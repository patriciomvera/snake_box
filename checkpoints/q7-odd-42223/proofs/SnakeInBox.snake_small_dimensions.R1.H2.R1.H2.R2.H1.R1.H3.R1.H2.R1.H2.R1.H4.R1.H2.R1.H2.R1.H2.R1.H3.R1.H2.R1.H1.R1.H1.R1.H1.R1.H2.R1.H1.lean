import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (lf 286725) (lf 162730942447652) (lf 1477224662940811272) (lf 9445881521099197104318)) (node (lf 14027071633) (lf 106114751766673) (lf 6241869851) (lf 3522857)) (node (lf 88520954929301) (lf 105016045559979) (lf 9445746397716005126304) (lf 3375473)) (node (lf 1318945) (lf 34638576148527) (lf 679987) (lf 1318945))) (node (node (lf 13221568645) (lf 129204227498147) (lf 15906480269) (lf 3252619)) (node (lf 46732801122323) (lf 12282388643) (lf 68725718605853) (lf 3359031)) (node (lf 102814874558611) (lf 68723570860085) (lf 7315742763) (lf 3473789)) (node (lf 123708011454623) (lf 140200686117023) (lf 1684415537855774774) (lf 123708011454623))) (node (node (lf 10201727113) (lf 130303739076749) (lf 14430134419) (lf 3211535)) (node (lf 99516339658901) (lf 828761849185206420) (lf 139103322218709) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 15906726061) (lf 105565196386356)) (node (lf 11476983971) (lf 11806208975238779502624) (lf 16980599019) (lf 11476983971))) (node (node (lf 1433759) (lf 12819226791) (lf 999917328870719638) (lf 3244315)) (node (lf 10256777031044749778962) (lf 9076653869361651925142) (lf 69825364418591) (lf 3490133)) (node (lf 6375612447) (lf 139100905971869) (lf 7315529777) (lf 6375612447)) (node (lf 12148121765) (lf 9445602264933327044768) (lf 139105067049149) (lf 12148121765)))) (node (node (node (lf 1335443) (lf 162730942431240) (lf 1925339) (lf 141304359002305)) (node (lf 82814444134824463330082835) (lf 3691421747) (lf 14832853203) (lf 3326251)) (node (lf 828750302635278484) (lf 9224227824150620029098) (lf 1941701) (lf 3539313)) (node (lf 35736342732825) (lf 69823216705567) (lf 2023603) (lf 35736342732825))) (node (node (lf 13221666949) (lf 129205167022243) (lf 6510223437) (lf 3326211)) (node (lf 29139004465157) (lf 1482805) (lf 68725718556749) (lf 3359035)) (node (lf 120409073901723) (lf 35738221977645) (lf 16040943787) (lf 3383707)) (node (lf 106113677893777) (lf 140200551866543) (lf 2023639) (lf 106113677893777))) (node (node (lf 9887797112474236461060) (lf 8707709974640019669132) (lf 102762974726246480931749908) (lf 3326223)) (node (lf 117110136316053) (lf 65425170161703) (lf 139103322218653) (lf 3227975)) (node (lf 88521223397517) (lf 139100906021045) (lf 15906480301) (lf 105565599039546)) (node (lf 1351717) (lf 141300197744829) (lf 17114816731) (lf 1351717))) (node (node (lf 2214731789) (lf 35737416622125) (lf 6510272597) (lf 3178785)) (node (lf 118207768879251) (lf 106115288719541) (lf 140202833862871) (lf 3342685)) (node (lf 4228112407) (lf 9298010295745849426076) (lf 1657385143260282928) (lf 4228112407)) (node (lf 1368103) (lf 5704818693) (lf 1139548160517701820) (lf 1368103)))) (node (node (node (lf 2483101701) (lf 58827831877675) (lf 7315628109) (lf 141304291885248)) (node (lf 10403111059) (lf 3959873587) (lf 14698569883) (lf 3457325)) (node (lf 1269787) (lf 9224227823600260169882) (lf 15839297700) (lf 3252619)) (node (lf 53330676293657) (lf 106115691405495) (lf 137455463973042) (lf 53330676293657))) (node (node (lf 1140924421) (lf 1417261) (lf 123709085556881) (lf 3457285)) (node (lf 83418980732527781374738436) (lf 11363716796102272647188) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 981886983952629915) (lf 68723839311917) (lf 8389501035) (lf 1245208)) (node (lf 123705863905425) (lf 7084410014100092207262) (lf 8523849851) (lf 123705863905425))) (node (node (lf 112710479093893) (lf 4228243495) (lf 120960574963860) (lf 3490067)) (node (lf 117110136283269) (lf 11437512780695877238806) (lf 139103053652125) (lf 3490121)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 8523735147) (lf 138551351017536)) (node (lf 3557138469) (lf 141300197728441) (lf 2072701) (lf 3557138469))) (node (node (lf 82209907429036952849055752) (lf 3288702993) (lf 712729) (lf 3391779)) (node (lf 118209782145171) (lf 105565532897460) (lf 140202699579551) (lf 3490145)) (node (lf 10805829783) (lf 35738356244527) (lf 1007733) (lf 10805829783)) (node (lf 100617059360931) (lf 13758931077) (lf 14093884496544902529118) (lf 100617059360931)))) (node (node (node (lf 4630683653) (lf 96218878664867) (lf 15906513101) (lf 3162371)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 68725987057755) (lf 3424565)) (node (lf 10404368998033204142098) (lf 35738222026781) (lf 1630375) (lf 3375485)) (node (lf 106113677910173) (lf 106115691372719) (lf 2023543) (lf 106113677910173))) (node (node (lf 139273) (lf 90673421238059478307602444) (lf 14430150867) (lf 3178765)) (node (lf 99516339626131) (lf 103915996995733) (lf 139103053766869) (lf 3408193)) (node (lf 51129505521691) (lf 68723570810909) (lf 8389500973) (lf 105564659515436)) (node (lf 2617548835) (lf 9371810785588483047582) (lf 8523833451) (lf 2617548835))) (node (node (lf 385041) (lf 12819243183) (lf 1761367) (lf 3277079)) (node (lf 30238650343447) (lf 105015642841239) (lf 69825498701915) (lf 3293515)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 17114718383) (lf 1835104)) (node (lf 99517413499043) (lf 7121298999747529801888) (lf 14020088513050138345532) (lf 99517413499043))) (node (node (lf 10805715081) (lf 532529) (lf 794649) (lf 3375401)) (node (lf 963870386419859607) (lf 1531963) (lf 12986944728738600452128) (lf 3211631)) (node (lf 12819095707) (lf 35738356211743) (lf 1007735) (lf 12819095707)) (node (lf 100067236438178) (lf 21878194247) (lf 14093884494345342271550) (lf 100067236438178))))) (node (node (node (node (lf 141839281831940) (lf 1333091880531165192) (lf 876621) (lf 9445881518900173848766)) (node (lf 1543675923) (lf 97318457409680) (lf 6376087579) (lf 3195179)) (node (lf 101715094462613) (lf 105016045559963) (lf 1153045214564843680) (lf 3408241)) (node (lf 35736342749213) (lf 34638576148511) (lf 111830139851395718072385586) (lf 35736342749213))) (node (node (lf 11074117765) (lf 129205167038635) (lf 1712209) (lf 3260675)) (node (lf 29139004497941) (lf 12282388627) (lf 68725987057749) (lf 3408183)) (node (lf 120407060603027) (lf 33539064438813) (lf 7449960491) (lf 3506557)) (node (lf 88521223381137) (lf 105015911309487) (lf 2089207) (lf 88521223381137))) (node (node (lf 24740957921293) (lf 6936768500368374268044) (lf 14698569875) (lf 3244303)) (node (lf 117108525703317) (lf 846776247694688404) (lf 123709890928797) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 139104127639725) (lf 1474612)) (node (lf 12013854883) (lf 1441187619047604256) (lf 16980599003) (lf 12013854883))) (node (node (lf 11678236816) (lf 16040583343) (lf 1108007568553951382) (lf 3326235)) (node (lf 10256777044239291973655) (lf 9076626847213796245654) (lf 12913153249393756520478) (lf 3539285)) (node (lf 2080595991) (lf 139100905906333) (lf 202317522370640) (lf 2080595991)) (node (lf 11611185285) (lf 9445602263833815416992) (lf 1153060609606910172) (lf 11611185285)))) (node (node (node (lf 10872832132) (lf 1400875) (lf 15705260236) (lf 141304358772929)) (node (lf 10134659219) (lf 3959857203) (lf 16846135515) (lf 3375405)) (node (lf 828746454143238280) (lf 9224227824150620029082) (lf 1941669) (lf 3539315)) (node (lf 35736342732817) (lf 69823216672815) (lf 2056403) (lf 35736342732817))) (node (node (lf 13221798021) (lf 837765199746654370) (lf 794705) (lf 3350935)) (node (lf 46731190509573) (lf 11363464594523139899412) (lf 51132995575837) (lf 3391803)) (node (lf 120409073868947) (lf 35738221977629) (lf 16846250155) (lf 3408255)) (node (lf 123705863938193) (lf 140200551866527) (lf 2023607) (lf 123705863938193))) (node (node (lf 86321394720901) (lf 8707709976289488437388) (lf 117112149942421) (lf 3490065)) (node (lf 99516339626117) (lf 11437260579116744491030) (lf 139103053717709) (lf 3375433)) (node (lf 103914654638235) (lf 103916399599773) (lf 139104127393965) (lf 1523770)) (node (lf 3020202019) (lf 106115691389105) (lf 17114816699) (lf 3020202019))) (node (node (lf 2214731785) (lf 4362477615) (lf 712789) (lf 3211553)) (node (lf 100615985504407) (lf 101717107974297) (lf 123710025162911) (lf 3211615)) (node (lf 6375596055) (lf 9298023808193998979228) (lf 202317522141232) (lf 6375596055)) (node (lf 3691307043) (lf 1459212463857246212) (lf 1153060608667254972) (lf 3691307043)))) (node (node (node (lf 1409392645) (lf 58827831894059) (lf 6241755149) (lf 1157564759124213952)) (node (lf 12013723795) (lf 3691405331) (lf 16846119067) (lf 3522861)) (node (lf 32437673631771) (lf 1548349) (lf 2023663) (lf 3449251)) (node (lf 53330676293649) (lf 106115691405487) (lf 8389566549) (lf 53330676293649))) (node (node (lf 1677795333) (lf 90671650296583557193433100) (lf 14027423888) (lf 3482023)) (node (lf 86321931657363) (lf 93091568025196665124454420) (lf 123709890978005) (lf 3277119)) (node (lf 981886983952621714) (lf 68723839311901) (lf 7315742765) (lf 116558702215196)) (node (lf 123708011454617) (lf 9371810785588751548590) (lf 8389615723) (lf 123708011454617))) (node (node (lf 112711552966797) (lf 7449468967) (lf 117112082825364) (lf 3178773)) (node (lf 6641530511650192507012) (lf 11437512784544503480342) (lf 9298167940976811278492) (lf 3195211)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 8523735087) (lf 123159530176596)) (node (lf 3020201989) (lf 141300197728417) (lf 14020088513050675347548) (lf 3020201989))) (node (node (lf 9731940489) (lf 401453) (lf 794709) (lf 3211559)) (node (lf 118209782210711) (lf 101717040857240) (lf 1008928926708973726) (lf 3514795)) (node (lf 12819112095) (lf 35738356244511) (lf 958563) (lf 12819112095)) (node (lf 11745419427) (lf 14295801989) (lf 14093884496544902529086) (lf 11745419427)))) (node (node (node (lf 4630814725) (lf 102816082665643) (lf 14027432077) (lf 3187075)) (node (lf 1220629) (lf 12148170915) (lf 53332555816989) (lf 3473717)) (node (lf 87421711769747) (lf 68723839311931) (lf 135255903748262) (lf 3391869)) (node (lf 123705863954589) (lf 106115691372703) (lf 8523800663) (lf 123705863954589))) (node (node (lf 204809) (lf 97318390292621) (lf 14698586323) (lf 3195149)) (node (lf 117108525670547) (lf 103915996881045) (lf 121510733455517) (lf 3440961)) (node (lf 15944730714125) (lf 68723570745373) (lf 7315497005) (lf 1409068)) (node (lf 2885984291) (lf 1581121) (lf 8523833435) (lf 2885984291))) (node (node (lf 148437157003280) (lf 16040468655) (lf 6376054807) (lf 3408153)) (node (lf 47832447000599) (lf 100617327796375) (lf 69825498701911) (lf 3342667)) (node (lf 1302559) (lf 139101174472861) (lf 139654017663150) (lf 2064508)) (node (lf 11611185315) (lf 9445602264933595545776) (lf 114852565098911132447113276) (lf 11611185315))) (node (node (lf 11879456905) (lf 401425) (lf 1794139) (lf 3408169)) (node (lf 963870386419851410) (lf 94905178124558541550665770) (lf 1153045214564942032) (lf 3244399)) (node (lf 14966579355) (lf 69823350956087) (lf 974931) (lf 14966579355)) (node (lf 3288653861) (lf 1753287) (lf 9445881521099734106334) (lf 3288653861))))) (node (node (node (node (lf 1204357) (lf 162730271342600) (lf 181426532859980) (lf 9408965512754617893054)) (node (lf 1812111379) (lf 105564995960976) (lf 104576584825608357357961242) (lf 3244331)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 1153045214430625952) (lf 3457393)) (node (lf 35736342749209) (lf 69823216705591) (lf 2056439) (lf 35736342749209))) (node (node (lf 13221601413) (lf 102816082649251) (lf 663629) (lf 3285391)) (node (lf 29138736029701) (lf 12550824099) (lf 68725987057741) (lf 3424567)) (node (lf 120409073885339) (lf 68723570860077) (lf 15906726059) (lf 3539325)) (node (lf 106113677893785) (lf 105015911309471) (lf 17114783959) (lf 106113677893785))) (node (node (lf 24740957888517) (lf 8707709976289488486564) (lf 981902380739747986) (lf 3260687)) (node (lf 99516071190661) (lf 846777897163456660) (lf 139103322218701) (lf 3342661)) (node (lf 85837127663780156267462668) (lf 103916399665325) (lf 16980484301) (lf 102266795671606)) (node (lf 12013887651) (lf 1441187618913386528) (lf 16980598971) (lf 12013887651))) (node (node (lf 1187857) (lf 8781505959783715651750) (lf 1108003719927611542) (lf 3391773)) (node (lf 87421443301523) (lf 9076653869361651826838) (lf 123710025195735) (lf 3490139)) (node (lf 4228112411) (lf 7084401006900703232156) (lf 202317522370608) (lf 4228112411)) (node (lf 12148056197) (lf 1613893) (lf 1153060609606910140) (lf 12148056197)))) (node (node (node (lf 872488965) (lf 32438747504683) (lf 1679437) (lf 141304224555201)) (node (lf 10403094675) (lf 3557187619) (lf 14832853147) (lf 3391789)) (node (lf 828750302635278472) (lf 9224227824150619963546) (lf 1613989) (lf 3211639)) (node (lf 53330676293661) (lf 69823216672799) (lf 2056371) (lf 53330676293661))) (node (node (lf 7231862348606289805445) (lf 1053937981860438178) (lf 663569) (lf 3391749)) (node (lf 46732801187861) (lf 11363716799950764785700) (lf 68725718556701) (lf 3440955)) (node (lf 837756402579759250) (lf 68723839311925) (lf 1126030764565946538) (lf 3441023)) (node (lf 123708011454621) (lf 140200551833775) (lf 16577650871) (lf 123708011454621))) (node (node (lf 95118293082253) (lf 7449485359) (lf 121510330671253) (lf 3358995)) (node (lf 117108525670533) (lf 11437512784544503578662) (lf 121510330736797) (lf 3408201)) (node (lf 121508719730837) (lf 139100906021037) (lf 1135037413930401964) (lf 138550948364346)) (node (lf 3557072931) (lf 141300197744825) (lf 16846250171) (lf 3557072931))) (node (node (lf 3288604689) (lf 4362477615) (lf 794711) (lf 3277089)) (node (lf 118208171548823) (lf 106115288719513) (lf 140202833862815) (lf 3277151)) (node (lf 6375858207) (lf 1564735) (lf 202317387923504) (lf 6375858207)) (node (lf 3691372583) (lf 14295867589) (lf 2089087) (lf 3691372583)))) (node (node (node (lf 2483134469) (lf 10994736874783114616866) (lf 14027432133) (lf 141304291655872)) (node (lf 12013756563) (lf 3959840803) (lf 9224371956933029675162) (lf 3375413)) (node (lf 32437539397651) (lf 35738222026805) (lf 1958087) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 8389566517) (lf 87046200935750735069642768))) (node (node (lf 73733) (lf 90673421238059478307651620) (lf 5839167571) (lf 3514795)) (node (lf 99516071190675) (lf 11363716799950764670996) (lf 139103322218715) (lf 3350935)) (node (lf 1286173) (lf 33538661785629) (lf 68726792478765) (lf 1277980)) (node (lf 123708011454609) (lf 9371810785588751548574) (lf 8389615707) (lf 123708011454609))) (node (node (lf 918820095555379332) (lf 7449600047) (lf 990909030104334484) (lf 3211543)) (node (lf 1237015) (lf 105015777091751) (lf 9298154428528259072156) (lf 3244363)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 1648386740300103726) (lf 1736788)) (node (lf 3557072901) (lf 141300197695665) (lf 14020088513050675347516) (lf 3557072901))) (node (node (lf 11879456909) (lf 4362477613) (lf 6510256153) (lf 3309863)) (node (lf 819742003801809042) (lf 105565532897432) (lf 1144037465621479582) (lf 3309923)) (node (lf 14966595743) (lf 69823350956091) (lf 958547) (lf 14966595743)) (node (lf 12282290339) (lf 116561924366468) (lf 14093884496544902398014) (lf 12282290339)))) (node (node (node (lf 78582687194285503361908741) (lf 129204361732267) (lf 14832738501) (lf 3195139)) (node (lf 29138736029715) (lf 12148170899) (lf 68725718605909) (lf 3506485)) (node (lf 102815008792731) (lf 33539064504365) (lf 1925227) (lf 3416479)) (node (lf 106113677910169) (lf 140200686117047) (lf 8523800631) (lf 106113677910169))) (node (node (lf 84122371432581) (lf 130303739125901) (lf 14295916691) (lf 3244301)) (node (lf 117110136283283) (lf 846777897163571364) (lf 139103053766813) (lf 3473729)) (node (lf 51129237020685) (lf 106115557187765) (lf 68726792233005) (lf 138550008840236)) (node (lf 87650737709102135901454371) (lf 1441187619047702576) (lf 8523833403) (lf 87650737709102135901454371))) (node (node (lf 1302673) (lf 11745452199) (lf 122609976631447) (lf 3424537)) (node (lf 30238650327059) (lf 7010591510958326464662) (lf 69825498701855) (lf 3391829)) (node (lf 2214846491) (lf 103915996946589) (lf 7449976913) (lf 2080894)) (node (lf 12148056227) (lf 9445602264933595545760) (lf 14020088509751603462204) (lf 12148056227))) (node (node (lf 14026940553) (lf 4362477585) (lf 6376104027) (lf 3424553)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 1013431976714698912) (lf 3285391)) (node (lf 12819095703) (lf 69823350956079) (lf 974899) (lf 12819095703)) (node (lf 2617548809) (lf 565257) (lf 9445881521099734106302) (lf 2617548809))))) (node (node (node (node (lf 1335429) (lf 162730942447624) (lf 1925325) (lf 141304359002337)) (node (lf 1812127763) (lf 1466419) (lf 14967087323) (lf 3309867)) (node (lf 720660063086346376) (lf 7010609527555859234970) (lf 194620672466978) (lf 3482023)) (node (lf 53330676293663) (lf 69823216705583) (lf 2023635) (lf 53330676293663))) (node (node (lf 11074183301) (lf 129205167055019) (lf 5436448785) (lf 3293443)) (node (lf 46732801155093) (lf 12550824083) (lf 68725987057693) (lf 3522871)) (node (lf 102815008776339) (lf 68723570860061) (lf 16846282987) (lf 3359103)) (node (lf 123705863938201) (lf 140200551866551) (lf 17114783927) (lf 123705863938201))) (node (node (lf 42334217805837) (lf 8707709976289488486540) (lf 1744981) (lf 3293455)) (node (lf 117108257235077) (lf 1499191) (lf 123709890863261) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 103916399665309) (lf 16980484269) (lf 1490998)) (node (lf 801734203301724323) (lf 106115691421881) (lf 17114816747) (lf 801734203301724323))) (node (node (lf 1140957193) (lf 1450033) (lf 1108007568553853078) (lf 3359007)) (node (lf 100615582834835) (lf 9076653868811560468630) (lf 140202833862875) (lf 3277149)) (node (lf 6375596059) (lf 9298023808194401632412) (lf 1657385143260282928) (lf 6375596059)) (node (lf 810742502000967812) (lf 5704884293) (lf 1153060609606779068) (lf 810742502000967812)))) (node (node (node (lf 1409359877) (lf 32438613270563) (lf 7315497029) (lf 141304291885280)) (node (lf 14161191059) (lf 3557187603) (lf 14967070875) (lf 3440941)) (node (lf 828750302635262088) (lf 9224218816401005428890) (lf 15906414757) (lf 3228023)) (node (lf 35736342700049) (lf 96114251522628260181950494) (lf 1728691) (lf 35736342700049))) (node (node (lf 1122313) (lf 1053944579064430763) (lf 6510223377) (lf 3449251)) (node (lf 46732801122309) (lf 11363716799950764785684) (lf 68725718491165) (lf 3506491)) (node (lf 981871590655615122) (lf 35738221912093) (lf 1941613) (lf 3539327)) (node (lf 106113677861009) (lf 140200551833759) (lf 2056315) (lf 106113677861009))) (node (node (lf 95118293049477) (lf 7449468971) (lf 120960574963908) (lf 3424531)) (node (lf 117110136348821) (lf 11437512784544503578646) (lf 139103053717661) (lf 3424585)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 1957999) (lf 1572928)) (node (lf 29140078338083) (lf 141300197744801) (lf 16846119099) (lf 29140078338083))) (node (node (lf 5436088337) (lf 4362477613) (lf 6510272537) (lf 3326241)) (node (lf 118209782161559) (lf 106115288703129) (lf 140202699612375) (lf 3318163)) (node (lf 86441664369572614550798358) (lf 35738356244535) (lf 974965) (lf 86441664369572614550798358)) (node (lf 1324087980348203042) (lf 117111747289221) (lf 69826975227967) (lf 1324087980348203042)))) (node (node (node (lf 2483200005) (lf 10994736881380318601250) (lf 14832771277) (lf 141304157438144)) (node (lf 14161240211) (lf 12282405043) (lf 1810525) (lf 3391797)) (node (lf 50031738724379) (lf 35738222026797) (lf 1958055) (lf 3219847)) (node (lf 88521357631641) (lf 140200686117051) (lf 7852433461) (lf 88521357631641))) (node (node (lf 1677860873) (lf 90673421238059478307651596) (lf 5704933395) (lf 3547567)) (node (lf 117108257235091) (lf 103916265447603) (lf 123709890977949) (lf 3375425)) (node (lf 18143888236565) (lf 68723570810925) (lf 8389501005) (lf 100067101294636)) (node (lf 1335331) (lf 9371810785588751483038) (lf 8389615675) (lf 1335331))) (node (node (lf 918828891648401540) (lf 11879702699) (lf 120960574849172) (lf 3227927)) (node (lf 30238247673875) (lf 105015777091735) (lf 1826911) (lf 3260747)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 17114718443) (lf 1753174)) (node (lf 29140078338053) (lf 141300197695649) (lf 14020088513050675216444) (lf 29140078338053))) (node (node (lf 14026940557) (lf 4362477585) (lf 696345) (lf 3326247)) (node (lf 963857191877664914) (lf 105565532881048) (lf 1843297) (lf 3342691)) (node (lf 10671579287) (lf 35738356211759) (lf 958515) (lf 10671579287)) (node (lf 12282355879) (lf 1630279) (lf 14093884496544365527102) (lf 12282355879)))) (node (node (node (lf 10000343173) (lf 102815948431523) (lf 13758931085) (lf 3227907)) (node (lf 29139004465171) (lf 12550856883) (lf 51133398294557) (lf 3522869)) (node (lf 120407194837147) (lf 33539064504349) (lf 7449976939) (lf 3441021)) (node (lf 123705863954585) (lf 140200686117039) (lf 7986667575) (lf 123705863954585))) (node (node (lf 9664798852) (lf 97318390243469) (lf 14698602707) (lf 3162383)) (node (lf 86321931657349) (lf 846777897163571348) (lf 123709890928845) (lf 3506497)) (node (lf 85835946946058649289785356) (lf 106115557187757) (lf 16980484331) (lf 100067638165556)) (node (lf 11476967587) (lf 1441187619047702560) (lf 17114833147) (lf 11476967587))) (node (node (lf 1433745) (lf 12819226795) (lf 1108007568553951430) (lf 3490073)) (node (lf 47832447049751) (lf 9076653869361651925158) (lf 69825364451415) (lf 3424597)) (node (lf 4228128799) (lf 139100905971885) (lf 7449976881) (lf 4228128799)) (node (lf 99517413499013) (lf 9445602264933595480224) (lf 141304224768189) (lf 99517413499013))) (node (node (lf 11879587985) (lf 106114751783085) (lf 6241869907) (lf 3457321)) (node (lf 10330320810210796666888) (lf 94905178124557991190806554) (lf 1153045214564941984) (lf 3342703)) (node (lf 14966579351) (lf 69823350956063) (lf 1007667) (lf 14966579351)) (node (lf 1333091880531165192) (lf 663561) (lf 9445881521099733975230) (lf 1333091880531165192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc3afc2750779 0x1d863a5873b062e 0x1d8e0d5819b00c5 0xc161a58305048d) (w 0x17523b2c71d0d2d 0x18bc34c47678b6e 0x1da626085e28c5f 0x101430f87110da9)) (q (w 0x17c1d8476b8006 0x1c7436e43b180ba 0x12e4265840a8dbb 0x1b0631b86c08edb) (w 0x187a3b7c289055d 0x1886001861f8c42 0x16c30e87170c81 0x1c4c35d47718006))) (q (q (w 0x1a8639486a08ee7 0x110c2c847758d6e 0x1c6e38e871a8eef 0x1dee1df87798d72) (w 0x1b823bec28b055d 0x18bc38f46358c6a 0x6840da80628dc3 0x1e060e882ac8eff)) (q (w 0x192602d862b0c91 0x18a3c1c0cf0585 0x12b42eb47858362 0x2dc21e84508f0f) (w 0x1e2e39487188f13 0x196e34b871d0cb5 0xabc34bc6370d3d 0x1e3639486b68d3f)))) (q (q (q (w 0x1cb4352c7130d49 0x1e3e26785e88e5b 0x3d23c8c1890789 0x16423c9c1770122) (w 0x17142c847958b52 0x1e6639487268f2f 0x1c9a31bc6370d4d 0x1c9e2f986a78f1a)) (q (w 0x1c0a3c6c7990e01 0x10e4232479b8e36 0x1bc637986f08f3b 0x17923cfc4c108a1) (w 0x133c2f347a18b7e 0x1e9626184508f47 0xb7c171817d01ed 0x134e20484d28f4f))) (q (q (w 0x101432087170da5 0xe142fa47a980b6 0x1eb635383c08f57 0x15bc3d7c7270779) (w 0x10f404c47b18ae2 0x1a0e38b86828f67 0xaac3dac7650d71 0x1ee62a385e48f6f)) (q (w 0x1c4c34747bb8b8a 0x1ef605a82be8d1f 0x2f43d947bf853a 0x1a3e34786988f83) (w 0x118a346c71d0d19 0x10ec22847c38b4a 0x1f1e14d82bc8f8b 0x1c84348c7070d21))))) (q (q (q (q (w 0x1f2e319869a8f93 0x9643e6c17300c5 0xb962c482e48f9f 0x17f23e8c39500c5) (w 0xac23e9c39d0b4e 0x1f242ea42b18512 0x1f5629c87c98472 0x178a3ebc5b70bad)) (q (w 0xd7c15e47d98b7e 0xf143da82b48fb7 0x199638e86648fbb 0xb0a3edc1d90fb5) (w 0x1f861af87df83b2 0x1f8e3a185970ea9 0x1cf6194832d0e79 0x18a3f2c39105c1))) (q (q (w 0x179a3f3c39f0742 0x85a3f4c4cf06b6 0x1fae11982390a42 0x17d23f6c3a705c1) (w 0xe4c3e847ef89b6 0x18ae31586da8727 0x133c3e8c43908a1 0x87c18747f18186)) (q (w 0x13a42d285fe8fe7 0xea41d580628feb 0xf142bb87b68fef 0xe8c18447b78fba) (w 0xa441b782fc8fbb 0x1b4e36984048ff3 0x1e823d9c1210f65 0x86c3ee47a18c12)))) (q (q (q (w 0x4741d2830a8fbb 0x175a1d2c7dd00c6 0xe1416747dd8afe 0x1c4c36f47fb8b3a) (w 0x15f42bf85f48dbf 0x1ffe2de82fa8ffb 0x17de2fc85790bed 0x17522fcc7130e3d)) (q (w 0xc8415988018dc2 0x16c42ea48038516 0x201e38b861c900b 0x202614583150559) (w 0x96e03f825b00c5 0x113a405c0c708a5 0x1e2c354480d8876 0x203e1bd83bc8f17))) (q (q (w 0x117a408c0eb00c5 0x102a409c4e5087e 0x17042e1881587da 0x115240cc44f102f) (w 0xfb4227481b8876 0x20662c58818903b 0x2c430c87150ca5 0x1bf435940b18006)) (q (w 0xe3e02d838f0c8a 0x186c334803b0329 0x824128805b0c7e 0xaf230cc06f0402) (w 0xbbc30dc33d0532 0x165419b82ac8ca7 0x165c05382b48d67 0x206e25c881a903f)))))) (q (q (q (q (q (w 0xc4421d8177025d 0x15f43d748218b22 0x1de41de47af8afe 0x16dc1b785d51047) (w 0x209e13a8539104b 0x1e12414c0ef05c5 0xa2c3c04785833e 0x1bcc32f431d863a)) (q (w 0x20ae0bb81328cbf 0x20b60f683810599 0x189620286250dad 0xc5c1de46d78dce) (w 0x20be0e982088dcf 0x1442418c3ed0a21 0xf942884833883e 0x4e609c8448906b))) (q (q (w 0x1192415c0911055 0x16fc3ae483781de 0x20ee0c483be9073 0x20ea36ac6d50809) (w 0x3c4171483b8632 0x1dce3b9867c907b 0x19f241fc1e10585 0x1dcc104467d8e26)) (q (w 0x18ce319867e8ee7 0xafa420c17b0265 0x190402d48438192 0x21163b688188c83) (w 0xaf232ec7130cb9 0x9fc031484786a2 0x167c16748498502 0x1e6c2b6484b81b6)))) (q (q (q (w 0x19fa427c5d5109b 0x14bc288467f8f96 0x1df6190877c8f97 0x1dc2412c31b1049) (w 0x114a06bc0d901ae 0x214616080d98b1e 0x1d9a429c36d05cd 0x163c16148558636)) (q (w 0xc843eb485788a6 0xb8413087cc90b3 0x12e424a47cd85c6 0x2176267845090b7) (w 0x217e1458315055d 0xb9a430c22d0621 0xd14161486383d2 0x1dd41df48658532))) (q (q (w 0xabc32d80fe90cf 0x1f762bb87dc8cb7 0x175a36dc6db0809 0x21ae2db8869894e) (w 0x562436c5a30b21 0x17d2437c04d0346 0xc8415948718b62 0x4840a948738516)) (q (w 0x21de10f81c690eb 0x21e606a84d708c5 0x17e634c85f90bad 0xbc0ff4699855e) (w 0x21f6215856c90f7 0x180630185850c01 0xebe1d683af00c5 0x18a301c2890f01))))) (q (q (q (q (w 0x117a43fc39b0732 0x17e2244c489090e 0x39c08245f98b62 0x220e07784629103) (w 0x1352442c0e908c5 0x12341854887826a 0x163418348898916 0x1bf43224307861a)) (q (w 0x19160178106861b 0x119a445c5b10bad 0x1a62230c4610b0e 0x119e2ca8339015a) (w 0x19a2446c5570bf9 0x146a334c63f0e2a 0x19a402d488f8a9e 0x1014315866e8cd3))) (q (q (w 0x22462d484628cdf 0x224e2e682230611 0x155c3024895853e 0xa7c1a58892912f) (w 0x20ae41581089133 0x122e24584870bfd 0x226e14f85ab05c1 0xb8244ec58d0bfd)) (q (w 0x1a22079c5ad01e6 0x1a2610a84050c56 0xece1da80610765 0x464001861f0cc1) (w 0x187e11081c6876b 0xc22330c5cd0611 0x1ad437b489f843e 0x1bde00185070c52)))) (q (q (q (w 0x176a450c0f105c1 0x1fc3e748a38e3e 0x1aa639486a880ff 0x19da3e7c2fd0d2a) (w 0x912315c4050c56 0x1ac2452c2fb0416 0x1c7c2ea46b18d86 0x22a61108244914f)) (q (w 0xa455c5ab0b21 0x754310461d8c3a 0x119a456c28f051a 0x201c32a4467895a) (w 0x16a32ac0e10006 0x13a427f430d861a 0x1f6a457c60b100f 0xa443fd47db8536))) (q (q (w 0x1f8614d87e08ff7 0x21623bec5950ef9 0x10ec42d48598b2a 0x21ce2ca887290b7) (w 0x209a401c5951005 0xa7c1d248278662 0x18a63148002874b 0xa311c6230005)) (q (w 0x18b400e40038c4e 0x76318801c8c4f 0x16a316c64300b5 0x191c02d46318c7e) (w 0x1c6325807080b7 0x22231fc6510111 0x193404446438c9e 0x5be333816e8113))))))) (q (q (q (q (q (q (w 0x10120dec6710379 0x1b9424244058db2 0x141e37a8506890b 0x16822c1c70b0b05) (w 0x1c3c2d046478e1a 0x22639480888b43 0x1c120b7c72902dd 0x1c1c00e464b8e0e)) (q (w 0x193637986d0803b 0x18fa038c6f300e1 0x1bcc242463f8de6 0x193e38e86aa890b) (w 0x6f2313c71d0c4d 0x1c4c36741bd8e3a 0x190e38986428ca3 0x1a02333c6c30d25))) (q (q (w 0x1c5431846718d86 0x18ee38b863a8c63 0x1b4a30ec7170c39 0x1c4436446818e2e) (w 0x195e38886568d27 0x188a2d0c7110b41 0x1bbc00146238dfa 0x16e377805a8007)) (q (w 0x198a202c6ef0809 0x1ad433b46638d6a 0x18a635a86288cef 0x200a355c5c310b5) (w 0xd2c1d246b58b6e 0x18660af8618874b 0x2a02ac02500a9 0xa2416646c3854a)))) (q (q (q (w 0x1b3e14482ce8d93 0x114a368c58f08a9 0xa9418746d38b16 0x39409380988db3) (w 0x1882072c2a7087a 0x1b0a372c28d051e 0x139424a46c3854e 0x1252095c5cf0256)) (q (w 0x1d9435146ef8b9e 0x1bce14486cf055e 0x1bd615388930815 0x198610f86610815) (w 0xf6442480eb1135 0x1bf61c8833f05da 0x1ea2382c5570a59 0x1142383c26d0a62))) (q (q (w 0x24407d470b8b16 0x1674166470d82ee 0xa0e02e82828e1f 0x35a388c2730ad9) (w 0x8343b840d783d6 0xed624183b48e27 0x189a06bc1ed01ad 0x1141f4803503a6)) (q (w 0x11dc39840ab8156 0x1a22313c75503a7 0x1c560f58689822e 0x17042e1854b0815) (w 0x1b9a38bc5e70bd6 0x1a1c10a46e784de 0x1c7629180038006 0x13fa214c4290f51))))) (q (q (q (q (w 0x29c157472989ae 0x1d943c048038b2e 0x2e4005485b8d72 0x11dc3aa40cb8196) (w 0xb3439685f29127 0x1cb62ce81ed0aa6 0x8e244dc5510ed5 0x822138c2710086)) (q (w 0x13743d448b18076 0x166c3f744d989b2 0x1fba459c5bd0fdf 0x102a45ac5bd06ea) (w 0x18b245bc5450a7e 0x1eda45cc37d06fe 0x1ed41df48bb83a2 0xb9a45ec85f06ea))) (q (q (w 0xe6c42448bf81aa 0x179a460c3e307ba 0x153c2fe48c386c2 0xdd441d48c586da) (w 0x23263da82ac918f 0x17a2465c20b046d 0x1592466c5c10a7e 0x174142478d8f1a)) (q (w 0x166c3ab428580c2 0x23460f082bc919f 0x2302469c3890be9 0xc5445e48d586b2) (w 0x235e0ef82c4917b 0x17a2447c1e9111d 0x154c2f948d98b82 0x234a46dc5bd070e)))) (q (q (q (w 0x81a469c5bd09ba 0x5842fa48dd83de 0x13dc30a48df82be 0x238e2a385e891c3) (w 0x239613583710779 0x239e0c28373077d 0xb0c162829705e9 0xa5c17482be91d3)) (q (w 0x1b9e1ba86e691d7 0x461008011040d 0x23b618c818d077d 0x218a477c5470a21) (w 0xba415e486386da 0x1b9436a48f1852e 0xe341c5864091e7 0x9e418a83bc91eb))) (q (q (w 0x6441df48f786ea 0x23ee26b85f491f3 0x23f610481b9040d 0x72e0e581eb0401) (w 0x1884019c033105d 0x10fc2c8482f8396 0xb0c0f0873691ff 0x174a39bc2870522)) (q (w 0xbf2480c4a90a6e 0x1b5c258490382c6 0x24162a885f28daf 0x241e13b818f0789) (w 0x1d02484c3850be5 0x18723a0c31b0642 0x7d428d490b839a 0x7d416f490d8a9e)))))) (q (q (q (q (q (w 0x24460f282c4921f 0xef2423c1e1108d 0xefa135c26b06fa 0x9ac3d4818506fe) (w 0x16c33a81ee9227 0x24562aa85628ceb 0xbf2416c2911059 0xc9c3c3415d82ba)) (q (w 0x93410049178b6e 0x108c282424d84a6 0xdcc0ae83be9233 0x246e26b887082bb) (w 0x1642489c9071225 0x18b248ec443053a 0x2a1c0c3830702 0x1e421c1c29d0536))) (q (q (w 0x2e4161479184f2 0x794005491f86ba 0xb1414e829b1243 0x9cc4274923857e) (w 0x198c36d49258a72 0xbec17e85210232 0x148617e80870233 0xab2331c6e110b1)) (q (w 0x1e6c2b149278dc2 0x1e6c2b249298baa 0x2a496c8051257 0x71a497c2a10546) (w 0xbac17149318452 0x7dc4084933852e 0x21fc408c2df05c2 0x15fc2f9493585da)))) (q (q (q (w 0x1b4c20e870a926f 0x24ee04980fa9273 0x1f9249ec17101e9 0xdec16747e5853e) (w 0x704116493f8512 0xa9c090830a9283 0x227e152889e9287 0x1af24a0c25d1281)) (q (w 0x196407049458c96 0xb44166862302d2 0x5a60c383be81c3 0xfcc005462386f2) (w 0x251e2c784508cb3 0x22423b9c7730789 0x19624a4c0d509ae 0xb04428829d0536))) (q (q (w 0x76c0f1800a90a3 0x253613c88b09297 0x22c24a7c279101d 0x9cc45849518cfe) (w 0x25563da82ae92a7 0x1b3a4abc42b0ad5 0x10a23bac3c30eea 0x12e42284429885e)) (q (w 0x114c010810a885f 0x16ec3d44959818e 0x257621c844e92b7 0x1224adc5b912b5) (w 0xb9a318c6310c72 0x18e615085ab03ea 0xb824afc3310779 0x125c2eb489d913a))))) (q (q (q (q (w 0x258e04d845092c3 0x259606481e110a1 0x259e15a88ad055d 0x25a62a985510f51) (w 0x1ea44b5c5b30ba9 0x25aa383c26d0e0e 0x21342ee496b8a62 0x5c40ba889c909b)) (q (w 0x1b9404e82ae82eb 0x2276320862d0c3a 0xad415680a50dc9 0x26c24b845092db) (w 0x25c6139884c92df 0x25ce13b81930789 0x188c1bb81930f51 0x1b044bac3bd078a))) (q (q (w 0x1c2424c84a50b66 0x25de2b6884d109e 0x25e616681fb0559 0x175420884990da9) (w 0x16d42eb497b8bae 0x25fe38d867a92fb 0x1a5c31b89790779 0x3fa4bcc2890d82)) (q (w 0x12743d449818136 0x1e363c685f29307 0x175a4c2c0cf0f49 0x1dc24b7c2af12de) (w 0x246a4c3c1ed03d6 0x6441e2491b8f32 0x16cc29a85d49313 0xf6c0ba825a9317)))) (q (q (q (w 0x5d61ce85a707ba 0x17f212dc09f055d 0x24d24c6c559073e 0x15fc2ea49358b56) (w 0x25f6250897c931f 0x1e0a4c6c5a31319 0xd4417a478386ba 0x12524c8c2c30582)) (q (w 0xbf2221c443011a 0xbbc3de49938646 0x7743e347bd853a 0x20ce21088328f8f) (w 0x23fe2e485a511fd 0x98612f8261038d 0xb724cac5cf0815 0x9e41de42dd85ca))) (q (q (w 0x20f24cbc32d05cb 0x16c4434483d8546 0xce4195875090d3 0x42400f810c9333) (w 0x266e01f810c803f 0x267615081f505c5 0x17fa4cfc29f05c1 0x18b24d0c4e70b92)) (q (w 0x3da109c6d50426 0xdd43a7417782ee 0x268e1a483550e96 0x245a4d2c35d0589) (w 0x13742fa49178b26 0x13762ce88f50c82 0x23aa47ac5250459 0xd1c15f49a786a6)))))))) (q (q (q (q (q (q (q (w 0x26ae2a785689353 0x5da4d6c3851165 0x14e440240918122 0x17742b885d882ef) (w 0x10f404584548bb3 0x26be22285908bbb 0x17aa4d8c02907e9 0x18a4d9c35b09a2)) (q (w 0x1792079c87f01e6 0x33400549b58a7e 0x1bc0368568936f 0xaac2bb82b48ad3) (w 0x1d5421c87568557 0x26e620a8432856b 0x4240858079007d 0x219e43386c89377))) (q (q (w 0xabc15680a91215 0x26fe24b8140937b 0xc3a4e0c00f0161 0x26c08549c38446) (w 0xab24e2c0d5005e 0x18dc2c149c78cfe 0x76c45449c99096 0x15620f80549153)) (q (w 0x39220fc5cd1329 0x171c38240e5816e 0x20f62d6883c8e0b 0x247a095c4410255) (w 0xa94498491f853a 0x20de2d688369263 0x2402454c5411151 0xc9c43549018b26)))) (q (q (q (w 0x1986152866090d7 0x1c1a4b7c59512dd 0x10e43cf470784fa 0x20e425c85e28f3f) (w 0x272e09286ee932b 0x14962e685250621 0x117a49fc59d127d 0x163c2fd89cd8a2a)) (q (w 0x19a40ca49cf8b1a 0x274617682e08cd3 0x274e0ea81cd0c41 0x17624d4c0c11351) (w 0x16544b649d5894a 0x69c43a496d865a 0x221243ac0b5068e 0x275e27488858882))) (q (q (w 0x13a4281807d0fcd 0x173c092830a93b3 0x21cc37085da93b7 0x1b624eec5b70b2a) (w 0x77416146d98b9a 0x2786372897a93bf 0x1b424f1c1e10f05 0x19cc0f749e587e6)) (q (w 0x173c36187f293cf 0x17a23f9c34b024a 0x27a61b185470b86 0x134a4f5c0a90dc9) (w 0x1f741574407880e 0x134e2ca87650e36 0x102a387c3850e1d 0x90429649ed8a92))))) (q (q (q (q (w 0xe941dc826104c6 0x1fdc36c85cd02f2 0x14c026840b0726 0x1c3f9834b054a) (w 0xa244254261843e 0x1b662a089ec84c7 0x20c23fbc5b10fdd 0x1c32418c1db0a92)) (q (w 0x1ec083810f05ae 0x5e403f825900c6 0x76c36c824880ff 0xb5e2e287a284b3) (w 0xd2c02982610cc1 0x87c12c80070fe6 0x1e1a580070fe6 0xb7a12cc8790be9))) (q (q (w 0x16ac0fa86390206 0x16c4393899684c3 0xb4c2be82ca8cc3 0xb4e3da876e8597) (w 0x1a8a393c2890559 0x74411a464f8c9e 0x32442847f384de 0xb4604182d090f3)) (q (w 0x17524f6c32d1009 0x33c4d349ef8e36 0x1c3e148870e934f 0x19224f8c50d08a9) (w 0x78443249f38326 0xa5c17582be93eb 0x27e60e882aa93ef 0x27ee14b82eb0581)))) (q (q (q (w 0x279a456c8ad103d 0x15aa4f3c61d0aa6 0x14ec3f949fd928a 0x1ec442d47f38652) (w 0x27fe19487af077a 0x280629b84810ed5 0x1dca501c1c103f1 0x274c36a4a058392)) (q (w 0x282606089f6940f 0x210a4f5c9eb0555 0x157c1044a0b85de 0x283e1998790941b) (w 0x1762508c5390ba9 0x2822509c537095e 0xbbc3134a1586ba 0x286629b85d8942f))) (q (q (w 0x1d7a50dc53713a9 0xd84504475f8652 0x27f64fe83c29413 0x1d2a50ec315077d) (w 0xc543ad873505ae 0xb5e189832d0656 0x1e8a50ec3751439 0x102a3d1c34f0c2a)) (q (w 0x133c3ad4a1f8976 0xf12510c7550e6a 0x15f42b788c99192 0x1144014892e9447) (w 0xcac4aa8790944b 0x1e462be856f0146 0x8224aac4790eb1 0x271e2be856f138e)))))) (q (q (q (q (q (w 0x1d6c26487910e69 0x17144714a2792aa 0xc54194874b0e76 0xa7c4294a298626) (w 0xb7c466894090a7 0xa7c1a7830911c6 0x1cd43a5836d0b8a 0x16643c888f705ca)) (q (w 0x3f41dd82a905ee 0x18bc35d859d0e8e 0x289c514857d1006 0xa8440b85909457) (w 0xeda516c0290016 0xb840fb84eb0f2e 0xa8c078883d1122 0xad43cf844f145a))) (q (q (w 0xbdc3a38a2b0eaa 0xaa42cc87590eae 0x166c2ce85ed01fa 0x1d6c51384790776) (w 0x240424e8912876f 0x1aec38f888b12d6 0x15f42b788030c5e 0x13ae1db832d0af2)) (q (w 0x17341b682fd0e95 0xa840fa859105be 0xfb405d800b0816 0x16644ae845107e6) (w 0x120421c85790afa 0x1cd437484b108f6 0xbdc0c281890c92 0x1d1c07e83bb0552)))) (q (q (q (w 0x1d5c23c84470b3a 0x9ac34a86a90b36 0xcb431786bb120e 0x3544cf4185876e) (w 0xefc07f874b06da 0xbdc2cc8185117a 0x1d1c07e83bb0552 0x1aec34e865f0b3a)) (q (w 0x15bc2be82af0c5e 0xec4b183b7065a 0xedc2b789ed0822 0x6162cd87570872) (w 0x15f42b78963055d 0x1c7c0c2888a8963 0xcb42b784b10c5e 0x166c3ab8439076e))) (q (q (w 0x1c94051869e830b 0x125c26185d70e6a 0x15e42be856f030a 0x11e43ac83b7065a) (w 0x6142758754830b 0x9441983f4830b 0xede21f89ca804b 0x7a434d86330409)) (q (w 0xce4051869889d7 0x207424b84cd0e6a 0x17342e7875b0816 0x15bc14f85910b8a) (w 0x1d1c2bc857d0b32 0x224c22382b50b3a 0x170c205465f8b36 0x14242f1869f8b82))))) (q (q (q (q (w 0x1d64306895d07da 0x6143a7889308f2 0x2552374c59b0eae 0x224c3ad86e90982) (w 0xe241c386748dd3 0x23f410384d70bee 0x10b42ae856109fa 0x7d430f45618846)) (q (w 0x3c4205892f0016 0x22fa33ac79d1026 0x6043bf865b0732 0x1464200892f0ac2) (w 0x1cec286867507ee 0x16642b785d50a72 0x6143a785790afa 0xf9401d859d0e8e))) (q (q (w 0x26c4ae83ed07e6 0x193434a879908a2 0x1c7c34d86330d3a 0x11e43ac84b10c5e) (w 0x1d2c37483210eae 0x166c22382b50cbe 0x130c4aa41859126 0x1a5c3be80a30e6a)) (q (w 0x1ba444988590e4a 0x61424b865f0e96 0x15862fc82ac830b 0x11422fcc29f0f2d) (w 0xeda326c44f0052 0x150c2a5840b09ca 0x1cec39a84c90bd2 0x171418983290656)))) (q (q (q (w 0x107c2c8465b8e96 0x2224205441f87da 0x3341f784568cbf 0x1d4419b87388ceb) (w 0x123409946e98e7a 0x21b2246c14f02b2 0x71a39cc5cb054a 0xd643dc473d8a56)) (q (w 0x2226153800a907b 0x1aec2b588c50779 0x22fe34d862f0c96 0x15f43b2871b12dd) (w 0x125c22b48c58af2 0x258e13a89889227 0xc2a4b7c5a10c59 0x14bc494499f8122))) (q (q (w 0x1d4c26487329253 0x5d60ba87d28e67 0x28a23a9c1850eb9 0x289e2e8832b1442) (w 0x1c12515c36311c5 0x151c2058a2d8446 0x1cec3a584d1097a 0xca418a8a290e6a)) (q (w 0x1f3c3a54a298656 0xdb408883030f02 0x268427386ab0e76 0x1da42f388b70a8e) (w 0x15f42cc856f0982 0xc0e30385bf0af2 0x1d4c3a78a291126 0x12d4205476992aa))))))) (q (q (q (q (q (q (w 0x94431647cf898a 0x265c48383c502be 0x18bc31986bb040e 0x224e13c832d0d36) (w 0x81a3d3c1f50f4d 0x19ec2d089970592 0x12c446288930d72 0x130c01d8471056a)) (q (w 0x61413c87910e6a 0x1d6c4aa8755065a 0x61623b874f0ed2 0x19d23b4c29f0fd9) (w 0x12e445b4675899a 0x18242f387a10f23 0xcd439a47ed8b7e 0x1ee445b873b097a))) (q (q (w 0x182418985e70f42 0x1fa630487e88f43 0x132c449c5450fb1 0x1644512895c945f) (w 0x113a512c4c10872 0x224a518c815097e 0x10c40314893898a 0x1dfc3aa84bf0a0a)) (q (w 0x17fc2ab84ed0816 0xe744d087d3131a 0x182c2cc859f0e8e 0x171c518840a8eff) (w 0xe744d0877f0b16 0x182c2cc859f0e8e 0x24c2c8477f8eaa 0x1fd41ce83a101ea)))) (q (q (q (w 0x28c627487c30c16 0x102c40a84bf12b9 0xad451885c70b92 0x16643aa877f0eae) (w 0x25543a9847701fa 0x10c42814185830a 0x1dfe40a844e8ea7 0xc2a518c4410b21)) (q (w 0x24bc2c84a33869e 0x28de2e4840a946b 0x144251cc5c70b21 0x13442054a3b8a7e) (w 0xc543a64a3d897a 0xcb43a4474d8ea2 0x1d06154874d0e82 0x26da3a4c5570a35))) (q (q (w 0x155c205474d8176 0x16fc30385fa8ea3 0x1f9c218840a936f 0x17ec30085c70b92) (w 0x22840054a3f8c16 0x21bc1d248a1925e 0x1d2c373873a9483 0x1d2a521c34f06c6)) (q (w 0xca418a873b0f76 0x4dc27c47bb8626 0x12c415784971442 0x1aa43b286f105fa) (w 0x23dc35b86b90d7e 0x118c3a584d706ea 0x15bc22384390bf2 0x3bc2bc857d0b32))))) (q (q (q (q (w 0x614398859b0eae 0x4de21587bb0ba2 0x4dc2fcc4730ea9 0x1d3c30a875d0eb2) (w 0x265c2f78956826f 0x1eee13c86b90e06 0x128c3aa82b51189 0x15bc3dd871b1116)) (q (w 0x1d743ac832d0b36 0x291606187348f77 0x291e24b84a708a2 0x1d3c09b87bb0eb5) (w 0x196e18a865a826f 0x1304512881712b9 0x7a4429874a8f77 0x1aec10088f705ca))) (q (q (w 0xab434d862f0c66 0x9e42be85990ade 0x17a4262865e902f 0x171414f834d112a) (w 0x23dc172874b06da 0x564029840a8cbf 0x13241b189e9119a 0x26c0568735034e)) (q (w 0x197c35c8765055e 0x205c0e8873b0a8e 0x15bc32d87bb0eaa 0x1d5c077857d0b32) (w 0x1d740c287310b36 0x1d5c07788168cb7 0xcb40c287310b36 0x14bc20f85108cbf)))) (q (q (q (w 0x17bc3a5892d053e 0x231435c899711ee 0x1d5c2cc856f0872 0x1eee13c832d0b36) (w 0x17bc24b89190ad5 0x1aec38f89971116 0x15bc34d862f0c96 0x14422f7c279065a)) (q (w 0x213c219852f082a 0x15e42b7842300fa 0x144401083f4882b 0x12dc2058541102f) (w 0x41c20a8505098e 0x69c2f782af0136 0x1eec3aa84670e6a 0x3bc2bc857d0ade))) (q (q (w 0x614398859b0eae 0x1cec0e48279065a 0x1d74308865f03a2 0x1d3c09b865b0eb6) (w 0xef443181fe826f 0x1d742ce874683ff 0x9e44ab4137826e 0x196e49585d48bdf)) (q (w 0x43a32fc3af1021 0x28448547bb807a 0x15bc15782ad002e 0x10ac45f48118afa) (w 0x139c205485384f2 0x153c2aa86050a3a 0x57c0ca80590ad2 0x1b044cb83c506da)))))) (q (q (q (q (q (w 0x16642b785d50e4a 0xcb42f681850af2 0x1be433582790eb2 0x1274337819480b3) (w 0x25ac2eb803902be 0x81c4cb83c51202 0x18bc31986bb0e3e 0xcb40c2856f0d36)) (q (w 0x9e42bc857d08ce 0x1cec520874a8ad3 0x19ae1898329062a 0x2fc05980070015) (w 0xc54335873b0e96 0x223c2f7466f8652 0x1a6c319864b0402 0x15f42cc856f055a))) (q (q (w 0x7d43a446f984f2 0x10ec21e840b0016 0xfcc1f6892f0b22 0x223e236875690c7) (w 0x1ea4336897d0329 0x9440af8537061a 0x8044cb85d512d6 0xe431986bb0e3e)) (q (w 0x271c511869b0c5e 0x15e42be856f055a 0x22fe1968279030a 0x150420584b31019) (w 0x2052406c5110a92 0x218e43185c70b92 0x18ac0f7490b901a 0x175c4808251093a)))) (q (q (q (w 0x1aec38f899712d6 0x15e42b7862f0ad2 0x1e6c02c41ef865a 0x15bc29785490baa) (w 0x150451b832d0af2 0x11ac3aa40598a92 0x74439d890b0c57 0x181c3ad88bf0392)) (q (w 0x16641fd888f0eb2 0x242e09b874f0eae 0x7240e8880d0e75 0x16641fd88bf10c6) (w 0x1ac4e349198eb2 0x1274312866d032a 0x25ac2eb890102be 0x18bc35d871f132e))) (q (q (w 0x6142b78a23055a 0x15f4233832d04f2 0x23bc39d41958af2 0x1be43c081c90c4b) (w 0x16fc1fd886310a6 0xb5c2be85990ade 0x213c0e487ca8cdb 0x218c13c842b0df2)) (q (w 0xb5c336875b07f6 0x19b62bc85990ade 0x1d5c33684690ea9 0xc0c48c875a8cdb) (w 0xc0e336875905ae 0x19b64d087510bf9 0x1be645b87050815 0x14bc3a8c4231355))))) (q (q (q (q (w 0x139c3ec8501136e 0xbec10586f9096a 0x1a5434d86a90c96 0x19b41b685790afa) (w 0x19b62cc85bf1126 0xc0e3ab83030c55 0x1d2c51e83a71129 0xca418a866f0e76)) (q (w 0xcac39a85bf0626 0x19be25f840a8c57 0x1d3c09b890b0605 0xb9412a85ee8607) (w 0x64c32586bb0c5a 0x288c34d862f030e 0x9e42be856f055a 0xad41f98a348df3))) (q (q (w 0x144423987cb8eaa 0x7240e8873b0a8e 0x181c51487590df2 0x17b42d085990b7e) (w 0xad452345a1858e 0x1be622c84a30eaa 0x7ba3ecc4f70c2d 0xad40ca8811039a)) (q (w 0x1f643ac84e908c6 0x16642d0875b065a 0x61439880ef0e9e 0xc0c22c82c70c8e) (w 0x24ba0cac1370bda 0x1f2c2c88453018e 0x7be22c8755056a 0x16640f788531021)))) (q (q (q (w 0xb1c2f684590c8e 0x614398862b0b7e 0x102c26288068b43 0xeb42ab843f0f0a) (w 0x13a43fa89b708c6 0x16642df85a10eb2 0x16860c2873101de 0x114c27785c71029)) (q (w 0x1d5415a846303de 0x1a5c15788110136 0x15bc37c85d70e4a 0x3bc2bc857d0b32) (w 0xb1c32381850e62 0x7be19685ed08b2 0x155c3c287530815 0x1fd42fd83ad075e))) (q (q (w 0x13a4231858b087e 0x16843ad81ef0eb2 0x1d3c09b8599032a 0x614398830301de) (w 0x44c3108212832b 0xbf417d8115022e 0x2a0f7c5790afa 0x1792109c0bf0166)) (q (w 0xb244b74303869a 0x8044ab83bd049a 0x61c319864b0d76 0x288c34d862f0072) (w 0x15f42b782ad138e 0x214058424d84f2 0x16860d18062875f 0x9b61bb826d0779))))))))) (q (q (q (q (q (q (q (q (w 0x82c3a5836f05f5 0x12c43b68705145a 0x1adc35c86a90eca 0x1fc439a818d078a) (w 0x4dc2bc857d0872 0x1d5c3a781850e62 0x1d540ca87470b3e 0x74439d854708e6)) (q (w 0x4dc2f68a29049a 0x9e40ca87470b3e 0x181c3ac824d8e9e 0xdbc3a5462b826e) (w 0x1ae400589970e72 0x10e440688c507e6 0x4dc4eb874f065a 0x1d1c2cf87570b32))) (q (q (w 0x191e0c28731032a 0x15a435d82c9132d 0x16440b45698c5e 0x43c20a84fd098e) (w 0x15a415788110136 0x1d542338735034e 0x15e42be856f0c8e 0x4dc2748279065a)) (q (w 0x6543a3859f0eae 0x1cec0e481850e62 0x1d3c27b88bf03a2 0xaa4178861700b3) (w 0x10560ca862b0eb6 0x15a61968a290eb5 0x155230bc74f026e 0x9e42f7884f0a3e)))) (q (q (q (w 0x188c32486ff0856 0x1b04325897304da 0x1be42eb87250e42 0x4dc2f685790ade) (w 0x167c3ab81850e62 0x9343ad81950e8e 0x201a126c74f0c2e 0x155c2ac87850f9e)) (q (w 0x1622f7c4e9136e 0x17bc3ad82a905e2 0x1d5c20a824d0eb2 0x1cc40ca87470b3e) (w 0x1662cc8137030a 0x18a09bc0ef0fc9 0x7c0cac1af033a 0xb8416e892f03ee))) (q (q (w 0x2dc2fc424d85da 0x24bc17181f50016 0x9341e78109003e 0xbb42cd875701de) (w 0x1cc43ae859d0e8e 0x1d642cc8059030a 0xa4013851085bb 0x2c45b803d020a)) (q (w 0x7ba20ac43f0882 0x6ec0ea83e787ce 0x1b7c3ff88730892 0x1c9438f86a90d2e) (w 0x1cd448b84ad0e32 0x2c05b80b30eaa 0xc8403282e303ea 0xdb443f809b125e))))) (q (q (q (q (w 0x934084801f0eb6 0x1d2c16e81b30c1a 0x1d5c17680ef026e 0x1d742ce859b0e8e) (w 0x15ec2be85990ade 0xb760c2873100b2 0x15e42b783371249 0x1434039824a8c2f)) (q (w 0x188e0838453007e 0x18ae41888a90815 0x188e31180b70015 0xfcc323c1e30a21) (w 0x1b6431586230c93 0x912311c46309de 0x18140e2854f1252 0x172427788ff0642))) (q (q (w 0x1ce40ed862b0e96 0x40c22983f30016 0x16642b7862301d2 0xf341ea83d10af2) (w 0x1d5c3aa82b507ae 0x1cec17687470b3e 0x182c3ac842b0c2e 0x18243ad81850e62)) (q (w 0x1d621e8c05905ba 0xf4430583d588e6 0x21621e8c05905ba 0x15f42b78321124e) (w 0x188e1f9845287af 0x164305846d0eb1 0x243c00546df85ba 0x1b7c3ab4753925e)))) (q (q (q (w 0xe0404282fc8dbf 0xfe436386930c3a 0x1aa434b8401055e 0x1c6439281d50d9a) (w 0xc8442c83d7118a 0x1ce421580650e96 0x2c3a3803f036e 0x3bc07483e507e6)) (q (w 0x43c0848453005e 0x11642bc857d0ade 0x61439886f90872 0x1cd419c86988d27) (w 0x15bc349809b0186 0x1cc437c85790afa 0x1d641e88693830a 0xb74304875b0c16))) (q (q (w 0x13bc30243d180b2 0x205422946998b92 0x1f0c30281010b8e 0x1a6421584f909ae) (w 0x15642eb87230de2 0xf3c39a80630672 0x6040d781a5033a 0x1b7c21c86f907a2)) (q (w 0x1cc42bc85990ade 0x1d6c3058759030a 0x1d5402c82dd0c12 0xb6c2ac851a833b) (w 0xf41fd865f00c6 0x11a43ab42db81d6 0x1d64239819c87a3 0x67616e80590c16)))))) (q (q (q (q (q (w 0x170c2f0850509e9 0x7d420a859108c6 0x1ec03e82e307c6 0x7c1cd887f125e) (w 0x3bc176824d021a 0x16743a3859b0eae 0x614398819d0eba 0x93216ec59900b2)) (q (w 0xb7420ac1af10fe 0x166c3a3875701de 0x1642cc875d0b3a 0x159a16ec1850e62) (w 0x14bc32587590856 0xacc288869b0cda 0x74404d8029004e 0x1d4c031803d021e))) (q (q (w 0x15bc12680e701d6 0x1e844c6857d0b32 0x235439d87d30a9e 0x1d2c1ce83e104ce) (w 0x16fc0ce81750686 0xb740c2873105da 0x11c11c402780b2 0xb240f781758a76)) (q (w 0x18cc34882010396 0x1a6c01a80390d52 0xc740e889c70d2a 0x1cd43a5873b04e6) (w 0x1fb43f4834306b2 0x16fc3d0856f0eaa 0x7be3a3805905ba 0x167c3ab85ef07a9)))) (q (q (q (w 0x1cc416e819d0e8e 0x9c0f78599030a 0xb742df898d032a 0x6740c2873100b2) (w 0x7be28c8836804f 0xb8c0fa800b0882 0x3bc20a801f125e 0x1d1c176859b0eae)) (q (w 0x1640c287310b3a 0x14e442642c98b32 0x212439d83370856 0x15bc2eb426784ce) (w 0x101c40a42dd8af2 0x26c39d845306ae 0x1a5c25882af0f02 0xf7c18982dd0e4a))) (q (q (w 0x15f42b786f904ce 0x1d54013875b033a 0x13a43ac84f109de 0x1d742cc82b508c6) (w 0x1d1c2cf87570592 0x1640c2873105da 0xb8e2e3888c84cf 0x114c228848b1029)) (q (w 0x1664133810305c6 0x1d54164875d033a 0xbb43a3859f056a 0x99e02c81850e62) (w 0x1cec35486d91149 0xf5c30b87190392 0x1d6437c842b05ba 0x15e42be84ef09d2))))) (q (q (q (q (w 0xbb43a3859f0eae 0xf1c1b681850e62 0xe5c3a583210796 0x1d6c02c82c90eba) (w 0x1c7c16e42e3804e 0x23fa16ec4970c5e 0x1e0439d862b139e 0x11441f9800b05ba)) (q (w 0x1f0c074810308a6 0x15f42cc856f05c6 0xad43aa8757033a 0x1cc417687470b3e) (w 0xc841e583c7030a 0x1d7413383970e96 0x9c3ad80590592 0xb763fa83d484cf))) (q (q (w 0x118c171c4e907a9 0xb762cc82dd0b16 0x172c42484f10bfd 0xc8419b874b0e76) (w 0x167c16e87568797 0x61439882ed0e8e 0xb243ae826700b2 0x11742ff42dd833a)) (q (w 0x273430043d58b16 0x167c3ab82dd07aa 0x61439882ed0e8e 0x6742cc82c90eba) (w 0x1d7413382e300b2 0x1d1c2cf87570592 0x1640c2873105da 0xc4c1e583de85bb)))) (q (q (q (w 0x162c28a85fa8797 0x1d5c0ce84610f86 0x16417687470b3e 0x61439882c90eba) (w 0x1d5c13382e30b32 0x16417687470b3e 0x61439882c90eba 0x1cec026848c85c7)) (q (w 0x10ac23386170e6a 0xf9a1eac5790afa 0xb2c22481eb07d2 0x1a7435086a90c6a) (w 0x15bc056877d0d2a 0x1cc417687470af6 0xb2e1908059030a 0x140c39a80770919))) (q (q (w 0x22bc24b82cb09d2 0x3a408183d50eb2 0x1d6c0ce82e301aa 0x1d1c2cf8757004e) (w 0x99c0c2873105da 0x1d2c1e383a106da 0xb743f38065072e 0x40e02c82c90eba)) (q (w 0x1cd431784ad1145 0x31c05f82b30eaa 0x43c0e885390136 0x1d4c42482db0e76) (w 0x15bc12680e701d6 0x1cc42bc857d0b32 0xf84013875b030a 0x1d1c1ce83dd0626))))))) (q (q (q (q (q (q (w 0xb243ae87570b3e 0x936081819d00b2 0x43400f807b007d 0x22bc3ac426787c2) (w 0x1c7c2ed84970df2 0x1cec29c87810c5e 0x15bc13380ed1092 0x61439885790afa)) (q (w 0x1d6c1e5810307c2 0x1d741268059004e 0x99e2cc819d0592 0x2764165c6930eb1) (w 0x40c013875b033a 0xb243ae8267049a 0xb2c3ad42db80b2 0xb243ae824d004e))) (q (q (w 0x113440642cb8206 0xda40ed82cb115e 0x3a406380c30016 0xaa416d810d021e) (w 0x9341338397004e 0x61439882c90eba 0x40c0ce805907c6 0x135428a8812821b)) (q (w 0x43c51f8431029a 0x13a445789d90a06 0x4343aa84730eb2 0x614398859907c6) (w 0x1f9c1268103033a 0x164164875d04ce 0x26c35a410d804e 0x1cec08781d10a72)))) (q (q (q (w 0x1cc4086884900f6 0x1f9c1d08103030a 0x1d7413383970e96 0x9c3ad80590592) (w 0x1bc421584f880f7 0x6042b7886b0e46 0x172c3a584d7094e 0x1d642ac898d0c02)) (q (w 0x6cc0ca87e70e6a 0x1d7403d81af034a 0x164013875b0592 0x9e0ce81850e62) (w 0x24bc02cc3f31015 0xf40d1810680f7 0x2564005403d817e 0x48404c410381de))) (q (q (w 0x436467875c8133 0x14820a6c0090f4d 0xe8c17341859206 0x22ea0cec5ab03ee) (w 0x39c3d9424d84de 0x1b041de4267853e 0x23b435388b48593 0x1c7c29c89ec8597)) (q (w 0x18b437286b30c5e 0x257c1e2837f0326 0x744137859504d6 0xb764c589e085b7) (w 0x60438d896102b1 0x16c43fb83bf0e56 0x23dc3da880885c7 0x19c40f4887a8747))))) (q (q (q (q (w 0xf2e2e285e4878f 0xf5605a80c50015 0x1d2c13787ad1169 0x268c1af83490e76) (w 0x1440ac43d78626 0xf9e2d5899c80a3 0xab220ac6150bcd 0xd34471445d93d6)) (q (w 0x122e2e287a288c3 0x18b222ec9d308b9 0x22e2258c1830316 0x20c05844d584ee) (w 0x148613783c489e3 0xef22bcc4bd02a5 0x574334837500da 0xa2c18a8a1d11ca))) (q (q (w 0x1ac334406d8b7a 0x5760cb814e80d7 0xef41df82770cd1 0x1d943fe87808af7) (w 0xef435b86b90f32 0x1714181457d84de 0x166e22387e28607 0xb022d0c1970b41)) (q (w 0xca429045ef87aa 0x185e13b862c8a43 0x14840ff81810c89 0x27020ffc26f03a2) (w 0x824155828d051e 0x18ae13781d10f02 0x23da31ac0130fd5 0x1d5c45a872f0d82)))) (q (q (q (w 0x19163aa87350fe2 0x133c1b1870b0bd1 0x42403c87cc8cbf 0x16b4077810b8216) (w 0x1a4e1a482bc8cdb 0x102a34cc32913f1 0xe9444c85cf1272 0xf5c0c687348dbf)) (q (w 0x39c00547239412 0x6040f281dd0212 0xf1239cc26f0782 0x9ac25883bf09aa) (w 0x1174147825a89ab 0x117619584d504b7 0xf4031811d02b9 0x1b040ff403d809e))) (q (q (w 0x1d520aec3290ce2 0x1ed415541ff87a2 0xf4619481d10ebe 0x6741a5803d0015) (w 0x222a01ec29f000e 0x57439287858df2 0x16ac077803d0e76 0x16540618267053e)) (q (w 0x1c6c16e86b2807b 0x16c416d86b90eca 0xaaa0aec1d10b2a 0x434b86670c6a) (w 0x439281768003 0x14840c986410d06 0x60e8826f0b2a 0x1aec3b2867d0c55)))))) (q (q (q (q (q (w 0xdf40ae80010d72 0x62ca857d06fe 0x1b7c44a8a1f10dd 0x1c00586750696) (w 0xb8a0aec0c304ce 0x5741b687f70d4e 0x1c1a5800b009e 0x1d5c26d80010e76)) (q (w 0x1d6c16b8595007a 0xbe4133848b0c26 0x30c09a844701fa 0x1cac38d87848003) (w 0x10e423184d710e2 0xf63a1859501de 0xbf40e681d5075d 0x1a5c35882ad0efa))) (q (q (w 0xf43ab88b30e5e 0xc54322875b0b2a 0x1d2c2de83750516 0x16ac07e81350002) (w 0x1e5a000c4470e86 0x111c2d5846d056a 0x1a5c22e403d853e 0x99e392815d8d82)) (q (w 0xb5e195859510d2 0x1d5c15a84d71105 0x1adc3cc88b50bea 0x1d2c2de8375143a) (w 0x63416b875b007a 0x17e422380010e6a 0x1112000c5ab0e86 0xf9c1ea403d8922)))) (q (q (q (w 0xbac14b80ef0cda 0x17620ffc1ff05af 0xb6e35c871b0a72 0x1b4c203822d1041) (w 0x7d4005802b08ae 0xb8416f80e703ee 0x9bc16d83c106da 0x1cd439d818d094e)) (q (w 0xb042d589a9068a 0xafc391875b0626 0x1d5c17582970192 0x259439d42db85ae) (w 0x22cc39786c10e72 0xc4c16d874b06ea 0x7fc06482c1057e 0xa5c17582d70eae))) (q (q (w 0x82c0e340018002 0x1d64000874e83ff 0xb6e061865e8003 0x1b216ec7251115) (w 0x1a5431786a90d76 0x31c005406d9012 0xebe061885c85c7 0x146c10c82210ab5)) (q (w 0xa840fa81db038e 0x43ae42198b56 0x26622080988003 0x5642f4842100ad) (w 0xf06194857c80af 0x19a2203c2990f2d 0x4942bc406f80de 0x122e137895e888b))))) (q (q (q (q (w 0x1d7a0b9c1730771 0x248a2bcc32910b6 0x3a404c457d8626 0x1b042454099854e) (w 0xcb44bc46138e4a 0x18d640a84548c57 0x27d43a5831b129d 0x1b04245873b0c8b)) (q (w 0x19b63bd888a8cbf 0x19b2341c18713e5 0x2cc04c466d8666 0x1cec14485788133) (w 0xb72353c7430fc6 0x248216ec62b065a 0x1b7e16186d383ba 0x26606080990532))) (q (q (w 0xc6c445865f0e49 0x3041bd80990e96 0xb4e16983be8133 0xb321e1c2790785) (w 0x270c205465f926e 0x102a391c2a70242 0x53c0a98053097a 0xc3c111821b02e6)) (q (w 0x2cc15381211286 0xa0b9c5c5069e 0x1fec17e82fb010e 0x7340ea86a10d52) (w 0xe8c39685510d6e 0xdec144857911ee 0x13c239cc3150b7a 0xa9c3bb44f183d6)))) (q (q (q (w 0x1dee06288d68eef 0x25a20bcc179025d 0x1e162fb85f50b76 0x1e864b4895b0be5) (w 0x26ea181c6150605 0x24fc15780d50136 0x1adc35c86a10eca 0x1cd40c6832b077e)) (q (w 0xa241bd82a905e2 0x16400087f10e8e 0x17d23d1c5f90872 0x1e6449f87a79292) (w 0x6341df86b70d42 0x1e8c2b88735144e 0x1d1c1bd8439088e 0x1e8e00085f90fe2))) (q (q (w 0x114424b82dd0eb5 0x1eb652282dd86f6 0xb4a3d9c5950eb5 0xb740c689990136) (w 0x1d1c3d9837b0f5a 0x42fc87a30872 0xe0c3ca42d3911e 0x1db42e082dd80b2)) (q (w 0x1e8e21c80c908a2 0x1d0a1dcc05f0771 0x1e8e2fc82d30f46 0x19b60c684a70cd9) (w 0xd7444586130e75 0x1cd452380990626 0x1d6c3a1837b0cda 0x21c204cc4390e8e)))))))) (q (q (q (q (q (q (q (w 0x1a843cc82cf1292 0x1d2c47687348c27 0x1cec0f089f50f06 0xe0c30986b70916) (w 0x1d6c3a180c900b2 0x2642bb874706f6 0x17e421c82d30002 0x43a340998f46)) (q (w 0x162c30a88c28cdb 0x10a21d7c3af099e 0xb3c16680df03da 0x1ff427c851d0b76) (w 0x1e6424b876d0fde 0x1afc35086f1082a 0xdec2e283c30d6e 0x1cd40c683d709b6))) (q (q (w 0x1cd4165874b075e 0x17e43ab8743075e 0x19b41bd809905a6 0x1cec06486448597) (w 0xefa1d7c37b0916 0xeba1e1c18d0666 0xdec3fb872f0d82 0x1d1c3ad87570e86)) (q (w 0x416980990596 0xa943cb40018bf2 0x4e00980b08133 0x5e61848179061d) (w 0xc2433a82230815 0x162c21d843d0016 0xb2e003834b0b1e 0x14bc01589130ba5)))) (q (q (q (w 0xc3c03f83050486 0x19d4027840b0446 0x10ec21e82cb0016 0xd2c061858f0b16) (w 0x150c181402b800e 0x6000874e80ff 0x1b3a165c50d08a5 0x966350879904b2)) (q (w 0x1582169c2a70b21 0x43ac43038b2a 0xc1619487808003 0x96c31786bb132d) (w 0xf5e1a78444875f 0x185a214c43b085d 0x1b0434b83c504b6 0x111601c8986885f))) (q (q (w 0x2442000c0010eb9 0x173431a44db818a 0x26922b0c58b0b9e 0x1b9415645bb8182) (w 0x8cc3f986308ba7 0x1b94182869b0d22 0x9d41be837f1172 0x25ac4c1430583a2)) (q (w 0x63c38f888b1202 0x29c40f87b70c5e 0x23ca0c7c32d0b62 0x1d9426982af093a) (w 0x127438f888a8c2b 0x241c44e87a90c5e 0x14dc29886150d72 0x227230bc32d014e))))) (q (q (q (q (w 0x1b0434b8635920e 0x75430b89ed0e4a 0x17a20c7c18f039a 0x439846178a8a) (w 0x12f41db447588ea 0x360068630876f 0x185a25ec1e50585 0x1c06544d189a2)) (q (w 0x110407884628197 0x185e1a288d08883 0x11d62f683bb08e9 0x32e39d80cb0e69) (w 0x1d62322c2990d25 0x6fc184447588ea 0x19b63ad83d50b8a 0x1cd233ac49d0bad))) (q (q (w 0x1e1a349c73b142a 0x5da3c1c5930666 0xf5415f41778662 0x1e1e1af87db057f) (w 0x1d5a101c1e90405 0x1eb616b87a388d6 0x101c0bc8491061d 0x10944b444078b8a)) (q (w 0x15b408b8167085a 0x1e6432589930bea 0x1e3435b86bd0d52 0x1c943c147cb8b7a) (w 0x5623e6c5b102ba 0xdfc33447cf898e 0x9e413582e5078a 0xefc0b0857a8fa7)))) (q (q (q (w 0x1734205416184d6 0xdfc0c7426b8e46 0x63e13c859306fa 0x1edc35c81d50c29) (w 0x15ee1968593078a 0x23ca30ac8ad1005 0x1d9438d82ad12d6 0x1b040b088708e47)) (q (w 0x58638c87250f32 0x8123dbc8fd11b9 0x14ec3b547e78cf6 0x154435c87cb0156) (w 0x1adc3cc85bd0be6 0x1f2e2d688288157 0x1cec3a580cb13e9 0x13c00540cb8e86))) (q (q (w 0x1b4c2f747e982b2 0xb8416f80e703ea 0x1d1c14c85ab05d6 0xdb41ba837b0e96) (w 0x1d1c0c282ce8bdf 0x1274060835d0e6e 0x1cd439d80cb0d26 0x5dc48088051116)) (q (w 0x1a84354871b0f06 0x164c1de86b70d72 0x32a349c7430b62 0xcc418d87378666) (w 0x1d0c39885ef0d26 0xc6c06545ef84f2 0x17ba065c48b077a 0x1c8a2f7c75b08ee)))))) (q (q (q (q (q (w 0x2bc05086d513a6 0x222c480857b093a 0xf1435c871b12d6 0x9e419685b10b2e) (w 0x14c10981588af7 0x22642e7840b098e 0x69c1d280070696 0x1cec0e887d48d27)) (q (w 0x19a403480650d26 0x1d1c3e687350af6 0x11d427b87310e96 0xdb419685b10b2e) (w 0xdfc1be837b06ea 0xcb40c7469384f2 0xa242c1418f8d26 0x23f43db84350a0e))) (q (q (w 0x185446f806b09c6 0x1b542bd86770dd6 0x127436d8681080a 0x21c43c1888b1202) (w 0x1e643b2871b0cfa 0x1aec36085510aa6 0x198413c86b70d72 0x165c23a84f705ca)) (q (w 0x17bc0c7832d0b62 0x208c0bb418f8eb6 0x1f3a202c33104ea 0x2c3b1840b009e) (w 0xc244a1821b0446 0xaf221ac00713b6 0x268c17589f70cda 0x141e14f836d0ba2)))) (q (q (q (w 0x1b9421b81390111 0x80400883fd13a6 0x16b417381e9040e 0x2b4398875701de) (w 0x1b8c14f836d08d6 0xf1434a84d502ba 0x1a6c31982790656 0x1d0c22387e308ba)) (q (w 0x1d2c1bd87470a0e 0x38a008c73106ea 0x135432b801108d6 0x141c3a1832b06fe) (w 0xdd43a5837b0e8e 0x4444df40118e62 0x1cec1a6830b11c6 0x96c15584b103a2))) (q (q (w 0x4435c86650eca 0xdf41b6832b015a 0x111c3f1829f0b8a 0xdec3a385070e86) (w 0x4639883750e96 0x84c00580510815 0x84a028c225044e 0xca4335873b113e)) (q (w 0x21bc182873a8113 0x1d944b3809b015e 0x22e404487d30d72 0x82c028806300ca) (w 0x48408e81250612 0x132451981a7069e 0x11d427b80110e6a 0x1f8c14f85c506da))))) (q (q (q (q (w 0x1d1c2838743088e 0x1cc41ba874b06f6 0x2260c583c48023 0x440c740e384fa) (w 0x12ac02381448023 0x51614782ae8273 0x2b41e842258142 0xd3439d82278e86)) (q (w 0x1b4c322427d8692 0x9f411382eb0f7e 0xc161758786844f 0x151c24b88350891) (w 0xabc0e4858111c6 0x1f8c3a180ad0556 0x1ae43b286dd060a 0x111c39d8279077a))) (q (q (w 0x9f4113829f0b8a 0xc143a14227831e 0x89c195832f0e76 0x44398829f031e) (w 0x2bc14689e6844f 0xf442bc89ff0402 0x89435d867d03a2 0x9e41de86b90eca)) (q (w 0xe94109886e84fb 0xca413e428d800e 0x1f8c3a1828d0e76 0x1cd42648a09069e) (w 0x1cc42e282c7088e 0x89c0c7801108ea 0x97612e8a0284fb 0x1da2146c5a30e91)))) (q (q (q (w 0xa7c0ce43058b4e 0xe962d68440833b 0x1b3a1fec0270d91 0x16544f64441804e) (w 0x98615082608893 0x9aa09bc2ed026d 0x165c112426b8696 0x117619089dc844b)) (q (w 0x1bca0a6c2a10299 0x9c3ba44ab804e 0x40e21c810289ab 0x2282283c5ab0ea5) (w 0xca4126457b8b5a 0x36033800c849b 0x219a033c38b0e59 0x9c315438b804e))) (q (q (w 0x101e14c84068b03 0x10d22c1c59f1391 0x9c12c44358696 0x10be195842e84b3) (w 0x106620b84190bd5 0x185a09bc5ad026d 0x16ac0a645ef8532 0x18562d68a24829b)) (q (w 0x101a2c0c5950b01 0x9e416444078692 0x74c3d687428593 0x2b42cb885e8c2f) (w 0xef435c87650c2e 0x443a5831904f2 0x59c1da4227844e 0x1d9417e85f5044a))))))) (q (q (q (q (q (w 0x7340ea86a90f32 0x1b414586b70d72 0x166c3a1831511ee 0x1d2c39a85bd1412) (w 0x11d427b8011031e 0x74e13e822703a6 0x5e2113c01105c9 0x2d41ea84b5043e)) (q (w 0xa642e2883f11c6 0x1cc43a1827d8e76 0xc4c09a8475031e 0xb92113c227065e) (w 0x89e00882270656 0x14ec0238217046d 0xf5416142178806 0x102c36984070452))) (q (q (w 0x17a42d484c5110a 0x11ec26f88b70eae 0x85c3c287a109ae 0xbe409a805b0d0e) (w 0x1e6435c868d0b8a 0xd2414c87310d6e 0x7b43d782cc80b7 0x16a10bc2790aa6)) (q (w 0x1d1c35d867d0396 0xc3c29788ca80b7 0x4fc24b81110bd2 0x50a09fc5c5028e) (w 0x17a418784970222 0x9c4119852f0416 0x4fc04d82c30392 0xa642e2818b0086)))) (q (q (q (w 0x1ff416741438692 0x1e64350816702c6 0x10dc06e8642828f 0x226c2b241638526) (w 0x37c0b742298396 0x14bc114416f89c2 0x11424b849f0bd2 0x4fc0b181410272)) (q (w 0x1b4a09cc67d0b8a 0x26c16185a91462 0x51c0b787570272 0x11d40a1805b0306) (w 0x1ae434686650b8a 0xa6435e864b0d76 0x1d0c1a4821704f2 0x1a840e98747031e))) (q (q (w 0x9f400882270d6e 0xd24398813508ea 0x197a02dc18f0e86 0x1e64350855303da) (w 0x16c197827c8273 0x63c23a87430692 0x1dba02dc731026a 0x2b42cb813f8656)) (q (w 0x74c3a3805b0283 0x16e11386b90eca 0x2aa09fc0ad027d 0x152055c1eb0522) (w 0x1444124824500ea 0x1cec1af81e10a8e 0x1d0a02ac1350156 0x63a03ac59b0e72))))) (q (q (q (q (w 0x1fec043870f00aa 0x45c17d820b0d42 0x1d414886a905fa 0xef435b87990be6) (w 0x16f4008831904f2 0x74c3a3805b0e96 0x4741dc805680ab 0xb0c0a980230482)) (q (w 0xa6406085e902b2 0x1d1a011c34f0b8a 0x6fc47a405783a6 0xf5c161843500a2) (w 0x30401183090bd2 0x69c2e2829910ea 0x1fa2011c34f0992 0x5cc00380518426))) (q (q (w 0x13241a780230d4e 0xeec3988735034e 0x63c2f6844700ae 0x1540e984750022) (w 0x90446c840a8047 0x14c028891f0246 0x3040ac81530fc2 0x1d8452188f70e86)) (q (w 0x994031405b8e96 0x14448f811b047e 0x82c39d886f0fc2 0x44417e82ff062e) (w 0xd84060815902a6 0x17cc0f4854f00ea 0x1a8435487990e1e 0x69c264805b0d6e)))) (q (q (q (w 0x1cc439a82910b7a 0x440c784750e96 0x74c01183b300aa 0x4602b85ed0776) (w 0x432011c06f0ad9 0x17b43a1874705ae 0x1cc4008859d004e 0xf604b803c8023)) (q (w 0x42028c3fb0a35 0x93439d401188ee 0x15e1a680558e86 0x82202dc6770dfd) (w 0x794160407580d6 0x104408c40ab818a 0x34405e800a821b 0x1b4c21e82ca8233))) (q (q (w 0x1d5406488510287 0x9aa0a3c7310022 0x13ea0b1c4cd0976 0x17642b684970846) (w 0xbec38a82fc82df 0x27d43a582910e1e 0x5bc29b85390e76 0x21c42f984d70aa2)) (q (w 0x1e6409c871b0c96 0x1ae435e86a10d52 0xdec199880f0d6e 0x18442d882790b3a) (w 0x4e61dd85ed0ba2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037463540572278),(1,32038231518424479794610180),(3,102815948365981),(6,2804112281281264459785),(8,8523522113),(9,25388696716618210033680397),(14,128450877253388956818538501),(15,828750302635278469),(17,7464194158208291123517869808386072),(18,116561454334093),(19,974901),(21,517264758889389423761979158494602083647604),(25,1333091881000837125),(30,117661972979867),(40,135255903879334),(42,810742495289016340),(43,76471531802157248237797396),(44,117112082473093),(45,3006759),(51,572024226576744495),(53,29015916919841163728584713),(54,2576153250769494365287277433946136),(55,29017208250474767954706456),(56,129660245848911147956273160),(58,6003830941677244336479228928426008),(61,959382181633220761),(63,76776124656499320247771309),(68,11806208974138462412817),(72,117658147291287),(76,1139545959749345443),(85,828761849185116293),(88,25388696716618210033680388),(101,96718677547956825493995548),(107,2029317502238957109252),(108,117111143162004),(112,51509978373941032304083220645420351492),(113,1441187618913230865),(114,959369535638675603),(121,64986884076261718724296848),(129,64987621946024666032447634),(133,74355727132375417971982484),(134,3501383072076983180701843904725522697030959122),(140,117110136389781),(149,8302025745498272915603),(155,968380035307593881),(156,557127727032566957369303949341),(159,93091568137793253214167069),(160,11363577191111229612061),(161,117110136414356),(162,11363716799950764539923),(163,828761845761843224),(166,963871487609299096),(174,15975452388761184673821),(176,63307059474796958884278983049099837464),(177,8154420250116200046739),(180,11806353092076257116191),(186,90672277539926908315402269),(187,14020097521899197177901),(188,619035913036677177452637946002),(194,427414925790639929054041973843213276119063),(199,1134976933005271105),(202,106114550341785),(206,102816619552918),(222,126034132481866612198375459),(229,1333095729493024803),(247,968389380887863449),(255,801732004144242731),(257,1333157302144106504),(268,1144023169285595299),(274,1387155418501259283),(294,292763115857379348),(300,8377244297794979301006968348926005),(301,14648101966986315472925),(302,12215214247),(304,855784545454334101),(305,11437373172956055117849),(307,14056991005095391305757),(310,1441187618913443887),(312,90673421238057828436123665),(321,97318457409695),(322,12886352031),(326,140203504746662),(341,1387141674136010772),(344,11363716797201985601556),(346,14160674900),(351,6936804533563976597657),(356,238048629997628),(360,93696104699460626340290579),(361,1126035160867233939),(365,9335115467918692032665),(366,9224340427886743167129),(369,959355791340642450),(370,175926223028284),(385,38388006873147058308923428),(386,1148520721666203798),(387,855787295844155546),(390,220455168622608),(398,1387172460864380973),(448,1783460091014864912),(449,12148170884),(453,19647332235249081842450464),(455,38083487868852574695440400),(457,106115691405456),(465,4685995448017088847908),(466,122060220588179),(471,982962174404392288596896686109),(472,864796144299327633),(475,9335052420825262547101),(480,38387674840763680174809133),(481,11806479210458210877469),(483,1950150457066651684),(485,1153060608666992827),(488,292768064196681748),(490,99516675203221),(499,101167352012950),(510,1396149973036736550),(514,4686036008451684417581),(522,76776124724053316537417916),(524,1153060606855192764),(527,9076757466447672205490),(532,139102919499924),(535,1072091135268223587962115571741),(538,619038028730648479348733223060),(544,1396149973036736534),(545,9224371956933029175443),(546,2029317504987400577028),(548,14020097521898660306997),(558,37782916774040687840886804),(560,1139548159443689645),(563,4612235504314728464413),(578,129661795582611912733114394),(580,1108007019066613958),(581,1441220604597878829),(582,465521675725584822268471689356),(597,35061136435335603819823124),(600,1783461189653897245),(606,846776247694557317),(616,1139548158437064861),(617,15385147558008749203476),(618,19647332212729983858376726),(620,38387305919409498479771664),(621,846777897163366533),(622,970660447901533819813868453904),(629,169885753966600),(632,207990550768935739068799688708),(643,855785096552267908),(656,1441187618443599904),(658,8744815141316914987162),(688,1130524467044769940),(692,140192095117365),(700,4279937393164812697645),(701,7932955736791659593860),(702,101167217672253),(704,15975443353524182114357),(705,2474741203356510683301839492235289),(720,95668317429913),(733,6789217065776431997081),(745,119997251313551896354258948),(748,1711436585126035516),(750,990909029164441747),(759,102816686710957),(763,1720444884026638398),(764,1736801),(768,1153061708313116862),(769,11363716799950899028013),(777,8377167543998324164386004071276594),(778,9335178524913364017335),(780,732889520465272166948641447964),(781,869297544769216676),(782,216056316706820),(783,8670771450496058425507),(784,218255339962372),(785,117112082432133),(786,139101375594540),(787,1736856),(788,224852409729028),(790,217706389553168),(791,3449141),(792,22971287808256118655918084),(793,3481897),(794,435612607289559416858770018973629542506500),(795,3547447),(796,104465886896278),(797,3219725),(799,129660319644891343849947155),(800,215507366297616),(803,129755526832261),(804,129756667682949),(805,3481969),(806,120960574963845),(807,2580791),(808,3449161),(809,869297544567750809),(810,25993159635432724009992196),(812,117111210131602),(813,37783433390989184002916400),(814,3449113),(817,1391681010508718133),(819,3547437),(820,29015916919841163728584720),(823,1053966022695665877),(824,3547433),(826,114852565098911131306205244),(830,3449129),(831,2531625),(832,216061149134924),(833,1842025578270933025),(836,2150123602706401580692780295102491),(838,3416365),(839,2531629),(840,3481901),(843,3547445),(844,1387144422915153940),(847,16980598988),(848,3383607),(850,3449143),(852,3383611),(853,1139532766214004890),(856,3547451),(857,11363757328498919055396),(858,4612172439626294001684),(864,3547457),(865,12550824068),(872,990909029164671124),(873,12148056210),(874,217710416576588),(875,32040076413534074370097180),(876,15906586797),(877,224307486343244),(879,846776247694557330),(880,3121461),(882,218256615301124),(883,1441221704109482029),(884,1135012670756855861),(887,8191345281055680061594),(888,3514721),(890,65893984296366659362726035),(891,477435988608696324),(892,968358040913584221),(894,7121285486199130292377),(898,140203572158634),(899,7707625169459625631235503890505758),(901,138003474981012),(902,117659959255191),(903,1396185707433091110),(904,202317387923501),(905,146090526637718666236546646020),(907,1153060607593250989),(909,3416445),(910,33549388792942766262992900),(915,11363716799950899028004),(916,1153045214430232671),(921,9335047913369357680668),(923,4611978785942164373548),(926,9261323968782303264931),(928,1135012671696379957),(934,117108861280405),(936,1657456068538499120),(943,1441187619047645229),(946,3416373),(947,14020088509751603200059),(949,3911115109376611991556),(950,139103926198485),(951,11363716799950899027988),(952,1697253593662491852804),(953,2398346971950579187720),(955,1126035161471213715),(956,3121473),(957,6936804533563640979589),(958,1387177408666705940),(959,1053963273715228882),(960,11363716799950764785709),(961,14020088513048594620445),(963,9334881263146218397849),(964,120960574496915),(965,3121467),(966,38387896309803697845026864),(967,9335178530960543547549),(968,139104127525077),(969,100065961246871),(970,137453383598258),(971,1139545959749345458),(972,3383679),(973,3121521),(974,1108003720128938134),(975,1139534415213011092),(976,7748194941031549023410162369806352),(977,1753173),(978,1013427028240867476),(979,945851177525039351529887744023),(980,3911115109377417396240),(981,115457101795695840444506167),(983,38387453349228757064769584),(984,38387711806309421631897648),(985,16912392245),(986,2629941),(987,10921796579616537034760),(988,1153060609606516909),(989,6789122479188067098757),(990,869298094323474579),(991,846777897163366547),(992,7859128224799693914259),(993,1148539965200285846),(994,120960977641620),(995,103366442524835),(996,2535603292888877971567018068181004),(997,7932928714643804045465),(1000,120960709206164),(1003,14020088509750529458235),(1004,141304157175905),(1005,1139511872942612643),(1006,1711436584052031539),(1007,6936791021115491508372),(1008,1139510223138218132),(1009,14228553845),(1010,9076667381809868628118),(1011,228700969009160),(1020,94905178138069340432818202),(1021,1396185707433091094),(1022,1720444882952634419),(1023,94905362591999278646181930),(1024,11400650854583919018044),(1026,14020097521899197530172),(1028,11363716802699946532900),(1031,11806488200064943972400),(1034,128657491927237),(1036,139105067040981),(1037,1139531116543770772),(1038,120960574963917),(1039,11363577188362316185625),(1042,37783211994006760169332784),(1043,4612208471722250657837),(1045,65893320186543012744208532),(1046,1396180759630766127),(1047,119996808316967952448692242),(1048,117111747092643),(1049,13758660749),(1052,16980598910),(1053,11806208975238712238105),(1054,1153060609606557869),(1055,846776247694762132),(1056,1004422576154566802),(1057,7859159753297432559769),(1058,139105067155669),(1059,869295895300423853),(1060,106114751766686),(1061,11437373172956055093273),(1062,37783211994021604985634864),(1063,37783433390988082612240432),(1064,959367887847719060),(1066,14020088509751603241019),(1067,7859195784293474664596),(1068,1711436584052023349),(1072,5071181814282179479670321510105242),(1074,842272647731773588),(1076,114852638899398225428971549),(1077,14020088509750864994333),(1078,140204511477938),(1080,14093884498194169839678),(1081,11363757331797655191572),(1083,6899884019419941470371),(1084,959367887847719065),(1086,202317388062768),(1087,106115691372688),(1088,55617339931263982684496008),(1090,1108007568553484435),(1091,9298154428528259072029),(1092,102816351010948),(1093,14020097521899197399100),(1095,1753185),(1096,122060220809366),(1098,8670825501939333521581),(1099,9408965512754416566462),(1102,51177630745802109379174870189363822596),(1103,9224227824150619988131),(1107,15495828038947439476796),(1109,137453047832754),(1112,162730942431257),(1115,16980484314),(1118,38387674710155991842029588),(1120,77378373745326616365867168),(1123,11806488200064876650521),(1124,287221736372624968617094840352),(1126,139103993299132),(1129,14093884494344469569567),(1133,1720444884563222575),(1136,141304291393633),(1137,1139548159443697837),(1138,1441187618913476655),(1139,11806208974139200626713),(1140,7084396500551222886548),(1141,869298094457921684),(1144,869298094457921700),(1147,1441221704109482037),(1148,11806353092076257116185),(1149,14094316844858177667134),(1154,14093884496544902504510),(1156,115457101795695841518247991),(1158,1107994372266549359),(1161,117111142907997),(1162,111234678988720773255528494),(1163,1711436583582261277),(1165,15238014977428371193918),(1166,1126035161471164563),(1167,815246651317002387),(1169,103366442524820),(1170,4612235521358970716205),(1174,38388006981260940847579184),(1175,12282388612),(1176,1058448727910678691),(1177,9076622342513851834518),(1178,869295345343078544),(1181,963870387829194903),(1182,819743653069250706),(1183,11437553318590417379350),(1184,128654404575399),(1186,3023169),(1187,120960574709908),(1189,11611185298),(1190,162732083281945),(1192,169877768011801),(1193,162730741104665),(1194,1835033),(1195,202317522280496),(1198,120960709206212),(1199,11806479192865823391789),(1201,11806353092076122775577),(1203,14648101966986315472916),(1205,1711436585663029308),(1206,119997251354087041779662873),(1208,37783211994021604985634861),(1209,1441205211435073553),(1210,6490633545776634918178734066819120),(1211,2535588435190149169486178722177072),(1213,980563363679120088852419321916),(1214,14020088509750462349341),(1215,3121449),(1216,10330847735215691055112),(1218,1013427028241064093),(1219,2029317504987400634372),(1220,11806353092076122800153),(1221,14020088509751536091181),(1223,14020088509751603200051),(1224,55012803315556162741665940),(1225,777463219196379063835288641562),(1226,9445872506202085826686),(1227,1441220604597878837),(1229,6789122479188201308292),(1231,619034704184649047666267979927),(1233,1139514621721305151),(1235,959372835784401053),(1238,14093884482798926389303),(1239,75566940505900969258008722),(1240,116561924366485),(1241,9445872506201146138781),(1242,1153060609606901948),(1244,14027366544),(1245,828746454143238276),(1246,973113962446334092735836037138),(1249,75566534542408513138040986),(1250,828746445619372041),(1253,8191345281055680061597),(1256,74356059205296692592320662),(1257,218256615186450),(1258,14020088505352818630716),(1263,846776247694680212),(1265,959366238379024541),(1266,990909028023566469),(1271,15385147574505182167100),(1272,990909030104080532),(1274,102816485318804),(1276,1387141674136084500),(1277,824258248618221716),(1278,4058644019924580040736),(1280,309517956961058164455071956996),(1282,6087718311288501436424),(1283,3911115109377887215634),(1285,7859182273494592667801),(1286,1333126519912169480),(1287,1441220604597608473),(1288,14020088513050674954285),(1289,1711436583045398557),(1291,116561186070709),(1292,1711436584052170812),(1293,1711436584387715132),(1296,121504357056540),(1299,1139456889575678005),(1301,1139548159443574941),(1303,1153061709319676109),(1304,1126035161202704531),(1308,1148553160681996466),(1309,139103993102500),(1314,117108257234972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c35b891b09fd 0x4e439a80cb034e 0xdec15485d10c22 0x17b41dd859d0002) (w 0x17d2065c0c904f2 0x1a843cc82cf08b6 0x1d2c35b82910b7a 0x17a41898349101e)) (q (w 0x1e7c45b870b0eae 0x32c3ad84290982 0x41bd80c904f2 0x17b41dd87470b3a) (w 0x51c3aa873105d6 0x1ed412d40cb8022 0x51e06387ba8273 0x1dfa0b7c0350889))) (q (q (w 0x5ce2c585cd0b9e 0x31c00588310815 0x6fe21d881508ae 0xf120e9c0110ea9) (w 0x1b04338815d00ea 0x1dca03ac37d06fe 0x25f43d480390316 0x1cd406184348317)) (q (w 0x1cec24b81730316 0x25ac0bb85d70a6e 0x9e403a87250892 0xeec00081d309ee) (w 0x1ecc39880270bda 0x1d6c2d88743065a 0xdf41bf836d0196 0x1d2c1bd8747053e)))) (q (q (q (w 0x16b420f407586ea 0x5de14f843912ba 0x104428f83af0da9 0x11242eb897d0be6) (w 0x9c0ae87250e5e 0xf020aec5b1065a 0x147439d86d709be 0xad421c840b0056)) (q (w 0x1e9420883ed0876 0x1d2c22485d708ae 0x1b40b080c30986 0x13dc03a815d0e6a) (w 0xeec00081d3088e 0x1ecc39880270bda 0x16c40658743065a 0x31c22b402b8eb6))) (q (q (w 0x24c440a406d87e6 0x7d421484570a1a 0xdb41ba874b04c2 0x13043c4806d0016) (w 0x17b41dd80010056 0x74c0658743004e 0x13843b840758e62 0x1ebc12980350072)) (q (w 0x804104828f0ffa 0x1e643b2867d055a 0xb9435b86b90d76 0x289c0bb875704f2) (w 0x1b400581b7088e 0x401584c10f12 0x1d0c01385ed0776 0x1d439881d30196))))) (q (q (q (q (w 0x30c1d1874a8187 0x2432061c0cb0e86 0xfec13c87b10b56 0x2c2238a2702ee) (w 0x4260878900da 0x1d0c01385ed0776 0x58639881d30196 0xaac1fd809b0f3d)) (q (w 0x153c0fa87650a36 0x23dc3d885ab0d72 0x2c2238a2704f2 0x4260878900da) (w 0x1d0c01385ed0776 0x1d2c39881d30196 0xac03a80c302c2 0xaac4e2820880eb))) (q (q (w 0x1a843b2867d127e 0xb9435b86b90d76 0x111c513837b04f2 0x74c3a187310056) (w 0xeec06582f10e8e 0x1714230402b80ea 0x2c1fd821880eb 0x17b4036878902ee)) (q (w 0x74439d81d30e62 0x30e06587430056 0x130c44582670e69 0xeec3988001092e) (w 0x1ecc0e980270bda 0x32c3a1875b065a 0xdec061874682c3 0x1d6c003873502ba)))) (q (q (q (w 0xac0e8873b0f66 0x5843c4806d0016 0x1cc40e980cb0e86 0x69c39488708187) (w 0x57435b87350f32 0x30c3a5837511ee 0x1cc4013800102c2 0x32c3a187b30eb6)) (q (w 0x30e1dd85ed0c22 0x1b603687890015 0x85408a89d30d09 0xbf446d85f30a46) (w 0x1adc35487990ffe 0xdd42de828b11ee 0x1d416d874b0e6a 0xac0e8873b0a8e))) (q (q (w 0x1b40db8447144e 0xeec00080c30982 0x32c3a180270bda 0xb8a000c73103a6) (w 0x12cc337402b816e 0x32e4bf88048187 0x1fea0aec26f0ee5 0x1e6435085bd0f4e)) (q (w 0x5de066815882c3 0x25b44e9809d12cd 0x84e21c85908317 0x59c241809d0219) (w 0x21c43be844910b2 0x1e643b2871b05fa 0x16c435b86b90d52 0xa2c1ba832d004e)))))) (q (q (q (q (q (w 0x62405188bc821b 0x1654196818a842b 0x85e2e788148317 0x43210cc5cf0b21) (w 0x84a086c595042a 0x11c43ab421382e6 0x1642113c001042b 0x84c06182298b9a)) (q (w 0xa7c11385ad0872 0x30e0e9800112aa 0x84e29e85350db5 0x278a119c3310e6d) (w 0x10143ad423f852e 0x3544c088e88483 0x135c1d288910da6 0xd9c120856f10e2))) (q (q (w 0x3f41dd81350312 0x89c21c83750076 0x1adc3cc823103a6 0x4343a186bb0cba) (w 0x1d6c061874b0dce 0x26143ac42418002 0x1d0c120873508f2 0x1d2c00086e7021a)) (q (w 0x89c21c875b0186 0x15742fb424183a6 0x22441fb84d70802 0x26c07f80d50f3a) (w 0x125c4ae845107ca 0x10e43ad88051116 0x1c2129c0010312 0xc3409d842704ee)))) (q (q (q (w 0x1bac37680ff0d02 0x11e444884e301aa 0x44c08b824f0a46 0x17cc17e87ff09ae) (w 0x94c2b7857710e2 0x1e6438d865d0ca2 0x1ae435d86bf0d52 0x16c40c4883b0d6e)) (q (w 0xc6c1ba80010076 0x1c621c84590eb6 0x8fc3a1810d132d 0x90439d80710e6a) (w 0xdd40e982270b5a 0x1d6c00080c30e96 0x30e196823280e3 0x30a086c4990425))) (q (q (w 0x16740c740c38636 0x89a119c747031f 0xdec3ad859d0c26 0x1b5211fc0710e8e) (w 0x262c208847d105e 0x15dc14987dd100a 0x21c411982b5047e 0x1aec3cc871b0cfa)) (q (w 0x9bc24586b70d72 0x16741bd875b0186 0x89c22c80710e8e 0x261439a42338002) (w 0x1adc47c883b0eb2 0x17bc3a58291047e 0xbd41bd875b0186 0xad400080fd0776))))) (q (q (q (q (w 0x63c3aa822708b2 0x1c43a382330e76 0x8fc35b89968467 0xad411987430512) (w 0x1d1c1bd875b031e 0x1c6113845900e2 0x22420c7c8890f2d 0x63a119c79911f6)) (q (w 0x62402b40998132 0x1c41a787350146 0x15202bc7430002 0x206447140558146) (w 0x16640b0418f8e76 0xae430a85910e8e 0xad4260879f1032 0x20ec35b80110eaa))) (q (q (w 0x268c11384590002 0xd8439a83490e96 0x1e4c448423f80e2 0x185427286ab0483) (w 0x113c4668819102a 0x443aa82b50982 0x116400080fd047e 0x44aa8071044e)) (q (w 0x1d0a02bc0570023 0x1d2c1ba801107a2 0x89c3cf809b00ae 0x1ada11fc07103a6) (w 0x34c463808b0466 0x8fc39d83630e6a 0x3f4260879f0c9a 0x40088743004e)))) (q (q (q (w 0x89c0e9843900e2 0x15c3a585bd06ea 0x34a02bc00112aa 0x22dc272812b076e) (w 0x13043cf85e90c9a 0x2882069c5c50872 0xeec118841500aa 0x111c3a185d10bda)) (q (w 0x34c3ac81910b8a 0x89c008805703a6 0x15600080fd00e2 0x1cec20a807f0ed9) (w 0xeec2e280d300aa 0x89c00080fd0bda 0x1c40e980570022 0x1d2c1ba83d080ab))) (q (q (w 0x26c008874300aa 0x1c40e982270f3e 0x74c02b84c1031e 0x6000895500e2) (w 0x188437281cf0d65 0x2bc0eb82aa8023 0x17344e140118022 0xa5410787fe80ab)) (q (w 0x1c62da867480af 0x1c203fc4a91431 0x14f42ec40718b26 0x4ae294894081a7) (w 0x8dc11a80150091 0x34e25480d2802b 0x1ea20c7c6d90e75 0x26ba0e7c40b081a))))))) (q (q (q (q (q (q (w 0xb2439241d38012 0xa24145874483af 0x89e36c8510841f 0x8ce36a85b512f5) (w 0x14e44b187790bb1 0x2164370877c847f 0x21ac3bc83c284a7 0x2054288426186de)) (q (w 0xc141a5899e84cb 0x99e2e5829f074e 0x9a61bb826912bd 0x9ae212842d0f41) (w 0x9de14b82e905bd 0x4ca0b5c16b0881 0x1642099c43d0876 0x115451c88150b92))) (q (q (w 0xa3e2e285e684fb 0xe1c17d824f0be5 0xc0412f822a849f 0x63419783c48457) (w 0xefc0c1870684bf 0xf2a14ac97d077a 0x59c2fa42c98686 0x7fa0b3c38905fa)) (q (w 0x18dc16682fb03d2 0x17620ffc2910d62 0x2492165c5390676 0x173410b42d78856) (w 0xb6e14d87de842f 0x2422171c1d10401 0xe140b042ff8b7a 0x83e10782ac8603)))) (q (q (q (w 0x24f2182c8270e95 0x222080c1010116 0x25f450987a90e0e 0x6e438e408992d6) (w 0x1c3c3ff85f30106 0x93c00b83850ff6 0x6ec04280028107 0x1ffc17e85f30a46)) (q (w 0x266a0dcc24f002e 0x45438941bb803e 0x16f417e87ff0226 0xc5625382ca861b) (w 0x9cc159868f0471 0x123c420431783a2 0x34c03886d48637 0x2740a240d39316))) (q (q (w 0x5162d18a38813b 0x8240af825100d5 0x19c436083bd0402 0x175c08685d4865f) (w 0xd8640d840a821b 0x17520bbc04f02ed 0xf121bac2fd0f16 0x89a1bdc18d0656)) (q (w 0x22021bec43b0896 0xc400e40b5816a 0xdfe1928a108063 0xca1c3c5bd0f55) (w 0x14e4388403384e6 0xebe14e87c08747 0xab20b1c16302a5 0x26221d9c28b0642))))) (q (q (q (q (w 0x14e44b843b584f2 0xa041c943b7866e 0xa3a1dcc3e307ba 0xd6447143c18686) (w 0x6400d82b28787 0xa4323401987d6 0x16f40dc401b8d86 0xdbc4cb4029855a)) (q (w 0xe7430485fe8373 0x1b521e5c5a70b7e 0x16dc1bf43d184b6 0x284c3b283d086ff) (w 0x1ae41e8c97d12d6 0x16542c089970e4a 0x16e02d855487af 0x10ca1f1c08d0635))) (q (q (w 0xce43b743eb8836 0xa3a203c0a3080b 0xcd44fc44158692 0xc36191830c8837) (w 0x5e220fc4390f29 0x26004821f000e 0x12c20bcc0c90fa1 0xcac34b842f04b6)) (q (w 0x22409c86d4884f 0x1c944b5897d1426 0xf5c1bc8377084e 0xc7c15941398656) (w 0xf140e8832e86ef 0xb8a197c3290d82 0xe4c18542e384e6 0xdcc0c183be87af)))) (q (q (q (w 0xa8615085908307 0x15c18643bf8b56 0xbac14b80aa861b 0x31606284bc8157) (w 0x10a62f387910bc9 0x6ea217c3210ecd 0x165421741bb81d6 0x10d60d78934885f)) (q (w 0xb02222c1f5038d 0x20a224c29705d2 0x1c6435086a90f32 0x9c42c82530606) (w 0x20e14583210b6e 0x174a0b1c12102c5 0x112e4b389d3015e 0x1c403f896b140d))) (q (q (w 0x1d9438d82250e4e 0xf4222cc32d0b26 0x2221e8c5950e36 0x23940c184270e4a) (w 0x7fa0c1c3d10d72 0x7440ae41ff870a 0x16442e7874a82bb 0xb8a213c2870516)) (q (w 0xcdc400445b8cfe 0x1a6c325856688c3 0x11f6306875888eb 0x1d620d6c1ad0eb1) (w 0x181c3ac44838c16 0x12c62608758893f 0x1d6225ec4c90eb1 0x69c3ac41ab8356)))))) (q (q (q (q (q (w 0x13062618758834f 0x1d62261c4c50eb1 0x12fc3ac44c5898e 0x131e2748758897f) (w 0x1d62264c4e70eb1 0x10c43ac44df89da 0x6ce0d987588863 0x1d62259c4b30eb1)) (q (w 0x12dc3ac44b5896a 0x13862728758896f 0x1d620d0c1a10eb1 0x66c3ac419f833e) (w 0x6d60da87588337 0x1d620d8c1b10eb1 0x13ec3ac44e58a0a 0x13a627f875889cf))) (q (q (w 0x1d62276c5010eb1 0x140c3ac44fb89fa 0x13ce27b84f289fb 0x183a27ac4f709e9) (w 0x12c439944f789ee 0xe1e2ce838689ff 0xbfa1d9c5950765 0xcc411f42ff8b3a)) (q (w 0x59e2de8166847f 0xeda127c5bd049d 0x16dc1ba43b78b2a 0x5862ce816086eb) (w 0xa52186c3230619 0x130c2f542958666 0x13a404084e68a03 0x4260d981088103)))) (q (q (q (w 0x124624884930b21 0x9cc0e889510835 0x14162e088448a07 0x147e13989510555) (w 0x1f2a141c0610505 0xd5447841ef83de 0x14d6000874e8a47 0x285c15e453b9072)) (q (w 0x14142c6853b06aa 0xd400e453b8e86 0x454108876b008a 0x264c17d8057022e) (w 0xacc34a869b0d52 0x1cd439d80ad03a2 0x1d3c145835b06b2 0x11cc23e401d8002))) (q (q (w 0x16bc00e853d8bd6 0x1d3c3aa85c50e96 0x14143f188390002 0xf94206853b0552) (w 0x170c45b8511083a 0xc4c29e401d8d3e 0x1d3c2828755003a 0x144420e88390002)) (q (w 0x7634f85c3116e 0x274429ec0e70a0d 0x140c39882ed0aab 0x1cd41ac80ad0e76) (w 0x17e423e89b30bd6 0x1d5429d85850b1a 0x1074000874f0a0a 0x170c45b851107e2))))) (q (q (q (q (w 0xe143a3836d0d3e 0x20e42e2874b003a 0x189a1f8c50b003b 0x141436983550f7a) (w 0x11f4280441d803a 0x10c1f480308a03 0x83410881cf0ed6 0xbec02b8113022e)) (q (w 0x10c4272403185fa 0x11a40f787568087 0xbb449a81af0086 0x15c281873080af) (w 0x17842ef858b0b1a 0x1cec2e085c30816 0x1cd43aa80ad06b2 0x141420e874306b6))) (q (q (w 0xbf408a803080af 0x1aa402b8747070a 0x2b415986950d36 0x1cec3a187350516) (w 0x102c206874b0eaa 0x16bc189835b06b2 0x20e42e185c10b8a 0x10743f1801d0392)) (q (w 0x17e4280401d8a0a 0x26b40f586548063 0xc202bc70f0ff6 0xfc434f801d0a0a) (w 0xc60008838803b 0x1d3a0d7c0e71265 0xb6a00ec031003a 0x169451c40318192)))) (q (q (q (w 0x7be14b88aa839f 0x6ea159c0a30a05 0x129c18141bb80ba 0x16ac0d743e98672) (w 0x6840da8062835f 0x9601285108343 0x1daa0b4c37302d1 0x178a0dac115022e)) (q (w 0x105c27e43738986 0xd242f243f189d2 0xe4c184441d803a 0x84e10989d488d3) (w 0x1f1c3df84db0015 0xdce2a2837289b7 0x178a0d5c1ab00c5 0x89400845018962))) (q (q (w 0xf5c09380628023 0x2941584127854e 0xa7451842b183aa 0x84410687a88a07) (w 0x4a609483068a0b 0x179a29dc4b10f11 0x13b227fc5c509fe 0x8c41b2455d8866)) (q (w 0x1c6c00880d286cb 0x34e21e800a8023 0x6c60d8819f00c5 0x2ec21e82a304f9) (w 0x1f4417680fa84fb 0x1f408781070f12 0x3ee22b89b900ba 0x1ea21bbc28b06ed)))))))) (q (q (q (q (q (q (q (w 0x42a2b7c1170226 0x22da085c2eb052e 0x179c2f28577896a 0x12522c0c5bf093e) (w 0x1cf42c8458d8922 0x24403088608b33 0xf94200409181ee 0x166e00e859081ef)) (q (w 0x138a2d7c01d0bcd 0xe362f885f3071a 0x812149c29305a1 0x1442007c00f002e) (w 0xa942c842058a9a 0x138e24f8a2e85a3 0x1b4a294c5290a35 0x32422b454d887a))) (q (q (w 0x174e1bc82ce8b8b 0x96621c85a904b1 0x5ee247817b09e5 0x113a216c42d0ad9) (w 0x133c205843b0a12 0x74268801d0f1e 0x1cc2268c4cf119a 0xd6c3a7456d88f2)) (q (w 0x17044da44d189a2 0x134626887548bab 0x71a0ffc5bd03fd 0x2c1fd81f50a52) (w 0x1b4c288881507e6 0x161c21c843d0876 0xe041fe4529852e 0x6ae0cd81aa8703)))) (q (q (q (w 0x161e00e84bd1455 0x64e0c381930c81 0x1cea180c4390601 0x75c2ec45df86b2) (w 0x17ce1d483088bc3 0x1ffa19fc33f0e75 0x8a2fac291070a 0x1e6c2ec402390fa)) (q (w 0x1ee22fbc5390746 0x84c4ba4607803a 0xcc44c5810d0b6a 0x84e33183b2821b) (w 0x136a162c6d30589 0x1cea198c2ef06aa 0x118435941db83b6 0x12940c244618a72))) (q (q (w 0xc8442c842f0ff6 0x1a8414485b1070a 0x18bc38f86950d52 0x182e14483e889b7) (w 0x130e25a84c30815 0xc943fd864f05f9 0x18362d88291070a 0xecc041849909b5)) (q (w 0x5dc0b1800a89b7 0x2a0b1c0070e9a 0x182c26d417790ee 0x4a61ca812889b7) (w 0x23604b808d08a9 0x16142c4841f0ead 0xe56471873a812f 0x1cea2c2c7db0e75))))) (q (q (q (q (w 0x78439d458993ea 0x16bc2ea84c283c3 0x151e2a3873a8b5f 0x272a1e5c4c70795) (w 0x21fc1ed45d58992 0x16be1aa85ae87b7 0x1cea307c251071d 0xd7c39d43c38786)) (q (w 0x184614d89de86bf 0x2c2070c29301c1 0x1cea007c00f0526 0x2c618983590f02) (w 0xfa113c2270e75 0x754070403f8c92 0x38614482ad0ede 0xd64058845b0e75))) (q (q (w 0x3840e682ac8163 0x16e448240e18512 0x90e121873a8527 0x1cea0b5c16d02d5) (w 0x7441e416d8436 0xd66303873a8437 0x13f427484170865 0x116e35287fa882f)) (q (w 0xdaa2dcc8470e75 0xd4439d436b8462 0xd761ae873a86a3 0x1cea1a5c34b0e75) (w 0xa0439d435786ae 0x78e0f1873a8503 0x1cea0efc1df0e75 0xd1439d41d983b2)))) (q (q (q (w 0xd361a6873a868b 0xd9a1b4c23106d1 0x92c39d43678462 0x916122873a8497) (w 0x1cea2a5c54b0e75 0x14c39d45498a92 0x91e123873a80a7 0x8ba124c2490e75)) (q (w 0x8c4116422f8462 0x79e11881e6845b 0x1cea1b1c3630e75 0x13c39d421f843e) (w 0x15062a0873a809f 0x1cea2a1c5430e75 0x88c39d42218442 0x9fe13f873a8447))) (q (q (w 0x1cea11dc23b0e75 0x87439d423d847a 0x136026873a843b 0x1cea303c7e10e75) (w 0x225439d461390ca 0x185e37e873a8c2b 0x1cea315c7170e75 0x1bd439d46439092)) (q (w 0x191e48f873a8c8b 0x1cea326c94b0e75 0x227c39d464f9062 0x195e41f873a8cab) (w 0x1ba2003c0070e75 0x1e1c39d465f8462 0x16ee2dd873a8cc3 0x1cea2f7c5ef0e75)))))) (q (q (q (q (q (w 0x6fc39d407580ea 0x4ae118812a837f 0x1cea02ac0550e75 0xb6c39d426784ce) (w 0x187e30f873a85b7 0x1cea115c2310455 0x6c39d43b98772 0xdf61be873a8037)) (q (w 0x1cea331c8c10e75 0x1dec39d40098012 0x19ae4c8873a8ccb 0x1cea141c2310505) (w 0x192439d40318062 0x161e2c3873a8c93 0x242102c2310409 0x58c39d40918462))) (q (q (w 0x5de0bb873a82c7 0x1cea01fc03f0e75 0x34c229421b8436 0xb0c0ef80d28463) (w 0x78413241df85b6 0x1b440ef845484cb 0xa641a282bc83bf 0x18960f0862485b7)) (q (w 0xb4a336c2210a59 0x1a0c08642d381a6 0x37e06f85d2821b 0x174e14e80bd0cad) (w 0x10d2337c1db044d 0x2d221ac617053e 0x23c36940b585d6 0x7429188eb03de)))) (q (q (q (w 0x25ac22586d4811f 0x1c6112807100fe 0x18d203fc49f0a01 0x7540e688e511ce) (w 0x153422942259012 0xa6c2c8444b8892 0x11a414082448a47 0x144410f82a5042e)) (q (w 0x12fc0214469867e 0x185e23e85008087 0x1f5a0e2c1c50455 0x251443e422b864e) (w 0x6b60d687348c6b 0x5d613981d102e9 0xf42126c18d0499 0x10ac2fb43d18672))) (q (q (w 0x9cc29c887c8ceb 0x3ae07586388cef 0xd8c1ac88e10b0d 0x161e38d807086b3) (w 0x62c4b58a1b0465 0x262435c87650e36 0x11820c5c59504f2 0x8ce2ca828b0b6e)) (q (w 0x8e42ec84130dad 0x16d42d986910e3e 0x1acc230869b0c5e 0x13b2209c5390b2a) (w 0x130439a45b387c6 0x134626887348b6b 0xe5231cc329066a 0x1a5c0704395803a))))) (q (q (q (q (w 0x38638c87250d42 0xa521abc3570e69 0x9b4509808906f2 0x5ba044c6bb0e3e) (w 0x1bc417184f902d6 0x1dcc04f86a10cfa 0x93435b86bb0d7e 0x133c39a825f031a)) (q (w 0x5ae0e8842b092e 0xc3c183817d1275 0x1c6403842958e1a 0x1cd2038c5970d2a) (w 0x39c4dd41a7834e 0x19fe2d1875c89f3 0x14b2067c0cf0e69 0x152420546838a7e))) (q (q (w 0x9c2ce873e8d0b 0x1a6c32586768d0f 0x1a4e0e884608d1f 0x4222bc4c108ad) (w 0x15ba008c5970eca 0x83617d8993041a 0x5c408087d101f1 0x4062d3874681f3)) (q (w 0xbf20b8c4e109d1 0x1f422b7c2fb0d12 0x1a2604d80a30b6a 0x5f416c809301e9) (w 0x5861c2816081eb 0x12520bec4bf1039 0x225a120c4e10482 0x1f0c2e381cf01ea)))) (q (q (q (w 0x3d621c85a5098e 0x3620e7c3370c05 0x51c08789350042 0x1402010c0c705da) (w 0x12ec39a40d9916e 0xb661998734828f 0x7ba10cc29f0431 0x1412270c43b0b86)) (q (w 0x11e11c8235008e 0x14b2192c3250e95 0x1504324450584ba 0x16c42ca86928b87) (w 0x1a9e4d387348d27 0x1b4a359c92f1269 0x194e329833d0f7a 0xafa082c0730209))) (q (q (w 0x7844fd42bf8f8e 0x5660ac87348d7f 0x1d541f380ef0f45 0xbac35f83d50192) (w 0xd142e586548d7f 0x1d741b6836f0e96 0x1c9436082e50002 0x3243a787550f06)) (q (w 0xc9c15e82c106a2 0x1cd42f7874b0b6e 0x16140ec875b0b76 0x76635f87470536) (w 0x1d1c1b781d7122d 0x21443aa41d78d7e 0xb6c39a874b03ae 0x7840ec83d50b76))))))) (q (q (q (q (q (q (w 0xd4449141d78e9e 0x15f40ec83d503ae 0xe0a0ebc1d907aa 0x7661af86610cca) (w 0x75e0ec81d70eb5 0xb9435c871b0455 0xd7c39a875b095a 0x11cc2c041d986ba)) (q (w 0xbec2db875b057b 0x82c17286b70d52 0x14d43ae81d90492 0x1d1c1b7829103c2) (w 0x191c24641d98e9e 0xa1412b80c10b42 0xc64124824b0e6a 0x1afc17c81d90626))) (q (q (w 0x940eb82ef0e9e 0xf520ecc44703c2 0xd143098249043e 0x7643a5424983c2) (w 0x78422380250492 0xf5410f830e804b 0xa641a286130922 0x1d6c2e488250e96)) (q (w 0x942978547031e 0x1afc3a385a304f2 0xbbc29a875d0e9e 0xaf2012c1e103ae) (w 0x942c9875b06be 0x75c17785350eba 0x10ec2598450804b 0x9262e9865883b3)))) (q (q (q (w 0x943aa80c90f89 0x95e15b886c8497 0x19241b7852f0bc1 0x174c2c4800b0e96) (w 0xc419984970e8e 0x1d6c25d873504ae 0x324204824b0eda 0x14d43ae85c90876)) (q (w 0x1afc0eb82ef0e9e 0x89a125c0250eaa 0x1d5401881e10492 0x34a018c24b004a) (w 0x9940a287050442 0x14d43ae818f0c92 0xadc12580250eaa 0x9601881d705de))) (q (q (w 0xc63a788250e8d 0x5163a1876f0e8d 0x29e05180a709a1 0x10bc05281cd1401) (w 0x202404e896b0bae 0x1d9438d82fd055e 0x265c35b86b90d52 0x29614585b70b2a)) (q (w 0x75e21784110dad 0x58a110c4c70eb9 0x14b20b1c4c10696 0x5b42f942278446) (w 0x18ec10880148493 0x25cc47281930f52 0x1ae200ac3c5030e 0xd1c39a418787a2))))) (q (q (q (q (w 0x846137832e8327 0x28ea125c34b0e69 0x14cc00a41e783ce 0x97c4b981690f52) (w 0x5613a83bd06e2 0xc420b4c36f0599 0x13cc0bd8061045a 0x9c014877c80c3)) (q (w 0x1e64354828b0642 0x12b429c845c8053 0x2b40e8874b0eb6 0x5ec1e587a282f7) (w 0x245c3ad417b8eba 0x1c7c0bd83650b02 0xaa43a583770c5e 0x2b409a81d10b2e))) (q (q (w 0xcb43ad417b8eba 0x97e24f875c84af 0xcac39a832906b1 0x95e2b483bb04ae) (w 0x1d742a3847900fd 0x3f42df87310002 0x1d72132c4770eaa 0x75c42c42858992)) (q (w 0x61e0c38a0e83af 0x1df434c82670e95 0xbdc2ca8257028a 0x3f4000875d0552) (w 0x74430c41458776 0x11ec0eb42678746 0x99c003866f0e96 0x1c7c17283c512d6)))) (q (q (q (w 0x18bc319864b0d76 0x1d344ae81450d36 0x62c0c387350982 0x11dc3aa825704f2) (w 0x134a003c09b0b2a 0x95c1da86b91226 0x51600384770eaa 0x61c0ebc4570e69)) (q (w 0x1c23b8755028a 0x58c12481aa828b 0x19ea0b1c5cb0696 0x104c4a6857f13de) (w 0x9e40b1853903a2 0x1d5412b84c10da2 0x1654000875d08ee 0x28c39a874b000e))) (q (q (w 0x95c0c540a3828a 0x1a5c11240a38146 0x165412b87250d82 0x5144898858828b) (w 0x28c00384770eaa 0x97413e800a800f 0xa3428487050382 0x3d41fd83f30b46)) (q (w 0x11dc3aa84c101fa 0x1d1a051c0010eba 0x2941b781010542 0x1754091874b0016) (w 0x10ec26485c9092a 0xfcc26080a3102a 0x1d5412b81870e6a 0x1c000875d08ee)))))) (q (q (q (q (q (w 0x2532003c4790eb6 0x148435d867d03a2 0x43ae800704ca 0x52c27440a38322) (w 0x10a425882b30e6a 0x1324355849f0b7e 0x1fc271853f0816 0x1c13285bf0146)) (q (w 0x11dc3aa80010eba 0x16543b28586800f 0x28e01380e080ff 0x222052c0b709f1) (w 0x165412b813f0c5e 0x120429b81848113 0x84c3fc8855059e 0xa24013836f0b6e))) (q (q (w 0x1c7c34a86a90d42 0x165412b87270c5e 0x1a4086866881c3 0x1d7c11c88c906f2) (w 0x1a44144800704ea 0x1aec136871f0d36 0x95c2ca87270c5e 0x130416c85d880d3)) (q (w 0x1dc1f540f5892e 0x40600e83c280ef 0xee2086c5c10d05 0xa94004413f867e) (w 0x5162e682268013 0xe2a0a5c5cf0eed 0x111c27f416384ae 0x5d619a8174830f)))) (q (q (q (w 0x11a2047c355011d 0x167c06f418b83b6 0x6462ca840481bf 0x5a206cc01d01b1) (w 0x10f40df41698522 0x6fe0e181d28357 0x1182002c0050149 0xcdc00840a58b2a)) (q (w 0x70600382108023 0x7fa0e1c59d0719 0x167418041d38b3a 0x836191820c83ff) (w 0x104a023c323008d 0x172c3ae4211866e 0x89e2d3875c844b 0x1d72124c5a50eb9))) (q (q (w 0x17243ae42658b8e 0x9b6304875c84cf 0x1d7213ec3a70eb9 0xe5c3ae428d873a) (w 0xade2ac875c8543 0x1d7215ec4ef0eb9 0xe7c3ae42cd875a 0xb6e1d0875c85b3)) (q (w 0x1d7217bc3ab0eb9 0x155c3ae42f98752 0xc06241875c85f7 0x1d7218cc4df0eb9) (w 0x17f43ae43238c02 0xcae2ff875c8653 0x1d72196c5fb0eb9 0x17b42ad432f8c0a))))) (q (q (q (q (w 0xd162f684f48667 0x1cd21a3c5ed09ed 0x48c39a41218242 0x5260a487348247) (w 0x1cd208dc11b0e69 0x47c39a411d823a 0x4960928734823f 0x1cd21a5c4cd0e69)) (q (w 0x30439a405380a6 0x2e605c87348183 0x1cd205dc0bb0e69 0xd4c39a40b38166) (w 0xd661ad873486a7 0x1cd21a0c3410e69 0x133c39a434f869e 0x6960d2873486b7))) (q (q (w 0x1cd20d1c1a30e69 0x33439a41a98352 0x2fe05f8734819b 0x1cd2025c04b0e69) (w 0x13439a404f809e 0x6660cc8734809b 0x1cd20cbc1970e69 0x131439a435d896e)) (q (w 0xdc625e873486cb 0x1cd20cdc19b0e69 0x54c39a436386c6 0x55e0ab873482a7) (w 0x1cd20a8c1510e69 0x53c39a415582aa 0x4b609a812c829f 0x4ba098c1350261)))) (q (q (q (w 0x4d41b4412f826a 0xd9e09a836686d3 0x18a09ac13506d5 0x20627480810336) (w 0xcb428d822107f5 0xf4185419b85f6 0x48402a403d8b22 0xc8e2a7832280ab)) (q (w 0x5fe232817f0689 0xdae112827d065d 0x87c0048125061d 0x29140eb43798496) (w 0xe2e13e832883af 0x1f121c6c12f0621 0x10ac1db4397828e 0xe7e52287d0873b))) (q (q (w 0xe8633685170c3d 0x11421b1c3630729 0xc1a1caca450b6a 0x55211dc1550476) (w 0x88444843a7809a 0xd642f543a98872 0xc96192875a8757 0xeb6113828d0655)) (q (w 0xb6e16d82d900c5 0xca21dac4b30815 0x89c1c543b78cfe 0x884124832c8717) (w 0xee61c2820c8493 0x54a1ddc44d1361 0x59c44e43bd8242 0x4ba1e1c027049e))))))))) (q (q (q (q (q (q (q (q (w 0xc221e5c31100ba 0x124409843eb82da 0x10461328814880b 0xbec13285050a35) (w 0x1c3a144138cfe 0xd8e1ad836288a3 0x115e13a863512c5 0x188a11fc23f0eb5)) (q (w 0x11dc3aa81190b1e 0x114414d829d0016 0x1186026806288a3 0x1196125811d0615) (w 0xbe611282f907d5 0xbde11282f708c9 0xb82095c12b05bd 0xf6a16fc22704fa))) (q (q (w 0x198c0cc81a90c86 0xd2c029815887b7 0x5641ae882a87d7 0x21fc1c88073029e) (w 0xa141d644658366 0xeae1b883aa875b 0x5c625a81b302e1 0x5541c9823d060d)) (q (w 0xde211ec125074e 0x67c09642a5854a 0xc64321437989d2 0x1ae2234c32b07be) (w 0xdbc12b82e508b2 0x8ee08e823a84af 0xc2222cc27d0c29 0xcba184c2a10682)))) (q (q (q (w 0x11840ac4473856e 0xa92230c2f705f2 0x8941c54481844a 0x19fc132819a8717) (w 0x9f409583108337 0x4ae11382250716 0x10a2188c4bf0769 0x102a1a6c225069a)) (q (w 0xde21c5c26704ca 0x18a1bcc4b10a76 0xbde12582f705f2 0x1aaa17cc54f065d) (w 0xd34205828506f2 0x97c280854b0a86 0x94398434d9072 0xed617683da86f3))) (q (q (w 0x1d2c14382250611 0xea407c84e8850f 0xbec12440f98442 0x12fc259840b04ca) (w 0xea43ab40f981f2 0x1c2a184c0d501b6 0xc4606482650622 0x4ac1d680e7025d)) (q (w 0xa0c112829f0fca 0xf841ee822706d2 0xc040d982ed051a 0x2cc18d80808257) (w 0x2060268159074e 0x19fc13282fb0651 0x6b41ab83de844f 0x110c09684948507))))) (q (q (q (q (w 0x99c259843b03b2 0xe9c1f181588653 0x5ec3aa4369809a 0xacc3a1417b8e86) (w 0x5642d98154874f 0xadc1db43db86e2 0x68e0d182f6876f 0x54622a813302a1)) (q (w 0x118217bc43900a1 0xbec0a241a38346 0x29144a381a287bb 0x13c00543df8496) (w 0x110e2a183dc87c7 0x68c0ab804f0d85 0x2cc0054157824a 0x47c0a940b3817e))) (q (q (w 0xa9c02a411f832e 0x1204059815680ab 0x174451085e682af 0x68e136875a832f) (w 0xed2230c34b08a9 0x11cc03143b586ae 0xff4278844088e7 0x49c1f1814e87fb)) (q (w 0xa04321827f023a 0x121c17c411d86ae 0x33400541278ac6 0x5260a4830684ff) (w 0xf8e0a3848f02a5 0x33c1a583ef03bd 0x24bc222800a83bf 0xf6a066c0cd0176)))) (q (q (q (w 0x4dc3a5434b8842 0x10641a543db8eae 0xeac0cb81870d3e 0x11f42238359035a) (w 0x1a543cc8386830f 0x18c0b683068697 0x5fe0bf845e860f 0x2ec13f43ab8912)) (q (w 0x9fe258862a8177 0x54c02781210015 0xfbe38582a502b2 0x42605b80e70211) (w 0x2220cc27b0859 0x25c28d40098b9a 0x98c0f483fb0a9e 0xe1438781ff05fe))) (q (q (w 0x9fa131c7990d42 0x9fe3ad85df08fa 0x1a840ff884b0ead 0x10b602a800a83ff) (w 0x49420580090015 0x54c029804f0242 0x8ec321404f82b2 0x7c413b405386ae)) (q (w 0x16b414b887f01e6 0xa94059804e81e7 0xdc13d87b683e3 0x115201bc6730c82) (w 0x524123423b828e 0x190c1c9806302da 0x5261ab81990352 0xfac0b6c1470815)))))) (q (q (q (q (q (w 0xf9c0814277809e 0x1617680ef000a 0x107a081c173083d 0x16420b9c299044a) (w 0xa6411282c30a9a 0x27940ef816c84f7 0x174c32b800b0b86 0x1b7a0b6c0cf0c22)) (q (w 0x18343a582990242 0x54c3ab811101b6 0x11e42da81ad0fa2 0xd4c0b680cf0e8e) (w 0x234208859081b7 0xa1418d8133053a 0x54c03b84ed0632 0x16d40d6830102b2))) (q (q (w 0x36c33f827b0ada 0x23607e8353019e 0x19244f284b3031d 0x18442e986570016) (w 0x11c43e8875681b7 0x19ec38d82cb092e 0xe0c1f988568223 0x44445881c90586)) (q (w 0x13b206dc0db04e6 0xf34247824300ee 0x68432a830f0c86 0x7cc25985cf0252) (w 0x87c0c58177031e 0x1ab406a845a80ef 0xa4c26b856f08c6 0x1d5c04b8a13070e)))) (q (q (q (w 0x11c403387250e5e 0xa44193838503a6 0x16c41be80770e96 0x6dc05e80d10b3a) (w 0x46414d87c703ba 0x2f6081821480ef 0x34608c829b0966 0x16a40be82290815)) (q (w 0x46414d80d10872 0x6d406b860c81a3 0x10645098033040e 0x1c2439286790aa2) (w 0xe140e981610f1a 0xad43ab80d10e96 0xcec29c827308e2 0x6dc0ee829b00ee))) (q (q (w 0x11e401d80db0232 0x16742d8808d088e 0x58438c40338e8e 0x1d1c3e884970596) (w 0x139c1e984fa80ef 0xe1c211849709ae 0x1c9439783a30596 0xaec15c81d30e12)) (q (w 0xad43ab80770232 0xcf43a5847908e2 0x111c019831306a2 0x852019c08d0e8e) (w 0x11e403bc30101f2 0xce3a1803301fa 0xdf4327838b0a45 0x19fc0f0866b0232))))) (q (q (q (q (w 0x2054230408d8a6a 0x164413382650716 0x33c16086d3087a 0x35e253823e81a3) (w 0x3fc32e86bb141d 0xec0c482c10136 0x1d3c228867f01a2 0xc2401d8a050a6a)) (q (w 0x9bc068818901ae 0x1144061808d05ea 0x1d0c3a787470cfe 0xce07e80330a6a) (w 0xa14259843b0b19 0xcc3ad408d84ce 0xc6c07d84fa8067 0x16d40a9878907de))) (q (q (w 0x3460d98a4506ae 0x85c06985130b21 0x35e324818b028a 0x104c06dc5190335) (w 0xf7a07cc511102a 0x1efc16240fb8b6a 0xbbc0a188788207 0x1d0c01987310192)) (q (w 0xde2090c5350223 0x9ea094c7430066 0x199c00a874b0326 0x129c25284990d82) (w 0x10ac33b85f70e12 0x4ce2848412802b 0x75c0bc881507f6 0x50e06481d90b6a)))) (q (q (q (w 0x14418c825d0719 0x15941b6854f065e 0x1c84360864b0916 0x5cc29c826f0e4a) (w 0x19fc14c8591087a 0x17140998814828b 0x5cc1fd814501ea 0x3240ec83110a72)) (q (w 0x1c6c07a41338286 0x1844172806d0d72 0x4cc3a5836706de 0x30c29c80150286) (w 0x19fc094874f0e8e 0x44439880c90242 0x2052019c0330e86 0x1d6a07ac5110826))) (q (q (w 0x10ec10c40338066 0xc0413383ac8223 0x4a60dd86428243 0x3c41d7839b0809) (w 0xcf40f286d30af6 0xa5c08c88eb0892 0x8ba078c6a705d2 0x1664079861b00be)) (q (w 0x3c40ee81f5038e 0xba42dc85ab0872 0x80c02840f1852e 0x102c39285270ce2) (w 0x125c25984bf0596 0x11e401d850d08aa 0x7240f280d303de 0x3c40a681190892))))))) (q (q (q (q (q (q (w 0x1a9c2d5873104e6 0x3c614b82e90b72 0x3ce00580e7075d 0x3ca099c0ab0926) (w 0x34c0f781330262 0x112419e805d03ba 0x3240558a0b126a 0x1d0c353829701e2)) (q (w 0x23a2078c75b0066 0x15840c981ef0a9a 0x142079c0cf0b6a 0x152428841318666) (w 0x1642099c8150816 0x4cc2a082650a52 0x104422a4143811a 0x1740a8414583de))) (q (q (w 0xfcc016804100f2 0x18c18c832e80f3 0xbec28d81f705aa 0x1e4419804b040a) (w 0x162c3e883fb0582 0x23406785b5028a 0x1b4c1f982970b56 0x3cc0a2843d01a6)) (q (w 0x16ac04680cf0b6a 0xf2c020404b852e 0x10840ce802d045a 0x4ba016c40b0122) (w 0xbec292836b0632 0x14a406983f3005a 0x5cc13e81ef087a 0x2341618367044a)))) (q (q (q (w 0xb602582970b56 0x16ac0f084790285 0x6245024041852e 0x10400a804b005a) (w 0x1cc406182790076 0x14d42d581190e9e 0x99c21d81ee802b 0x10630f8132805b)) (q (w 0x14415b82fb045d 0x16d430887d10326 0x3541d4404b819e 0x4f42a780ff00a2) (w 0x192c11b85d90aca 0x1af4346871b0cba 0x62450786b90d76 0x14e401d84570096))) (q (q (w 0x1d3c39880c304f2 0x7d40e3820b0082 0xa5c2d5801503ba 0x19d200ac535005a) (w 0x7bc0a28311092e 0xc4c0f081dd01a6 0x2ac175884313f6 0x14d401680150192)) (q (w 0x1d0c078875b052e 0x52409f40158066 0x18c10e8244805b 0x46c02688150c86) (w 0x6b40a981590246 0x1444005856d0b6a 0xce05d83570c92 0x63c284843b0475))))) (q (q (q (q (w 0x7fa019c0bb0066 0x11fc2c14041870a 0x1a2429b86d70eae 0x274217896b0dee) (w 0x1a5438c82b10efa 0xc841c280830082 0x111c0c5874b0ada 0xa2439885b10f66)) (q (w 0x1c62025c1b7002a 0x8f43a5842f0082 0x14bc1ab8289035a 0xb42020c18f028e) (w 0x15b402040518b9e 0x1d1c00a80330096 0xa9c05e40338e62 0x1d2c324818b0016))) (q (q (w 0x201413184970a5e 0x1a54317871f1116 0x1ecc0198339080e 0xce00a87470e62) (w 0x10622a8147031d 0xd1c26d802d0e95 0xb42da89f0805b 0x2ec0e48747002a)) (q (w 0xb60ed81e301a6 0x2ec016850f0081 0xb60ed81e301a6 0x22c4375855f0385) (w 0x25ac402868108e2 0x1cac25784a10e3e 0xf44181862f0cf6 0xb419c840707d2)))) (q (q (q (w 0xa2401981c905e6 0xaa42d887470e62 0xb63ad80150f66 0x552019c09b0fa1) (w 0x1a4a020c341024a 0x5401687470512 0x12e2d880a4805b 0x1d6a03cc1d112a5)) (q (w 0x17401f402d805a 0x22141cb8107068a 0x17605b85a901d2 0x20c00589310e95) (w 0x5fc37c805d0a32 0xad43ab80970816 0x14bc324846d072e 0x6941ab83eb088e))) (q (q (w 0x7ec007405d948a 0x19c4156876f039a 0x1c6439286a10d2e 0x111c02e8805109e) (w 0xa242d880fd004e 0x474122400f8856 0x88c2e68541054a 0x3c190874b04ee)) (q (w 0x3e52281a506ae 0x114c1fb81fd01ed 0x25c3e883ab0146 0x11b404d82b50eae) (w 0x1c7c34b86510ede 0xce41f488690e4a 0xa2407e8447001e 0xa243d986930856)))))) (q (q (q (q (q (w 0x10b413b400f802a 0xd5c0ed81e30e96 0x12c26d8a45034a 0xa2400781c90c16) (w 0x3e3a3802d002a 0x1b44a3870b0741 0x2444480d68097 0x125c041874b067e)) (q (w 0x192428888150096 0x15ba025c1d9031e 0x14bc0c5874b070a 0x1c7c402896b1426) (w 0x6dc34a862f0d52 0x12c04d802b0322 0xce414485b100ce 0xc0c24b806c8097))) (q (q (w 0xce402581c903b6 0x1ecc349828901a2 0x1d1c00780150512 0x3e29a875b005a) (w 0x34c0d5818f0741 0x16d40ec858f0b16 0x73a016ca45072a 0x1c3a7404b8d1e)) (q (w 0x1cc403b805d8e62 0x17442b68015001e 0x2c226860680db 0x741af85d30bd2) (w 0x10ec12040778a8e 0x12c430b88b7042a 0x7429a87310ada 0x1dc312408d801e)))) (q (q (q (w 0x86a03bc5470c92 0xd54214409184da 0x2763ad801d0346 0x11bc45b825f0a01) (w 0x107c2cd87570876 0x1d0c04e874f08a2 0x74398808d0cfe 0x65a04ec06d0eb6)) (q (w 0x86c1d3801d06b2 0x274154805d0346 0x111c046875b0e62 0x35c205406d80da) (w 0x192449785ab0222 0x1f9a046c51107da 0x2ec17383d103d2 0x191425f84550bba))) (q (q (w 0x4441c8833f042e 0x14ac066409d8b22 0x1a0423d897d102a 0x10bc4b580370a6e) (w 0x1c7c38588db02ce 0x125c35487990c66 0x94c34a869b0c5e 0x1d2c190828b0efa)) (q (w 0xb1c0138511011a 0x28342f840378a6a 0x1a5434d87990c66 0x1d2c26b877d0d6a) (w 0x76c005809d074a 0x1a2420f80370392 0xec2388757056a 0x16ac2238649125e))))) (q (q (q (q (w 0x1cc423c85b1004e 0x5429a806d0f66 0x7341e140378eb6 0x192c1d9841903aa) (w 0x1c8435487990d2e 0xc8421787190e4a 0x10ec08884270e96 0x16ac01b852f031e)) (q (w 0x54398875b0f66 0x32c03c403780da 0x1cc401b83370a72 0xde00a87b30eb6) (w 0x23600e852903dd 0x741ad83590bd1 0x174423c827e813b 0x18e40e8851e8147))) (q (q (w 0x23c3a180a3014e 0xdc39880010a6a 0x102a000c06d088e 0x193c0fa81db0c3e) (w 0xb9a01bc43b01a6 0x22c3a5887309d6 0x2c0e482250136 0xec01b859108aa)) (q (w 0x24bc25f864f0a22 0x89c324840b102a 0x15b40908301031e 0x17414687310b56) (w 0xa1a01dc00100da 0x8d43c0831d0416 0x9cc33d868d0eca 0xaa41d380790a72)))) (q (q (q (w 0x17401d81d1066e 0x543d9875b0e62 0x22dc046403b8002 0x1b401d874309c2) (w 0x10a4159835880db 0x1d3c1368091003a 0xec398806d000e 0x1444740018002)) (q (w 0xee00780078002 0x7d40ed861f0261 0x24bc359800b00be 0xec08481b30042) (w 0x3c00282ed0b56 0x16c416b40058002 0x21409d80128077 0x9cc1ba86b50f92))) (q (q (w 0x6dc3a5828b0a72 0x141c005836d0722 0xec08481b30042 0x16c4002833703a2) (w 0xbb43ad80150b2a 0x3c00080fd088e 0xcfc23440058a6a 0x3e18082250542)) (q (w 0x4e14284b309d1 0x52c02880590015 0x14bc09340218876 0x1644005864913ca) (w 0xa8432a843b0296 0xe0201dc225067e 0x11ca028c03903fa 0xf8c0ac804d05b6)))))))) (q (q (q (q (q (q (q (w 0x19fc1338147023e 0x17e00081a5148a 0x1c0a007c1b3001d 0x19fc01d805f07a2) (w 0xb4c005403b867e 0xec0c7806d8c92 0xa8419f86550056 0xee33f82250002)) (q (w 0x25dc240852f00d9 0x1d3c06182790272 0x19fc112842b0076 0x143a380150f66) (w 0xd5c02f403b8eb6 0x100423683f880bf 0x100c207891480db 0x1b14028806d0032))) (q (q (w 0x26f431486fb0d8e 0x27c34b882d13a6 0x1b343818017039a 0x84c12987250d46) (w 0x9c253886b07a2 0x6621583210512 0x41c0a78073007d 0x2c2c880e9012a)) (q (w 0x104c33680d307f6 0xe2c205864905f6 0xd5c02f83eb031e 0x111c00c8a45034a) (w 0x1d2c3a3867f0002 0x1d941fe876e8033 0x75435b86b90d42 0x9841b780e10372)))) (q (q (q (w 0x1d2c19080190e9e 0x407e84470076 0x1d6c00a87b3000a 0x4e43a740198e8e) (w 0x8c201dc0fb001e 0x3e40ed850d0056 0x6cc009818f0c92 0xb201fc0010602)) (q (w 0x75c07083f30392 0x1d2c01f874f0272 0x1d6c3a380190076 0x19fc00080150f66) (w 0x16540254019800a 0x643ad80150e8e 0x102c0218062805b 0x89c19583b70632))) (q (q (w 0x89418081b30542 0xee000867f0042 0x14e40e8813900d1 0xec3a7875b0e8e) (w 0x1ecc0168019000a 0xadc17b403b802a 0xc64218844f00c6 0x13a427288150816)) (q (w 0x176c0f484970336 0x18bc319871f05c6 0x14e40e785b70d36 0x1d6c3a3874b064a) (w 0x19fc18081b30026 0x543d980010032 0xb6002802d0076 0x1d6c3a783050e8d))))) (q (q (q (q (w 0x543d9803b005a 0x24bc2aa40198032 0x1c00c402d85da 0x41768128800f) (w 0x4ac064844a8077 0xf8440a81d70076 0x48418081b3044e 0x4176828d000e)) (q (w 0x1922003c019000a 0x164401b85c30d0a 0x19fc14f8111044a 0x115424b82128077) (w 0x193c288802b0392 0xdc2c8838b07da 0x213c2978649125e 0x1d2c13c85b70856))) (q (q (w 0x1d3c3d9867f0eb6 0x54003803b0e82 0xfe00280190002 0xe541f9892f006d) (w 0x1d2a021c00103ae 0xfc021875b0306 0x1ecc01d87410e9e 0x1c00c8005002a)) (q (w 0x13cc07580608077 0x107c3ec82270656 0xa7c088827d044a 0x64002867f0002) (w 0x8ca01fc03b000e 0xfc3ad874b03a2 0x263a01fc03b002a 0x14e40e082110e4a)))) (q (q (q (w 0x56c307404383a2 0x4bc3af80e305c6 0xf4418586b90cf6 0x164421e8043026a) (w 0xa7c088827d044a 0x1d6c0e882330e96 0x197c3a78275007e 0xec00a82a90f66)) (q (w 0x19fc00c82c7000e 0x1d0a002c447000a 0x16a404c400780ee 0x91c14a8104802b) (w 0xe4c1e683cf0446 0x394322840b0c86 0x2c0698015016e 0x86c32480010316))) (q (q (w 0x12e42a3801d0bbe 0x6600281010996 0x100435686a500a1 0x144400183e50bea) (w 0x72400b81cd013e 0xa24107825b055e 0x7ac0014017863e 0x18dc358870f0bea)) (q (w 0x6f4105810c8007 0x261c2a7861d0d46 0x234c17f84dd00ae 0x100401c80030e5e) (w 0x27c054845307ca 0x147414482ab0136 0x41a001c31f0b7a 0x2c01781950126)))))) (q (q (q (q (q (w 0x4343368401043a 0x144428a83e5089a 0x5c2b980030392 0x5841fb86950d96) (w 0xad404b817f083e 0x16f4033846d0eae 0x10ac28e80190e96 0x1c3a3876d0512)) (q (w 0x185c04e86870972 0x3f422380910202 0x192403b801d0002 0x14d4001c0050a8e) (w 0x110c3b68074800f 0x102a00bc005000e 0xaf4015864f0cda 0xbdc1fd84631376))) (q (q (w 0x7a406a854f0a36 0x10ac0b184d513fa 0x1d2c1b78279031a 0xd343a3874f0e86) (w 0xbc4003867f002e 0x1dc00e80010006 0x141b185470c92 0x24bc01b859a8007)) (q (w 0x151c32480030b56 0x16400a4003800a 0x14b2003c0010872 0x102c17d8227038a) (w 0x178c4ca85e50996 0x560018005003a 0x1aac23180ed0259 0xaf4010839f0f12)))) (q (q (q (w 0xe7a00bc4390972 0x31c4f2401986b6 0xbe29f84128057 0x166c29189e50015) (w 0x7421d84b9123a 0x3d201bc0010192 0xd8421e86d30a8a 0xdc40a80c908aa)) (q (w 0xde000802f0cfe 0x840cf8329034d 0x97c06c8013050a 0xa8c015800a8027) (w 0x10ec25c83bf0b36 0x862d5801d0002 0x421c807b083d 0x106c12c86948057))) (q (q (w 0x1d2c04d85bd070a 0x400380190fa2 0x1425c87470006 0x121201dc743111e) (w 0x6d426c86af0936 0x27c2a883b90ed6 0x255c01c80350aea 0x8240ba86030836)) (q (w 0x1a2c34a87010396 0x16f40b080670cf2 0x18e421c80070e96 0x9cc0e88289088e) (w 0x223c00180050e86 0x14d401d88b7013a 0x223a003c0050e8e 0x19fc0028001002e))))) (q (q (q (q (w 0x9b400a4017800e 0x5ac0194015800a 0x6400a874f049a 0x18e400e8001083e) (w 0x9cc3a388b7088e 0x143a18007002e 0x5bc17140158006 0x574350867d01be)) (q (w 0x63435b86bb013e 0x9cc144837b049a 0x824043816e8033 0x1fe40b480df059e) (w 0x15c435086a90cfa 0x1d7c2bc86b70d76 0x641a7874b06de 0x178c2f4826d0e9e))) (q (q (w 0x1d5c1fd802f0eda 0x22dc0e88273002a 0x18e41448007002e 0x742238743004e) (w 0x1e3a38003000a 0x74000843905b9 0xbc3b64015800a 0x14d400a83fb006e)) (q (w 0x5600280010662 0x135c04d834b0835 0xf0427481d90e96 0x11f40d9818701b2) (w 0x1d0c00187470a6a 0x1400a80070962 0x19fc00940038002 0x400a80070006)))) (q (q (q (w 0xac4474001800a 0xe0028001003a 0x36430b853504bd 0x401088b70006) (w 0xc1a000c005003a 0x8f40d481990726 0x42fc4003824a 0x1d542518674800b)) (q (w 0xfd40f340078002 0xd041ae80028027 0xa041c980528007 0x7ac0e68200802b) (w 0x6602a864c802f 0xda432182db0505 0xd5c0d683010632 0x860d6830109d2))) (q (q (w 0x102a015c0b90779 0xac1fd83650826 0x2c2858503123a 0x89414c80c50586) (w 0x30430881a70cfe 0xeec102400b8326 0x1f4443810f0812 0x105c1f884fd09d2)) (q (w 0x86a015c0010442 0xd642f3403388fa 0xde23e801d06e2 0xcac11382850815) (w 0x97c33f801d0077 0x10e00e8372807f 0x12e1b8834f051d 0x14620e85770829))))))) (q (q (q (q (w 0xbe12f80db005d 0x54c026801b07ad 0x6b41ae8041024a 0x1a4c233833f0006) (w 0x43aa80050b9e 0x1d1c14485b10a6a 0x61445340038e86 0x6e25487fb0c5e)) (q (w 0x20c35086a90052 0xe14349807108ce 0x11ec001874b0642 0x16c400087550b26) (w 0xe3a187470512 0x912020c0010c4d 0x54059821f03b6 0x91200ac33f009e))) (q (q (w 0x24059811d0032 0xd9420582230b9a 0x63c0d68041002a 0x143498467067e) (w 0x16c429a80010eaa 0xc3a187470512 0xa424e801a8007 0x119c04186a10d52)) (q (w 0xc841c2869300e2 0x1d0c14480030e96 0x43aa85930e8e 0x40a001c75b0b62) (w 0x2617783530182 0x45c2a9879904d5 0x24b442687190226 0x14e4139837f06ea)))) (q (q (q (w 0xa441c28009095a 0x194c012874b064a 0x1d6c2c980030082 0x167429a80010eaa) (w 0xe9c01940038e8e 0x140018535006e 0x11f42d740158e62 0x11f40b887a28033)) (q (w 0x640008755002a 0x5600285350006 0x8240ba80350369 0x1aa431986911326) (w 0x2c434a869b03d6 0x16f413981d10f02 0xb2428e874b070a 0x5445b840b0bca))) (w 0x1d0c3f18289066a 0xcc01b80430032 0x14d4001801d08fa 0xe3a380050002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,213),(1,1491071),(2,97),(3,68725986787373),(4,106115020038172),(5,56523997497062397844389916),(6,2804112281281264459785),(7,74356059191769397545664556),(8,1878069769794920493),(9,626468692092643099106723528749),(11,1333095729828593699),(12,139101174407264),(14,2072827),(15,828750302635278469),(16,66498041359755862862037020),(17,911156511682264092116403847192),(18,12147957804),(19,974901),(21,348491018770081887727920480445753266118685),(22,9076667383459068715140),(23,1139539910555844704),(24,58035154519358763006648368),(25,139101173710892),(27,139101173710876),(29,77380476935370793227894880),(30,619044376476757768278719815858),(31,1139522868662485088),(32,152),(33,140754468577376),(35,49848240565018580112596429178392518672),(37,1153060605377904668),(40,1153060605378601056),(45,1328631166756798510),(46,12886147125),(52,309517653216799120414323539996),(53,29015916919841163728584713),(55,29017208250474767954706456),(60,162731278049305),(63,1878069769794977845),(64,348485701310478643548305454339054253735964),(68,4612068860133533720605),(71,139101174423733),(72,139101173956652),(85,100617461899397),(89,89070710726684),(90,6752323570481449033864),(92,99515802738716),(95,84122639835164),(96,99516071190556),(97,8389140541),(111,11437373174605322534943),(113,1441187618913230865),(133,9076622342512979394708),(146,120409073868828),(148,58337460022481032121098284),(152,9076852044237326565503),(155,968380035307593881),(160,11363577191111229612061),(171,544759812911009250869135114268),(179,945881095376874730880709836831),(189,524942798459932365000150458397),(199,15906586668),(201,103916399665180),(205,1153050708364214368),(211,88520954478620),(215,824258248752439443),(216,95668317397088),(217,106113677860960),(223,75566940505900969257918627),(231,11363757363133870940205),(237,11074297900),(248,619036517499586974870478880796),(262,52174673550995853722001449922404261904),(272,122609975935072),(274,16845856894),(275,140753260494974),(277,14020088509750529450013),(279,1053944579064422445),(281,562982392571469860),(292,9445858996502446194784),(293,103916398542876),(295,945881095376874730880709836847),(297,563000534916046868),(299,4612068860133802172469),(303,141304223744096),(307,16846119038),(308,11806479192865353621549),(312,90673421238057828436123665),(318,105015911309438),(322,122610244370528),(326,106115691372670),(336,106115691405438),(347,16040452222),(351,846777897163571353),(357,1711436584051908637),(358,105015642808446),(364,106115691307134),(365,106115691053182),(367,6899911046516069023870),(369,162731278049318),(380,9224480044421651349615),(381,16040943742),(384,141300197212256),(386,6862751809149411450925),(390,6368991071057130144741433542836228),(394,1711436584387452957),(395,287234732325185825880521474060),(398,1387172460864380973),(401,1153043563149246575),(402,138550947848237),(405,9445859000900962992254),(406,9445859000902036996222),(407,9224480053219892379774),(425,106115557138460),(427,106115556016156),(430,121510732496924),(434,121509792972828),(435,9298023808194400591901),(440,139103052759068),(443,93091568020693064557502484),(444,12147064856),(447,1711436585662636077),(453,16845996158),(455,38083487868852574695440400),(462,563003285909708845),(467,98959066636313),(472,864796144299327633),(474,9445602261082954891292),(483,1950150457066651684),(490,99516675203221),(493,869295343664807994),(494,1062978717226090540),(499,101167352012950),(504,1153043564156158048),(524,24696946705),(536,114912723607648),(538,869297544701878316),(546,824256599753523363),(556,8670816494190054064172),(558,37782916774040687840886804),(562,32071499804066465014058038652104867868),(570,1391672765245423664),(574,141304224292960),(581,1441220604597878829),(597,35061136435335603819823124),(602,139103053766752),(609,139103926198368),(628,1153043565162791008),(630,9445732885816805687392),(638,1153043564357484640),(643,855785096552267908),(656,1441187618443599904),(666,1572991),(670,7010591510956648620164),(675,16980484140),(686,77379443800609073168253024),(732,869295895300423724),(775,38083487868852574225678352),(781,869297544769216676),(783,8670771446647633502252),(784,218255339962372),(787,1736856),(790,217706389553168),(792,22971287808256118655918084),(793,3481897),(799,129660319644891343849947155),(805,3481969),(809,106115422920857),(813,37783433390989184002916400),(827,202318528913453),(831,2023550),(840,3481901),(843,3547445),(852,3383611),(857,869295343665283204),(858,4612172439626294001684),(864,3547457),(873,12148056210),(887,8191345281055680061594),(936,1657456068538499120),(943,1441187619047645229),(966,38387896309803697845026864),(972,3383679),(973,3121521),(977,1753173),(987,10921796579616537034760),(991,846777897163366547),(996,2535603292888877971567018068181004),(997,7932928714643804045465),(1009,14228553845),(1010,9076667381809868628118),(1022,1720444882952634419),(1026,14020097521899197530172),(1039,11363577188362316185625),(1081,11363757331797655191572),(1087,106115691372688),(1091,9298154428528259072029),(1115,16980484314),(1138,1441187618913476655),(1141,869298094457921684),(1144,869298094457921700),(1166,1126035161471164563),(1170,4612235521358970716205),(1175,12282388612),(1227,1441220604597878837),(1257,218256615186450),(1277,824258248618221716),(1309,139103993102500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbec16d84310815 0xc041ab8080802b 0x11d40e7401b8366 0x108c00d853904e6) (w 0x153c15b82a105b6 0xd74196832b09da 0x19fc3a38267050a 0xc0400087550b26)) (q (w 0x1040d987430006 0x54276401b800a 0xc0433f832d0656 0x8200ac003000a) (w 0x14001867f001e 0x18fc0b284aa801f 0x188421b80a101ba 0x103400680490c7a))) (q (q (w 0xd401c819b0816 0x82411c81e903da 0x18cc34882e3002e 0x9cc0e7869d0d36) (w 0x3c29c833703a2 0xc0400087550b26 0x1d0c1448003000a 0x3600d80410e8e)) (q (w 0x92416c81bf03f1 0x102c17d819b044e 0x6c00683650716 0x14180867f0002) (w 0x94c3a5400d8006 0x99c142832b0542 0xc00283010cfe 0x43aa80ad095a)))) (q (q (q (w 0x3e3ad8743001a 0x13a400bc3f1110d 0x3c23587570442 0x1d6c02081b3001a) (w 0x1418080010eaa 0xac3d1400d8006 0x19fc133891d0da6 0x940d982ef0602)) (q (w 0x1d5400480050006 0x3e00680410002 0x10c42b382db0645 0x54276838b0846) (w 0x5600180050602 0x1d5400dc2210f45 0x8600280030002 0x3c01080170029))) (q (q (w 0x16dc2ed87210c96 0xc9429c8273095a 0x940d980090e96 0xc0400680410ca6) (w 0x1d6c2c980050006 0x55a004c0010eaa 0x37c011400d8496 0x1a8c3818269078a)) (q (w 0x14e413a80110d72 0x1bbc21f8757001a 0xa2412b874b024a 0x1d6c06187470e86) (w 0x243a784770e62 0xc14280010eaa 0x1d2a006c00506ba 0x9d4005c00b0062))))) (q (q (q (q (w 0x164c00683790a72 0x1cc43ad80050006 0x1d54004874f08ee 0x2243a1400d8002) (w 0x15941b682f8801f 0x1c84360864b0916 0x14e413a82cb0e4a 0x34256800f06f2)) (q (w 0x19fc3a38267050a 0x1d3c000875508ee 0x1d6c00280030012 0xc0c783dc801b) (w 0x14e40e88068802b 0x1d2c0068015002f 0x43aa874304ae 0x243a7875b0e8e))) (q (q (w 0x8612581f0802b 0x542058365002e 0x1d0c12b874b044a 0x343ad80030e8e) (w 0x1d3c23b8731034e 0x1400087550012 0x1cc42c9800a801b 0xde413a875b0a72)) (q (w 0x43aa8477001a 0x1400180090e9e 0x153c00d832e8017 0x894245856506da) (w 0x1b0413a85390cfe 0xb2c390864b0e4a 0x11dc3a3800f06f2 0x43aa800b095a)))) (q (q (q (w 0x1400180090e9e 0x3c1bc83050eb6 0x243a784770016 0x43aa875b0b26) (w 0xa142ae40098e8e 0x189c45b83b1034e 0xdc02585e3007e 0x10c00e800106e2)) (q (w 0x14004800304be 0x1741d380908017 0x2c00480030e62 0x11d418e400d8e86) (w 0x1d0c150874b04e6 0x14bc19580010fc6 0x108c2a785e30a8e 0xcb415b81b109da))) (q (q (w 0xa14006801d0cfe 0xc004825f096a 0x11d40a0400f800a 0x108c007874f04ea) (w 0x153c15b81b109da 0x178c196852f0a8e 0x43aa84b5050a 0x2412f801d0cfe)) (q (w 0x1d0c00580050006 0x102a005c00d0e8e 0x10c005800d805e 0x14004800304be) (w 0x10cc0d884ec8017 0xcac19683b1056e 0x7433f84b5050a 0x1cc4006825f0086)))))) (q (q (q (q (q (w 0x2c00c805108ee 0xc004825f0086 0xe00080050eaa 0x23aa004c12907b1) (w 0xb7c1b3400b8116 0xbac14b80e70f7e 0xe441a1803c801b 0x16ac000829f026e)) (q (w 0x7c009400f803a 0x4e00080ef07ce 0x27ec08580e70da5 0xbac15f85ab0576) (w 0xbb40044015852e 0x2600183570366 0x6cc1768465021d 0x187c3e58130802f))) (q (q (w 0x2cc49781f503b6 0x241cc8017017e 0x16ac1ab83b50602 0x7a004c00305da) (w 0x16ac01687a301de 0x6cc17680010eaa 0x4544e940178006 0x59c17e88730c5a)) (q (w 0x1aa43cc8697049e 0x19411587190e4a 0x5c1b6887f051a 0xc8400480ad095a) (w 0x10d43a5828b0b6e 0x1f8c00187550082 0x1d6c3a180270002 0x11642054009800a)))) (q (q (q (w 0x84125835d06ca 0x14c402d4019844a 0x1bc01187b70ad6 0x643a588e500d6) (w 0x43aa8477058e 0x9e406183c50302 0xffc10340198006 0xe3c12a82510ad6)) (q (w 0x2b425680e304a6 0xf144cb815f0032 0x1fc35c867b0e06 0x1d3c02e80c304f2) (w 0xb1c00280090a6a 0x1d0c00180010eaa 0x128c1ce40098eb6 0x243ad80010eaa))) (q (q (w 0x18cc03c40198e86 0x1d54398881f0d36 0x6e19b81d10002 0x1d0c3ad8009002e) (w 0x59c31840178032 0x154c05786a90f32 0x1ad43e48719084a 0x9cc40289250f1a)) (q (w 0x1942d8828b0a72 0xe4443f828d0e96 0x1f8c3aa801706da 0xc0e880270002) (w 0x1d0c3ad8009066e 0x117423583da802f 0x5c05684ad0a72 0x74400087550036))))) (q (q (q (q (w 0x1d6c3a180090006 0x10640af860e802f 0x1c0c290875f05c6 0x8cc00886b90cf6) (w 0x5c29a874f0a72 0xb1c3ad800903a2 0x1d0c00180010eaa 0xbec12487a28013)) (q (w 0x14d412f85e30986 0x1d542a380050066 0x46004801d0002 0xcb4276864b0ea1) (w 0x22dc18e82850d36 0x12c2f1874b0a5e 0x14d402e825f034e 0x743a1803706e2))) (q (q (w 0x4c3ab401784e6 0x6cc17684c308d6 0xe9c398847d0086 0x2400280170eaa) (w 0x442d580010fc6 0xe2402340138006 0x9c423d8045061a 0x178c29788b7062e)) (q (w 0x1a6c35486910026 0x5ec14583770d2a 0x7423e800f0e96 0x2b419a827303a2) (w 0xe9c39887550e86 0x16ac00087e3002e 0x4400480050006 0x10c13e803a801f)))) (q (q (q (w 0x3c29a825f02f6 0x740088005002e 0x16ac00087e30012 0x2e436940098006) (w 0x3e1a988f111d6 0x16e418a879b0ced 0x2414b82e9001e 0x1c1bc40118006)) (q (w 0x443a784770186 0x43aa875b0012 0x1f940058506800f 0xba42d58391067a) (w 0x186c0f280090006 0x2e004800305d2 0x8343fe84d709f9 0x10942a886a90f32))) (q (q (w 0x249432d87190846 0xf2429c8273100a 0xafc016806506da 0x10405586b30366) (w 0x1d542c985ab0b62 0x3c19d80070002 0xc14b82e90b72 0x2c3a5875b0012)) (q (w 0x1cc4055802c8017 0x16ac005828d08ee 0xc00480010eaa 0x2d41e387248017) (w 0x724369837f035e 0x69c0c989fb0e96 0x9cc3ad85930182 0xa5c15f800706f2))))))) (q (q (q (w 0x1d5423b873105d6 0x1e00180090002 0x341b3827d0a0d 0xbac05582bf000e) (w 0x14d423b873106f2 0xa5c00087550016 0x1112003c0030012 0x14f4170400b845e)) (q (w 0x2ac17582970b56 0x43aa84770e62 0xf52006c0030012 0x544fd8a3b0016) (w 0x1412f804307ea 0xafc1a4800d059a 0x1cc41bc82eb0156 0x1c047853508ee))) (w 0xc3aa8009052e 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h60 h64 h84 h100 h116 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R u36 Z1841 36) u52 52),Z3261⟩,⟨(R u71 Z369 71),Z1222,(R u37 Z2285 37),Z3515⟩,⟨Z573,Z1475,Z2485,Z3826⟩,⟨Z758,Z1564,(R u57 Z2928 57),Z758⟩⟩,⟨⟨(R u65 Z65 65),Z1056,(R u101 Z1941 101),Z3322⟩,⟨Z450,(R u121 Z1276 121),Z2339,Z3572⟩,⟨Z631,Z1507,(R u37 Z2710 37),Z3877⟩,⟨Z794,Z1589,(R (R Z3024 u51 51) u60 60),Z794⟩⟩,⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z1121,(R u121 Z2106 121),Z3384⟩,⟨Z478,(R Z1338 u122 122),Z2367,Z3619⟩,⟨Z675,Z1529,(R u114 Z2786 114),Z4019⟩,⟨(R u65 Z849 65),(R Z1630 u64 64),(R u121 Z3136 121),(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1172 71),(R Z2218 u108 108),Z3445⟩,⟨(R Z515 u3 3),Z1390,Z2401,Z3713⟩,⟨(R u7 Z714 7),Z1545,(R u56 Z2875 56),(R u7 Z714 7)⟩,⟨(R u114 Z908 114),Z1657,Z3194,(R u114 Z908 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u20 Z996 20) u28 28) u52 52),(R u101 Z1901 101),Z3294⟩,⟨Z410,(R u57 Z1239 57),(R u101 Z2307 101),Z3525⟩,⟨(R Z595 u108 108),Z1495,(R u116 (R u114 Z2579 114) 116),Z3832⟩,⟨Z770,Z1569,(R u121 Z2938 121),Z770⟩⟩,⟨⟨(R u65 Z70 65),Z1067,(R u56 Z2025 56),Z3327⟩,⟨Z457,Z1288,Z2346,Z3589⟩,⟨Z641,Z1511,(R u101 Z2742 101),Z3881⟩,⟨Z798,Z1594,(R u121 (R u115 Z3039 115) 121),Z798⟩⟩,⟨⟨(R Z269 u5 5),Z1127,Z2142,Z3390⟩,⟨Z482,Z1359,Z2371,Z3645⟩,⟨Z680,Z1533,(R u114 Z2798 114),Z4050⟩,⟨Z864,Z1636,(R u121 Z3143 121),Z864⟩⟩,⟨⟨(R u7 Z336 7),Z1184,(R u44 Z2224 44),Z3469⟩,⟨Z523,Z1421,Z2414,Z3749⟩,⟨(R u7 Z722 7),Z1551,(R (R u56 Z2883 56) u64 64),(R u7 Z722 7)⟩,⟨Z917,(R u36 Z1727 36),(R Z3209 u122 122),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1032,(R u37 Z1913 37),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u65 Z424 65),(R u57 Z1248 57),(R u101 Z2320 101),Z3531⟩,⟨Z599,Z1499,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3854⟩,⟨Z777,Z1580,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z777⟩⟩,⟨⟨(R u36 Z154 36),Z1076,Z2052,Z3334⟩,⟨Z462,(R Z1312 u28 28),Z2351,Z3596⟩,⟨(R Z649 u69 69),Z1515,(R u56 Z2755 56),(R (R Z3957 u60 60) u124 124)⟩,⟨Z802,Z1600,(R u57 Z3106 57),Z802⟩⟩,⟨⟨Z291,(R u7 Z1146 7),(R (R Z2166 u108 108) u122 122),Z3408⟩,⟨Z486,(R Z1365 u28 28),Z2375,Z3658⟩,⟨Z700,Z1537,(R u56 Z2808 56),Z4077⟩,⟨(R u20 Z875 20),Z1645,Z3158,(R u20 Z875 20)⟩⟩,⟨⟨Z360,(R u20 Z1194 20),(R u44 (R u36 Z2232 36) 44),Z3479⟩,⟨Z535,(R (R Z1442 u84 84) u124 124),Z2427,Z3762⟩,⟨(R u71 Z736 71),Z1555,(R u57 Z2915 57),(R u71 Z736 71)⟩,⟨Z954,(R u114 Z1757 114),(R Z3232 u64 64),Z954⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1050,(R u101 Z1934 101),Z3317⟩,⟨Z436,(R u121 Z1268 121),Z2332,Z3566⟩,⟨(R Z621 u5 5),Z1503,(R u116 (R u115 Z2630 115) 116),Z3873⟩,⟨Z787,Z1584,Z2999,Z787⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1102,(R u121 Z2093 121),Z3372⟩,⟨Z472,Z1320,Z2361,Z3615⟩,⟨Z656,Z1519,(R u56 Z2768 56),Z4002⟩,⟨(R u1 Z814 1),Z1604,(R u57 Z3116 57),(R u1 Z814 1)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1163 71),Z2170,Z3427⟩,⟨Z499,Z1379,Z2385,Z3668⟩,⟨Z704,Z1541,(R u115 Z2850 115),(R (R Z4150 u60 60) u124 124)⟩,⟨Z895,Z1653,(R Z3182 u64 64),Z895⟩⟩,⟨⟨(R u71 Z365 71),(R u56 (R u20 Z1200 20) 56),(R u44 (R u36 Z2241 36) 44),Z3508⟩,⟨(R Z544 u67 67),Z1447,(R Z2459 u64 64),Z3820⟩,⟨(R u71 Z745 71),Z1559,(R u57 Z2919 57),(R u71 Z745 71)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R Z3236 u64 64),(R (R Z964 u67 67) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u20 Z993 20) u52 52),(R u37 Z1876 37),Z3262⟩,⟨(R u1 Z389 1),(R (R Z1231 u84 84) u120 120),(R u37 Z2291 37),Z3519⟩,⟨Z575,Z1476,(R Z2486 u108 108),Z3827⟩,⟨Z761,Z1565,(R u57 Z2929 57),Z761⟩⟩,⟨⟨(R u65 Z67 65),Z1058,Z2011,Z3323⟩,⟨Z452,(R u121 Z1277 121),Z2341,Z3574⟩,⟨Z632,Z1508,(R u37 Z2716 37),Z3878⟩,⟨Z795,Z1590,(R u121 (R u115 Z3036 115) 121),Z795⟩⟩,⟨⟨Z261,Z1123,(R u121 Z2109 121),Z3385⟩,⟨Z479,(R Z1339 u122 122),Z2368,Z3620⟩,⟨Z676,Z1530,Z2788,(R (R Z4031 u60 60) u124 124)⟩,⟨(R u65 Z851 65),(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),(R u65 Z851 65)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1175 71),(R Z2219 u108 108),Z3449⟩,⟨(R Z518 u3 3),Z1391,(R Z2404 u39 39),Z3715⟩,⟨(R u7 Z716 7),Z1546,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u7 Z716 7)⟩,⟨(R u114 Z909 114),Z1658,(R Z3205 u122 122),(R u114 Z909 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3300⟩,⟨(R u65 Z415 65),(R u57 Z1242 57),(R u101 Z2310 101),Z3527⟩,⟨(R Z596 u108 108),Z1496,(R u116 (R u114 Z2580 114) 116),Z3841⟩,⟨Z772,Z1571,(R u121 Z2940 121),Z772⟩⟩,⟨⟨(R u65 Z71 65),(R Z1070 u69 69),(R u56 (R u36 Z2028 36) 56),Z3328⟩,⟨Z458,(R Z1309 u28 28),Z2347,Z3591⟩,⟨Z644,Z1512,(R u101 Z2746 101),Z3882⟩,⟨Z799,Z1595,(R u121 (R u115 Z3040 115) 121),Z799⟩⟩,⟨⟨Z284,Z1128,Z2152,Z3397⟩,⟨Z483,(R Z1362 u28 28),Z2372,Z3652⟩,⟨Z681,Z1534,Z2799,(R (R Z4062 u60 60) u124 124)⟩,⟨(R u20 Z865 20),Z1637,(R u121 Z3144 121),(R u20 Z865 20)⟩⟩,⟨⟨(R u7 Z339 7),(R u20 Z1187 20),(R u44 (R u36 Z2225 36) 44),Z3470⟩,⟨Z525,Z1423,Z2415,Z3752⟩,⟨(R u7 Z723 7),Z1552,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u7 Z723 7)⟩,⟨(R u20 Z919 20),(R (R Z1737 u33 33) u50 50),(R Z3210 u122 122),(R u20 Z919 20)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1038,(R u37 Z1914 37),(R Z3313 u124 124)⟩,⟨(R u65 Z427 65),(R u57 Z1251 57),(R u101 Z2322 101),Z3534⟩,⟨Z602,Z1500,(R u116 (R u115 Z2625 115) 116),Z3861⟩,⟨Z778,Z1581,(R u57 Z2952 57),Z778⟩⟩,⟨⟨(R u20 Z155 20),Z1097,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3335⟩,⟨Z467,Z1313,Z2356,Z3610⟩,⟨(R Z651 u69 69),Z1516,(R u56 Z2757 56),Z3971⟩,⟨Z803,Z1601,(R u57 Z3110 57),Z803⟩⟩,⟨⟨Z293,(R u7 Z1148 7),(R (R Z2167 u108 108) u122 122),Z3412⟩,⟨Z487,(R Z1366 u28 28),Z2379,Z3663⟩,⟨Z701,Z1538,(R u56 Z2815 56),Z4133⟩,⟨(R u20 Z876 20),Z1648,(R Z3179 u64 64),(R u20 Z876 20)⟩⟩,⟨⟨(R u71 Z361 71),(R u56 (R u20 Z1195 20) 56),(R u44 (R u36 Z2234 36) 44),Z3500⟩,⟨Z538,(R (R Z1444 u84 84) u124 124),(R Z2430 u103 103),Z3763⟩,⟨(R u71 Z739 71),Z1556,(R u57 Z2916 57),(R u71 Z739 71)⟩,⟨(R u115 Z956 115),(R u114 Z1758 114),(R Z3233 u64 64),(R u115 Z956 115)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1051,(R u101 Z1935 101),Z3318⟩,⟨Z440,(R u121 Z1270 121),Z2333,Z3568⟩,⟨Z626,Z1504,(R u115 (R Z2646 u113 113) 115),Z3874⟩,⟨Z788,Z1585,(R u57 Z3011 57),Z788⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1105,(R u121 Z2096 121),Z3373⟩,⟨Z473,Z1331,Z2362,Z3616⟩,⟨Z657,Z1520,(R u56 Z2769 56),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u1 Z817 1),Z1606,(R u57 Z3117 57),(R u1 Z817 1)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1165 71),(R u44 Z2177 44),Z3433⟩,⟨Z503,Z1381,Z2388,Z3670⟩,⟨Z705,Z1542,(R (R Z2856 u103 103) u120 120),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u114 Z897 114),Z1654,Z3183,(R u114 Z897 114)⟩⟩,⟨⟨(R u71 Z366 71),(R u56 (R u20 Z1201 20) 56),Z2276,Z3509⟩,⟨(R Z545 u67 67),Z1469,(R Z2482 u108 108),Z3821⟩,⟨(R u71 Z746 71),Z1560,(R u57 Z2921 57),(R u71 Z746 71)⟩,⟨(R u20 Z971 20),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3258,(R u20 Z971 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3263⟩,⟨(R u1 Z392 1),(R (R Z1233 u84 84) u120 120),Z2299,Z3521⟩,⟨Z593,Z1487,(R Z2487 u108 108),Z3829⟩,⟨Z764,Z1566,(R u121 Z2935 121),Z764⟩⟩,⟨⟨(R u65 Z68 65),Z1060,(R u56 (R u36 Z2023 36) 56),Z3324⟩,⟨Z454,(R u121 Z1279 121),Z2343,Z3575⟩,⟨Z635,Z1509,(R u101 Z2736 101),Z3879⟩,⟨Z796,Z1591,(R u121 Z3037 121),Z796⟩⟩,⟨⟨Z264,Z1124,(R Z2112 u97 97),Z3386⟩,⟨Z480,(R Z1340 u122 122),Z2369,Z3641⟩,⟨Z677,Z1531,(R u114 Z2796 114),Z4034⟩,⟨(R u65 Z854 65),(R (R Z1632 u28 28) u64 64),(R u121 Z3138 121),(R u65 Z854 65)⟩⟩,⟨⟨Z334,Z1177,(R Z2220 u108 108),Z3452⟩,⟨Z520,Z1392,Z2409,Z3739⟩,⟨(R u7 Z719 7),Z1547,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u7 Z719 7)⟩,⟨(R u114 Z910 114),Z1712,(R Z3206 u122 122),(R u114 Z910 114)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1025,Z1905,Z3306⟩,⟨(R u65 Z418 65),(R u57 Z1244 57),(R u101 Z2311 101),Z3528⟩,⟨(R Z597 u108 108),Z1497,(R u116 (R u114 Z2583 114) 116),Z3852⟩,⟨Z774,Z1572,(R u121 Z2941 121),Z774⟩⟩,⟨⟨Z87,(R Z1072 u69 69),(R u56 (R u36 Z2030 36) 56),Z3330⟩,⟨Z459,(R Z1310 u28 28),Z2348,Z3593⟩,⟨(R Z646 u69 69),Z1513,(R Z2748 u113 113),Z3883⟩,⟨Z800,Z1597,(R u121 Z3041 121),Z800⟩⟩,⟨⟨Z287,(R u7 Z1139 7),Z2161,Z3401⟩,⟨Z484,(R Z1363 u28 28),Z2373,Z3653⟩,⟨Z697,Z1535,(R Z2803 u120 120),Z4063⟩,⟨(R u20 Z866 20),Z1639,(R u121 Z3149 121),(R u20 Z866 20)⟩⟩,⟨⟨(R u7 Z342 7),(R u56 Z1191 56),(R u44 (R u36 Z2228 36) 44),Z3472⟩,⟨Z526,Z1426,Z2418,Z3754⟩,⟨(R u7 Z725 7),Z1553,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u7 Z725 7)⟩,⟨(R u20 Z922 20),(R u114 Z1755 114),Z3211,(R u20 Z922 20)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1046 u5 5),(R u101 Z1932 101),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),Z2325,Z3563⟩,⟨Z605,Z1501,(R u116 (R u115 Z2626 115) 116),Z3866⟩,⟨Z780,Z1582,(R u57 Z2953 57),Z780⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1098,(R u57 Z2067 57),Z3337⟩,⟨Z469,(R Z1314 u28 28),Z2358,Z3613⟩,⟨Z652,Z1517,Z2762,(R (R Z3977 u60 60) u124 124)⟩,⟨Z804,Z1602,(R u57 Z3111 57),Z804⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1149 7),(R Z2168 u122 122),Z3424⟩,⟨Z493,Z1372,Z2380,Z3665⟩,⟨Z702,Z1539,(R (R Z2832 u39 39) u51 51),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u20 Z878 20),Z1650,(R Z3180 u64 64),(R u20 Z878 20)⟩⟩,⟨⟨(R u71 Z363 71),(R u56 Z1197 56),(R u44 Z2236 44),Z3505⟩,⟨(R Z540 u67 67),(R (R Z1445 u84 84) u124 124),(R Z2432 u103 103),Z3773⟩,⟨(R u71 Z740 71),Z1557,(R u57 Z2917 57),(R u71 Z740 71)⟩,⟨(R u115 Z958 115),(R (R Z1760 u97 97) u100 100),(R Z3234 u64 64),(R u115 Z958 115)⟩⟩⟩,⟨⟨⟨Z61,Z1053,(R u101 Z1936 101),Z3319⟩,⟨Z443,(R u121 Z1271 121),Z2335,Z3569⟩,⟨Z628,Z1505,Z2700,Z3875⟩,⟨Z790,Z1586,(R u57 Z3012 57),Z790⟩⟩,⟨⟨Z178,Z1112,(R u121 Z2100 121),Z3375⟩,⟨Z476,(R Z1336 u122 122),Z2365,Z3617⟩,⟨Z670,Z1527,Z2773,Z4015⟩,⟨Z833,(R (R Z1628 u28 28) u64 64),(R u57 Z3118 57),Z833⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1167 71),Z2209,Z3434⟩,⟨Z505,Z1388,Z2392,Z3708⟩,⟨(R u7 Z707 7),Z1543,(R u56 Z2862 56),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u114 Z899 114),Z1655,(R Z3184 u64 64),(R u114 Z899 114)⟩⟩,⟨⟨(R u71 Z367 71),(R u56 Z1202 56),(R u37 Z2278 37),Z3510⟩,⟨Z546,Z1470,(R Z2483 u108 108),Z3823⟩,⟨(R u71 Z748 71),Z1562,(R u57 Z2922 57),(R u71 Z748 71)⟩,⟨(R u20 Z973 20),(R u44 (R u36 Z1833 36) 44),Z3259,(R u20 Z973 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u20 Z995 20) u28 28) u52 52),(R u101 Z1892 101),Z3293⟩,⟨(R u1 Z398 1),Z1235,(R u101 Z2304 101),Z3524⟩,⟨(R Z594 u108 108),Z1494,(R (R (R Z2511 u33 33) u50 50) u51 51),Z3830⟩,⟨Z768,Z1568,(R u121 Z2937 121),Z768⟩⟩,⟨⟨(R u65 Z69 65),Z1064,(R u36 Z2024 36),Z3325⟩,⟨Z456,(R u121 Z1280 121),Z2345,Z3579⟩,⟨Z637,Z1510,(R u101 Z2740 101),Z3880⟩,⟨Z797,Z1592,(R u121 Z3038 121),Z797⟩⟩,⟨⟨Z267,Z1126,Z2117,Z3388⟩,⟨Z481,Z1341,Z2370,Z3644⟩,⟨Z678,Z1532,(R u114 Z2797 114),(R (R Z4047 u60 60) u124 124)⟩,⟨(R Z859 u113 113),Z1633,(R u121 Z3142 121),(R Z859 u113 113)⟩⟩,⟨⟨(R u7 Z335 7),Z1182,(R Z2221 u108 108),Z3460⟩,⟨Z522,Z1393,Z2411,Z3746⟩,⟨(R u7 Z720 7),Z1550,(R u56 (R Z2882 u52 52) 56),(R u7 Z720 7)⟩,⟨(R Z911 u84 84),(R u36 Z1723 36),(R Z3207 u122 122),(R Z911 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1028,(R u37 Z1911 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u65 Z422 65),(R u57 Z1245 57),(R u101 Z2317 101),Z3530⟩,⟨(R Z598 u108 108),Z1498,(R u114 Z2586 114),Z3853⟩,⟨Z775,Z1579,(R u121 Z2944 121),Z775⟩⟩,⟨⟨Z141,(R Z1073 u69 69),(R u56 Z2031 56),Z3333⟩,⟨Z460,(R Z1311 u28 28),Z2349,Z3595⟩,⟨(R Z647 u69 69),Z1514,Z2753,Z3886⟩,⟨Z801,Z1598,Z3105,Z801⟩⟩,⟨⟨Z290,(R u7 Z1145 7),(R (R Z2164 u108 108) u122 122),Z3405⟩,⟨Z485,(R Z1364 u28 28),Z2374,Z3654⟩,⟨Z699,Z1536,Z2806,(R (R Z4076 u60 60) u124 124)⟩,⟨Z869,Z1642,(R u121 Z3150 121),Z869⟩⟩,⟨⟨(R u7 Z343 7),(R u20 Z1193 20),(R u44 Z2230 44),Z3475⟩,⟨Z529,Z1432,Z2420,Z3756⟩,⟨Z728,Z1554,(R u57 Z2914 57),Z728⟩,⟨(R (R Z943 u3 3) u51 51),Z1756,Z3229,(R (R Z943 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1049 u5 5),(R u101 Z1933 101),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u65 Z431 65),(R u121 Z1265 121),Z2329,Z3564⟩,⟨Z609,Z1502,(R u116 (R u115 Z2627 115) 116),Z3868⟩,⟨Z785,Z1583,(R u57 Z2956 57),Z785⟩⟩,⟨⟨(R u20 Z158 20),Z1100,(R u57 Z2074 57),Z3339⟩,⟨Z470,Z1315,Z2359,Z3614⟩,⟨Z653,Z1518,(R u56 Z2767 56),Z4000⟩,⟨Z811,Z1603,(R u57 Z3112 57),Z811⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1158 71),(R (R Z2169 u108 108) u122 122),Z3425⟩,⟨Z496,Z1373,Z2382,Z3666⟩,⟨Z703,Z1540,(R u115 Z2843 115),(R (R Z4144 u60 60) u124 124)⟩,⟨Z881,Z1651,(R Z3181 u64 64),Z881⟩⟩,⟨⟨(R u71 Z364 71),(R u20 Z1199 20),(R u44 (R u36 Z2238 36) 44),Z3506⟩,⟨(R Z541 u67 67),(R (R Z1446 u84 84) u124 124),Z2435,Z3774⟩,⟨(R u71 Z742 71),Z1558,(R u57 Z2918 57),(R u71 Z742 71)⟩,⟨(R u115 Z961 115),Z1765,(R Z3235 u64 64),(R u115 Z961 115)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1054,(R u101 Z1938 101),Z3321⟩,⟨Z446,(R u121 Z1274 121),Z2336,Z3570⟩,⟨Z629,Z1506,(R u37 Z2703 37),Z3876⟩,⟨Z791,Z1588,(R u57 Z3015 57),Z791⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z1114,(R u121 Z2102 121),Z3382⟩,⟨Z477,(R Z1337 u122 122),Z2366,Z3618⟩,⟨Z673,Z1528,(R u114 Z2784 114),Z4017⟩,⟨(R u65 Z843 65),(R (R Z1629 u28 28) u64 64),(R u121 Z3132 121),(R u65 Z843 65)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1169 71),(R Z2217 u108 108),Z3437⟩,⟨Z512,Z1389,Z2394,Z3710⟩,⟨(R u7 Z713 7),Z1544,(R u56 Z2863 56),(R u7 Z713 7)⟩,⟨Z907,Z1656,Z3188,Z907⟩⟩,⟨⟨(R u71 Z368 71),Z1210,(R u37 Z2281 37),Z3512⟩,⟨(R Z567 u28 28),Z1473,(R Z2484 u108 108),Z3825⟩,⟨(R u71 Z749 71),Z1563,(R u57 Z2925 57),(R u71 Z749 71)⟩,⟨(R (R u20 Z991 20) u28 28),(R u44 (R u36 Z1836 36) 44),Z3260,(R (R u20 Z991 20) u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
