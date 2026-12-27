import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 3539325) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 35737416622121) (lf 122610110881991) (lf 132507192090799)) (node (node (lf 1269911) (lf 15435874344) (lf 1269911) (lf 1269911)) (lf 33539064438813) (lf 68725987057693) (lf 8389615707)) (node (node (lf 121508719730843) (lf 14227767375) (lf 121508719730843) (lf 121508719730843)) (lf 55531042054213) (lf 1013431976714698912) (lf 3195149)) (node (lf 24741763391493) (lf 14832738445) (lf 136905372803301) (lf 3260747))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1080969475564880044) (lf 53332287332377) (lf 111225344864161882050265136)) (node (node (lf 14295474325) (lf 138550008840236) (lf 14295474325) (lf 14295474325)) (lf 16980123837) (lf 139103322218653) (lf 139105067049149)) (node (node (lf 10805829783) (lf 17047347326) (lf 10805829783) (lf 10805829783)) (lf 56630687899719) (lf 107598382910851810972958756) (lf 3522841)) (node (lf 89462576903014139050622984) (lf 53331750363153) (lf 16040943787) (lf 3490135))) (node (node (node (lf 112161729937549) (lf 131951596797976) (lf 112161729937549) (lf 112161729937549)) (lf 104465954029718) (lf 136903762026697) (lf 1007733)) (node (node (lf 84628054252200188107210772) (lf 12885450816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953575599) (lf 105785658228184424664121374) (lf 140204511707358)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 128107668906183) (lf 1062977070777794724) (lf 3457321)) (node (lf 26941055131661) (lf 5839167571) (lf 139104396091627) (lf 3457381))) (node (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 16846135515) (lf 16779067602)) (node (node (lf 10671595675) (lf 15301640259) (lf 10671595675) (lf 10671595675)) (lf 96716463925156082222497824) (lf 6510338129) (lf 3187075)) (node (node (lf 123708011454621) (lf 138554572243056) (lf 123708011454621) (lf 123708011454621)) (lf 1925327) (lf 62129454243941) (lf 3473729)) (node (lf 1433647) (lf 102762974726248130400518164) (lf 9298240007368015970476) (lf 3441009)))) (node (node (node (node (lf 4630683653) (lf 10469212167) (lf 4630683653) (lf 4630683653)) (lf 62126769446957) (lf 999917878962176150) (lf 140203773485287)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (lf 68723839311917) (lf 68725718491165) (lf 17114833147)) (node (node (lf 8117414157133615939724) (lf 15034081376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 46734412128261) (lf 6913040483) (lf 3244303)) (node (lf 15369347237) (lf 663631) (lf 1080992019110461640) (lf 3211601))) (node (node (node (lf 13423018121) (lf 94568200896536) (lf 13423018121) (lf 13423018121)) (lf 12685090981) (lf 119311441764553) (lf 132507192074449)) (node (node (lf 1253527) (lf 109963645616186) (lf 1253527) (lf 1253527)) (lf 16980091053) (lf 139103053652125) (lf 139104999932092)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 126457663258823) (lf 130307766132963) (lf 3391773)) (node (lf 89464347826477860678582280) (lf 132505178579145) (lf 62129722712109) (lf 3211615))) (node (node (node (lf 647185) (lf 10469310492) (lf 647185) (lf 647185)) (lf 12752044182) (lf 123709622395033) (lf 974947)) (node (node (lf 119307817394327) (lf 116561118134336) (lf 119307817394327) (lf 119307817394327)) (lf 140200686117023) (lf 123710025195679) (lf 1148555359906676926)) (node (node (lf 35736342700049) (lf 138553498501216) (lf 35736342700049) (lf 35736342700049)) (lf 7969930299079227113608) (lf 108203214755541699262988326) (lf 3391789)) (node (lf 90673421238059478307651596) (lf 14698586323) (lf 139104127639725) (lf 3408231))) (node (node (node (lf 5435957257) (lf 139648446742556) (lf 5435957257) (lf 5435957257)) (lf 94905178124558541550665770) (lf 14967070875) (lf 8523800679)) (node (node (lf 120409073885339) (lf 17046683715) (lf 120409073885339) (lf 120409073885339)) (lf 869299194305118384) (lf 106389051217826615441096736) (lf 3285391)) (node (node (lf 123708011454609) (lf 139654889193596) (lf 123708011454609) (lf 123708011454609)) (lf 7315529805) (lf 62129454243881) (lf 3178821)) (node (lf 91277957943850287122169894) (lf 990910679573217428) (lf 69826572574827) (lf 3391859)))) (node (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 1777753) (lf 8855513644349823500462)) (node (node (lf 46731190509573) (lf 13892943916) (lf 46731190509573) (lf 46731190509573)) (lf 139101174472891) (lf 139103053766869) (lf 17114816747)) (node (node (lf 2214846487) (lf 15436734566) (lf 2214846487) (lf 2214846487)) (lf 117111747322053) (lf 6913024035) (lf 3211543)) (node (lf 56628003282983) (lf 1712335) (lf 7315742763) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 109961363914776) (lf 42334217805837) (lf 42334217805837)) (lf 103366442385556) (lf 136904298930391) (lf 132507057660081)) (node (node (lf 1761431) (lf 117660227125306) (lf 1761431) (lf 1761431)) (lf 1564735) (lf 1826911) (lf 8523735135)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 40136939708425) (lf 125909316706469) (lf 3473695)) (node (lf 58827831877675) (lf 132506252353737) (lf 68727060930661) (lf 3375457))) (node (node (node (lf 9961593105864873607174) (lf 10469531676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1581241) (lf 9150562459341049888920) (lf 1007667)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9371810785588751483038) (lf 140202699612375) (lf 8523751521)) (node (node (lf 123705863954589) (lf 16644866148) (lf 123705863954589) (lf 123705863954589)) (lf 647245) (lf 131407277777063) (lf 3326257)) (node (lf 130303739125925) (lf 1794259) (lf 139104396091597) (lf 3359083))) (node (node (node (lf 14026940553) (lf 548904) (lf 14026940553) (lf 14026940553)) (lf 1126004373065261226) (lf 1810525) (lf 16712007896)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 869298094524989600) (lf 123710025179345) (lf 3391749)) (node (lf 8265006124671624741008) (lf 100344827939109294114897932) (lf 57731139051561) (lf 3408201)) (node (lf 11745452199) (lf 1761367) (lf 69826438324327) (lf 3187075)))) (node (node (node (node (lf 40134925950981) (lf 15301640199) (lf 40134925950981) (lf 40134925950981)) (lf 132504104607917) (lf 53332287348809) (lf 62129856946257)) (node (node (lf 1745045) (lf 125355869110316) (lf 1745045) (lf 1745045)) (lf 139100906021037) (lf 139103322218709) (lf 16846119099)) (node (node (lf 6375596055) (lf 2031823) (lf 6375596055) (lf 6375596055)) (lf 116561924391109) (lf 128658297356515) (lf 3408153)) (node (lf 22542605918217) (lf 1712209) (lf 16846266603) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 12617810068) (lf 136903762043033) (lf 1085498367919390896)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 12953575611) (lf 69825364451415) (lf 140204578824415)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (lf 99135754527527676485861384) (lf 1062977070778040516) (lf 3227943)) (node (lf 102266259734699) (lf 8855446076609906966728) (lf 68726792429613) (lf 3539297))) (node (node (node (lf 1433759) (lf 116558702215196) (lf 1433759) (lf 1433759)) (lf 16711688377) (lf 6376104027) (lf 111830139851395718072385586)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 4362592305) (lf 9371954918371161129118) (lf 8389533761)) (node (node (lf 106113677893785) (lf 16644882534) (lf 106113677893785) (lf 106113677893785)) (lf 1695949) (lf 1044962122311188646) (lf 3350935)) (node (lf 103915460010125) (lf 102762089264516544363790356) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 7674638256168252833928) (lf 14227767336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548349) (lf 68725718605853) (lf 136904768684216)) (node (node (lf 85837127663781805736280084) (lf 131954818023496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 811075) (lf 123709890896033) (lf 3514795)) (node (lf 1351717) (lf 14832738501) (lf 128108608659657) (lf 3539273)) (node (lf 16040583343) (lf 103367511405016791359471638) (lf 110621361578709332299202606) (lf 3416479))))) (node (node (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 35737416605737) (lf 122610110881943) (lf 140203907735783)) (node (node (lf 1728663) (lf 16107044904) (lf 1728663) (lf 1728663)) (lf 68723570860077) (lf 68725718556749) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 14228774996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 46734143692805) (lf 1013431976446263456) (lf 3244301)) (node (lf 55528357437477) (lf 15906480269) (lf 132506789388489) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 17046683655) (lf 110511187435657) (lf 110511187435657)) (lf 1080961229026328720) (lf 48933972287513) (lf 132507192107241)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (lf 139101174472877) (lf 139103053717709) (lf 139104127525053)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 98531217785703672605851654) (lf 107598678058756990325784612) (lf 3244315)) (node (lf 89464347826477860678582308) (lf 62127843385361) (lf 9224444023324234498218) (lf 3539287))) (node (node (node (lf 112161730035853) (lf 16644243480) (lf 112161730035853) (lf 112161730035853)) (lf 12752191654) (lf 119311307448473) (lf 958563)) (node (node (lf 84628054252196339615170568) (lf 109964048269376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953575583) (lf 105785658228184424395685918) (lf 140204511707326)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 128107668906181) (lf 1892455) (lf 3506473)) (node (lf 59926672416781) (lf 6107603027) (lf 132507057873069) (lf 3506533))) (node (node (node (lf 1140957193) (lf 131951865233436) (lf 1140957193) (lf 1140957193)) (lf 136902151184537) (lf 14832853147) (lf 8389566565)) (node (node (lf 120407194837147) (lf 16107044931) (lf 120407194837147) (lf 120407194837147)) (lf 106115691421881) (lf 53332689952801) (lf 3195139)) (node (node (lf 106113677861009) (lf 139654083887216) (lf 106113677861009) (lf 106113677861009)) (lf 1925339) (lf 57731273498697) (lf 3506497)) (node (lf 3288719403) (lf 121510599237829) (lf 9298226494919463764140) (lf 3457393)))) (node (node (node (node (lf 78582687194285503361908741) (lf 327687) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416572945) (lf 972895731106496662) (lf 131407411994799)) (node (node (lf 15944596496389) (lf 102266124582956) (lf 15944596496389) (lf 15944596496389)) (lf 68723839311901) (lf 123709890978005) (lf 16980599019)) (node (node (lf 8117414155484147122316) (lf 15301640271) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042021381) (lf 7181475939) (lf 3260687)) (node (lf 15302230181) (lf 647239) (lf 1117020816129425608) (lf 3342673))) (node (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (lf 12685090965) (lf 136903762043093) (lf 132507192074417)) (node (node (lf 10671562903) (lf 12482895930) (lf 10671562903) (lf 10671562903)) (lf 16980091037) (lf 8265136760400524181660) (lf 1139548160517701820)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 126458200178887) (lf 128108474425509) (lf 3440925)) (node (lf 89464347826477860678565896) (lf 132506252353741) (lf 68726792478821) (lf 3277151))) (node (node (node (lf 385031) (lf 94568469331996) (lf 385031) (lf 385031)) (lf 1515577) (lf 136904298930329) (lf 974931)) (node (node (lf 119307817394325) (lf 117660629778496) (lf 119307817394325) (lf 119307817394325)) (lf 17114325179) (lf 140202833862871) (lf 8523849841)) (node (node (lf 53330676293657) (lf 139653010145376) (lf 53330676293657) (lf 53330676293657)) (lf 8560226109437932765320) (lf 108203214782563847118569510) (lf 3440941)) (node (lf 90673421238057828838834188) (lf 1745107) (lf 139104396091621) (lf 3457383))) (node (node (node (lf 10805715085) (lf 11543085096) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550665754) (lf 14698569883) (lf 8523800663)) (node (node (lf 14698143899) (lf 13422420040) (lf 14698143899) (lf 14698143899)) (lf 869299194305118368) (lf 123710025212121) (lf 3293443)) (node (lf 7084274890716363292816) (lf 6241755205) (lf 57731273269289) (lf 3211591)) (node (lf 11879702695) (lf 972894631594852500) (lf 62129856929839) (lf 3424627)))) (node (node (node (node (lf 581639) (lf 1695751) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 53332287348821) (lf 9372026984762365821102)) (node (node (lf 1253525) (lf 116559775957036) (lf 1253525) (lf 1253525)) (lf 12685107373) (lf 121510733455517) (lf 17114816731)) (node (node (lf 2080595991) (lf 16107044943) (lf 2080595991) (lf 2080595991)) (lf 125907840344261) (lf 15504023779) (lf 3227927)) (node (lf 10847144907794593103878) (lf 1695943) (lf 109412288176133265261609002) (lf 3473749))) (node (node (node (lf 9887797112474236461060) (lf 10201194520) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12617973924) (lf 123709622509721) (lf 132506789224625)) (node (node (lf 14429708439) (lf 123157785346106) (lf 14429708439) (lf 14429708439)) (lf 35738356244527) (lf 53332690034775) (lf 8523735103)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 99135754527527676485877828) (lf 130307766132901) (lf 3277089)) (node (lf 32438747488291) (lf 123709085524113) (lf 62129722662989) (lf 3408225))) (node (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (lf 1515673) (lf 9150593986187843141784) (lf 811091)) (node (node (lf 7969822186296669536392) (lf 131954281152576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1581121) (lf 140202699612319) (lf 8523751489)) (node (node (lf 106113677910169) (lf 138553766936676) (lf 106113677910169) (lf 106113677910169)) (lf 745551) (lf 131407143526599) (lf 3309881)) (node (lf 130304812884139) (lf 1744981) (lf 139104396091565) (lf 3391851))) (node (node (node (lf 11879587985) (lf 13422362664) (lf 11879587985) (lf 11879587985)) (lf 1126004373065261210) (lf 53332555817045) (lf 16712007864)) (node (node (lf 18143888236557) (lf 123158724870216) (lf 18143888236557) (lf 18143888236557)) (lf 565315) (lf 123710025179297) (lf 3416479)) (node (lf 8265006124671490523280) (lf 14027432133) (lf 62129453998121) (lf 3424585)) (node (lf 16040452267) (lf 103367511432038939215151174) (lf 69826438324271) (lf 3219847)))) (node (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833297) (lf 53332287348761) (lf 7584211025)) (node (node (lf 10537345173) (lf 126455380754476) (lf 10537345173) (lf 10537345173)) (lf 139100906021021) (lf 123709890928797) (lf 2072701)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 125358017413317) (lf 1876069) (lf 3424537)) (node (lf 26940786663433) (lf 53331750395977) (lf 15906726059) (lf 3408215))) (node (node (node (lf 112711552868493) (lf 123155503644696) (lf 112711552868493) (lf 112711552868493)) (lf 12819308711) (lf 123709622493385) (lf 1085498367650955440)) (node (node (lf 31337759301653) (lf 16644522042) (lf 31337759301653) (lf 31337759301653)) (lf 106115691405487) (lf 52232909938719) (lf 140204578824383)) (node (node (lf 35736342749209) (lf 16644751446) (lf 35736342749209) (lf 35736342749209)) (lf 114912455614661) (lf 1062977070778040484) (lf 3375401)) (node (lf 128654538801323) (lf 8265082710607389065360) (lf 59930162339885) (lf 3375461))) (node (node (node (lf 1695903) (lf 117658213859356) (lf 1695903) (lf 1695903)) (lf 16711622809) (lf 104576584825608357357961242) (lf 2056419)) (node (node (lf 32437673631771) (lf 13422362691) (lf 32437673631771) (lf 32437673631771)) (lf 4362592289) (lf 9371950412022486253726) (lf 8389402689)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 1794253) (lf 1071984270166769830) (lf 3375425)) (node (lf 130304812884133) (lf 102762974726248130400632852) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 1237141) (lf 14362001448) (lf 1237141) (lf 1237141)) (lf 35738222026797) (lf 68725987057749) (lf 136904768684216)) (node (node (lf 85837127663781805736280076) (lf 16644636744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1613893) (lf 123709622460577) (lf 3547567)) (node (lf 24741763391523) (lf 15906480325) (lf 136905372803303) (lf 3162443)) (node (lf 1450033) (lf 103367511432038939215052822) (lf 110621361574202983892762670) (lf 3441021))))) (node (node (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (lf 26941055115281) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 1728667) (lf 2031656) (lf 1728667) (lf 1728667)) (lf 68723570860061) (lf 51132995575837) (lf 8523833403)) (node (node (lf 8117288054694580748428) (lf 14362001487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55530236715013) (lf 1013430876934635680) (lf 3162383)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 136904835899593) (lf 3457357))) (node (node (node (lf 10201727113) (lf 85772107743256) (lf 10201727113) (lf 10201727113)) (lf 1080969475564863632) (lf 53332287234073) (lf 132507192107217)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472861) (lf 121510330736797) (lf 139105000063196)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (lf 127008023060679) (lf 107598678076771388835266596) (lf 3277083)) (node (lf 89464347790445215167578120) (lf 101553310987325458780586000) (lf 1941613) (lf 3359067))) (node (node (node (lf 139271) (lf 138548666662936) (lf 139271) (lf 139271)) (lf 12752191638) (lf 136903762026649) (lf 958547)) (node (node (lf 84628054252200188107210760) (lf 12885549120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 17114341567) (lf 123710025195735) (lf 140204511576254)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 128106595131529) (lf 108203214782563847118798918) (lf 3522857)) (node (lf 59926403915789) (lf 6107619411) (lf 139104127639781) (lf 3539301))) (node (node (node (lf 5435957261) (lf 16644276252) (lf 5435957261) (lf 5435957261)) (lf 34638576115739) (lf 14967070931) (lf 8389566549)) (node (node (lf 12550643867) (lf 2031683) (lf 12550643867) (lf 12550643867)) (lf 106115691421873) (lf 6510338081) (lf 3227907)) (node (node (lf 123705863905425) (lf 16913465468) (lf 123705863905425) (lf 123705863905425)) (lf 128657491869900) (lf 57731273498665) (lf 3522881)) (node (lf 3288719399) (lf 121510599237781) (lf 1957999) (lf 3482023)))) (node (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (lf 68723570745373) (lf 139103322218715) (lf 16980599003)) (node (node (lf 8117414157133615890572) (lf 15302516836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 97926090784102505085681668) (lf 6778806307) (lf 3293455)) (node (lf 1368103) (lf 778319) (lf 1925227) (lf 3375445))) (node (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 12416491669) (lf 119311441764505) (lf 132507057856721)) (node (node (lf 14429659287) (lf 13893058618) (lf 14429659287) (lf 14429659287)) (lf 139100905906333) (lf 9298167940976811278492) (lf 139104060407996)) (node (node (lf 14966579351) (lf 16644735060) (lf 14966579351) (lf 14966579351)) (lf 1646665) (lf 130307497681093) (lf 3522845)) (node (lf 32438747504683) (lf 123709085556881) (lf 59930565189677) (lf 3318163))) (node (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (lf 35737953443865) (lf 136903761928345) (lf 1007715)) (node (node (lf 119307280490633) (lf 123158187999296) (lf 119307280490633) (lf 119307280490633)) (lf 17114325167) (lf 123710025162911) (lf 8523849825)) (node (node (lf 87046201075363972919787536) (lf 126459138850916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 8560262142083443769480) (lf 131407277777123) (lf 3522861)) (node (lf 90673421238059478307602444) (lf 14698602707) (lf 132507057823949) (lf 3506535))) (node (node (node (lf 10805715081) (lf 12482723880) (lf 10805715081) (lf 10805715081)) (lf 94905178124558541550600218) (lf 16846119067) (lf 7986798679)) (node (node (lf 14698373275) (lf 13893173320) (lf 14698373275) (lf 14698373275)) (lf 869299194305052832) (lf 123710025212113) (lf 3326211)) (node (lf 8264866511433774596240) (lf 5167947789) (lf 62129454227529) (lf 3227975)) (node (lf 12819243183) (lf 990909030104334484) (lf 69826572574823) (lf 3252619)))) (node (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 48934106603593) (lf 9372022478413690945710)) (node (node (lf 14295441557) (lf 117659287601196) (lf 14295441557) (lf 14295441557)) (lf 12685107357) (lf 139103053766813) (lf 17114816699)) (node (node (lf 4228112411) (lf 16107823216) (lf 4228112411) (lf 4228112411)) (lf 125908377215173) (lf 15772459235) (lf 3277079)) (node (lf 15503581351) (lf 1827023) (lf 16040960235) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 13892780056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12617973908) (lf 136903762043081) (lf 1085498367919587536)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 35738356244511) (lf 69825498701911) (lf 69826438225983)) (node (node (lf 18144022470681) (lf 125358687682646) (lf 18144022470681) (lf 18144022470681)) (lf 99135754527523827993837576) (lf 128108474179749) (lf 3359011)) (node (lf 58827831894059) (lf 132505178546321) (lf 62129722662957) (lf 3440993))) (node (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 2039993) (lf 9150593986187708924056) (lf 811059)) (node (node (lf 7969822190145161576584) (lf 16644571200) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362592317) (lf 140202699579551) (lf 8523620417)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 876623) (lf 1071984270166999238) (lf 3359035)) (node (lf 103915728511141) (lf 46734814781461) (lf 132507057627309) (lf 3506539))) (node (node (node (lf 14027071633) (lf 647208) (lf 14027071633) (lf 14027071633)) (lf 1126003273486385306) (lf 68725718605909) (lf 16711876792)) (node (node (lf 15944730714125) (lf 125357748158536) (lf 15944730714125) (lf 15944730714125)) (lf 581699) (lf 123710025113761) (lf 3449251)) (node (lf 6644080675) (lf 14832771277) (lf 132506789404901) (lf 3457353)) (node (lf 12819226791) (lf 103366625961301253300994070) (lf 69826438291503) (lf 3375485)))) (node (node (node (node (lf 40134926016521) (lf 16107044871) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607889) (lf 48934106505241) (lf 7584194641)) (node (node (lf 117108525703317) (lf 131952938975276) (lf 117108525703317) (lf 117108525703317)) (lf 12953559213) (lf 139103322218701) (lf 114852565098911132447113276)) (node (node (lf 86441664369572614550798358) (lf 16913129596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125358554316997) (lf 107598678076773038304280644) (lf 3473689)) (node (lf 57727649128487) (lf 62127843418185) (lf 16040943843) (lf 3424599))) (node (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 12819308695) (lf 136904298930389) (lf 1085497268139327664)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 106115691405471) (lf 69825364418591) (lf 140204578693311)) (node (node (lf 53328528793625) (lf 138552827412566) (lf 53328528793625) (lf 53328528793625)) (lf 128106595147973) (lf 1044961022799544484) (lf 3408169)) (node (lf 128655344124075) (lf 8855378520966094717072) (lf 68726792233005) (lf 3391845))) (node (node (node (lf 1695919) (lf 123155772080156) (lf 1695919) (lf 1695919)) (lf 12953526425) (lf 14967087323) (lf 2056403)) (node (node (lf 50031738724379) (lf 14227767363) (lf 50031738724379) (lf 50031738724379)) (lf 4362575929) (lf 1843297) (lf 7584096321)) (node (node (lf 106113677893777) (lf 139653412798566) (lf 106113677893777) (lf 106113677893777)) (lf 1925325) (lf 1071983720075411622) (lf 3408193)) (node (lf 130304812884109) (lf 102762974708232082422267924) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 1269909) (lf 15033172008) (lf 1269909) (lf 1269909)) (lf 35738222026781) (lf 53332555767837) (lf 2056315)) (node (node (lf 85837127663781805736230924) (lf 138551887888456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 46734412161093) (lf 1013431976714764496) (lf 3211529)) (node (lf 55528088969251) (lf 13758931085) (lf 132506789404873) (lf 3195211)) (node (lf 26941189365801) (lf 122610110882003) (lf 132507192090855) (lf 3473789))))) (node (node (node (node (node (lf 4630618117) (lf 10200743943) (lf 4630618117) (lf 4630618117)) (lf 62125695672361) (lf 999917878962176198) (lf 140203907735727)) (node (node (lf 115459056910484) (lf 16912449576) (lf 115459056910484) (lf 115459056910484)) (lf 35738221912093) (lf 68725718556701) (lf 8255135803)) (node (node (lf 8117414157133615939732) (lf 14362992726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55531042086981) (lf 1859683) (lf 3211535)) (node (lf 55528357404677) (lf 1695823) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 13422952585) (lf 10200875032) (lf 13422952585) (lf 13422952585)) (lf 3959840803) (lf 123709622509781) (lf 132507192107185)) (node (node (lf 1252047977422446598) (lf 12482797626) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 12684992669) (lf 139103053717661) (lf 139105000063164)) (node (node (lf 10671579287) (lf 125358553464916) (lf 10671579287) (lf 10671579287)) (lf 117661570236615) (lf 107598678076773038304034852) (lf 3375389)) (node (lf 89464347826474012186542088) (lf 101553901350691461298487312) (lf 62129722712165) (lf 3490139))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 12349390998) (lf 136904298930377) (lf 958515)) (node (node (lf 84628054252200188107194376) (lf 13893107776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 140200686117039) (lf 140202833862875) (lf 140203706269886)) (node (node (lf 53330676293661) (lf 16644833376) (lf 53330676293661) (lf 53330676293661)) (lf 8560262142083443769540) (lf 108203214782563847118798886) (lf 3375405)) (node (lf 90673421238059478307651620) (lf 14430150867) (lf 130307900350637) (lf 3359079))) (node (node (node (lf 3288473609) (lf 138548935098396) (lf 3288473609) (lf 3288473609)) (lf 34638576050203) (lf 16846151899) (lf 7852564565)) (node (node (lf 14698127515) (lf 16912449603) (lf 14698127515) (lf 14698127515)) (lf 106115691421857) (lf 6510321697) (lf 3252619)) (node (node (lf 123708011454617) (lf 17047683198) (lf 123708011454617) (lf 123708011454617)) (lf 1679437) (lf 62129454243913) (lf 3547567)) (node (lf 7449485359) (lf 990910679573217476) (lf 62129856929895) (lf 3359091)))) (node (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 91882494649641645491191824) (lf 999917328870719638) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 109962706092076) (lf 46730922074117) (lf 46730922074117)) (lf 12953559227) (lf 123709890977949) (lf 16980598971)) (node (node (lf 1302559) (lf 15435874383) (lf 1302559) (lf 1302559)) (lf 97926681079912863791333380) (lf 7181492323) (lf 3326223)) (node (lf 56627600613411) (lf 909391) (lf 7449976939) (lf 3391829))) (node (node (node (lf 24740957888517) (lf 10201096216) (lf 24740957888517) (lf 24740957888517)) (lf 12684927125) (lf 123709622509769) (lf 132507057856689)) (node (node (lf 1302679) (lf 116560715481146) (lf 1302679) (lf 1302679)) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 44535120453701) (lf 130307497681061) (lf 3440927)) (node (lf 32438613270563) (lf 132505178579089) (lf 68726792478765) (lf 3342687))) (node (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (lf 171528109367320) (lf 8265118743802991411352) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 125357211287616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17114325151) (lf 140202833862815) (lf 8523849793)) (node (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (lf 8560262142083443753096) (lf 128108608643239) (lf 3359023)) (node (lf 97318390292645) (lf 1761491) (lf 132507057823917) (lf 3539303))) (node (node (node (lf 11879456905) (lf 12885426216) (lf 11879456905) (lf 11879456905)) (lf 94905178115550791936065562) (lf 9224371956933029675162) (lf 136904835801273)) (node (node (lf 981886983952629915) (lf 116561655005256) (lf 981886983952629915) (lf 981886983952629915)) (lf 869299194036617376) (lf 123710025212065) (lf 3350935)) (node (lf 8265006124671624773784) (lf 7315496973) (lf 62129454227497) (lf 3375433)) (node (lf 16040468655) (lf 990910679573102740) (lf 62129856897071) (lf 3449251)))) (node (node (node (node (lf 22541666164741) (lf 14362001415) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766673) (lf 48934106603545) (lf 1974385)) (node (node (lf 1286293) (lf 123156845821996) (lf 1286293) (lf 1286293)) (lf 16980091067) (lf 123709890928845) (lf 16846250171)) (node (node (lf 4228112407) (lf 2031695) (lf 4228112407) (lf 4228112407)) (lf 125908377247941) (lf 15772475619) (lf 3375385)) (node (lf 15436464295) (lf 1958095) (lf 15906726115) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (lf 12349374612) (lf 119311441666201) (lf 1085498367919587504)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956091) (lf 53332690001951) (lf 115457101795695841518534718)) (node (node (lf 35736342749213) (lf 126458199326806) (lf 35736342749213) (lf 35736342749213)) (lf 99135754527527676485877768) (lf 130307497435301) (lf 3506467)) (node (lf 129205167038635) (lf 132506252353681) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 12953526425) (lf 1794139) (lf 679987)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362592313) (lf 8265145767599913156766) (lf 8389533793)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 12175328519692063703106) (lf 1071984270166999206) (lf 3440955)) (node (lf 130304007577765) (lf 102762974726248130400632900) (lf 139104127590605) (lf 3539307))) (node (node (node (lf 14027202705) (lf 1695784) (lf 14027202705) (lf 14027202705)) (lf 1126004372998013082) (lf 51133398294557) (lf 136904768684216)) (node (node (lf 51129237020685) (lf 126457259802696) (lf 51129237020685) (lf 51129237020685)) (lf 680003) (lf 123709890961569) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 15906513101) (lf 136904835916005) (lf 3490121)) (node (lf 16040452263) (lf 103367511432038939215151126) (lf 110621361578709332567638062) (lf 3391869)))) (node (node (node (node (lf 40134926082057) (lf 2031623) (lf 40134926082057) (lf 40134926082057)) (lf 864788446912544912) (lf 53332287332425) (lf 62129722499121)) (node (node (lf 14295441557) (lf 16644407340) (lf 14295441557) (lf 14295441557)) (lf 12953559197) (lf 123709890863261) (lf 139105067180221)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 107598678076773038304280612) (lf 3490073)) (node (lf 31338833174537) (lf 62128917192777) (lf 16846282987) (lf 3473751))) (node (node (node (lf 94568470151309) (lf 126454038577176) (lf 94568470151309) (lf 94568470151309)) (lf 12819161239) (lf 123709622493337) (lf 974965)) (node (node (lf 84628054144109948558278664) (lf 139650460008506) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 140200686117051) (lf 105784551419033653416149022) (lf 140203773386943)) (node (node (lf 18143888220177) (lf 139652339056726) (lf 18143888220177) (lf 18143888220177)) (lf 119311039013063) (lf 1062975421309026468) (lf 3424553)) (node (lf 1417261) (lf 1728595) (lf 132507057873125) (lf 3424613))) (node (node (node (lf 113261375897744) (lf 125354795368476) (lf 113261375897744) (lf 113261375897744)) (lf 16711688377) (lf 14832853203) (lf 1859795)) (node (node (lf 1270064574955225115) (lf 14362001475) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 4362543153) (lf 53332690051153) (lf 3162371)) (node (node (lf 123705863938193) (lf 16644964464) (lf 123705863938193) (lf 123705863938193)) (lf 1794255) (lf 1908841) (lf 3440961)) (node (lf 8707709976289488486540) (lf 102762974726246480931749908) (lf 8855504637150434525356) (lf 3342703))) (node (node (node (lf 1728661) (lf 15301640232) (lf 1728661) (lf 1728661)) (lf 68723839311931) (lf 53332555702301) (lf 8523849851)) (node (node (lf 121506840682651) (lf 139651399532616) (lf 121506840682651) (lf 121506840682651)) (lf 55530505183301) (lf 1013431976714764448) (lf 3178765)) (node (lf 55528357404707) (lf 15906611405) (lf 136904835915977) (lf 3244363)) (node (lf 35737416622125) (lf 119311441748119) (lf 140203907735787) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd924b5c31507cd 0xf824b6c4950952 0xf5a1ecc3d90c8a 0x22a445a88af0602) (w 0x57c0a8805e87c3 0x25c61b184ae92df 0x1a924b9c2a10d4d 0x1fb43bf49758932)) (q (w 0x25de00083570dca 0x12741b24979860e 0x1fe43c7497b891a 0xd924bfc75d12fb) (w 0x1d924c0c4910946 0x260e17087658df6 0x1f024c2c2550ce5 0x1b9c37249878fca))) (q (q (w 0x1c0c373c0010dcb 0x262607e80350e07 0x14437187f30e0d 0xbc06d898b8002) (w 0x1d7a4c6c0fd01f2 0x1ec123498f8fde 0x1f1a4c9c1971323 0x26563dd87c7900a)) (q (w 0x91a4cbc5190cc1 0x266e12989998152 0x19d24cec3b70a01 0x268612d899f888a) (w 0x77a3fbc7f90fed 0xf0447849a3837a 0x1e5637c8794934b 0xf6a4d3c0890469)))) (q (q (q (w 0x62429d497f92fe 0x5a402f49a98b9e 0x1bbc38749ab82ae 0x28411c46ef80a2) (w 0x1f9e3f386588e1f 0x17a4d6c2610ce5 0xf2c1f449af82ca 0x1b1204ac0951363)) (q (w 0x1fe438c49b3858a 0x26de1e38406936b 0xd924dcc3c90cc1 0xc5c29c49bb8bae) (w 0x1e763f7879c937b 0x19824dfc2550ced 0x1a3c33049c18796 0x200e40288029387))) (q (q (w 0x271604f82a10469 0x19824e3c0a90489 0x26411a49c98a62 0x273629a83ea9397) (w 0x19824e7c5770ce5 0x14d429583ed0d42 0x12641f449d18ce6 0x27562c0867293a7)) (q (w 0x1a9a4e6c9cd0cf5 0x129c35449d78d12 0x274e21e89d293b3 0xfa24edc5810ce1) (w 0x1fcc3be49dd8936 0x1441ab870713bf 0x278e215867493c3 0x1ab24f2c2550469))))) (q (q (q (q (w 0x1fc33049e786f2 0x27ae049823693d3 0x9144f6c1f5032d 0x95433a49ef848e) (w 0x26ee2e289ba93e3 0x1efa4f9c6430a89 0x27d63a587bf8fde 0x21a4fbc1cd0a4a)) (q (w 0x240c02f49f98796 0x1134221892c93f7 0x27fe14e823293fb 0x8d2500c5d90d4d) (w 0x2644fc4a038126 0x1d263fc8748940b 0x2602503c3c107b9 0x282635386ad0d16))) (q (q (w 0x1a9a505c3c907d1 0x27d42934a0d8ba6 0x22f24fac5b9039a 0x9ca507c28d0502) (w 0x1fe43de4a11857e 0x1cb637d872c9427 0x7b450ac12300bd 0x1f043f28792942f)) (q (w 0xaf615e805e9433 0x1ff250dc2c50d85 0x1fbc3954a1d8fca 0xf2c1f54a1f8f22) (w 0x288e192840a9443 0x1a92512c6030d85 0xaa41194a278d12 0xdec1bc86a49453)))) (q (q (q (w 0x28b616782449457 0x13f4282812502d5 0x1ca63fc8728945f 0x28c60c485d90a75) (w 0x19e2519c5130a71 0xae41224a35889a 0xb1c164805e946f 0x28ee34683649473)) (q (w 0x161c3384a3d8d16 0x29061658244947f 0xaf2521c29b0d51 0x1a544b442bb8576) (w 0x197420442bd8d1e 0x291e26586c4948b 0xd5a524c27b1179 0xc5429c477d8efa))) (q (q (w 0x293612982349497 0x1fec3c8c7ef0f21 0x29463428268949f 0x1a619a80690665) (w 0x5ca529c3c107ed 0x28ea0b7c16f00a6 0x1ab435485c10ba2 0x1b843bd835682e7)) (q (w 0x1cc0f7805e8dc3 0x28ee2e883648ef7 0x28ea52ac3b500bd 0xb1c3614a578b82) (w 0x87410a805e94b3 0x297615086a894b7 0xd9252fc31107cd 0x1a245124a618d16)))))) (q (q (q (q (q (w 0x298e32d86c2944b 0x14e2532c2c50aaa 0x1412533c5bf0a2a 0x2ac02f4a6982ce) (w 0x13141e6840694d7 0x17f428b855494db 0x17fc2e0863494df 0x1a3418b836494e3)) (q (w 0xc542bc853c94e7 0xa844eb4a758a26 0x29e61e483ec94ef 0xf9a53dc09907d9) (w 0x1cc02f4a7d862e 0x1e62540c12514ff 0x124453c4799900a 0x1a9c1bc8a3c94f3))) (q (q (w 0x15e42ac4a8382e6 0x25ea542c513064a 0x2a1e35686a70d16 0x26ec346848d0d51) (w 0xcda544c2a1150e 0x26ba545c573073e 0x193428f49af82aa 0x263c38d4a8d8d3a)) (q (w 0x304547c2e1131f 0x91c12180a30562 0x14544bd86a49523 0x1edc38f497b8cb6) (w 0x6f60f881bc9527 0x1ba61ab86e90f01 0x14fa3c0c1810355 0xe0c0864a95862e)))) (q (q (q (w 0x2a5e15281590d5a 0x19d254cc2a30d59 0x2a7612d8a9b8896 0x108c54fc01f018d) (w 0x2a8e2c286709543 0x2a7a552c3c1127d 0x10e433a4a9f8286 0x912554c263154f)) (q (w 0xa943564aab815a 0xc041ec496d92da 0x2abe1808a06955b 0x111c21888ff127e) (w 0x2ace36e89629563 0x107c5564ab58b0e 0x2a9655283da955b 0xf72558c4111561))) (q (q (w 0x147a55bc5230ca6 0x257255cc5090b6a 0x11f45564abb8a12 0xc042b68526957b) (w 0x15fc55d851e957f 0x7c4444abb8abe 0xe7c21c8339108e 0x2ac41e0894b127e)) (q (w 0x1bdc3b8879307ba 0x258c3de87c10de6 0x199c2d285d10a4e 0x211a560c4110602) (w 0xe7c19c801f0126 0x25742bd888912c6 0x1dc43e085230a12 0x1e3c3c986f30dee))))) (q (q (q (q (w 0x1ab44a58471155a 0x2240bc8ac1150e 0x19d411a82330822 0x248451e82a104be) (w 0x157c18086670d12 0x2b1636e894a9587 0x16d445182a9150e 0x14244ae857b12c6)) (q (w 0x199c49085230a4e 0x2b0c46c855f0602 0x142428e4ac38d12 0x228c0c18888958f) (w 0x1a2456181791452 0x11f415588689587 0x2ac4238894b0d5a 0x2ac6208866707b2))) (q (q (w 0x24fc23e83c107ad 0x211c22584391296 0x8d41558869011a 0x1bdc3c98ab10112) (w 0x199c3448ac30f82 0x2ac633a84110602 0x8cc04481791581 0x19d4558869f046a)) (q (w 0x157c3448921147a 0x2b06509873c9563 0x2ac24dac9b50f1d 0x1f9438e4ab184aa) (w 0x6ac0638ac38e82 0x2b26106824d003e 0x11c43564acb8296 0x1dfc1ab4acd87b2)))) (q (q (q (w 0x1a2455889668eff 0x2b3e05882469563 0x2222568c47107b1 0x2ac44c24ad3849a) (w 0x279a558c68912ce 0x14ec29c86730452 0x252a56ac5d70cb6 0x2a1c0bc80891596)) (q (w 0x1a244908233046a 0x6a437c87429597 0x31c0c686f98e3e 0x21a40a0808d1522) (w 0x7c56582790556 0x19d4208855f0bae 0x258c444820d04aa 0x248451e8ad50b02))) (q (q (w 0x1c7e3448ab112aa 0x2b16423844b1589 0x258c12a86750e3e 0x248451e8ad50b02) (w 0x1c7e3448ab112aa 0x222438f824d1589 0x95433a858112c6 0x25544908a3d15aa)) (q (w 0xba238fc6891562 0x14c02c812f0446 0x62403d840f09b2 0x8cc11a8a03089e) (w 0x1c7c46c82a11512 0x160419482550cea 0x1a3432e8ad50aee 0xcb41e98921147a))))))) (q (q (q (q (q (q (w 0x1c7e3448ab112aa 0x33a544c08d153d 0x1c7c4b34ab18152 0x62411c471f8d12) (w 0x2b2e3f7873e958b 0x944123807b0469 0x16144b34ad5831a 0x196c2eb83130a72)) (q (w 0x1c7c47f8921147a 0x2245524ad78d12 0x8d42388411086a 0x23fc12f8a990cea) (w 0x28f42ee82a10e3e 0x1a244b386891242 0x1e3e39e86f30f1e 0x161c55d85b512c5))) (q (q (w 0x228c4b3825f0ce6 0x1cf437987bd0f1e 0x199c344871f11fe 0x68c1508ad48de7) (w 0x5e456b89550de6 0x97c33946f38d12 0x1a242af89670f1f 0x5b402a89a28f7b)) (q (w 0x177454c896d0702 0x48c4b182071146 0xbc42c38447089a 0x1a2c339867505d2) (w 0x1a244908a3d0d1e 0x1ef4379896703f6 0x1a2438f88ff0542 0x94411946f384a2)))) (q (q (q (w 0x1bce15086f30f7b 0x264c12381f50489 0x19cc2bf899380f6 0x92c11a8967154b) (w 0x1a2438f88ff0de6 0x1bce34488890542 0x1d0255dc2611405 0x19cc4b34ad58dee)) (q (w 0x2ad44b34ad78d12 0x2b662268674956b 0x19d42238ab51295 0x2b6e2238674956b) (w 0xaac56ec0970469 0x2b862ee86ac95bf 0x19c2571c44713e1 0x2ad456b4ae58afe))) (q (q (w 0x236438f88ff04aa 0x1bce34489670de6 0xf9a38fc2550465 0x10fc55ac50506e6) (w 0x197455a4ad78cba 0xfb41bd8a08956b 0x21a40508ae78556 0x211c32e88d90282)) (q (w 0x24c4345898104a6 0x1a244908a3d0de6 0x1f40864ae984a2 0xa941c18aeb8212) (w 0x52c43488d912da 0x25b609989210286 0xbac280812f09b5 0x2ba4346869f06ee))))) (q (q (q (q (w 0x26040998ab5084e 0x28f437989310d16 0x282234fc6891242 0x25b44a5869f0542) (w 0x28f437989311302 0x1a7e344868b1242 0xaac4b6c0a10469 0x1a7c46c814110d2)) (q (w 0x2ba434486f31262 0x197404e8ae68d3f 0x1a2c4c0869f108e 0x248451e86f31262) (w 0x27c11a409d8d12 0x51c4e288d8956b 0x2b5c4a5809d10d2 0x4cc574869f108e))) (q (q (w 0x1bcc4988981147a 0x27634489210d16 0x27c1f4844512cd 0x1bcc49889810cba) (w 0x51e34489210d16 0x14fa34fc263133d 0x28241f689c5845e 0x197432d85d7062e)) (q (w 0x1bcc4988981147a 0x2b5e34489210d16 0x15c44aa85d71379 0x19c422088ff1112) (w 0x248451e865b0abe 0x1a244b386f31262 0x60c56181aa937b 0x228c101824d153e)))) (q (q (q (w 0xaac15488d910d2 0x2552573c01f0542 0x22447f8ae7138a 0xf9c1f684110882) (w 0x1a2c4c0865d0cb6 0x26f44b38147108e 0x248437989311412 0x95412249c58d12)) (q (w 0x2ba615880a315cf 0x1d7c38e82e1018a 0x1cfc3a086f50dee 0x93437ac1830356) (w 0xaa446c88a30406 0x2554212801f0542 0x2714188831711fe 0x248451e8a0904f2))) (q (q (w 0x211c04e86f31262 0x26f43448967028e 0x1bcc04c8930813b 0xdec1f681478d12) (w 0x260451e865d013a 0x248434586f31262 0x1c1c028409d8d12 0x1a2404e88888def)) (q (w 0x1c1e1158674813b 0x259c32e843d13a6 0x2744a586f31262 0x1bec390473f8d12) (w 0xf9c21e89668df7 0x197439f8a0906f6 0x1bcc4988981147a 0x2744a589210d16)))))) (q (q (q (q (q (w 0x2641f4409d8d12 0x1c6e3f7871a8e43 0x1f0239fc425153d 0x84402f4741943a) (w 0xc842a44211842e 0x26f621886748f83 0x199434e8a4f07b5 0x274e32b83da938b)) (q (w 0x91a504c301158d 0x193c1ed4a1d831a 0x161c2238678949f 0x143c2888976953f) (w 0x2bb62f38976958f 0xc041ee8a190a39 0x147a577c3c1082a 0x194432a869d0e82))) (q (q (w 0x7d450a46518cc6 0xcda50ac247048a 0x97c33d4af18742 0x2bd60908ae695e7) (w 0x114a3c1c78306ad 0x2bde1f683ef078e 0xfcc57cc7990edd 0x159c1908afb8666)) (q (w 0x2bfe301855495fb 0xfe2580c2cb0d85 0x1b7c0004b038146 0x12cc1f946df8fe2) (w 0x15f42ab4b05878a 0x2c262d081ba960f 0x1b02585c51315fd 0x160c29c4b0d8c06)))) (q (q (q (w 0x2c462898554961f 0x2c4e2dc85b7129d 0x18ea58ac3c107f1 0x25c258bc3970722) (w 0xb3c02f497186ba 0xb0402f4b19859a 0xdd41a34b1b8586 0x28c1fb4b1d86f2)) (q (w 0x117c22e8406963f 0xdfc2ca83649643 0xf6a591c63b0c7a 0xf542914b258782) (w 0x291436243d58ca6 0x18e2522c4cb085e 0x12ba593c5ff0b86 0x180c31d4b2981e2))) (q (q (w 0x175431c4b2b8afa 0x22fc25a88b0965b 0x118c1394b2f9166 0x298c57f4b3188c2) (w 0x1f6c3854b338c06 0xd641af84ae8e17 0x2cd62f6854a8fb7 0x2cde1ca83910a05)) (q (w 0x278259cc6090d85 0x18e225ec4bd0972 0x1b0a59dc37506fe 0x6dc1384b3d8bfe) (w 0xe040ef41b78d2e 0x11743624b3f86fe 0x2cc1224b4188c2 0x437287229687))))) (q (q (q (q (w 0xf4404346e581be 0x2d1634b82708e47 0x84e10d821300bd 0x13f23f3c8050fcd) (w 0x2d1e26583b1085e 0x9125a4c44901a1 0x1cc50b4b4b8162 0x1d564028754942f)) (q (w 0x25a6c3010669 0x277c3d446e38dc6 0x1421abc4bf06ae 0xc942aa44bf8e16) (w 0x277e16282ee8e17 0x1852584c1f31611 0xe5426b4615872e 0x136e1ca84da89af))) (q (q (w 0x1362309c3970c25 0xe5c30844d9872a 0xee61c883b88c23 0xef21ddc3910775) (w 0xe5454043bd8722 0x1dee1cb877a9503 0x130a053c00f014d 0xe241d344c3871a)) (q (w 0xe961c483a4874f 0x82191c0130645 0xbcc1864021801a 0x13061c684c0861b) (w 0xc3a2fdc38f0bf5 0xe3c2fb430f85e6 0x64e00881928bef 0x2a5a2fcc38f0bf1)))) (q (q (q (w 0x199c55f4a978952 0xf5632283d4957f 0x2a22322c66715dd 0xbe45634a89883e) (w 0x27d633189f4958f 0x2b2255bc667156d 0x19b457e4ac98ae6 0x2bf658b8b2295df)) (q (w 0x24c6c2811319 0x1bac00046ed8dda 0x2e378800a8003 0x142375c70900a1) (w 0x1c3402846f18e0a 0x1c16398811c80a3 0x5da08ec72f0239 0x1cdc0bb47098e6a))) (q (q (w 0x7a63a781e882ef 0x116a1b8c78506e1 0x1e9422d470d8f4e 0x1cbe3e9859288b7) (w 0x164a398c7d70b25 0x1f542c947358fa2 0x1cde3f486588b27 0x1c2232cc7eb0cb1)) (q (w 0x20140f44709900a 0x116e402845a83d3 0x1dd239ac8050e69 0x1f943e5474f8fca) (w 0x1e163f287e28eeb 0x1dda1b8c7e506e1 0x1edc3d047778f6e 0x1c363db870c8f43)))))))) (q (q (q (q (q (q (q (w 0x1cba005c7f90015 0x1fe439b472f8ff2 0x1dce3f787728e6f 0x1d3232cc7ef0cb1) (w 0x1d9c3a2474d8ece 0x1bc63f886f08e8b 0x1b8a380c7f30e01 0x1fcc3be46e38fe6)) (q (w 0x1db63f6876c8ecf 0x1ce2389c7ed0e25 0x1eb400047398fda 0x1463d680508003) (w 0x1bb23a8c7590ea1 0xbd419146ed8eb2 0xe4c19442f58716 0xc9e1c983268647))) (q (q (w 0x9d2194c3930655 0xfaa076c69901da 0x14343f3432b8cba 0x1d6634a8a108d33) (w 0xfb23bec69504e1 0x1e23d2c37f06f6 0x19823d3c023076a 0x6dc1b247ad8a2a)) (q (w 0x182428b85a2836f 0x1f2e1db85048f6f 0x262a3e8c65d07d1 0x8d23e9c87510e2) (w 0x62a3eac2a104be 0x60c0d547d78a66 0x1f9602982228fc7 0x222a3f4c57b0ce1)))) (q (q (q (w 0xc623f5c27d050e 0x1fb629e853b06f6 0x1fac425827b1099 0x60c3338ab88fd7) (w 0x1fc612f88d28fdf 0xf623f9c25f0ce9 0x6b44c547f98606 0x640c0800a900b)) (q (w 0x2e048802f0606 0x1a2c34685dd06c9 0x2a2a438c6a90d5a 0x23f2508c01f084a) (w 0x6aa545c93d086a 0x15ec3394ab99582 0x2c8e2b88b4c962f 0x19c25a6c65b0d81))) (q (q (w 0x16d455f4b4f886a 0x2d4e456887096a3 0x17245aac8c706c9 0x1a343568b578bba) (w 0x28ec44e4b598d52 0xb40e64b5b9122 0x14443844205840a 0x15cc0d54b5d835e)) (q (w 0x24644384b5f803e 0x2d862e986ac90e3 0xa8c5a94b638546 0x2d9e14f823496cb) (w 0x2da62b88301156d 0xbd25b5c5090a91 0x19823b6c6eb0eda 0x264c11a4b6d879e))))) (q (q (q (q (w 0x2dc62a1819696df 0x2dce41280f70399 0xcd25bac1ef0c21 0x7dc3094b77833e) (w 0x288a309c5550ab2 0xaa40c54a23879e 0x15dc29d4b79846a 0x60c44a4b7b8a26)) (q (w 0x27b41234b7d926a 0x23423e83da96ff 0x2c44f74b818842 0x2e160588ae69707) (w 0x1c5a5c3c0a313dd 0x6345484b898f32 0x52c0a0885c9717 0x2e3e2ca8610971b))) (q (q (w 0x91c04480a30185 0x6a40bc818d046e 0x60c28f4b918356 0x2e560cb8a909727) (w 0x2d4c35687d70e3d 0x147a5cbc2550ce6 0x1bec5c84b999432 0x12e45634b9b8e8a)) (q (w 0xfcc2a2839d0606 0x1e8c3e78337066a 0xc8433683c10ef2 0x174c0c5439d8bda) (w 0x1c644be8aac973b 0x2e8648a8364973f 0x2d6c5d1c5d30bba 0x1e4c4c3852296b7)))) (q (q (q (w 0x2e9e5098770974b 0xc045d4c3350a46 0x11f45cf8a889757 0x1bb43c54a89811a) (w 0x3c00680c2973f 0x2da62118b68975b 0x2ebe46684311195 0x9225d8c78f1119)) (q (w 0x22da5d9c18d0146 0x8425dac57f0a12 0x96417882eb0586 0x6c437086fe976f) (w 0x2ee60e681c70066 0x25da5ddc2ab0d51 0x17143554bbd88ae 0x19ac49d4bbf8d16))) (q (q (w 0x2f0e1cc83849783 0x14e25e2c18b0471 0x5ca5e3c3130af2 0x6c44bb41739232) (w 0xc4c5874bc9835e 0xf0c23983da961f 0x2f2e2238aa288e7 0x2f362bf84350ced)) (q (w 0x60c38f829d1141 0xa7c56e4bcf82f2 0x219a5e9c25517a3 0x9f411a8bd5812e) (w 0x65a5ebc25504f2 0xb0c52d4bd98afe 0x8d4155884897b7 0x2b7a5eec089011a)))))) (q (q (q (q (q (w 0x2e7438f4adf84aa 0x95433985810d5a 0x10c423e887c973b 0xf741ec83c110f6) (w 0x21dc1b24bdf8822 0x14341ea87e697c3 0x1c5405343d582fa 0x89c1ea4715897e)) (q (w 0xf0c22c83da87ab 0xbdc17983dc97c7 0x11dc5f1845a97cb 0x1b8a5f3c3c301ba) (w 0xdac1ee4be9844e 0x1a64187436b87b6 0x1b843768769044e 0xaac425430f8f06))) (q (q (w 0x94411a46998552 0xa84155884e8dc3 0x1bdc2f5877e97d7 0x1b822f5c6e30dce) (w 0x20d451e4bed8542 0x6c0a480c6947b 0x2fc60be851e97df 0x2fce103820d1119)) (q (w 0x14025accb591119 0x243451d4bf58762 0x175c5d04a3b929e 0x4fc0634ba18b96) (w 0x28c50e4bf78036 0x2fee1d5850097f3 0x1a9251dcba11475 0xa844164bfd8b96)))) (q (q (q (w 0x3006481836497ff 0x24741b24c038d1a 0x16cc2d38976980b 0x16ce16282448b4f) (w 0x301e12882c50485 0x6040194c09831a 0x6aa605c1c70392 0x1f9a606c017030a)) (q (w 0x5243754c0f844e 0x1e0600b87809823 0x2f6c1754c138dce 0xfe25edc25105e2) (w 0xb143634c158f32 0x17043468be0982f 0x198260cc6ad0ba2 0x9441224c1b879a))) (q (q (w 0x238440c89e0983b 0x2f944f048199216 0x14345f848e1975a 0xbdc17983d6975b) (w 0x62404b884a85ef 0x2fc612886e10466 0x212a60fc09710b9 0x225a610c29f053a)) (q (w 0x2272611c85d054e 0xf5a612c863054e 0x83c0d44c278786 0x3400880450096) (w 0x363c187510dda 0x25f41858185156d 0x6244ff40119426 0x202442889e0808b))))) (q (q (q (q (w 0x1dfc28686e68097 0x17fc34886c0841f 0x1d4632985488ddb 0x1cda088c1110185) (w 0x28e239bc2270a1a 0x85e17582f1042e 0x4324ffc6010c71 0x142c5c94c29806e)) (q (w 0x30b604b88609857 0x30be3fd879107b1 0x1982618c03113c1 0x95456e4c3387a2) (w 0x96416282ea986b 0x36c09a80f8986f 0x2c9620b8b249873 0x1e4a61dc2a71869))) (q (q (w 0x95411b4c3d8e9e 0x281e20b8a06987f 0x212a511c0b11445 0x30845f84c4195ba) (w 0x22544de889697e3 0x31164c986e09887 0x3102623c57704be 0x9644de4c498312)) (q (w 0x313622389be9897 0x2a8210bc29d042d 0x313e126808d0282 0x31461d884470a09) (w 0x308c60fcc1f0469 0x194c1eb4c2384aa 0xc042b88c538a3a 0x315e218867098ab)))) (q (q (q (w 0xbc262cc5b91725 0x68262dc219053a 0x91c61f818d02f2 0x31406380a30112) (w 0xa9c56e4c5d84aa 0x31862f2854498bf 0xe6429c86350a0e 0x19b419a833705f6)) (q (w 0x17aa631c56b0642 0xbf41d180a5031e 0x2c542a485450606 0x1e8c3e78335066e) (w 0xc84211801f0ef2 0x2be657c83368747 0x85a632c3a31161 0x1834361421784be))) (q (q (w 0x31a612f804498cf 0x2cf2635c65f07d5 0x2cb234bc6970596 0x262a10dc21b075e) (w 0x12ec3754b2d814a 0x12ee1fd86e70efe 0x30aa59ec253048d 0x6545354c2b8b5a)) (q (w 0x95c58d8243048a 0xcac1bc87d094d7 0x2c945568a8a98db 0xb144b44a8b8cce) (w 0x15440fb861098df 0x1b14363859f0486 0x1b4446b8969058a 0x258427484b10dba))))))) (q (q (q (q (q (q (w 0x23f42c2895298e3 0x1bec4be8aa11516 0x3023d9c7b90f66 0x2a2c3cb86fb170e) (w 0x23f42bf858512a6 0x148a5c3cc71073e 0x9344c388d7179e 0xc043338a890f26)) (q (w 0x23f44a98509155a 0x161c2c0888712b6 0x11f4046855f0af6 0xb14368896898e7) (w 0x1bec05f80a3048a 0x7c1cf8c710f72 0x31c23dcc9610842 0x261c3da851f0c3a))) (q (q (w 0x2a2c5e787930f22 0x256c4a985090cce 0x1ee447e857f0b0a 0x2342af824d11ae) (w 0x19bc23e81430842 0x65a3dccc7312c2 0x2a2e57382470582 0x28c638cb7f15cd)) (q (w 0x1ee43d98b8698eb 0x50c210808d110e 0x31cc4b0866f08fa 0x96446b47b39292) (w 0x1ee64b086dd0cea 0x2e1e3d989490b02 0x15242a2818f15d9 0x6140be85a695db)))) (q (q (q (w 0x161c3dc4c738a3a 0x2e1c4a98a8911fa 0x1ee644389490f66 0x1ee412587b30ce9) (w 0x148c50c8a068f67 0x199c4de8bcf127a 0x313c4da8a068f73 0x1ee44de88d7127a)) (q (w 0x9543338301011a 0x221c47e89530a12 0x15ec2c3858112b6 0x26f23dcc7b30abe) (w 0x1c0437b4b8784aa 0x3e407e8115006a 0x31de1d28620822b 0x1ecc2a18ae30b11))) (q (q (w 0x24f263cc51b0f72 0x313c50388d71896 0x31ee0468a930f2a 0x2da423b865318e5) (w 0x199c04683d907ba 0x1b82639c3010846 0x69414e818d1322 0x2afc2da861f1142)) (q (w 0xce446b825f179e 0x1e4c37d874f189e 0x1d0c3e18c730f2e 0x108c00f830118f6) (w 0x31e44ad857f11fa 0x246c47388210cce 0x1ee44b087b30abe 0x63459a89688c3f))))) (q (q (q (q (w 0x97c5738247058a 0x11dc5638aec966b 0x25f40468b2506d6 0xf0405183f90f36) (w 0x31bc1214aed8cda 0x15242a2818d0bda 0x1e6c0058aed0c86 0x228459a80a307f2)) (q (w 0x246c4738821008a 0x108c3dc89610abe 0xc841e0866d04be 0x23f42bb895b127a) (w 0x1f3430f89530b0a 0x2a42410c7b31896 0x63412a871f04f2 0x83456481a902f2))) (q (q (w 0x208446b824d0282 0x1ee44b0808d0abe 0x161447e801f0846 0x1ee63a1861f12a6) (w 0x11dc1818ac70745 0xf045928a0706d6 0x1bec211808d0cda 0x2a2a1d1c71912fa)) (q (w 0x19b41908b150146 0x235c625825f127a 0x1ee454987a1189e 0x16144ad88fd0846) (w 0x1ecc30f89530aee 0x151430c83328c3f 0x1e343c987c70e9e 0x19b41908645140e)))) (q (q (q (w 0xc0433385090846 0x187e30f88868c33 0x19c42bd85870645 0x39607282728f67) (w 0x149a0f8c1f10375 0xc042b88aad1432 0x7dc36147b98cce 0x10ac4db482183ea)) (q (w 0x8a44e882ae91cf 0x14dc35549d18796 0x29cc1f64a8b87da 0x2ff2539cbbf1516) (w 0x22b45394a8b813a 0xd9434587ac94e7 0x22b453984910946 0xaac4e84a738796))) (q (q (w 0x62445d87d514e6 0x273621e89cc93a3 0x26142c086d71171 0xf2c11489cd1166) (w 0x27364e888bd1176 0x27924e8c6db1165 0x22ec61f88bb139a 0x29ce45689ba939b)) (q (w 0xc6a576cc610d81 0xde418d4b359456 0x8345af4bcf87d2 0x2de461f4c61849a) (w 0x273445a8663117a 0x273645d82551176 0x7c0d58ac30189 0x12345394b798ae2)))))) (q (q (q (q (q (w 0x1ab2637c6a90d4e 0x1a2c5398365093a 0x31be4568c6f0d1a 0x22e2639c75f05c1) (w 0x31e64c286d30b02 0x31bc15088a50de6 0x31f64c288ba98f7 0x2b2463fc179187d)) (q (w 0x161445c88a90846 0x2340a08c7d0b02 0xaac42682a1114a 0x199445e886d18de) (w 0x22bc45d8667116a 0x2a744154c81939a 0x320645d8c811907 0x2cf44f6c9ed15cd))) (q (q (w 0x1b7445c4c858152 0x229464088b30b02 0x22ec33388b50faa 0x27344578665117a) (w 0x32063d087cc939b 0x1502643c6dd1165 0x196c29c454186f2 0x2a0e2e586a71506)) (q (w 0x19824e6c9cd18f9 0x22b44c04c898d12 0x29cc54a83649303 0x2a56456868d0d16) (w 0x302645c3c70cc1 0x26025c4c3f71712 0x323635386ad0d16 0x19d2647c68d0d51)))) (q (q (q (w 0x2644e64c91887a 0x32562c089849927 0x324c4578667116a 0x24c4e64c979176) (w 0x326e36e88a49933 0x25ec35388b30542 0x22f464b88b9115a 0x199c45a865b0cca)) (q (w 0x261264ecc93115e 0x22d445d8c9d0a52 0x327664988af0cce 0x327e64b8c871171) (w 0x22dc4de86fb18c9 0x157c2bb822b189e 0x2f2c63e8c6f1152 0x203445388ab193e))) (q (q (w 0x22e443686430c7e 0x22ec64c882b192e 0x22d44e68097109a 0x199445e84570cce) (w 0x19ca632cc93115e 0xa8412f8c7d988e 0x22ec63288a51933 0x199445e8667116a)) (q (w 0x22f45398c93115e 0x22bc33388b50cca 0x326c45c4c659926 0x22fa64dc8b3192e) (w 0x326c15089d70da2 0x22f464b88b91166 0x319464988af0cca 0x326e5158318992f))))) (q (q (q (q (w 0x229429f8c790de6 0x2f2c63782a1045e 0x22d464e8c65192e 0x22bc3328667117a) (w 0x27364e688bb1926 0x6a40c682551521 0x504627871d15aa 0x15cc126820d011a)) (q (w 0x2132632c423003e 0x9e46328c798556 0x2f2c4544c6598de 0x2f2e64188a518ca) (w 0x8a454f8c7b1935 0x14ec29c83d318de 0x25ec5e588b90b02 0x14d43384bcb915a))) (q (q (w 0x1a9432e8a9507ce 0x22b44bd843d0932 0x22bc5e5886c952b 0x22b45434a95952a) (w 0x112c627882a950f 0x15fc33a88a910da 0x319656d88a89797 0x22dc28485230602)) (q (w 0x1e4c37d89871796 0x31ee2af89cd0f2e 0x2734454841507c1 0xf72641c3c107a6) (w 0xf044e68c7b011a 0x31e463dc9bd1162 0x111c41588a90602 0x8a433a84110896)))) (q (q (q (w 0x19ca649c179116a 0x2a544528c930452 0x313c4364c93950e 0x281c64bc7970df6) (w 0x2734155884d011a 0x9844154c9b8602 0x326e62b88b11936 0xf6c64ec9b50181)) (q (w 0x31344544c9f8282 0x22d43398a871936 0x320c64b884c989b 0x26f445884710942) (w 0x17d425e4c979152 0xfcc2a280690b1e 0x19ac28483210a3a 0x1d3c3c687c70f32))) (q (q (w 0x31e2034c793130e 0x1bec03488b71796 0x203445388ab0f2e 0x22c41e0855f139a) (w 0x8da034c301137a 0xd9c03483dd0112 0x1a34379868b06ca 0x22a41808c970d4a)) (q (w 0x104422584471056 0x26f445883c10cea 0x2a1c45a89cd115a 0x49426d4069989a) (w 0x324c12a8068897b 0x1f42034ca95114a 0x10f424c86a50e0e 0x1a65438069115e))))))))) (q (q (q (q (q (q (q (q (w 0x1c1e3e2874516bd 0x177a54ac5c906c9 0x2d4e5a986a90d16 0x2afc28f8bb51151) (w 0x313a5dac55f139a 0x95464843a38746 0x13f4225882a9797 0xcd425883990172)) (q (w 0x1ddc1fc83f30666 0x14743dd87c30f32 0x273428483010c8a 0x1054190866d0782) (w 0x22ac1d18c788173 0xe8e4e6880d114e 0x21b41d18a9b1055 0x2e445a85cb1172))) (q (q (w 0x16944528adb1152 0x9544de88b10abe 0x1a43518bcb115e 0x222c0c18c7a8747) (w 0x20ac15582a9109a 0x21b4208844b0602 0x15dc33a88a9116a 0x22941d188b70afe)) (q (w 0xe8e12a8bcb115e 0x112c4158c97172d 0x2e5e637857f0cea 0x1474626ca1907ad) (w 0x2e4180847118f3 0x14241e089cd082a 0x2e5c45b8c650173 0x22bc1d18c6f116a)))) (q (q (q (w 0x9544de88b11796 0x1a42d288a50abe 0x2e62b180b880d3 0x1fca034c0691309) (w 0x2e5e03483a3887a 0x1a2632c7f300d1 0x2245034c7b8542 0x2afc3e182350f2a)) (q (w 0x22a4180886d0306 0x22c422584471056 0x22bc4e689bd0cea 0x1a45b2888b172e) (w 0x22e463788b50b4a 0x127463d86ad0ba2 0x22b4346868b06ca 0x1a263dc06904be))) (q (q (w 0xa846374c9384be 0x2a543534c6f80d2 0x2d94151849d091a 0xa845434a95915a) (w 0x320a543c0690b4a 0x1f0c52e879508e2 0x21b445c8183176a 0x2a1c05c88b70af6)) (q (w 0x22bc63284471152 0x324c4de88b1172e 0x2a544458c6f116a 0x324c339806918f6) (w 0xfcc4be879a80d3 0x269a05cc3c107b6 0x26ca4d3c25f0542 0x1b4425888bf0de6))))) (q (q (q (q (w 0x160445c839f09d2 0x11f438d88b50f6a 0x22cc0a1873f1512 0x1fcc208878f00d2) (w 0x2a5634586a6950f 0x21345b2c2a515b9 0x22bc4d38259150e 0x1fcc21a842b1152)) (q (w 0x2a1e0448bec934f 0x1a9c24a84a914c1 0x21b2530c8ad0d5a 0xe7c45c49a7934e) (w 0x1ddc5ce8b978672 0x149c3dc87c308e2 0x2a1c15087bd02f2 0x22cc4e6886d003e))) (q (q (w 0xc043c7855f00d2 0x2e7612586750822 0x2e7445a82a1188d 0x22a44f188af0f1e) (w 0x269c1258675086a 0x15ec3a78b96973b 0x11c455689930f26 0x2a1c15086e10d5a)) (q (w 0x1a4459886d003e 0xc04125878f0abe 0x16944578c99116a 0x104421a88a9173a) (w 0x269c125867513c6 0x269c554882a934f 0x11c44be83e0934f 0x188c2a286a50f92)))) (q (q (q (w 0x2cbc34486c10bca 0x157c03489cd0962 0x111445783c10822 0x22c445483210cda) (w 0x1e3c2a18589134e 0x15221f0c7f3089a 0x1dd429183350332 0x1e6c3cf8a130e9e)) (q (w 0x14241f083f3150f 0x157c4e6866d0642 0x22c41e084110f1e 0xc0428d886d134e) (w 0x1114457844d1152 0x2d4c35643e18fe6 0x22442682a5152e 0x320c1ee847108fa))) (q (q (w 0x104403488b3139a 0x146c4d388b10782 0x22bc22688a90602 0x22dc2bd87f3088a) (w 0x8c254bc78f07c2 0x2aa60bc82a10126 0x2d4e35386d10de5 0x16942da888b0546)) (q (w 0x1e4c4c38aa9176a 0x22dc2bd88b9152e 0x1e3c03488b307c2 0x1fcc22288af04c6) (w 0x16045a988b887c3 0x22bc1f088b50f1e 0x1a445987f3088a 0x2aa61638610952f)))))) (q (q (q (q (q (w 0x117445f86c10d8a 0x171434686a90da2 0x98c4e78a9714e6 0xf8445a85811172) (w 0xa8403488b30f1e 0x2604647836487c3 0x22b464685c10ba2 0xcb422787f2915b)) (q (w 0x15fc1508c449303 0x269c1f089811152 0xf8612f878f00d2 0x272a4c0c4410fe5) (w 0xa841f087f30cde 0x1a464343e18f1e 0x26124d3c3e1114a 0x11045724a738abe))) (q (q (w 0x2d4e1908544952f 0x2a1e2b18509150d 0x1f1c238878d1905 0x179431185450d4a) (w 0x12c459786890d82 0xc841e08a8707e6 0x10e443688b10cda 0x22e44e686730cea)) (q (w 0x22cc20f832d134e 0x158c284851b00d2 0x26b25cbc2610602 0x22e45cb88b50b02) (w 0x26844574b97934e 0x15ec4d64b97972e 0x269c45c8b97116e 0x2e762268670972f)))) (q (q (q (w 0x22e45cb88a90b0e 0x161c5a74b97934e 0x18d40f78614969f 0x80c1704bb58c7a) (w 0x31963298524988b 0x22d2637c2b105c1 0x22a400f82030dea 0x1104436855f0b02)) (q (w 0x106c0a586750ce6 0x1bd645989e31162 0x222a63dc24d10d9 0x22b413c82a90dea) (w 0x20ac12a8c7b00d2 0x22944d388b9172e 0x2a2445446f587c2 0x22b64368587116a))) (q (q (w 0x213411986730312 0x1a445982a914c2 0x2e5c415825518f6 0x1bd445783e1114a) (w 0x320e4d388b90ba6 0x22b633985811159 0x5e41018ab90a3d 0x2984119888b0b4a)) (q (w 0x142400f82ab1906 0x213445a88a9116e 0x16042c3857b10da 0x273433988ad0abe) (w 0x269c45c825518f6 0x1bd445783e1114a 0x1a44598b971056 0xf8628b866080d3))))) (q (q (q (q (w 0x1dba37ac6530a89 0x22b619985450f8e 0x22ba4d3c3c107e5 0x10142ac4a618602) (w 0x2ae61548a02880b 0x2e5e37886ff0065 0xc7263dc3190a71 0x32041fd4c8386f2)) (q (w 0x180c531855c990f 0x323614e87bc94c7 0x316428f888b02f2 0x323e03488bd139a) (w 0xfec270c4e1066d 0x1c5c38e87990e9e 0x19b4126814b018a 0x7c2b583210832))) (q (q (w 0x163c182800c9927 0x151462c8c8f066a 0x284c56a874f160a 0x1c6438e87990f8e) (w 0x273445388ab0e2e 0x15ac19084190cda 0x1a445e801f031e 0x275445a85090736)) (q (w 0x229412c839f1172 0x163c2fb400d9926 0x1dd464785450d9a 0x1f7c3cd879f1426) (w 0x4f427186ef07f6 0x22d4284800d018a 0xe7c1d088b913aa 0x1064336880d1156)))) (q (q (q (w 0x96400f856b0642 0x22f40c88c93114a 0x1394062400d80d2 0x1de43cc86fb07f6) (w 0x19b400683370ede 0x7c2b583210832 0x1b3445f400d9176 0x1a412188bd058a)) (q (w 0x2294006824b1176 0x2982006c18d1926 0x4f64ea88b5133e 0xe862b38321066d) (w 0x222a271cc3d0671 0x22d2272c84d18be 0x16dc2d8888b18d2 0x19da2c7c069117a))) (q (q (w 0x2d9c426480d8882 0x912453c089011a 0x22ca455c6c50806 0xf64458847b0862) (w 0x1a445e89cd140e 0x4841224a618822 0x2d9e0fb86c6960b 0x31a6363869309ad)) (q (w 0x18ac363812d1459 0x28fa315c2c514b6 0x1b5c4594c8f8882 0x95433a844b1927) (w 0x229264bc069117a 0x22f42c78c9b8db2 0x1b6445e458f80d2 0x1ec5734ca180d2))))))) (q (q (q (q (q (q (w 0x1b2c45f82c51947 0x22f461f8ca1114a 0x1982652c8b900d2 0x23404189c50cfa) (w 0x22bc57383c1090e 0x312c21e82c51162 0x1b5c36588b3117e 0x19d42088069117a)) (q (w 0x163c64b882b04aa 0x329e03488bd051a 0x9546538bd11099 0x624295888b1936) (w 0x261403488bd194a 0x15441214bd19172 0x19fc45f82c51436 0x2643704c9b8cfa))) (q (q (w 0x329e4458ca5853a 0x2982654c2551395 0x22bc1808abf1432 0x1ef404481791952) (w 0x20ac12a86750dc2 0x3284452858f192e 0x229c24389c49957 0x10f445888af0782)) (q (w 0x213436b88b31896 0x326c6558279053e 0x22d42c48ca1114a 0x1a445e832d17a2) (w 0x95433a8411130a 0x22e42c78c971056 0x22a42238c928b1f 0x1a445e88b90b1e)))) (q (q (q (w 0x13922c7c2550cea 0x1bec5cd8c4f0406 0x95433a84110abe 0x26142c388a9003e) (w 0x13962c7886d049a 0x2984291808918fd 0x273427287970f8a 0x22dc284855f0cea)) (q (w 0x161c45483010af6 0x163c4ea88b5130a 0x12c457644e584aa 0x20ac22589d0909b) (w 0x22f412a867509ca 0x28c12344e580d2 0x2742006c18d001a 0x22f427288af087a))) (q (q (w 0x139612a867500d2 0x1f245098c59194d 0x19b4006844f0a92 0x22a44e683f10642) (w 0x3626e80b50a12 0x222c0bc829d0e3d 0x1e4c4c38c590a46 0xc04453847b155a)) (q (w 0x34458842b115e 0x19d403488bd139a 0x161c454886d0abe 0x26142bd88b70a12) (w 0x9542c789d5116a 0x2982006c4e5114a 0xc044538335187a 0x10f445888af0642))))) (q (q (q (q (w 0x7c00688b31896 0x21b433a84110abe 0x275445a85871152 0x163c2bd88b704aa) (w 0x3627288a5130a 0x28c59782c515cd 0x19b45438b1507e6 0x22bc45883c10642)) (q (w 0x267c21c844b027a 0x1394452800d1056 0x21b445488b5116e 0x163c2c389d50af6) (w 0x9544c286750822 0x1dd43c9400d939a 0x12dc25989e080d3 0x13961808afa827b))) (q (q (w 0x1f242c7c97d07ad 0x14745d383329057 0x1c3e153870e90db 0x2772453c08f0dc5) (w 0x5f44bb48a98142 0x117457e48b18b56 0x1b40378c510a06 0x111c1d8834d004a)) (q (w 0x22e63b287a29167 0x13024e6c57f089d 0x58417847a98f52 0x2776327869c93a3) (w 0x29863fb897d07ae 0x28b2576c6070d85 0x38c2374b2f8156 0x2e9e3a883f281c7)))) (q (q (q (w 0x1b0a5e8c00d1175 0x30f630186c1025e 0x2c2a625c4cb0d81 0x2aa43604b0b8aea) (w 0x1dea554c45d1682 0xb1417582e9160a 0x2cac61e8a5498a3 0x40c1c0804094ab)) (q (w 0x53c02f4103820e 0x17f428b870a829f 0x53e0ae814e9657 0x1aaa0aec6031895) (w 0x28ca625c4a90ba2 0x7942a34c938aea 0x183c52c41e583ce 0x1b7c3b4830c83cf))) (q (q (w 0x83e285820e861b 0x151e1ee86530a39 0x9aa36fc2c505d1 0x97450147698502) (w 0x306e3498c1a94b3 0x325e45f828510d1 0x29fa52bc91914ad 0x24644dd411f823e)) (q (w 0x215e42b83649377 0x29fe4be8a13156d 0x326e36d86dd12c1 0x2512650c6d111a5) (w 0x329e4a589490d96 0x1b12655c4871649 0x1baa656c4c70d26 0x15720dac77f036a)))))) (q (q (q (q (q (w 0x2352657c5570682 0xa5c15088bb056e 0x32c605782449177 0x32ce21084171265) (w 0x32d61cb83950d81 0x32c658d8cb100bd 0x32de28485610a3d 0x2bb258fc4b1163d)) (q (w 0xae41744aed858e 0x32ee14f86e09973 0x32f6347829704e5 0x28b265fc3630955) (w 0x1d441fc4a2d815e 0x33062ce86608ea3 0x193c2a48c8107f1 0x8da661c66d0c9a))) (q (q (w 0x2ab4291808902f2 0x142418087910f7e 0x2f3c1f54cc58ac6 0x1b0409784d6979f) (w 0x199c5044cc78d86 0x1e443df8c529413 0x1e2629c69d0ff6 0x32fa664c4f309e2)) (q (w 0xaac2554cbf86ba 0xd8c2ca86a50d4e 0x1b040fc861106ba 0x2ab2665c6890d8a) (w 0x138e180839f09c6 0x27123dac7b509d1 0x33361e08487011a 0xbc417482c7029d)))) (q (q (q (w 0x1b5c36c88cc999f 0x2c0634a8b0099a3 0x1e8450380bb1629 0x334e3e487cd12fa) (w 0x3356123812b0485 0x158c2848cd30a91 0x334e19083010cce 0x335e18086670a45)) (q (w 0x336617f830512ed 0x1f062b185090f81 0x336e1e780b1081d 0x2afa5b5c56316d5) (w 0x23455e4cdd9432 0xa9425486ac99bf 0x2c6c5a1805e99c3 0xd742ca8c7a99c7))) (q (q (w 0x339628985550c26 0x1a9a673c0a3017d 0xd042044ce98b8a 0xae41214341881e) (w 0x33b618083dc99d7 0x1e643e386f507f1 0x33be2b383210deb 0x147e28485630a3d)) (q (w 0x1a72678c92106c9 0x16044aa47418e82 0x17243534cf392c6 0x163e2c7877099eb) (w 0x34a67bc7450345 0xf7405180150112 0x1ddc3ca83f9066a 0x148c3dd87c30f32))))) (q (q (q (q (w 0x199c28485630602 0x33e620a83210782 0xc042a4806907b9 0x199c1e08321082a) (w 0x117426d40698a12 0x327e2438c9e99f7 0xd9267ec2a11505 0x22441b24cff9232)) (q (w 0x1ede34887b69a03 0x2e8a5d0c5c51741 0x172c6494ba38b92 0x2cae2be8b2a9927) (w 0x2c3a5ebc27f17ad 0x144c5e34b0f8b9a 0x28262b18a08978f 0x2fba5aec22716b9))) (q (q (w 0x198c62c4bef849a 0x22ce2c388b298b3 0x1f4a681c2cf1609 0x215402547d39016) (w 0x18662b386188097 0x2982186c2f30619 0x19b437a480b8cca 0x1a1e3438be68deb)) (q (w 0x2cb242ac66718a9 0xe3409e4a61801e 0x2aa61b18aa8827b 0x138a2a3c6670a8d) (w 0xbcc66c44e38ada 0x2f9e20e8cd2965b 0x314a62ac66d19f1 0x199464f4c538cca)))) (q (q (q (w 0x17ae1c785ea993f 0x33121eac66707a9 0x10541ce4cc58cce 0xbce179830e873b) (w 0x88611080550449 0x138a112c6931551 0x19b45f3430f883e 0x2aa60468c9e89c7)) (q (w 0x1a921cec5670739 0x30125f3c09d0922 0x1f8a64fc5d50b86 0x2b0455f47e38ae2) (w 0x33665658c7299a7 0x203267cc2570489 0x17043534d058b0e 0x166e2cd8b449a0f))) (q (q (w 0x2d162dc830118a5 0x3426131844b0cf1 0xbc4175821d1471 0x343602887dc9a17) (w 0xf62687c5c10d59 0xc8c2074d1188f6 0x18ec1bb86369a27 0xf601e81de9a2b)) (q (w 0x77e25086f30d51 0x423bec2bf0ef9 0x202c39e4011811e 0x202e18087e30b72) (w 0x41c085806b0081 0x2bc600e8af08083 0x345e353837f0d51 0x15c447c4d198d12)))))))) (q (q (q (q (q (q (q (w 0x15cc47a4d1b929e 0x329a68dcd1b0ade 0x15844404d1d8d9a 0x255a68fc87f1106) (w 0x253a690c5650ade 0x347c690894d0ad2 0x21f410689449a3f 0x257c2d889649a43)) (q (w 0x1b2c46c4d2392a2 0x1b5c6534d258db2 0x347668e89630d36 0x108c0d48ac30185) (w 0x284c2a34ac3803e 0x13ac3604d2792fa 0x258c36788d29a53 0x198c4934d259a4a))) (q (q (w 0x1b044904d2b8cca 0x1aa2696c397072a 0x1c7c48c4d2f8942 0x8ca0e9c1d303a2) (w 0x74c0dd4d3184be 0x8d20e9c05d06c2 0x1a2465a4d3380fa 0xe4c1cb8b109a6b)) (q (w 0x34de36788c69623 0x140428183e50fb5 0xa7454e816b187e 0x15c1c88395054e) (w 0x1b6c4634d3980b6 0x76c69c8909053a 0x2dba69dc35f193e 0x34f62a18b6f84aa)))) (q (q (q (w 0xe4c1cb857b0aa9 0x32d64908cb50cb6 0x32d665a8d3d1221 0x241c481808d0c89) (w 0x26f421e8857106a 0x1b3448489d1153a 0x18ec33a858711da 0xd641cb821904be)) (q (w 0x32d41af83610722 0x32d469b85090aca 0x15ec4c249d18b4a 0x34ec4e88911196b) (w 0x24541af8ba3193e 0x1e3c10f49d190ee 0x15c1c883970c76 0x65c1244c9f80ba))) (q (q (w 0xa5c69982749a6f 0x62c38f42758d1e 0x65c1214d338a36 0x9d469982a105a2) (w 0x327c2bd8d3504aa 0xd6428d89d10bc6 0x245402e805b06c2 0x160464f41d383a6)) (q (w 0x24540e9890d0b9e 0x9d60b38b3683a7 0x27461ca8397182d 0x246259bc3cb07d9) (w 0xa8452c41d383a6 0x34ce0508cba993f 0xc6a69dc2a10d59 0xfb41f485350686))))) (q (q (q (q (w 0x34fe14b82348687 0x29326a0c09b1499 0x94c11b4d438126 0x24642c086349a8b) (w 0x74c48a8391072e 0x87c1548b6e9a8f 0x15c1c883970c72 0x24640e9891500ba)) (q (w 0x34e436d89089a93 0x87c34d8b6f03aa 0x18e402b805d05a6 0xe440e98397122a) (w 0x15ec31a4b6f9232 0x24541c8839716de 0xfca5b7c91903a6 0x12d41908d39950e))) (q (q (w 0x352e48383010782 0x247431a857b1a91 0x24541c8839716de 0x2dbe169891903a6) (w 0x231c4e886cd1241 0xf0469c4d4996de 0x10e43338d4a9a73 0x267c33a89030822)) (q (w 0x23b443b8d47121a 0x34d449086690b0e 0x15ec4888d49123a 0xe5c1c881d30c6a) (w 0x1f5269ac919122a 0xa843568d4987ca 0x161c26e87f3089e 0x74c5b788c70c6a)))) (q (q (q (w 0x245448c83970722 0x1b3448e83f11a6a 0x2dbc46389d11242 0x2ab427380be9a97) (w 0x32ec12380890146 0x69466f818d10ae 0x1f0c37d87450f2a 0x199c18085230f8a)) (q (w 0x352c48388e71206 0x34d441a8425003e 0xd7c1b0839506b2 0x23b40fd855f0726) (w 0x15ec48885090b0e 0x18e410c88910306 0x18d443b8d47121a 0xe440e98b6f118e))) (q (q (w 0xe4e48a8919072e 0xe8c48186671755 0x14242af801f083a 0x18e410c88910306) (w 0xc8443b8d47121a 0xe4c48489bd120e 0x161c476857b1222 0x74c5b788c70c6a)) (q (w 0x245448c83970722 0x9d6225827483a7 0xe4c48481d3106a 0x74e48c8b6f118e) (w 0x74e0e982551231 0x74a1c9c5771621 0x1b7446343978da2 0x74c1cb892113a2)))))) (q (q (q (q (q (w 0x28c0cb8246872f 0x58442b808d017e 0xd7c02e836106b2 0x1f6a273c3a31206) (w 0x140417882a1053e 0x139a448c391072a 0x1bec11188910266 0x24442c4839d008a)) (q (w 0x204c1c3805d00ae 0x241c20e81d30c2e 0x240c4c288ed137a 0x187455f43878746) (w 0xb9c38f8179073b 0x2fc19c80a315ce 0x1e4c37d874f130e 0x215c0468a070f2e))) (q (q (w 0xd7c1b0835902c2 0xc04333841d03a6 0x692273c3a31206 0x5e403d8745143a) (w 0xa7464687970dc2 0x11c40fd822307ae 0xe441ca85011122 0x74c30b805d00ae)) (q (w 0x4cc27348139206 0x243433383011026 0xf0400f83870726 0x111c483890311da) (w 0x157c12f89bd0746 0x24843f98411130a 0x1b44484438793a2 0x274449081d3070e)))) (q (q (q (w 0x9d41cb8908870f 0x74a13ac387106a 0x1404250891d0db2 0x9d44638391072a) (w 0x5e40448ac8870f 0x24721c9c233046a 0x10741c982ab0db2 0x23b21cbc13303a6)) (q (w 0x56c41a839715b6 0x231c4de8907070e 0x24221c3c25504ea 0x231c1c383978dba) (w 0xe5a1c3c1d304ea 0x91a1cbc1d3153a 0xe4c03d88ed17b2 0x10444c2805d046a))) (q (q (w 0x20d40a082550cea 0xe1c42b81d3072e 0x231c1ac835f06c2 0x1b740e9405d84ea) (w 0x34b21acc275118e 0x1743ed86a10da6 0xd644848c910a02 0xe5412a839702d6)) (q (w 0x231c02d80570722 0x24641c381d304ea 0x16e1538d4080af 0xfca02bc05710ed) (w 0xaac6a0405d8642 0x9d614886a683a7 0x19821acc713014d 0x108c47d435f88ce))))) (q (q (q (q (w 0x2524218893c86c3 0x160462b438792ca 0xe4e2b78b928723 0xe56324863f0b6a) (w 0x33fa1cbc405048d 0x21fa1d1c68b0d1a 0x108c47944058aee 0x2cd41f344e78842)) (q (w 0x12442518cfe8e27 0x15c59883648fb7 0x20d62e48cf09027 0x15c4b74877892a) (w 0x17e02b805e9123 0x26aa15dc0570575 0x15c4d748c780ae 0x23b602b897a91cf))) (q (q (w 0x2852481c05714b5 0x15c109490780ae 0x242602b8a388427 0x285a486c0571631) (w 0x15c58d491180ae 0x84602b8210922b 0xd920dbc057036d 0x15c5ed436580ae)) (q (w 0x247602b8a6a9233 0x85a490c0571505 0x15c5db421780ae 0x53e02b814e92df) (w 0x2952315c0570c55 0x15c671497b80ae 0x26be02b8cb09357 0x342a08fc057023d)))) (q (q (q (w 0x15c66749d180ae 0x15e02b8cfc942b 0x226a50bc66d12b5 0x24f251cc8950cda) (w 0x8ec2ad4a17942e 0x24ca52acb330c06 0x19b443d4a5b8cda 0x14541b24a6b9102)) (q (w 0x2182541c3e30a72 0x1ed256dc85b0cda 0x109450887730286 0x19b44684773873e) (w 0x1a441b247b59196 0x2c4633689229423 0x24fa58cc6d91289 0x223a58dc95d0cda))) (q (q (w 0x1b02599c8fd141a 0x188c2e08b5b08ba 0x2cd630b86a70d52 0x1aa42e484951801) (w 0x252c250886896df 0x249425088589757 0x276604e89d8976f 0x26aa5eccc511435)) (q (w 0xba4039824303d6 0x65a5edc2c5186e 0xb144554c379042 0x3146303805e9157) (w 0x243436286c309aa 0x315e2be8afe89ab 0x18d2646c0a30189 0x33fa658c6030afa))))))) (q (q (q (q (q (q (w 0x32c2667c49d091a 0x124467f4cb18762 0x33fa671c6a91a2e 0xed457e4cfd8bfe) (w 0x2c3c67f4d0b843a 0x34d62eb8a269a5b 0xc5c1b24d418946 0x34d624e8d349a8f)) (q (w 0xd926a5c4950d51 0x14f26a6c4a50926 0xd926a7c6931a8e 0x354e2e28d518bae) (w 0xd926aac2cb0491 0x1a443d64d578946 0x24ec33689589ab3 0x12542548cfe9ab7))) (q (q (w 0x2f663448bd89abb 0x257a6afc60919fd 0x1a243604d618db2 0x35966568cfe9ac7) (w 0x359e4238669107d 0x2c6c334866b126d 0x21a443b88a29637 0x21de3548d170d4e)) (q (w 0x18fc180841f07ad 0x8c02f464b8c96 0x654055805e9ad3 0x35ae4868243048a) (w 0x35b641c866d107d 0x351a6b7c7ad1a8d 0x1dc31b4d718d26 0x1b0a6b9c63500ef)))) (q (q (q (w 0x17241b24d758d12 0x1a9a6bcc8971aef 0x16fc67f42998532 0x170c67f4d7b8b9a) (w 0x24ca6bec89f0baa 0x24e26bfc94b0cd6 0x28f26c0c9630cd6 0x18ac1774d838bba)) (q (w 0x58c0a9805e9b0b 0x362610e863c9b0f 0x2ee259cc6911671 0x171c29f4d8b88ea) (w 0x363e11f86c69b1b 0x259a6c8c25717b1 0x93443d4bc19782 0x19ac4784d939196))) (q (q (w 0x1a2c1f04d9591fe 0x33962bb8ce49b2f 0x2aca6ccc18b187d 0x1b4c4a24d9b8daa) (w 0x366e6cd894b1b3b 0x366c46c8ca11199 0x9c0674ca1996a 0x259a6cdc0530246)) (q (w 0x32844a388d50daa 0x367e18c8c929943 0xe2c3b6437986f2 0x368625a89a68edb) (w 0x14ea6d1c2971a85 0x214a6d2c5cb0b06 0x33c26d3c8610642 0x111442c4da98952))))) (q (q (q (q (w 0x1a3c14c4dab90ca 0x2a1e1808a868533 0x148a6d6c66712a1 0x36be2848301189a) (w 0x27ba543c667150d 0x328412989ef8152 0x34403689069943 0x36ce0568db181a6)) (q (w 0x27be129854313dd 0x36d6284856518b1 0x36ca6dbc3151441 0x36ee1298db98126) (w 0x227208bc11707ed 0x1b4443143f78da2 0x10641908c869b7b 0x312438f4c878f82))) (q (q (w 0x36fe1e58bce9893 0x90c051818d190d 0x1b3c4a44dc195ce 0xfec19088ee9b87) (w 0x2a40694dc594a6 0x199c55740d38126 0x371e2b188fa955f 0x24b260ac0a31829)) (q (w 0xc044474dad9b5a 0xc2c2914dc99132 0x373629986a69b97 0x23ea6e7c1790a45) (w 0x351c1f64dd18ad6 0x12446ab4dd38d1a 0x372e0c28dca9bab 0x19d26ebc57f1739)))) (q (q (q (w 0x163c1994dd984c2 0x351a2c7c56d0602 0x9fc4454ddb8922 0x190c293488b9142) (w 0xc845d345218a42 0x2afa5d3c4190ad6 0x284c2914ddd8b4a 0x37862e083649bbf)) (q (w 0x1efc3c88c6507ad 0x378e09284d898cb 0x826f0c5d11bc1 0x1aaa6f2c6e30dfa) (w 0x14ea6f3c4a90bba 0x2cc4255453b8a2a 0x324a598c6a91a2e 0x1c721bccbfd06f2))) (q (q (w 0x5c0634de98eea 0x290e3478a42802f 0x32846f5c6d51075 0x172407683649bdb) (w 0x1a3c3538d1703a2 0x2b9c03d8d3e9bdf 0xac415b800d04aa 0x1ec4f68ace9be3)) (q (w 0x37ce0f9861493db 0x293a6fac2030fc5 0x83444246418c82 0x37de1268884949f) (w 0x307a6fcc6d5128d 0x37ee42e82ab04aa 0x37e205ec0bd0341 0x36720d0c6d51bf6)))))) (q (q (q (q (q (w 0x91c0fa8197162e 0xaa44f2807b15ce 0x25126fdc255112e 0x37f636989850b0e) (w 0x1d7c38d8aa111e6 0x37ec143820305c2 0x37ee43e808d0282 0xe0459d81f31345)) (q (w 0x93443e4dff967e 0x37e40d08df11bf6 0x1c620d0cded0daa 0x2c42044ded8e52) (w 0xa5461a4dfb879e 0x5e04780169c03 0x1c52701c4350ce9 0x25c432400f801e))) (q (q (w 0x381612688428e2b 0x381e573807b13c9 0xb4c36a81a11b85 0x52437b41a18d5e) (w 0x14242b28b929b87 0x2c54640854a9c13 0x1a2640c4150642 0x2a1c58a40698ac6)) (q (w 0x104441e83211c17 0x19d44ea88311072 0x31d454fca9f137a 0x270c03f8d3e98eb) (w 0xf0420a805c9387 0x227c02d88649c1b 0xc845bb87c080b7 0x2dde20884331276)))) (q (q (q (w 0x18e40f581ed0485 0x239c67f8a570c02 0x13f4281849d091a 0x1a9c2468a569c1f) (w 0x1a145e8829702e6 0x180410f4e118cfa 0xd3431e86350046 0x160c4768bb51352)) (q (w 0x180622485cb0762 0x9146cd819505a1 0x35a24d4c0a9167a 0x239c06880d70156) (w 0x6544cc48e78892 0x28745b54b3d91ce 0x31d441f4a1d8f8e 0x92c4208b17104e))) (q (q (w 0x2dae36981a1153a 0x2ddc62a8db91275 0x1eec3e187c70eee 0xf4c6d683010a46) (w 0x25440c185650a12 0x2dde1258ab9113e 0x123467f8a571529 0x25da54ac173093a)) (q (w 0x7342f8802f0062 0x1f9c3a686b7044e 0x2e4c3dd87c51006 0x123434686a50b4a) (w 0x1641e084db08ae 0x24c6d988e71276 0x11241d88e0f0962 0x14242b2818311f6))))) (q (q (q (q (w 0xf4c4a88dad16ee 0x245c40f88e50d5e 0x227c0e988651c22 0xa5c5e8824b1572) (w 0x2dde4ac8885152a 0x9c31c84fb019d 0x65c02a81eb03ee 0x15401380d2819f)) (q (w 0x172c4cd8197019e 0x36cc19440cf8152 0x24c06784490c02 0x92c3578b7701a7) (w 0x140434684da8c03 0x2cf44d44b778d4a 0x1abc30089a98126 0x210c54a82970496))) (q (q (w 0xb7c0d082d312be 0x1b3c4b282d705ba 0x1a9216ec6d316d6 0x295c67f82df893a) (w 0x93436788868c03 0x1b3c3698960967b 0x2cf659e82dc96d7 0x6343c68c15048d)) (q (w 0x21fc19084e3155e 0x92c58b89d51102 0x1b4c44144e38782 0x364c43984e3182b) (w 0x111c20889bd17ba 0xb741268b3d0cea 0x138e0d0824b05a6 0x2cf605780e1010d)))) (q (q (w 0x22125eeca2b0639 0xb7616e824d09c6 0x6a2271c99313c9 0xac47034c55803e) (w 0x334e6698c6098eb 0x2e4638d8acb1721 0xc046308a7f0e79 0x304253fc56f0846)) (w 0x28c54f4c118276 0x2a7412a8ae7107e 0x369c54383f89b27 0x36e61e0886110a6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250518020),(5,126033652970105136648265733),(6,16711630906),(7,3173191286739758669840),(8,1032473428561955796012945842181),(11,693273021504043192437245681669),(16,9740205152083120300036),(30,71334187369106840803950749),(32,66498447197157976588894356),(34,125907034898605),(37,386269332112014665571836854288),(40,14942214005766452543494),(43,1139543212447015105),(45,136349709860892),(46,846786653983331405525146026057),(47,11678236816),(52,292184982837838984368496099348),(59,8892402629997261103249),(74,120960776315033),(78,16980598910),(83,152837887868951),(92,2393611563733162676467502080901140),(94,6003731906473917047625348626456599),(103,5132046386344492420597972143906964),(105,5152358509833669855605037565673625),(113,75566055071195379098968221),(114,1126004373065261213),(118,120409141239978),(129,56825859922511189674983568),(136,693273020434028447872634224648),(138,212522434585259103273066868442397856799337966311882756),(139,846786653651262990050518360095),(142,126940679326662691903455254),(143,97318457319579),(158,2150175607069896720337866078683142),(163,139105066459262),(167,106114550341789),(174,9408965510005369086167),(183,1008911880453062808),(185,1139547061341618364),(187,129358678485806842428817443),(201,1324114368627269666),(208,123153825833025),(218,65798611401359282513404559324264660998),(219,8043699254927570722989),(222,128655344099495),(233,16979828889),(239,9335065914577821614165),(242,108203214755541699262816303),(243,1148555359436677295),(244,124825649438156246720266278),(248,128654404575399),(258,742796666782169733297973993489),(263,250093812170447533426222350340),(264,106114751766686),(265,132503030833310),(267,1148554807130562720),(269,1085498365838729361),(272,131954281685164),(274,9408920467961110290625),(314,1139548160517480635),(332,139104060137645),(349,106115691405456),(350,138001259675772),(366,572022029566877753),(367,1139548160517742797),(377,309054435489329930952084327941565454594336885422735364),(378,179227241021511),(379,12544308438262711230531),(390,25390246441303525124259844),(391,279804977834523939713377796104),(401,15436677319),(403,14362935495),(404,15436792007),(405,1130522268021588116),(416,8597182655677521797270),(417,70428046519326764671738004),(427,2150173131189928875084353894891550),(428,218258829721623),(431,124259781009618),(432,1117002664724045849),(434,15705260236),(437,102762974708232082422341652),(440,128452353245149422426816524),(444,76473782548156669234938056),(451,1135026411431264342),(456,1121528813736173783),(457,881448370989410184924271845417),(458,13134617770966043172905),(459,70126220951343373173063846),(462,107598567364772951952531492),(464,812122821726039217393512292360),(465,139105067270348),(466,12396644407632368042000),(467,12396716473473078755344),(476,1080987069898653896),(477,1008921229187940496),(478,1080978823225868432),(490,562205623273948927328412147479558953918485),(492,12544200349672429617172),(496,137454725947602),(507,1080958477092528172),(514,1121524415822856232),(557,124826092304153396034289690),(569,102762974748767778006278164),(605,2096542207670886640602117310564065585510080379310240219140),(606,1144036915530088609),(607,14794640053176776130566),(608,12913288357932669026334),(609,12913288357932668993566),(618,1148555360107946128),(619,1008928926708973726),(620,1144037465621479582),(621,1144036915530088606),(624,812120101421615681340032204808),(625,136904634237112),(626,160630559199384287956843076351652633583686),(627,1008916273667153945),(655,107598678076772488548261924),(656,13134568226422339960868),(669,1062978720246833316),(672,8707908163813372436644),(675,7221379650771543236786418746949652),(711,19276098101258189272370868440655274054),(713,129359564199774646644260906),(717,1067482317055295675),(723,2292182186669900681325678885388292),(729,140200686059670),(757,18777597010780121137247816918254010372),(763,13503584177088541573166),(764,13503584177088541540398),(765,13503584176538450182190),(768,76473782579687364520321242),(776,1080995317913796782),(777,76775645036654204836135110),(778,1144045712696983726),(780,279805582444985181619504750612),(783,76171514163677233965932569),(789,9408924973208125767857),(800,12544339963460102823956),(802,267426484283635823224025587732),(805,102763085447249917576388681),(808,309517654655852345188011106340),(812,127243944051482240049889330),(835,8377477000597060416286307802914836),(843,140203907702971),(844,139100904849436),(847,136903493427353),(879,1148524020469530800),(880,12953550996),(881,1769950939722072068),(882,222849155601905811259270414340),(883,1787965338231554052),(884,14794766178158820032578),(885,14610172612439680614406),(886,140203907703006),(887,15089787958356128956422),(888,14351918195407746891782),(889,139105066270805),(890,1022571721747150195846537592854),(891,14462598659850004201478),(892,84930876002923001273434120),(893,3547417),(896,3219725),(897,1211504585928130564),(898,128149605146277321078161430),(899,883923342897642492283918254105),(900,124825206662251983023669283),(901,8781695141208057897161),(902,129661795582611912733114394),(903,117109599535261),(905,626473226154834541713504747720),(906,16644218908),(909,3449113),(911,16711647396),(912,120960776315090),(913,120406859235476),(916,3416349),(918,3547421),(919,126035018195834416413818922),(920,130568490019389275818967082),(922,124826092376219787239112746),(923,1032478869355459469938767912995),(924,3252519),(927,693275741144415467583658205204),(928,107901241636127014692552764),(930,3547433),(932,3416365),(934,3547437),(935,3481929),(936,59489889687644719326815724927050891286),(938,3383611),(940,1148524020469555354),(946,3547457),(947,14499618272979467206722),(948,777463219196379063835288641562),(950,30830265051100522454581254),(953,2292152473993411412333976445231129),(954,3481959),(955,3514697),(957,131403519107230),(958,1148524020469555370),(959,14610298737421724516418),(960,732891937394506636878170759173),(961,15053020595190753755202),(962,3481969),(967,16712007873),(968,3449173),(970,3514709),(972,3383639),(974,3449175),(976,3514711),(978,1067470223769706644),(979,72845197015620544632070284),(980,14462814860124271362078),(982,137454725931218),(985,136905372664007),(986,1035945574925262912),(987,1148547663124029610),(988,2190750330402161762012256058769428),(990,12953551012),(991,3449189),(992,108203214751036999385817126),(995,3383655),(997,8892344074404938121361),(1000,1130524467246309524),(1001,1697280617460084637700),(1002,139104932602004),(1003,130307765665957),(1005,1139547060871864533),(1009,732891031327367254858969456648),(1010,1080961229026328735),(1011,124826092412252981700476978),(1012,136905372786904),(1013,837764099160416317),(1014,8560320698774942449828),(1015,881447463962981562626609618985),(1016,1121528261026644032),(1017,16711876801),(1019,3416445),(1020,102762089264516543759417349),(1025,3383679),(1026,12961311744027297408778765592730583044),(1029,1393934064272307019528747269357144110686085128),(1030,1121523864859910328),(1033,8634071634176657293499),(1036,564532698138107373520033136656),(1040,140204511191207),(1045,108505372369417618980487236),(1050,76776124665503221772820606),(1062,7261734063089551181660026059874374),(1066,7221379650771432515789579843346473),(1067,1053962173263609884),(1078,19275996696640531701773554442528407620),(1080,1139547059932070061),(1083,76776124724033519018672156),(1093,9297996777242667491372),(1096,123706736386205),(1107,118780098020886115820675078),(1108,1013428677710069917),(1109,9408965496810155548856),(1110,19608344260406572436250161416688418884),(1112,170159296240658023963203384199825284186116),(1113,9187564039926101622936),(1116,2810177),(1117,1139547057851195455),(1123,123708011561121),(1136,2084403467049405538270549240874693975910806444111651045392),(1139,8301940157861147648148),(1142,1139540463466602721),(1153,132504104607902),(1155,101165875511440),(1156,140200686117008),(1158,17114325136),(1160,12819243169),(1162,12953575568),(1164,132504104698016),(1166,127006546272400),(1168,1139543212447015100),(1205,8449599696438547857609),(1206,117110606332061),(1207,1121502422705217696),(1208,1135036313546424476),(1209,139105000063169),(1210,1139548160517742805),(1211,262470492037476332791580901380),(1212,17614319690375003757726382732043403268),(1213,77078245457963981942948014),(1214,3416405),(1215,97020577083078641820778516),(1216,136903493492929),(1217,130868618329269356407947296),(1218,2040040),(1219,3481957),(1220,25942680000359466098763960092179430352503907074052),(1221,193138595101796557928003584004),(1222,25942680003081725013854013281011702741382419578886),(1223,2629913),(1224,12349390997),(1225,15436546197),(1226,2941285),(1227,1126028565139980498),(1228,12349391001),(1229,1360025),(1230,8892344075504718184593),(1231,136903493353625),(1232,16711852185),(1233,584378427639960483573290868876),(1234,963880277124997192),(1235,103367511432038939215175750),(1236,76775312954706488165073049),(1237,968380035106193552),(1238,16712007833),(1239,106115221536912),(1240,120960776315028),(1241,140204511576257),(1242,2793753),(1243,999917878962200774),(1244,137454121869525),(1245,1139547061073256666),(1246,136904298913976),(1247,16712007896),(1248,16779067605),(1249,139103389049016),(1250,2535603290470436162648534027829268),(1251,12752191641),(1252,1126025815018479781),(1253,14295728312),(1254,616564568016516616730908983448),(1255,136904701681848),(1256,9408924951217557668000),(1257,102762974726248130400378900),(1258,136905372770488),(1259,140204713017532),(1260,1139527816330846334),(1261,136905372770520),(1262,114852565071885135562563644),(1263,1148524020201029792),(1264,2150158270771006118235229424582662),(1265,136903627808952),(1266,16711647380),(1267,1139540461855744188),(1268,16779067541),(1269,12349374617),(1270,1121522765482360981),(1271,1253479),(1272,2040024),(1273,108203214814092343112425542),(1274,2535558722512516134796365530431500),(1275,19275996689211983664765799015047790604),(1276,117108324352148),(1277,954858789118541908),(1278,119310501748820),(1279,8892393622246639665327),(1280,1139548160047677613),(1281,12617973913),(1282,14295449750),(1283,102762974703728481855021076),(1284,13134568225872584286281),(1285,990912329042010260),(1286,1139548160852983981),(1287,1135009364772757533),(1288,140204578652364),(1289,3416421),(1290,9408708775686396313757),(1291,1135033564296872055),(1292,2924885),(1293,140204511707329),(1294,1022594088571981083509235720262),(1295,2793757),(1296,118761551593620),(1297,127008090284233),(1298,1148557009375518910),(1299,140204713017564),(1300,139100570362020),(1301,139104999809221),(1302,17114267807),(1303,557139516568430222437820596368),(1304,1139538264443338925),(1305,1062977070912282820),(1306,1121523864054464665),(1307,106115422945430),(1308,1035945573583085612),(1309,9335119983066211024996),(1310,1139548708125474840),(1311,136905372664009),(1312,140200283406486),(1313,139102986395805),(1314,9408852905719020109974),(1315,1148555359034204350),(1316,9297996750854388424749),(1317,8707908163813708046537),(1318,12617719956),(1319,136347025678385),(1320,94905362591999278646181930),(1321,103367511432038939215175702),(1322,9408924972660920205497),(1323,1139547061341757658),(1324,12953551001),(1325,1008923972261961824),(1326,139104999932097),(1327,8117540287063797637321),(1328,1764762774112797123438590556241924),(1329,9408924972108949733542),(1330,9408911461862038094017),(1331,1085496718383685828),(1332,8302025743848535761049),(1333,126458199466024),(1334,1013430327178879174),(1335,1085496718383702214),(1336,9408979020804519690448),(1337,2039913),(1338,1040457422299799716),(1339,140204713017537),(1340,1139531116543770772),(1341,120960574963908),(1342,8449599696438547857613),(1343,2292162374792941588923718759030804),(1344,122607426191521),(1345,584377824689841339382474907852),(1346,1040457422434017446),(1347,6957158679035360798901875314835497),(1348,250093207523047756379608817689),(1349,1139543212245614718),(1350,63145550647122476612680803369643114532),(1351,84929437183913447769112608),(1352,30575611000944365426735120551201939476),(1353,3514649),(1354,1139547061341659324),(1355,136904701550793),(1356,1139540462862344365),(1357,136904298659993),(1358,16711950489),(1359,338961285010625498899810242393824209076246),(1360,693272114366956623696335413268),(1361,136904567357641),(1362,136902688047253),(1363,136903627571353),(1364,2535519103596072255525511036608534),(1365,118210252177561),(1366,102762421346446116274118676),(1367,102762421305910970848714772),(1368,828750302635262088),(1369,1144046255203950657),(1370,117110606332057),(1371,7221379649562506678158901750562836),(1372,139100570362009),(1373,16711647385),(1374,102762421346442267177754644),(1375,107598567396306945705582628),(1376,2924841),(1377,17281688130776389207947751796959789076),(1378,125906699264148),(1379,31133492715770148257054724),(1380,2292130184724847454198364400459796),(1381,3449129),(1382,841875699979859140131775086612),(1383,14429913254),(1384,12544781314024360411156),(1385,1143983578947199001),(1386,3481897),(1387,139105067114622),(1388,136902688047257),(1389,1035945572509343772),(1390,12617973917),(1391,16980582557),(1392,1139531665762648237),(1393,16711950537),(1394,136904701575369),(1395,16711663766),(1396,16710623255),(1397,990895282853224588),(1398,1148555360107765935),(1399,2292167329273735326001680028868676),(1400,812120101421584147896101838865),(1401,136904768684225),(1402,136901949661343),(1403,614085967448973804700899147924),(1404,103669226351082535891025928),(1405,19608222541185615862841066156418711620),(1406,8892375600152220139696),(1407,9408924972660920434886),(1408,17114710203),(1409,103368729025234195102449734),(1410,104465953988767),(1411,8892402627248079315110),(1412,16040427691),(1413,1148550411634647238),(1414,1148555360108077278),(1415,1085493419445952713),(1416,963886876476629076),(1417,1080989263283986477),(1418,103367511405016791560798230),(1419,136905372786872),(1420,1080987064260624449),(1421,139653413519479),(1422,8560284664479895593158),(1423,103371385505016089722675282),(1424,995415928669397190),(1425,812119194395164532798566768648),(1426,102762974726247580644352020),(1427,9408924974308643963053),(1428,9298154428528259072029),(1429,1085496718316462281),(1430,262473817026211141840735059974),(1431,140200081875097),(1432,626473226007224546031480299676),(1433,75566755957381139312214060),(1434,77078356178966320552312876),(1435,120960574849172),(1436,140203505017022),(1437,1085498366912733360),(1438,115459392512148),(1439,8154384221869138354346),(1440,140202565394622),(1441,118210252177567),(1442,20771662145633012960815346511126167597),(1443,9408924968811891450057),(1444,68009493773190824952250516),(1445,14429962424),(1446,140203706310878),(1447,136905372655817),(1448,107598567364772951415431204),(1449,886400735498763035597200875593),(1450,1053962173263904832),(1451,9335119974268373672000),(1452,9335043398780787884076),(1453,9335119983066211024940),(1454,124825391170226766032961571),(1455,732894658104826098746225098777),(1456,1139543211641372845),(1457,1139543211641413805),(1458,139101174431901),(1459,1148539963522277543),(1460,7221379648655221950059385349939220),(1461,138554572267585),(1462,16779067607),(1463,5132068671380192457887825276411988),(1464,11678310503),(1465,408364763334237644928849831261654726410261),(1466,1080995317913796785),(1467,5152358508322328073107571115032734),(1468,16783288479585856710620094892066676758),(1469,1121526065091354788),(1470,8412679162495584509989),(1471,126456656494742),(1472,102762974748764479068282905),(1473,15436800184),(1474,16711868606),(1475,16711950551),(1476,19608019702233996458672799008914849812),(1477,30574028916048527484430055399275831316),(1478,1008892082800304153),(1479,1080995318115123374),(1480,8539350036507128457588257256054792),(1481,881448370804924729788666847273),(1482,313090353340523607580944737349355966767124),(1483,1582216129874555527191914881269764),(1484,103065206253218178899132452),(1485,8782738951750948502675624271486984),(1486,136904768561305),(1487,1517749360589324292),(1488,1139541013222342768),(1489,1139541012483776624),(1490,103065206235202130920636452),(1491,59489889687644416874026913983208169510),(1492,19275915559573569796012425065751937032),(1493,9372085521654668328988),(1494,107598678076773038303813667),(1495,9187455935386055524416),(1496,1121523862107324460),(1497,12751003671),(1498,76775681939150651088748752),(1499,9335047913369357680668),(1500,224496517633718386492145986908729745885438107503951876),(1501,139104999932061),(1502,542249776619250733435481800708),(1503,1139539913710731452),(1504,139654621479031),(1505,8707854107422026203217),(1506,125356943442068),(1507,1062976521022054601),(1508,1825610005946804666110940771565572),(1509,16711950549),(1510,1121523315238314168),(1511,8412688192243150422164),(1512,1523770),(1513,16711688349),(1514,138548465336348),(1515,1135043999657599035),(1516,1148557006153941176),(1517,9408960992109540114616),(1518,1139548159980765381),(1519,6896635824969637805081052951322644),(1520,128657491853352),(1521,102762974739760578751537172),(1522,12544308436063486500884),(1523,1139540462795399294),(1524,14499438111950129643524),(1525,139100905013276),(1526,16980123796),(1527,84628054292737532555853841),(1528,125907033751580),(1529,864785694038827049),(1530,8892344075504718520480),(1531,693273020434064475570141560849),(1532,12348350487),(1533,8892344075504718553248),(1534,1139548160853319900),(1535,1139514619774631960),(1536,1053962173800874068),(1537,9335183033460592312404),(1538,1135035763589218428),(1539,17114341542),(1540,17114341415),(1541,408383371633673373053801974378318516158480),(1542,732891939054749633958316810245),(1543,1022575349041176426090307477539),(1544,119686534126683053747281926),(1545,540417582215828345658828276470089175474182),(1546,131949918691368),(1547,140203706269889),(1548,9335183037309419749416),(1549,140202900938967),(1550,12953567382),(1551,1008909682972819484),(1552,106115556016156),(1553,1121519458960375836),(1554,1080967821934297116),(1555,102762974726249779869425732),(1556,66497856833787026402869393),(1557,107598678072269438676475945),(1558,126453837250588),(1559,14056833363716612849684),(1560,144294678971621859886364232303472342573062),(1561,16779067611),(1562,16711647389),(1563,140204511641767),(1564,703177749821822150881258446868),(1565,16711524509),(1566,1148555360108077215),(1567,16711450772),(1568,846777896558493724),(1569,9187307305603236020268),(1570,792301272474878625566500921376),(1571,1121524415689400508),(1572,9187509976388465950748),(1573,9335178533708785746077),(1574,107900909459610304393134148),(1575,84627943648315082530856985),(1576,1148550412170936464),(1577,20771662155537440301522509057554415676),(1578,732891938021731965830582026265),(1579,9408924972110828871878),(1580,107599010100150317097525289),(1581,1085473625417818272),(1582,49187115535251647763561996782059855880),(1583,12349448349),(1584,89464679944441726964629529),(1585,3992279881050162409759403015751275290189701128),(1586,8539181677871191242982996369244196),(1587,1148555359705088175),(1588,77078282337937483061772446),(1589,1022435876964696212),(1590,1130522268021661844),(1591,96721112518173455911616544),(1592,136904634204310),(1593,126939609415521811590152224),(1594,16711647295),(1595,500951473975629049350865408352281589841936),(1596,19275996696640531701791573239889805380),(1597,71335183677961896250147016),(1598,1121522214250184888),(1599,16711319589),(1600,2393596711475411624805697893744662),(1601,125359158362309),(1602,16711991449),(1603,2393579379407945935368289813577750),(1604,140204712935634),(1605,137454121836757),(1606,84630378686081858195890184),(1607,136905372639433),(1608,136904298897592),(1609,1139543212379906244),(1610,16712081637),(1611,9371783744745506840637),(1612,139104932896961),(1613,138554572021825),(1614,103064173001323283021479956),(1615,16980123801),(1616,139653010686105),(1617,16711663765),(1618,14295769261),(1619,1144052859925168224),(1620,16711852220),(1621,841837009925958029092501790740),(1622,140202833830078),(1623,8781690634859047362726),(1624,9408924974859943682249),(1625,1008923970248548377),(1626,16712081639),(1627,107598678099293235598630948),(1628,869298094726381744),(1629,12953297044),(1630,139100973129882),(1631,1058469072567173276),(1632,137454994415826),(1633,304564685535939171768556896278),(1634,1042401127466476660486119792713),(1635,9408965508355631825110),(1636,68010305578557651431817352),(1637,77078356133924276360954068),(1638,2535603290470288584192343247396889),(1639,1139547060871897309),(1640,123158188236913),(1641,2292179710789637620605844568965145),(1642,12349391007),(1643,107598235323386772274618404),(1644,89765140462371964467937312),(1645,14899929286),(1646,103065095572752086300434468),(1647,102762421346442267177754649),(1648,1139540461855711389),(1649,9335178537559022805180),(1650,628948804444721803117698023622),(1651,84630378686068663586553864),(1652,1139548160450666684),(1653,106115422945446),(1654,841834289289466077568756686868),(1655,8376927354313624386563727231098902),(1656,1144042962843959422),(1657,9372067513853228744804),(1658,1139548160450330797),(1659,130870057148278909912268836),(1660,106115624018070),(1661,1144036915731415198),(1662,9408956502806651158732),(1663,136355147104460),(1664,1053962173263740972),(1665,140200081891487),(1666,1121528812662235320),(1667,1139548160853369020),(1668,1121523865665151129),(1669,72846340916446986914766993),(1670,13540261456164526620678),(1671,1139543212648267964),(1672,102763306790159455309299732),(1673,8486502191235264479382),(1674,1085498367650930864),(1675,139104999809212),(1676,140204712763580),(1677,1080989268317118505),(1678,1144052859925168253),(1679,131956832239721),(1680,1080987062314213425),(1681,1135043461647204461),(1682,139654084427901),(1683,1032474637598514423531754258452),(1684,9408965508355698958553),(1685,125358553669749),(1686,74962293200718758890127561),(1687,1139548159779242141),(1688,136902151209124),(1689,14295769245),(1690,1148557008570163405),(1691,126456589303958),(1692,1315901874847417282657742030052764696332238889),(1693,139104060408001),(1694,16711647335),(1695,139100771778708),(1696,1148557008570065101),(1697,1540249),(1698,11007107220),(1699,1053968221517553861),(1700,9335174019114847609025),(1701,1139548159376588957),(1702,128657693253789),(1703,631425288764845945698136006820),(1704,1139541013557977306),(1705,139104127590618),(1706,140200283259030),(1707,1139539363418030293),(1708,140203505000658),(1709,136354878636151),(1710,1139547060871864477),(1711,9408956501706602660044),(1712,136355548995649),(1713,140204713033950),(1714,9408956498957420822718),(1715,1144040759390822424),(1716,905319193217540233),(1717,1148544910921769104),(1718,1035945572240908312),(1719,9224403481030506987717),(1720,9408970009756571443397),(1721,1085498367919587473),(1722,140204713033918),(1723,1139541012484030637),(1724,76473302856242410617045036),(1725,1117025214645706970),(1726,1117025214645616684),(1727,1144037465016688736),(1728,1144046261109710960),(1729,9335183035107242082328),(1730,77077913380520966692995232),(1731,106114550341785),(1732,8892393620597372362897),(1733,15065810493522157241639519092450553858255755160504258229567492),(1734,8671001163216125796516),(1735,1148548761762717847),(1736,1148557006153941145),(1737,5050916747929738007278519882948632),(1738,1144031966519025736),(1739,139103993389266),(1740,136904499888276),(1741,60453338465717368663490708),(1742,1080987064394842177),(1743,76473450461726245536760008),(1744,846789374619841371450957799494),(1745,16980074649),(1746,9335137994716479037604),(1747,8486403079599613861916),(1748,76776124651994073097543806),(1749,977366891314708508),(1750,136354744402037),(1751,19275915564526236795160171968593469476),(1752,972878684850667668),(1753,972895729361297556),(1754,13134644787066249257001),(1755,1031443076219478164),(1756,313093011431506091830683133980640276611094),(1757,14497276057),(1758,1080949680999505948),(1759,1026939476592099476),(1760,41376075482227801930694313531656560713),(1761,970568567251504534098876243974),(1762,6937109031476173162481815929937942),(1763,1117002665797935205),(1764,8412616112100734443564),(1765,881448370657337264749968433157),(1766,9335178529312349847717),(1767,107600485893721058859302980),(1768,1117002665797935145),(1769,626473528607690908850982633620),(1770,139103926198485),(1771,136904701452441),(1772,16711876761),(1773,9335106469518751998149),(1774,107603142211355223811235876),(1775,126034796807880085240053796),(1776,139104396091610),(1777,1144037465621479585),(1778,178283314409011058047648317444),(1779,9335178513916435472541),(1780,2941209),(1781,1008889887938060312),(1782,2335001),(1783,1139514072368521381),(1784,1139547603445751871),(1785,1144045712696983723),(1786,732891031327407791653662302216),(1787,136343804387353),(1788,136354475270209),(1789,14899937495),(1790,9187487465533329899585),(1791,4888645092908910103338716476342445),(1792,16711639197),(1793,136903627710648),(1794,1116976274834137129),(1795,16711663804),(1796,107598678076772488548032553),(1797,19608202276107172761179473008145014806),(1798,103367511472574634396393545),(1799,5132063720829440832407460107452569),(1800,9335169526510872682619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd40518a1d0edd 0x369c6dc801f0602 0x36e6430885310be 0x1ece22387b31165) (w 0x1de2459ca9d0341 0xcd41018e139736 0xe1c62f83211142 0x256c30f867510ce)) (q (w 0x137465a898504aa 0xc042b8801f0846 0xe1c2c08952870f 0x1ecc47e8387930a) (w 0x22cc422888705ba 0x38560d08b6b0d9e 0x68454e86d31081 0x290e2508a429c2f))) (q (q (w 0x123442b82871a01 0x1a9c3548d170b8a 0x172424688569c33 0x387623b83de9c37) (w 0x20fc54f80a316fd 0x2a7e65a8d9304aa 0x345c2e0848d06c9 0x1a3c14b86a70d52)) (q (w 0x68454f8e1696ff 0x16244c248b39166 0x153c4e14a9f8a86 0xac415b8243001a) (w 0x14345cf4d9384aa 0x149c0a48369074e 0x4417083390a46 0x1cf43af87790f8a)))) (q (q (q (w 0x60c3f18b911736 0x199c00f84230406 0x26d455740118602 0x30ec431808d189e) (w 0x238c49c8011113a 0x95421186d3103a 0x1cf44be8aae86d3 0x63453f81a71272)) (q (w 0x1c7c044899102f2 0x364c1b4827913ca 0x261412a8589137a 0x7c2118d1b09ba) (w 0xda4369894e86d3 0x2b8624e8ae086d3 0x215e345868d10ad 0x2e7e3548e1b0d4d))) (q (q (w 0x9e43f58ae110ae 0xb741b481a090af 0x26421b4c8b31c2a 0x270e69f89c30a9e) (w 0x223a6c9c6d311f1 0x1a341b24d779aee 0xda61b48d929c2f 0x2abc55b8b8716f9)) (q (w 0x313c38c897d1426 0xc042b88423011a 0x212c12a8010956f 0xaa455b88511012) (w 0x462b884dd0556 0x1c642e9897d1599 0x108c0468c4f156e 0x14246ef48518602))))) (q (q (q (q (w 0x6340d38c2d0e7a 0x1c7c65a899102f2 0x44428825513ca 0x185c33385710602) (w 0x80c5474011803e 0x217c44c8141189e 0x32d427182ab0552 0x3415b801104aa)) (q (w 0x1a345ad401196fe 0x128469786ad1a1e 0x9f413d827910ae 0x185c5bf800d0022) (w 0x5243c483a68023 0xb841ea88a70b76 0x1d7c5b485270672 0x2b2c4be8a130eee))) (q (q (w 0x1f8c39d873d0e86 0x68426e82030306 0x15c400f842305ba 0x69e15b86850602) (w 0x68470a82dd0021 0x68c2088b8a8023 0x261412a855f0cea 0x60c170875f1596)) (q (w 0x223c0a0808d0406 0xf5615582a910a6 0x149e12a8cb509c5 0x1a2c3468ae106c9) (w 0x214634d8b33111e 0x149a42bc5d106c9 0x21421eac8f507aa 0xadc1ea827904f6)))) (q (q (q (w 0xda40088b7f001a 0x22cc0d08e1505ba 0x1d7c622889c8023 0x504627871b0da6) (w 0x1b4c4314369856e 0xaa4006836907ab 0x2e82428c2ab052e 0x1a9c354848d0da6)) (q (w 0xc6429f48a78d1e 0x17640c48ae111da 0x1ab43468d50951f 0xf542508d2f177e) (w 0x229c0068a8f06d2 0x38621b4c3d310a2 0xf5613c868f1486 0x1ab434685d71a01))) (q (q (w 0x9ec2508d2f177e 0x2a3c1ea800d0fd6 0xda46c943d584f2 0x441e983d5192a) (w 0x22cc0d08e1505ba 0x209a008c1a115c6 0xda600881a1153a 0x1a21eac0111829)) (q (w 0x32d41238881031a 0x1bec06080a304aa 0x5040468bdf0f2e 0x1a618084230cce) (w 0x12841558c191a5d 0x10c4034887a90a3 0x1ecc439887f05ba 0x21444248369016a)))))) (q (q (q (q (q (w 0x440d08e1507aa 0x32541ea401193e2 0x105455740118022 0xda609d8dc280d3) (w 0xc843cc8b031439 0xf04557878d07ab 0x1eec6e78c3e90a3 0x199c42883d50112)) (q (w 0x229e1e083010a12 0x34ba459c5970a31 0x111c5724a1d8556 0x23464e8aae9487) (w 0xa62547c4230282 0x94c4e34aaf8ba6 0x31255bc2b1138f 0x2340604acd9766))) (q (q (w 0x2cc02f40c18282 0x2ae61298ab89667 0x194c1ef4b7d913e 0x2ece0e988649717) (w 0x34725dfc37d0635 0x1a3c13a4bdf8d36 0x305634486a884eb 0x1db23e0c66d0f81)) (q (w 0x19b470640138026 0x30661568de68edb 0x372a616c66b1b41 0x19b46774c458cce) (w 0x33be0958d9a993b 0x83a643c66d190d 0x19b46e2420f85f2 0x32063368c8085f3)))) (q (q (q (w 0x36ba632c66718c9 0x19b45d34d0f8cce 0x163e333858e974f 0x2f6a616c4131859) (w 0x1a2459a4bdb84b2 0x343e2b18d0e966b 0x36ea386c3c30e19 0x1bec6274d1d8872)) (q (w 0x151c1e185a69b27 0x6144be8a1307ba 0x313c53f871902fa 0x2342b784230602) (w 0x6160c18cd282fb 0x3a2a3c42f0645 0x2aac58d45a78226 0x32d44214a7f9ace))) (q (q (w 0x32d46c04cd39082 0x29fc6698aab1782 0x4455b884294ff 0x271e4e388429557) (w 0x1b4c3578cd31acd 0x2adc1298a7e956f 0x2aac15886d30d5e 0xc242dd89f694ff)) (q (w 0x3cc37b86e313c2 0x6b40d781b101ba 0x2782079ca5104d6 0x16ec2d687951c3a) (w 0xbc62289f70f86 0x1bac37380910616 0x17d40f443098306 0x33a0f4c1ad0322))))) (q (q (q (q (w 0x33e04980a91692 0x3cc32b82270611 0x254428485650306 0x4cc09b8145019e) (w 0x384448b88e5103e 0x150c155886504f2 0x227c10181e90eaa 0x2a5414b8bd10552)) (q (w 0x25e2079c6d312be 0x15940c18523188a 0x2a448341378a12 0x4dc4a880cf02ca) (w 0x9ac0d781b101ba 0x245c472881f14a2 0xaac43282791c22 0xaa444f829717a2))) (q (q (w 0x260a067c543152a 0x9e43dd87c501e6 0x2a54154889f0406 0x4da079c6d312be) (w 0x19640d183c3031e 0x207c06787571596 0x1424708891711ca 0x25442b28c2b0306)) (q (w 0x227c357854301a6 0x4da067ca950552 0x16411384db08ae 0x239c0678e0f1b66) (w 0x23ec1d884490126 0x3cc2918c2b0602 0x245c472881f05ba 0x1424101829717a2)))) (q (q (q (w 0x34c4a881830aca 0x227c16986af0a86 0x1b4c4af8a950552 0x34c6d680110342) (w 0x68435783d305a6 0x150c369801112be 0x443678965110a 0x210c12980111086)) (q (w 0xa5c4d440cf8022 0x210c35782d3152a 0x25640d086d312be 0x33c36789650022) (w 0x4442182530022 0x2a9c49c40cf94fe 0x347458d40d39082 0x1abc0698cb51ace))) (q (q (w 0x954067866b0da6 0x36ec2198df881a7 0x33c06988431782 0x26461f40cf8d5e) (w 0x3ce54e8ca081a7 0x20dc4218bcb1bd5 0x2a6c6504137819e 0x51609b86af05a6)) (q (w 0x328204ac4990129 0x32820f4c6af087e 0x24b44b281e9012a 0xb4c3678137028a) (w 0x283204ac0cf0d5e 0x174451e40cf8552 0x9541298842826f 0x351c1f34095812a))))))) (q (q (q (q (q (q (w 0x18f42e9889e828b 0x36020f4c1fb0406 0x24ba16ec6af0da6 0x2c6a184c0110d9e) (w 0x196612a8cb5137a 0x19a43678cb512b5 0xfca184cb6b0612 0x25b21e2c459078a)) (q (w 0x10ac4f8445984aa 0x1d5e36d887c8dc7 0xc22473c6d91105 0x2522184c2551922) (w 0xc2636783090daa 0x27924b6c2551891 0x8340d449798112 0x15a44394983803e))) (q (q (w 0x143c2a249a98ace 0x27de2e685388a1f 0xe9a367c6cf12c9 0x1b3a1d3c6f10f0e) (w 0x16bc3c143098612 0x37c418446cf8b7a 0x1c7c6f7818a8f07 0x1b546ce4787852e)) (q (w 0x1ab42e88c0094ff 0x24aa555c68b0d1a 0x1f8a16ec2dd0022 0x300a55bc20319b2) (w 0x2b845068b1b8d16 0xaac5554b498552 0x50442c8bb7143a 0x2d24449827b156e)))) (q (q (q (w 0x21e4493824d003e 0x1b4c16e86590022 0x23ba50ec4dd0d5e 0x2aae3578d950022) (w 0x1b546bf80111249 0x28763578aab143a 0x2252555c2a916c1 0x28725a4c935156e)) (q (w 0xaac22c4b619796 0x2dae5b08a7e88b3 0x2aac506868b1ba9 0x9f455b88970552) (w 0x2e3436a894110ba 0x1166126801f08b2 0x2dac22c86d510f9 0x23ca22cca1d16c2))) (q (q (w 0x287422c8bcb0daa 0xc2404a878717a2 0x1b4c16e44598f06 0x325453f8c951796) (w 0x1a2c346814485bb 0xb7422c41458cba 0x29fc22ccb8705bb 0x1e1e65a89428f07)) (q (w 0x1e1a50ec27b156d 0x1b5449280110cd2 0xb7437184590f06 0x34fc1f286a88023) (w 0x69c44f42dd852e 0x2dfc13c82a917a2 0x1b4c0d0895f152a 0xc2404a892d1b5a))))) (q (q (q (q (w 0x254447d881f11ca 0xc6a0d3c011110a 0x1aa222cc3ed0f4a 0x2f040d38499052e) (w 0xc2434786af0022 0x1e1e369895e8f07 0x50455b4a7f8022 0x2aac155889f10ca)) (q (w 0x2a5413c801f049a 0x1e0c5e882b714fe 0x25444289510932 0x445e081a711f6) (w 0x446fc83090d5e 0x1e0e6fb8094834f 0x2a543c34a7f8022 0x2d8618482970f0f))) (q (q (w 0x80c4424b6b8022 0x445b58df8976f 0x19743458dd296d7 0x24b4044849912ea) (w 0x1d7c38d8c4f018e 0x221400f820305c2 0x504369895f0b96 0xaa4155889f10ca)) (q (w 0x25449d841d04f2 0xc240d3801111f6 0x29fc5b58bd1056e 0x37e400883090f0e) (w 0x7c50e41a78022 0x254453f888516d7 0xa5c5e888bb11f6 0x21940a082a9113e)))) (q (q (q (w 0x4404a83090556 0x109c0a289749797 0x1c6c627892d0932 0x221410182e10ebe) (w 0x257c5e58a7f0b96 0x227c43281410da6 0x9e445d82a90556 0x69c00888fb012a)) (q (w 0xc2400887870612 0x1c445f48268828b 0x69e00780a7035a 0x4600881451bf1) (w 0x60c290414595c6 0x25d622089f08f0f 0x27c253fc4411545 0x37f40084bcb886a))) (q (q (w 0x328a0a2c6d5028a 0x65c12a899103ea 0x197c3904be99322 0x312618883649807) (w 0x251a4f6c25513d9 0x5143c14ca38db6 0x334e04c8db68f07 0x251c66cc6db12c9)) (q (w 0x1b545b089469a3b 0xade15b8bd1028a 0x6b42d685f30e5d 0x5c53082f3041e) (w 0xdac34380c117de 0x25f439b871b07ba 0xb843ad875d0ebe 0x2394008832d0406)))))) (q (q (q (q (q (w 0xf040a28917103e 0x221404a808d0282 0xaac5e8889f10ca 0x2a5413c82970552) (w 0x257c3c183091c22 0xadc179c1450da6 0x251c217893b1782 0x4435784110daa)) (q (w 0x5144968dad12a2 0xc42c6835687bb 0x3e407e8cff01ba 0x12742468b251872) (w 0x239425884fd08e2 0x1ca426e808d122e 0x288c4ac435792fa 0x17ce35786691782))) (q (q (w 0xd5c3ae8bb705c1 0xd5e13c83b10282 0x18e4352868b0c29 0x131402a807314ae) (w 0x1b5627e8505145e 0x17d4016803111c1 0x1adc07e8c390d0e 0x200c394897d0e36)) (q (w 0xb843ad875d0ebe 0x123467f858d176e 0x256436a8471093a 0xb4c179893b1446) (w 0x254448b80b50d5e 0x3844046814101e2 0xd5c1d885f304f2 0xa5c5e882a9113e)))) (q (q (q (w 0x1e0c1ee82b7152a 0x24b4369895f1b5a 0x25400881450612 0x3740168c3085e7) (w 0x3e407e8c390bea 0x1d7440187290d6e 0x2edc2c682e10eb6 0x11c424e848d19fe)) (q (w 0x24ec51189590daa 0x17cc1ab82f3082e 0xa5c1548bd1113e 0xec47088a9504f2) (w 0x4405a86af05a6 0x257c48b881f11ca 0xf743c18dad0da6 0x5040788309056e))) (q (q (w 0x5144968095011a 0xade0a2892d0342 0x21941558a950341 0x1b4c4af8309056e) (w 0x2b4215bc145125a 0x2d2c49d8b77082e 0x14c039897d05a2 0x8a4170821f0eba)) (q (w 0x1abc16988bb052e 0x25404681410f06 0x18d40f781fb04f2 0x2a541d8863d03aa) (w 0x23b429c82fb1b4a 0x1b4c4af85830b96 0xadc0088145125a 0x51449681a10612))))) (q (q (q (q (w 0x2c3c1d18bfc812b 0x6842e588ed0942 0xadc184809510ca 0x51449686d312be) (w 0x297c1d140958022 0x68621d84990cba 0x10ec24c8c031381 0x51418480950342)) (q (w 0x5146fc40958022 0x4dc3564095812a 0x68623a8c26826f 0x2ff20f7c68b06c9) (w 0x292215bc68d091a 0x1472179c88b0512 0x68410785231162 0xd5e3458e168613))) (q (q (w 0x29421eec5cb0d4d 0x1c322f9c227035e 0x22222fac68108ea 0x381c4a346818d2a) (w 0xe461c889548d6f 0x392369ca471275 0x38044b346d5852a 0xca386c69510d2)) (q (w 0xdb41eb40338e06 0x6040bd80330906 0x1d343c881c9038e 0xf0433288010ff6) (w 0x2045734033882e 0x237c40b89e08393 0x1cbe15886d48e07 0x1b4c07c8a1f1649)))) (q (q (q (w 0x21944a3808d090e 0xa466447838cca 0x180c3388945088e 0xec0e785190a9a) (w 0x17c56282390cc2 0x6ec03e8085036e 0x11a409481f30b42 0x3643c186c50d86)) (q (w 0xee05a827304e2 0x28c6aa869703e1 0xf0420b82771552 0x257c3c186d301b2) (w 0x9da03ec865128e 0x1f43618b090392 0xac4397803b0526 0xb5416b86d90db6))) (q (q (w 0xc041c8403b85b6 0x25f459283d9127e 0x2342438c4f0e32 0x222436a807d90d2) (w 0x259c3d988ff0846 0x2d401d894b1a4a 0x1994158809505a6 0x3c4386403b8db6)) (q (w 0x108c03e80950076 0x34944b387b311fe 0xec34a86811296 0x25416980b50db6) (w 0xe4575403b8cca 0x33fc0dbc49f00fb 0x181c2ff889100be 0x1b143618cad099e)))))))) (q (q (q (q (q (q (q (w 0x15440cb41bb92be 0x9544c2824303ee 0x100c4f841f18d86 0x18420f9cae70d8a) (w 0x113c26b858706c6 0x27c4410812d0aa2 0x2b9c36286c3130a 0x41213bc2550486)) (q (w 0x2194448849f0072 0x28c040807b1552 0x33fc69b839180be 0x133c30186070bfe) (w 0x1b1436183c1082e 0x251c4af8cad0da6 0x1b4e3a783368d03 0x1b6416b81f10d01))) (q (q (w 0x24fa340c2b10db6 0x23fc4ae86d5914e 0x157c208843112aa 0x252c3d98659196a) (w 0x34944c289f113aa 0x1a044b382550db6 0x1a0604a82d3016a 0x1b1436184cf18a1)) (q (w 0xe2c4d389048e1b 0x19745228d128e5f 0x127c4ce47838996 0xa9c01e48039122) (w 0x14043038890807b 0x175444f488b8d8e 0x22c60fd82030c72 0xfd46ad831f14c5)))) (q (q (q (w 0x21fa45dc3c114a6 0x27545358881114e 0x220c43d8873196a 0x23864c2855f04aa) (w 0x216c476cadb1b71 0x28be153818a943f 0x1ec0838a45846e 0xeac24f888b09e6)) (q (w 0x275450f83651493 0x2b9c3488693196a 0x10444c2855f04aa 0x113a50fc9f1088e) (w 0x297e2c389f1170a 0x1a7400386cf0229 0x25f43fb80fd07b2 0x2aa438c83c30e52))) (q (q (w 0x121c04686650182 0x30346da811494c7 0x1fec39687450f7e 0x1c9c07c4a959002) (w 0x27841e180dd08b6 0x254454a869d0b56 0x1cc57e8b0f0abe 0x108c28184fd11f6)) (q (w 0x121c2618a630822 0x1bbc43287ab011a 0x2ccc0308803097e 0x180c4ac87830146) (w 0xfc426586c70c0e 0x196c33282b1012a 0xad4159827f0cfa 0xd9c48b881f11ca))))) (q (q (q (q (w 0x1a4c3488cff0756 0x17342c544c3928e 0x7ac0ca8d150c72 0xeac22885051122) (w 0x33dc3e245ab893e 0x1c9e2b28db50306 0xf62ea82130079 0x17d62fa80171771)) (q (w 0x20043ff86fb0e9a 0x71c3a687308f57 0x11d44f0850b0362 0x1f742fc87ab0d3a) (w 0x184082805101b2 0x25c448805f0706 0x1c9c4ac81951962 0xf444f85b90306))) (q (q (w 0x6f42d58b0f12a2 0x19941e980b5031a 0x245c40f88e517a2 0x105c442836712be) (w 0xf624f80f11276 0x254439b8b071ab5 0x1bac47d86e7161e 0x5c062801b003e)) (q (w 0x22ec3d1879b0df6 0x1ae401e82490146 0x127c44584b1099e 0x2f4433e865b0cca) (w 0xeac48b881f11ca 0x257c349869119fe 0x24ec20b83c1110a 0x1bbc06e86ce8037)))) (q (q (q (w 0x5c5fb80f9022a 0x27143cb86fb0e5a 0x21940468487164a 0x24ec1e084170036) (w 0x257c1b388850986 0x207c48b8cff128e 0x1994158809511ca 0x1a0434886930cfa)) (q (w 0x2f4415a82b304fe 0xb5c36c86db0076 0x238201dc2d905b6 0x27c45c38411088e) (w 0xeac24f888a807b 0x2aa456189a480a3 0x1be40624115811a 0x45450f88f9003e))) (q (q (w 0x157c2088447031a 0x2e1c05180810486 0x2b9c12a898513e2 0x297c4c2403d807a) (w 0xb6401d803d128a 0x1b6c36c82d705b6 0x1a0415883d3016a 0xf626580508077)) (q (w 0x1ae408ac2130c71 0x157c36a41bd899e 0x26144de89550846 0x32d44ea88ff12ba) (w 0x95405a87b30cb2 0x2541698d2505af 0xb6436d894a85b3 0x25401d8967012a)))))) (q (q (q (q (q (w 0x33fc1b389e08077 0xb66472881f122e 0x2bfa1c1c9050e05 0xf467f44c38af6) (w 0x1a4c4af893b10ca 0xe34397403d8d22 0xcc403080128b57 0x12c426789a700be)) (q (w 0x1a2434a88bc8663 0x1a062ff83648cb3 0x345c35485a11025 0x3e2367c2710d86) (w 0xa5c36746d588fa 0xac45c289648d9f 0xac4367803b0df3 0x24ea32cc03b0cb2))) (q (q (w 0x24f465e808115ce 0x2f4401d82b10cb2 0xec37c893c8cb3 0x5ec0c78b5c8d9f) (w 0x1c64394898d0df3 0x34dc05180c10e2e 0x219444f808d110a 0x289c15582a908e2)) (q (w 0x1542688a570d4e 0x1354362895900c2 0x207c4af814b144a 0x7cc4a3891711ca) (w 0x1c0e04a86f3148e 0x1cbe2b781830345 0x1c0c0f986dd128d 0x1c0e04a86f3148e)))) (q (q (q (w 0x30543618b410d01 0xacc38146819896 0x196636786590562 0x261427586230d49) (w 0x1b0c362827713e2 0x1a0615586808e07 0x30fc35282a90fad 0x1b1403d84eb13ca)) (q (w 0x2b9c13b89f1130a 0x1bcc32c893b04ef 0x2541e980b50d9e 0x2e1c4a446598562) (w 0x251a367c93d12ca 0x24ea39bca4703e6 0x1b3c379873713e2 0x25432c84110842))) (q (q (w 0x7c232cc03b0562 0x7c601d89650562 0x161c4338a49089d 0x19cc4ea89f10c3e) (w 0x2b9c040825507a6 0xb6c0624737816a 0x7c0d487431526 0x317c4508209110e)) (q (w 0x157c30f88fd10ce 0x25244f88985088e 0x63457380a3082e 0x1cdc4b082550486) (w 0x326c01d82b107e2 0x1a4c3488c050e6e 0xfc4158896503e2 0x77a0f8c03b0cb2))))) (q (q (q (q (w 0x2345c441df8556 0x289461b42db8282 0x1cde573824912be 0x356c43284b105b5) (w 0x289438186810d8a 0xf041f883d3016a 0xb6e04a86f3082e 0x28c16d827712bd)) (q (w 0xac41e980b50e6e 0xb6e04a86f307e2 0xd92340c2a91401 0x9c42348d170b42) (w 0x1b522d0ccbd052e 0x52c04680c11bda 0x1a9c2ca8d5c8e07 0x33fa3d5c2ab1776))) (q (q (w 0x1f5e68b86a70b2a 0x2b2c1d287e10c41 0x1694397856f02fa 0x34d435289511b5a) (w 0x1bcc1e98367093a 0x207c4728917012a 0x2ce40cb43a589ba 0xaa444f83a519fe)) (q (w 0x184377878b0fae 0x245c65684cf00be 0x21942f286c5103e 0x20840c686c30f56) (w 0x92444280950de6 0x2543798277149e 0x25421d2c0b507a6 0x284c2898885072a)))) (q (q (q (w 0x20c38c8d5b0cc2 0xe9405180c11712 0x32b43eb82a9113e 0x50404686dd128e) (w 0xacc15a87ab10ca 0x1b0c25885a117a2 0x9dc20b83c10d8a 0xac41f880950de6)) (q (w 0xb6e16d80b507a6 0xd922d0c2971661 0x1a9c24a878b8b2a 0xaac3618bbb1a2e) (w 0x345c3c586a68f57 0x1b0c3548b410f17 0x1f7661b82488faf 0x7c632c82db03e1))) (q (q (w 0x9da0e4c1c904e5 0xac41e9888503e6 0x7c412688870de6 0x7c604a80b50076) (w 0x108449d8a47128d 0x28ac2eb8a3283e7 0x12742ee8a2684e7 0x1a9c2cd8cf085b7)) (q (w 0xa5c2d080e91a2e 0x18c2d340e9997a 0x1cb406080f901fa 0x18e04681410df6) (w 0x25449f8b8712cd 0x18c06345a183e2 0x21da031c08d0df6 0x169e13c827b04fa))))))) (q (q (q (q (q (q (w 0x1e5c55e86dd19e5 0x11c4434808d00c6 0x247c35386a50556 0xacc4a584210296) (w 0x27c421a88ff130a 0x3a445f85a712ce 0x1bcc1e982b10b42 0x25449f803b12d2)) (q (w 0x14a445940e983e2 0x90c330854f01d2 0x261412a8ae707fe 0xac449f896713e2) (w 0x7c401d89690de6 0x7c404a8ad3012a 0x50404680f881d3 0x10d61df897e81f3))) (q (q (w 0x16860f8809512cd 0x168232cc2ab0d4d 0x7c401d896915be 0x7c404a8869012a) (w 0x5dc0bd88888fff 0x9940168643131a 0x3e407e8b2504ce 0x1c64549872912fa)) (q (w 0x90c051818d0182 0x228c159825515ce 0xac414b82a9117e 0xec4b4891f1046) (w 0x3a420b81f111d2 0x2340a080950b42 0x1a94238802d8ffe 0x7c44b486f30d4e)))) (q (q (q (w 0x16820bbc0950076 0x1c6c060426598ea 0x22244c1896284cf 0x2a3c56a89551516) (w 0x63406088ff0e3a 0x90c05184470abe 0x95457389f1130a 0x1a8c016847d1296)) (q (w 0x7c44b482b104ca 0x168407484170076 0x2b4c0bb87ff012a 0xb616a809503e2) (w 0x17fc1b2849f17f5 0x10844a3403b8d82 0xf636c803c81d3 0x5de5fa845109fd))) (q (q (w 0x123c67f86910075 0xee448899d1006 0x1a54072c2cb01c9 0xf601e8a4683e3) (w 0xf4166803b1219 0x251c432893b0996 0xf636c895f0db6 0x2982132c195195d)) (q (w 0x1e643a288bb181a 0x1eec3e2818d031e 0x105c1f88db50e4e 0x17540de42d58aca) (w 0xb544ac41bd8756 0x239448b81e104ca 0xf4c05a83f108a2 0x1f603e805e84cb))))) (q (q (q (q (w 0x1144587895104ca 0xfc409981490a0a 0x12c424f80b507a6 0xeac4588051099e) (w 0x6546ad42d5910a 0x6c0528a531176 0x12c420b83f103c2 0x32b43488cff00a2)) (q (w 0x224403e45a192be 0xb843ad87990b42 0x22c40de889f05aa 0x1441d586b9099e) (w 0x196c3488cff093e 0xb404a8cad0376 0x1f60f8895f110a 0x8e42d185bf0315))) (q (q (w 0x2f120ddc0970372 0x21940dd85150e2a 0x6ec1098b268377 0x131c35f81b719fe) (w 0x224401d83b70d7a 0x1f416782cd121a 0x251c4af803d03e2 0x1f643286db0db2)) (q (w 0x25920dbc59d16d9 0x52400d407d80fa 0x78430b8095008e 0x1b6c4a380550e1a) (w 0x99458789508037 0xfc41e980b508a2 0x1a4467f865b0c0e 0x11e65680550e1a)))) (q (q (q (w 0x4cc17088b90b41 0xeac00d80470a0a 0x1c343488cff093e 0xfc4101809500aa) (w 0x1b6c4a38cad0c2e 0xe4467f401b805a 0x1b0c30185ff0fba 0x1c6c2fa4047995a)) (q (w 0x1d743af87630e92 0x6ee101802d05c2 0x1e6c39e80bd07e9 0x6b423a82d8817b) (w 0x1fdc0e3869d0362 0x6ec09d80bd0e92 0x1c9c4ac8c57063e 0x254406c85b90306))) (q (q (w 0x8ac0c68b0f020a 0x1f2c122824908a2 0xd9c24f83910072 0x11c32d869119fe) (w 0x6c448805f00c2 0xf4c05a84b1099e 0x80c47289170cca 0xf420b83c107e2)) (q (w 0x32b4153889f110a 0x2f4434186db128e 0x33f200dc865052a 0x32b400d86c700a2) (w 0x6e43286db128e 0xe62e685830c69 0x1c6c00b8d8b0d39 0x1d743af87490fee)))))) (q (q (q (q (q (w 0x1a0c332802d05c2 0xc2c0d040478406 0x6b40e682d9172e 0xcc3a687910362) (w 0x245c33288010ff6 0x16e420b881f11ca 0x36d42fc40518306 0x1d1c3a587350f7e)) (q (w 0x1f7c28581b11816 0xda437789e10e02 0x4ec2dc82030d06 0x149418586e4820b) (w 0x9a41368655044e 0x1d1c3a587550f7e 0x11d408281ad038e 0x11c09d80510d3a))) (q (q (w 0xe44a885b90306 0xd9c24f87cb08a2 0x2541e980b506ba 0x207c47289170cca) (w 0x105c1f8820310ca 0x251c1db80610c2e 0x14601686830db6 0x16fc28a81b90b45)) (q (w 0x1a742418046820b 0xb4170875d0fee 0x11e10186830cca 0x141400f84711015) (w 0xf4c05a845111f6 0x1ce40c980bc8377 0x6b46da8c110026 0x1fdc01987bf035e)))) (q (q (q (w 0x4ec1e082030ff6 0x105c2dc8183008e 0x1d5406f826c8027 0x1c940d681c70e8e) (w 0x11d424186e913c2 0x6ec19680130d3a 0x16e40c180470276 0xd942c6810512a2)) (q (w 0x131c35e86bf00a2 0x18401d83b70962 0x6c166890d1122 0x207c47289170cca) (w 0xb434186db128e 0xf420b83f10406 0x2f44153889f110a 0x25946b08865052a))) (q (q (w 0x2e1c3ab401380fa 0x161c470401b90f6 0x954019c6170ce6 0x226451c88a68077) (w 0x239a023c89b111e 0x6c1f884170076 0xb2c121401b8026 0x14636d8b188077)) (q (w 0x80c6da8b9b0f89 0x24d461d889500fb 0x95465a89d5126e 0x7c4c2855f0822) (w 0x2f64f8844711e2 0x2f605e86d91271 0x1402023c255008d 0x2dc1cc8b2508e2))))) (q (q (q (q (w 0x1db41fc83370962 0x4cc1e0866d0642 0xc042dc878681bf 0x1e8c3e280df129a) (w 0x7c5cd87790f2e 0x304c60841338cca 0x1f140c781910e8a 0x23dc47a8db50e4e)) (q (w 0x4cc46d88eb1022 0x36d447a41338406 0x284c5c8801f11ee 0x4cc170875d0ebe) (w 0x275461d80470406 0x111c2088255196a 0x2f44c2855f13e2 0x1e8c06f4047805a))) (q (q (w 0x2e6c17087790f2e 0x255c44e801f0406 0x199401686d911f2 0x834612896c8267) (w 0x1b6447c41938406 0x1d7c0c98b91003e 0x9542c48c3b0266 0x157c4f884470822)) (q (w 0x148205ec0bd130a 0xc040c18b9b0f8a 0x253c00f82031626 0x95461d88f9113a) (w 0x11c05e89cf0db2 0x261420884470abe 0x11e12a8b8713e2 0x23cc00f807d1845)))) (q (q (q (w 0x104436d89411286 0x15ec4f8855f0b0e 0x14412a867313aa 0x27544764047808e) (w 0x216c20b8255196a 0x218a03ec9850abe 0x27c4223807d0db2 0x217203ec047170e)) (q (w 0x6c023807d0db6 0x11e443801b8026 0xe8406f861b13e5 0x256c50b832100fb) (w 0x16d40c240bd882e 0x2f42bb89530267 0x1e5c3d187cf05c2 0x2e6c4b0875f0ef2))) (q (q (w 0x23f400f83871722 0x261420b84470abe 0x13745c386cf13e2 0x2f61018255005a) (w 0x1fba0c2c5870ce5 0xb340cb41938ad2 0x28c0ddcae7048e 0x61464d41bd84aa)) (q (w 0x2b2c62e801f11fa 0x1084170875f0e36 0x80c05e89490296 0x95462f88a1008e) (w 0xb4009801b10ce 0x155c2008b4c8027 0x1fa42bd86030ab6 0x2434348870c8037))))))))) (q (q (q (q (q (q (q (q (w 0xbf41d3404799fe 0x19ca05ec335066e 0x1f720f8c57b14aa 0x2f2132c6c5163e) (w 0x1cf43b881a90322 0x2dc5f1426d8ad6 0x1e643b683f90982 0x2f4377876f0f5e)) (q (w 0x19b419083c10846 0x1e643bb80de816f 0x6440d4873b0e86 0x4ec136897d016e) (w 0x7c21184dd012a 0x16aa05bc3210ad6 0xc8405b838915f2 0x52400f84170ad6))) (q (q (w 0x2f626986c4816f 0x37e165869504c9 0x1a6450e8203016d 0x2dfc2938667001a) (w 0x216c4308adb10be 0x9545c38cb513aa 0x1ecc4248853003e 0x202401680b50c2e)) (q (w 0x2e7a05bc09503be 0x99634c884b1a32 0x218456d8da700f9 0x1f3c3af89cf05c2) (w 0x217c3bc87970f46 0x7c0998b9b1722 0x111c2af88531092 0x27c44c2885b0822)))) (q (q (q (w 0x9941048255170e 0x77c43280b710c6 0x25400986f3005a 0x2de36e895e80fb) (w 0x253a099c5131865 0x9b65d08a3b0b82 0x1b0433083cf09ad 0xd94167878b0b2e)) (q (w 0x1a9c68b87d7092a 0xaac04a86f31776 0x2cd216ac07d0026 0x214c00f8ab70d32) (w 0x21244ea818510be 0x218a1b4c255130a 0x4c1b483878dba 0xb442e8b8d10ca))) (q (q (w 0x1f5a009c07d05aa 0xa6e14d807d8596 0x238216acdf70025 0x26f420884470db2) (w 0x93412582d50cea 0x4c12687570026 0x19841fe84d685ab 0xd943c585970d82)) (q (w 0x12a424a82cf0d4e 0x77c5dd87ab0556 0x1bcc44286751092 0x92c04a82d5110e) (w 0x313a009c013049a 0x102216ac2e1131e 0x174416f43698a8e 0xe462e087b685bf))))) (q (q (q (q (w 0x2544180856318a5 0x336a1fac5a50b9a 0x5742658b470646 0x11d65db889e87fb) (w 0x6d2254c1fb1346 0x25f41ed83c306b2 0x1c6c1348c390182 0x1d743af87550e52)) (q (w 0x1994046802d0eb6 0xc8a0dac683090e 0x2c41a0c40f0682 0x7ec31e83cf06b3) (w 0xff41bf81b505c2 0x245c40f8141005a 0x132c1f8801311ca 0x13541db806102ba))) (q (q (w 0x259452382cb17a2 0xc4c444c186ce 0xb8406380fd03fe 0x1d9437d872d00c6) (w 0x195c11383db0f2e 0x50401683670982 0x239448b881f011a 0x4c4b284870cca)) (q (w 0x2f4426a806107e2 0x1caa260ca470596 0xd0407e80a304ce 0x7ec254863d0056) (w 0x99e243808d0282 0x1fdc07e836f0d39 0x5043ae81b50e52 0x1a0c2438665011a)))) (q (q (q (w 0x7ec1ac863c836b 0x18c0f1826886b3 0x1a743fa88010eaa 0x6d417083590b4a) (w 0x245c40f8141005a 0xfc4243866511ca 0x25945e8868300c2 0x28c1b4840e80c7)) (q (w 0xf3403186571552 0x259400984c119fe 0xb2c0ae84cb0dda 0x18e26a83b7148e) (w 0x1a740f1859105b1 0x1fdc17082691872 0x1840da87550e52 0x195c1e187170e32))) (q (q (w 0x181c55480c100be 0x1e0c36380a30166 0x207c0468141005a 0x121c33288e5122e) (w 0x19f426586ed07e2 0x2ce34a8bd10d26 0x2cec1fa8b4711f5 0x197424381fb04ce)) (q (w 0x33fc1d586950cfa 0x256426586ed0d26 0x4c05986bb059a 0x6d44be89d282bb) (w 0x5740dac2e10eba 0x1aec030821b055e 0xb416980b3121a 0x207c046814101e2)))))) (q (q (q (q (q (w 0x121c33288e5122e 0x2f441f8801312ca 0x1bb43498cff0d2a 0x1840da40b38996) (w 0x1b1c442890d1162 0x50401680b30c06 0x239448b881f011a 0x4c4b284870cca)) (q (w 0xeac34a8bd107e2 0x132c376869319fe 0x5762088dfa8167 0x2ca031c4cb00c6) (w 0x18e265806302ba 0x1e641e0841701bd 0x199449d8b250f1a 0x4c4b28487011a))) (q (q (w 0x2ce4af80631ab6 0x70c3f382271311 0x1a0c06e89c5158e 0x207c1b380b317a2) (w 0xf043c688e5122e 0x1d94170806701f2 0x1bec0638003005a 0x1e5c39680fd082e)) (q (w 0x234332893b164a 0x4c0a08965090e 0x25644af80631ab6 0x1a5c1658d648167) (w 0x26245638c0e81bf 0x3744e281c306de 0x2cc06f8bd10d06 0x245c40f8d5b12b2)))) (q (q (q (w 0x3e41e0878d11ca 0xb43b282e100ce 0x105c37d80c70006 0x2c943cb872d01fa) (w 0x19944af80631276 0x5044b28487011a 0x16944e240b38026 0x2f441db86830c72)) (q (w 0x180c36182cb121a 0x7ec20b83c10166 0x2c943cb876505c2 0x19944af80631276) (w 0x5044b28487011a 0x1bc2059c02d0026 0x89c37f826903c6 0x70c1b78989006a))) (q (q (w 0x19f434a89c517a2 0x3f403380030166 0x1bec39682e1018e 0x1e5c05287550eca) (w 0x105c5928aa90f1a 0x121c031893b0782 0x50401689650cca 0x245c40f8013011a)) (q (w 0xff2031c95f11ca 0x132c3768601091a 0x11445ee834a80cf 0x188c312806d09fa) (w 0x289c0bb86c1121a 0x123415b84c7195a 0x19c19483d3016a 0x2ce6d68b2480db))))) (q (q (q (q (w 0xb843ae897d020a 0x11c431c81fb0426 0x17fc02a8053076e 0x295c30080470d4a) (w 0x2340a0802d07a6 0x19c49d82df01be 0x11e00980950de6 0x11c2638b0d00d9)) (q (w 0x2544af80630de6 0x18e486870c808f 0x19e66d85531835 0x17c486860f0d85) (w 0x37e09985de80db 0x1982082c6d912c9 0x227c10482e1086a 0xb340db86108267))) (q (q (w 0x185c2658a470d82 0x25402381050de6 0x18440f083a482bb 0x25437986c30c2e) (w 0x5dc3068d3682ef 0x12c45c480a3014a 0x2340a086c30d8a 0x4c02381050de6)) (q (w 0x24ec1e08d5b012a 0x5fc6f2417782ba 0x64c65b80c70616 0x25f4509871b140e) (w 0x824170875d0ebe 0x36b44a8889f0c32 0xb41e98d3505b6 0x11c082808d0282)))) (q (q (q (w 0x2564472881f0026 0x2434030815d1276 0x1e1463b417f82ee 0x1d9c3b085ef0f12) (w 0x11dc24282e113c2 0x186444f81330412 0x16342e485970ac2 0x33fc0528dad12a2)) (q (w 0x12c42638b891376 0x2340a0802d07a6 0x25437984dd0026 0xf044728917103e) (w 0x64e2d2890d00c2 0x5fc0c98b8f0d81 0x1bcc30b8a270b4a 0x256404a8047020a))) (q (q (w 0xb340ae8d5b1276 0x6cc4f0417f82ee 0x191c1b6897704d2 0x19041ec80dd000e) (w 0x30e407c80fd164a 0x1d743aa872912fa 0x163452782e10eb6 0x11c424e848d19fe)) (q (w 0x24345e8806102fe 0x57449d81770596 0x4140468141005a 0x245c40f8013008e) (w 0x132c6fd415d91ca 0x57420884171276 0x15b41808d2682bb 0x10bc17088fb0eba))))))) (q (q (q (q (q (q (w 0x254444f84fd0412 0x132c69a82db075a 0x33fa0bbca270b4a 0x291c486817700ce) (w 0x333c26586c10c12 0x19e26586c10c12 0xc2c10783931109 0x284c5928a0708ee)) (q (w 0x824170875d12fa 0x207c1b382db113e 0x574033893b122e 0x1bcc0168141011a) (w 0x41451385a5012a 0xf4c6d68013008e 0xe544d3417792a2 0x31c18582f50042))) (q (q (w 0x284c38d8a0700d2 0x1d743af879912fa 0xb843b586fd0eb6 0x11dc24282090ece) (w 0x145c2e48133113e 0x1840bb8cff0b1a 0x26ec0368dad12a2 0xf4c25884c7099e)) (q (w 0x24ec2a188e5122e 0x504046815d00ce 0x289c04a86f3005a 0x860098047020a) (w 0x11c0828d3502ed 0x33fc15480de8267 0x8436086090266 0x57430b86a9144e)))) (q (q (q (w 0x11c08280950de6 0x25dc0d983308043 0x18fc323826906da 0xf6406380dd0006) (w 0x3f461c83db0c82 0x1ca44be871b01f2 0x1d743af87550f32 0x2f4452782e10eb6)) (q (w 0x2ce436082cd0596 0x123467f858d0c12 0xf040108471093a 0x50401680671276) (w 0x11c08286f3011a 0x245c40f80950026 0xe0ae854311ca 0x13f4360849d1abd))) (q (q (w 0xc941d984cb14da 0x7cc47d893b121a 0xc2088423082e 0x11c08286f302ba) (w 0x146460d4003812a 0x289c54585c114ae 0x1a9c15484748043 0x257c2688a57008f)) (q (w 0x2540018d1d0de6 0x7042c989e080cf 0x37e44f81ff0386 0x37400382a9158e) (w 0x3f461c864107b2 0x2a4c394897d0daa 0x1e400a80c70e32 0x5041b383750702))))) (q (q (q (q (w 0x239448b881f011a 0x3e60fd806108fa 0xd0422a833f0c79 0x37a082c409081e) (w 0x19041ec836d0552 0x141c394897d01fa 0x306c38c8a9301b6 0x41405180c10e06)) (q (w 0x3e467f8457079a 0x2340a083d30d4e 0xb4c05a816f01d2 0x11f44728917103e) (w 0x13540308959128e 0x1bb40fd80f10042 0xb2c5e886c10bca 0xc68e86f30d8a))) (q (q (w 0x2212010c0950026 0x84312862303d2 0x1bcc4af80670d82 0x8604a80031a3a) (w 0x69c5e882cb1979 0x29c3888701006a 0x364089836d000e 0x3f432083d90182)) (q (w 0x1ca44be871b0daa 0x1d6c3ae875f0eaa 0x1354030802105c2 0x2340a0802d07e2) (w 0x239448b881f01d2 0x3474379894708fa 0x257c04a80130006 0x347437980468043)))) (q (q (q (w 0x11d201ac0950006 0x257c68e80350ba6 0x2f2413440358006 0xaa45e8889f01ba) (w 0x172c39b86a70596 0x1c3238dad0146 0x19041ec80c106da 0x1c6c36a80fd164a)) (q (w 0x1d7c3aa872912fa 0xd4170875b0eba 0xb41e980211276 0x207c074808d0282) (w 0x251c23e88e5122e 0x4c0018d1d0de6 0x2212003c95f012a 0x23ec1bc89511512))) (q (q (w 0x2ca010c3d312f6 0x5c17d81a71926 0x30e432083d90182 0x1d54394897d0e36) (w 0x227c3ad875d0ebe 0x7ec10982e1110a 0x24345e880610042 0x289461e82cd0596)) (q (w 0xb41e9895f000e 0x207c074808d0282 0x251c23e88e5122e 0x4c0018d1d0de6) (w 0xc4a386dd012a 0x1e45986608007 0x221a001cdf70005 0xb5200bc8830db2)))))) (q (q (q (q (q (w 0x199c0be4021841a 0x24e4478887b126a 0xd640b890511be 0x11c42438aab0c3d) (w 0x1c645a4897d07b2 0x24d4627801f0602 0x504016887b11e2 0xc2c08013011a)) (q (w 0x19e12a81ba808f 0x149c154807b1b31 0x19c0518aa90c3e 0x4c2c080470782) (w 0x27c42238b87130a 0x83454840478006 0x9dc033887b047e 0x24e436c861f0de6))) (q (q (w 0x2340a083d3016a 0x9544c280950026 0x29e0238003170e 0xc00981bd1551) (w 0x14ac64440b38782 0x37e03d8c3f0106 0x2cc30f858900ce 0x111c0098047014e)) (q (w 0x11e001898513e2 0x2c9447c8d930f2d 0x5c33284870db2 0x1a200bc08d0c3e) (w 0x253c4418c4f136a 0x82053c08d11f2 0x21aa010c141005a 0x332451386a903ba)))) (q (q (q (w 0x34a40fd8209002a 0x154417080c71ac6 0x1e5c12387650df6 0x21fc54780690146) (w 0x2340a0802d0042 0x1bcc05a8277121a 0x25412a83d3002e 0x15dc5c38035014e)) (q (w 0x111c0238cb5130a 0x2ce009800313e2 0x289c44785dd1aed 0x358c694872f098e) (w 0x1d7c0c685511596 0x23d410682e11522 0x1bcc05380b310e6 0x32d42bb8035002e))) (q (q (w 0x9545c38447008e 0x50401689f1130a 0xc04a8013011a 0x2343328caa802f) (w 0x11e20889f0806b 0x113a00bc003002e 0x844a240a7830a 0x2272059c8f310fa)) (q (w 0x15dc1708a310406 0x1c6c4a7875f0a26 0xb4441873f1512 0x3a636e808d0282) (w 0x5e42438a291291 0xc045b4889707b2 0x23cc43e89410406 0x322207cc4e7011a))))) (q (q (q (q (w 0x1b6c30f81058a32 0x284c3af82e101f2 0x1bb438c871b12fa 0x28c20183ff0182) (w 0x261412a80670b02 0x4c0a0802d13e2 0x5c0018b4f09ce 0x4c70180b28183)) (q (w 0xc12a80c1002e 0x27c42018cca81f3 0xf4c07c80671936 0x30606080170006) (w 0x19cc200823b0d8d 0x7c43f4801b0c06 0x1b7447c401b8af6 0x1444c2861f01d2))) (q (q (w 0x6c12a8bcd0166 0x4c00b80030182 0x95405389f08183 0x3a61e980b5014f) (w 0x3e600b80c10006 0x2cc690857f1729 0x1bcc13b8673059a 0x2541e980b51292)) (q (w 0x30465980f900a2 0x4c0a0808d002e 0x412059c00304aa 0x161426b836308ca) (w 0x19cc66582cf089e 0x326c37982770cea 0x5c04a83d3016a 0xc12a80f90182)))) (q (q (q (w 0x27344c240b38166 0x2d405980f993e2 0x5c060800307a6 0xaa436d8886802f) (w 0x5e40e2871f10d6 0x261c07e85230a3a 0xc0466287930e56 0x21fc3338509157a)) (q (w 0x275443988810abe 0x92c5a7801b0ce6 0x6e5c3887d08fa 0x21f400d86dd1105) (w 0x4c0468141170e 0x6e0018017049a 0x25f401a80df110d 0x21cc1908b150f36))) (q (q (w 0x27c44c284470b12 0x92c43d84170066 0x28c126888114d6 0x1b7443e40b380ce) (w 0x105c01988830166 0x4c125801b10f6 0x2ce0018017049a 0x21ec20b803311cd)) (q (w 0x5c126824b0036 0x5e46ee40c18006 0x37e1548a290d4e 0x9a406d81ad0fa5) (w 0x61c32a864d04d6 0x16d45a8864502ea 0x270c5e880df10d6 0x1e343c98755130e)))))))) (q (q (q (q (w 0x21cc2af840500d2 0x21ec1258a43130a 0x1bcc13b890d00c2 0x30444380f907a6) (w 0x105c01988830166 0x92c126801b10f6 0x4c0468003002e 0xb404a83d3016a)) (q (w 0x4e23284da8007 0xb5a00bc46709b5 0x228a00dc003012a 0x2a2455b886918be) (w 0x275447f8955003e 0x252c0a5802d169e 0x95404a80030036 0x25400189671112))) (q (q (w 0xb400d80e8805b 0x6e001809512ce 0x2b842e4848d19e1 0xb4c692402d8d52) (w 0x23fa019c0030036 0x77c434802115c6 0x259c444803312d2 0xc04a801b12c6)) (q (w 0x252c00d8ab28043 0x2b4c00180950042 0x2192001c0950006 0x1a54145827901ca) (w 0x72200dc27f17a2 0x2f4434a801b0596 0x6e001827904fe 0x27945e8807b1481)))) (w 0x6c4b28bd704aa 0xa6a00dc00304f2 0x8600d80950de6 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994135250518020),(1,46733606748185),(3,1126030214407422162),(5,126033652970105136648265733),(6,16711630906),(7,3173191286739758669840),(8,13422813249),(9,1144036915261628574),(11,1144052309028421790),(13,1148556449149362201),(16,9408681737039557173273),(22,628950013739503318618193895550),(26,12544348967910376710169),(28,8892402626147359760585),(29,140200283406502),(30,9408956439024707837980),(32,66498447197157976588894356),(34,125907034898605),(35,2039897),(37,386269332112014665571836854288),(40,131956428742721),(43,1139543212447015105),(45,136349709860892),(46,846786653983331405525146026057),(47,11678236816),(49,1148555360108028048),(51,140204444532886),(52,12544240881519320178708),(54,1148555359436390544),(59,8892402629997261103249),(62,1148557009979146427),(74,1040449),(78,16980598910),(83,9187564039377218338968),(91,136355548766273),(92,2393611563733162676467502080901140),(94,1148555358631346335),(103,139105000104109),(105,16711852196),(113,75566055071195379098968221),(118,120409141239978),(121,139654688407705),(129,56825859922511189674983568),(136,693273020434028447872634224648),(138,8892402629995650195614),(139,846786653651262990050518360095),(142,126940679326662691903455254),(143,97318457319579),(155,76473819441638766588133400),(158,2150175607069896720337866078683142),(162,16711147585),(163,139105066459262),(167,106114550341789),(183,1008911880453062808),(185,1139547061341618364),(194,136905372541112),(208,102763306875729497698246724),(233,16979828889),(242,108203214755541699262816303),(243,1148555359436677295),(247,139105067024588),(248,1148554810352263366),(258,742796666782169733297973993489),(263,30529029805962833669701636),(264,106114751766686),(265,132503030833310),(267,1148554807130562720),(269,1085498365838729361),(272,131954281685164),(274,9408920467961110290625),(306,77078356178957519290728476),(310,1139541012483276900),(313,9335178528762728587469),(314,139104060186811),(332,139104060137645),(349,106115691405456),(350,138001259675772),(366,9335178520515183075512),(377,1135009372222005309),(379,12544308438262711230531),(380,846815067318801235305653002262),(388,2182528079817327424325728816345920223819373986132485259268),(390,25390246441303525124259844),(391,279804977834523939713377796104),(401,15436677319),(403,14362935495),(404,15436792007),(405,1130522268021588116),(416,8597218688323167076502),(417,70428046519326764671738004),(427,16980598988),(431,124259781009618),(432,1117002664724045849),(434,15705260236),(437,102762974708232082422341652),(440,128452353245149422426816524),(444,76473782548156669234938056),(449,529870376669163829950157144080),(451,1080949678985977884),(456,9408979020804519682218),(458,13134617770966043172905),(459,70126220951343373173063846),(462,107598567364772951952531492),(464,812122821726039217393512292360),(465,139105067270348),(467,2271867584580155762065474714730502),(476,1080987069898653896),(477,1008921229187940496),(478,1080978823225868432),(482,103367511427536988922372166),(490,8377090763909709067854069195489353),(492,12544200349672429617172),(494,1139548160853319868),(496,137454725947602),(507,1080958477092528172),(556,71637267518373420261245076),(557,124826092304153396034289690),(569,102762974748767778006278164),(605,2096542207670886640602117310564065585510080379310240219140),(606,1144036915530088609),(607,14794640053176776130566),(609,9408961006405741723846),(619,1008928926708973726),(620,1144037465621479582),(621,1144036915530088606),(624,812120101421615681340032204808),(625,136904634237112),(626,160630559199384287956843076351652633583686),(647,108203214782565496453390406),(655,107598678076772488548261924),(656,13134568226422339960868),(669,1062978720246833316),(672,8707908163813372436644),(711,2292162376909115265666066590277702),(717,1067482317055295675),(723,76776124723999430064709691),(729,140200686059670),(757,18777597010780121137247816918254010372),(761,94905362591999278646140963),(763,13503584177088541573166),(765,13503584176538450182190),(776,1080995317913796782),(777,76775645036654204836135110),(778,1144045712696983726),(783,76171514163677233965932569),(789,9408924973208125767857),(800,12544339963460102823956),(802,267426484283635823224025587732),(805,102763085447249917576388681),(808,309517654655852345188011106340),(812,139105000063133),(832,139105000005805),(835,8377477000597060416286307802914836),(847,136903493427353),(859,123158054535264),(873,128452205653182433972502536),(879,1148524020469530800),(880,12953550996),(881,16711868629),(883,1787965338231554052),(885,14610172612439680614406),(886,140203907703006),(889,139105066270805),(890,1022571721747150195846537592854),(891,14462598659850004201478),(892,15237474508084322050083),(893,3547417),(898,128149605146277321078161430),(899,883923342897642492283918254105),(900,124825206662251983023669283),(901,8781695141208057897161),(903,117109599535261),(905,626473226154834541713504747720),(906,16644218908),(911,16711647396),(912,120960776315090),(913,120406859235476),(918,3547421),(920,130568490019389275818967082),(922,124826092376219787239112746),(928,107901241636127014692552764),(930,3547433),(932,3416365),(934,3547437),(935,3481929),(936,59489889687644719326815724927050891286),(938,3383611),(939,123153691451432),(940,1148524020469555354),(946,3547457),(947,14499618272979467206722),(948,777463219196379063835288641562),(950,12618036868861838139465),(953,2292152473993411412333976445231129),(954,3481959),(955,3514697),(957,131403519107230),(958,1148524020469555370),(959,14610298737421724516418),(960,732891937394506636878170759173),(967,16712007873),(968,3449173),(970,3514709),(972,3383639),(974,3449175),(976,3514711),(978,1067470223769706644),(979,72845197015620544632070284),(980,14462814860124271362078),(982,137454725931218),(986,1035945574925262912),(988,2190750330402161762012256058769428),(990,12953551012),(991,3449189),(992,13208332683068834390054),(995,3383655),(1000,1130524467246309524),(1002,139104932602004),(1005,1139547060871864533),(1009,732891031327367254858969456648),(1010,1080961229026328735),(1012,136905372786904),(1013,837764099160416317),(1014,8560320698774942449828),(1016,1121528261026644032),(1017,16711876801),(1019,3416445),(1020,102762089264516543759417349),(1026,12961311744027297408778765592730583044),(1030,1121523864859910328),(1036,564532698138107373520033136656),(1040,140204511191207),(1045,108505372369417618980487236),(1050,76776124665503221772820606),(1062,7261734063089551181660026059874374),(1064,3732255552054745201495362677317652),(1066,7221379650771432515789579843346473),(1067,1139543212782600410),(1078,19275996696640531701773554442528407620),(1080,1139547059932070061),(1096,123706736386205),(1108,1013428677710069917),(1109,9408965496810155548856),(1110,19608344260406572436250161416688418884),(1113,130307564798179),(1123,123708011561121),(1153,132504104607902),(1155,101165875511440),(1156,140200686117008),(1158,17114325136),(1160,12819243169),(1162,12953575568),(1164,132504104698016),(1166,127006546272400),(1168,1139543212447015100),(1205,8449599696438547857609),(1207,1121502422705217696),(1208,1135036313546424476),(1209,139105000063169),(1210,16711852233),(1211,262470492037476332791580901380),(1212,16711647253),(1213,77078245457963981942948014),(1214,3416405),(1216,136903493492929),(1218,2040040),(1219,3481957),(1221,193138595101796557928003584004),(1222,25942680003081725013854013281011702741382419578886),(1224,12349390997),(1225,15436546197),(1226,2941285),(1227,1126028565139980498),(1228,12349391001),(1229,1360025),(1231,136903493353625),(1232,16711852185),(1233,584378427639960483573290868876),(1235,103367511432038939215175750),(1236,109958746939495),(1237,968380035106193552),(1238,16712007833),(1239,106115221536912),(1240,120960776315028),(1241,140204511576257),(1243,999917878962200774),(1244,137454121869525),(1245,1139547061073256666),(1247,16712007896),(1248,16779067605),(1250,2535603290470436162648534027829268),(1251,16644554776),(1252,1126025815018479781),(1253,14295728312),(1255,136904701681848),(1256,9408924951217557668000),(1258,136905372770488),(1259,140204713017532),(1260,1139527816330846334),(1261,136905372770520),(1262,114852565071885135562563644),(1263,1148524020201029792),(1264,2150158270771006118235229424582662),(1265,136903627808952),(1266,16711647380),(1267,1139540461855744188),(1268,16779067541),(1269,12349374617),(1270,136904634458261),(1271,1253479),(1272,2040024),(1274,2535558722512516134796365530431500),(1275,8892375604550803497156),(1276,117108324352148),(1277,954858789118541908),(1278,119310501748820),(1279,8892393622246639665327),(1280,1139548160047677613),(1281,12617973913),(1282,14295449750),(1284,13134568225872584286281),(1285,990912329042010260),(1286,1139548160852983981),(1287,1135009364772757533),(1288,140204578652364),(1289,3416421),(1290,9408708775686396313757),(1292,2924885),(1293,140204511707329),(1296,118761551593620),(1297,127008090284233),(1299,140204713017564),(1300,139100570362020),(1301,139104999809221),(1302,17114267807),(1303,125357010493597),(1305,1062977070912282820),(1306,1121523864054464665),(1307,106115422945430),(1308,1035945573583085612),(1310,1139548708125474840),(1311,136905372664009),(1312,140200283406486),(1314,1026924631238615188),(1317,8707908163813708046537),(1318,12617719956),(1320,94905362591999278646181930),(1322,9408924972660920205497),(1324,12953551001),(1325,1008923972261961824),(1326,139104999932097),(1328,1764762774112797123438590556241924),(1330,9408911461862038094017),(1331,1085496718383685828),(1332,8302025743848535761049),(1335,1085496718383702214),(1336,9408979020804519690448),(1337,2039913),(1338,1040457422299799716),(1339,140204713017537),(1340,1139531116543770772),(1341,120960574963908),(1342,8449599696438547857613),(1343,136904567333065),(1344,122607426191521),(1345,584377824689841339382474907852),(1346,1040457422434017446),(1347,6957158679035360798901875314835497),(1349,1139543212245614718),(1350,63145550647122476612680803369643114532),(1353,3514649),(1355,136904701550793),(1356,1139540462862344365),(1357,136904298659993),(1358,16711950489),(1359,1121528263913046119),(1360,693272114366956623696335413268),(1361,136904567357641),(1362,136902688047253),(1363,136903627571353),(1365,139104395952301),(1366,102762421346446116274118676),(1367,139104395681965),(1368,828750302635262088),(1369,1144046255203950657),(1370,117110606332057),(1372,16979959961),(1373,16711647385),(1374,102762421346442267177754644),(1375,107598567396306945705582628),(1376,2924841),(1378,125906699264148),(1380,2292130184724847454198364400459796),(1381,3449129),(1382,693303849223123828823946371080),(1383,14429913254),(1387,139105067114622),(1388,136902688047257),(1390,12617973917),(1394,136904701575369),(1395,16711663766),(1396,16710623255),(1398,1148555360107765935),(1399,2292167329273735326001680028868676),(1400,812120101421584147896101838865),(1401,136904768684225),(1402,136901949661343),(1403,614085967448973804700899147924),(1405,19608222541185615862841066156418711620),(1406,8892375600152220139696),(1408,17114710203),(1409,103368729025234195102449734),(1410,104465953988767),(1412,16040427691),(1413,1148550411634647238),(1415,1085493419445952713),(1416,963886876476629076),(1417,1080989263283986477),(1419,136905372786872),(1421,1139548708662771796),(1422,8560284664479895593158),(1424,995415928669397190),(1425,812119194395164532798566768648),(1426,102762974726247580644352020),(1427,9408924974308643963053),(1428,9298154428528259072029),(1429,1085496718316462281),(1430,262473817026211141840735059974),(1431,140200081875097),(1435,120960574849172),(1437,1085498366912733360),(1438,115459392512148),(1439,8154384221869138354346),(1440,140202565394622),(1441,118210252177567),(1442,20771662145633012960815346511126167597),(1445,14429962424),(1447,136905372655817),(1448,107598567364772951415431204),(1449,886400735498763035597200875593),(1450,1053962173263904832),(1451,9335119974268373672000),(1452,9335043398780787884076),(1453,9335119983066211024940),(1455,732894658104826098746225098777),(1457,1139543211641413805),(1458,139101174431901),(1459,1148539963522277543),(1461,16782984223636575101623001793100513305),(1462,16779067607),(1463,5132068671380192457887825276411988),(1464,11678310503),(1465,408364763334237644928849831261654726410261),(1466,1080995317913796785),(1468,16783288479585856710620094892066676758),(1469,1121526065091354788),(1470,139104865165356),(1472,102762974748764479068282905),(1473,15436800184),(1477,102762974757775526815367188),(1478,1008892082800304153),(1479,1080995318115123374),(1480,8539350036507128457588257256054792),(1481,881448370804924729788666847273),(1483,1582216129874555527191914881269764),(1484,103065206253218178899132452),(1486,136904768561305),(1489,1139541012483776624),(1490,103065206235202130920636452),(1491,7261949420227588158694346490978342),(1492,19275915559573569796012425065751937032),(1493,9372085521654668328988),(1494,107598678076773038303813667),(1495,9187455935386055524416),(1496,1121523862107324460),(1497,139104865165340),(1498,76775681939150651088748752),(1500,224496517633718386492145986908729745885438107503951876),(1501,139104999932061),(1502,542249776619250733435481800708),(1503,125357748953229),(1505,8707854107422026203217),(1507,1062976521022054601),(1509,16711868617),(1511,8412688192243150422164),(1512,1523770),(1513,16711688349),(1514,138548465336348),(1516,1148557006153941176),(1517,1148554808607121596),(1519,139654084690045),(1520,128657491853352),(1521,102762974739760578751537172),(1522,12544308436063486500884),(1523,1139540462795399294),(1524,136904634204309),(1525,139100905013276),(1526,16980123796),(1528,125907033751580),(1529,864785694038827049),(1531,693273020434064475570141560849),(1532,12348350487),(1534,1139548160853319900),(1535,1139514619774631960),(1536,1053962173800874068),(1537,124809335472341),(1539,17114341542),(1540,17114341415),(1546,140204712886460),(1547,140203706269889),(1548,1139548158436941981),(1550,12953567382),(1551,1008909682972819484),(1552,106115556016156),(1556,66497856833787026402869393),(1557,107598678072269438676475945),(1558,12618144956902162473030),(1559,14056833363716612849684),(1561,16779067611),(1562,16711647389),(1563,140204511641767),(1564,703177749821822150881258446868),(1565,16711524509),(1566,1148555360108077215),(1567,16711450772),(1568,846777896558493724),(1569,9187307305603236020268),(1570,107598235323386772274356229),(1571,1121524415689400508),(1572,1053962173867958469),(1574,107900909459610304393134148),(1576,1148550412170936464),(1577,20771662155537440301522509057554415676),(1578,732891938021731965830582026265),(1579,9408924972110828871878),(1580,107599010100150317097525289),(1581,1085473625417818272),(1584,89464679944441726964629529),(1585,3992279881050162409759403015751275290189701128),(1586,1042378157802076468892043608100),(1587,1148555359705088175),(1588,77078282337937483061772446),(1589,1022435876964696212),(1590,1130522268021661844),(1591,96721112518173455911616544),(1592,136904634204310),(1593,126939609415521811590152224),(1596,19275996696640531701791573239889805380),(1597,71335183677961896250147016),(1598,1121522214250184888),(1599,16711319589),(1600,272378244514514779922241994774),(1601,125359158362309),(1602,16711991449),(1603,255046177048825342514161827862),(1604,140204712935634),(1605,137454121836757),(1606,84630378686081858195890184),(1607,136905372639433),(1608,136904298897592),(1609,1139543212379906244),(1610,16712081637),(1611,9371783744745506840637),(1612,139104932896961),(1613,138554572021825),(1614,1022572628662875835702933266454),(1615,16980123801),(1616,139653010686105),(1617,136354475253825),(1618,14295769261),(1619,1144052859925168224),(1620,16711852220),(1626,16712081639),(1628,869298094726381744),(1629,12953297044),(1631,1058469072567173276),(1632,137454994415826),(1633,304564685535939171768556896278),(1635,9408965508355631825110),(1637,77078356133924276360954068),(1638,2535603290470288584192343247396889),(1640,123158188236913),(1641,125908578640073),(1642,12349391007),(1643,107598235323386772274618404),(1644,138555108892737),(1645,14899929286),(1646,103065095572752086300434468),(1647,102762421346442267177754649),(1648,1139540461855711389),(1649,9335178537559022805180),(1650,628948804444721803117698023622),(1651,84630378686068663586553864),(1652,1139548160450666684),(1653,106115422945446),(1654,841834289289466077568756686868),(1655,7379557918178389729428),(1656,1144042962843959422),(1658,1139548160450330797),(1660,106115624018070),(1661,1144036915731415198),(1663,136355147104460),(1664,1053962173263740972),(1665,140200081891487),(1666,1121528812662235320),(1667,1139548160853369020),(1668,1121523865665151129),(1669,72846340916446986914766993),(1670,13540261456164526620678),(1671,255046176864330879080394727460),(1672,102763306790159455309299732),(1674,1085498367650930864),(1675,139104999809212),(1676,140204712763580),(1677,1080989268317118505),(1679,131956832239721),(1680,1080987062314213425),(1681,1135043461647204461),(1682,139654084427901),(1685,125358553669749),(1686,74962293200718758890127561),(1687,1139548159779242141),(1688,136902151209124),(1689,14295769245),(1692,1315901874847417282657742030052764696332238889),(1693,139104060408001),(1694,16711647335),(1695,139100771778708),(1696,1148557008570065101),(1697,1540249),(1698,11007107220),(1699,1053968221517553861),(1700,9335174019114847609025),(1701,1139548159376588957),(1702,128657693253789),(1703,631425288764845945698136006820),(1704,1139541013557977306),(1705,139104127590618),(1707,1139539363418030293),(1708,140203505000658),(1710,1139547060871864477),(1712,136355548995649),(1716,905319193217540233),(1717,1148544910921769104),(1718,1035945572240908312),(1719,9224403481030506987717),(1720,9408970009756571443397),(1721,1085498367919587473),(1722,140204713033918),(1724,76473302856242410617045036),(1725,1117025214645706970),(1726,1117025214645616684),(1728,1144046261109710960),(1729,9335183035107242082328),(1730,77077913380520966692995232),(1731,106114550341785),(1732,8892393620597372362897),(1734,8671001163216125796516),(1735,1148548761762717847),(1736,1148557006153941145),(1739,139103993389266),(1740,136904499888276),(1743,76473450461726245536760008),(1745,16980074649),(1748,76776124651994073097543806),(1749,977366891314708508),(1750,136354744402037),(1752,972878684850667668),(1753,972895729361297556),(1754,13134644787066249257001),(1755,1031443076219478164),(1757,14497276057),(1758,1080949680999505948),(1759,1026939476592099476),(1760,41376075482227801930694313531656560713),(1763,1117002665797935205),(1764,8412616112100734443564),(1766,9335178529312349847717),(1768,1117002665797935145),(1770,139103926198485),(1771,136904701452441),(1772,16711876761),(1773,9335106469518751998149),(1776,139104396091610),(1777,1144037465621479585),(1780,2941209),(1785,1144045712696983723),(1786,732891031327407791653662302216),(1787,136343804387353),(1789,14899937495),(1791,4888645092908910103338716476342445),(1793,136903627710648),(1794,1116976274834137129),(1796,107598678076772488548032553),(1797,19608202276107172761179473008145014806),(1801,6673368352971174778585110137741320),(1803,139105067155660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8c5ad85c11139 0x9ec6bc80338dba 0x1a9c68c802117a2 0x9e435484951a5e) (w 0x6c04a86f30006 0xc13c807c8043 0x1f604a801b0de6 0x2834132838710b9)) (q (w 0x2f443f5827b04fa 0x6c379800304f2 0x6e03e8021012a 0x86085806b020d) (w 0x38a03ec4b10dd9 0xdc02f40b389a6 0x9e461a40379346 0x6c04a89670006))) (q (q (w 0x9e401682988183 0x25a414388a3057a 0xc06088690516 0x2aca016c0950036) (w 0xa2c15e8969019e 0x252c00182871146 0x2540608869005a 0x1bcc2d3402d8036)) (q (w 0xb445f827f12d2 0xe00d8003012a 0x1d5a00dc68917f9 0x21e4016c2551922) (w 0x30644288870006 0x24ca06fc65b1a9d 0x338a071c9250856 0x2f9c54140e59a0e)))) (q (q (q (w 0x350435785cb0036 0x3a66a389f68037 0x221207cc00310f1 0x3662016c0f9005a) (w 0xf2c64440fd8132 0x26461f80fd0a56 0x3e40168887130a 0x351c29f402d910a)) (q (w 0x41667a8ce281f3 0x1a9a083c5c70a75 0x44e1568c1916de 0x1aa42e4849117c1) (w 0xaa43448d190d4e 0xc01680c110f2 0x3062e6863c805b 0x4ce1c78d0d0bed))) (q (q (w 0x5761e384271151 0x30da0bac2510485 0x7dc6344177939e 0x273c0cb817700b2) (w 0x30fc129845282ef 0x272418d417d846e 0x4320bfc35b0d26 0xd8c4cb4187945e)) (q (w 0x11ba0c9c4d708ce 0x291411a41a78d26 0x1b220dac0a10367 0x8f434886610b3a) (w 0x23520dbc9f906ca 0xaac0ddc9651946 0x6f60da82551a66 0x820e0c69107c1))))) (q (q (q (q (w 0xd94059817101ce 0x843498cfe8043 0x35340e083ed0622 0x94c12a80a11a66) (w 0x860e081bd036a 0x2840108453179d 0x860da825504a6 0x1a2425380070d55)) (q (w 0x2ce69981ba800f 0x8400381b504aa 0x3fc4fc4007837a 0x94c12a80a115ee) (w 0x861668891047a 0xdec48889a30315 0x845df831b06ba 0x8616682cb0452))) (q (q (w 0xf2c330859d0d81 0x135c252849306ca 0x284207fc4930936 0x27e20dac4a50926) (w 0xb3c3628129025a 0x3fe05081b501fe 0xfc446a803d12c9 0x28407889e501fe)) (q (w 0x28bc01ec4a71a66 0x6dc05884d681ff 0x126c0508b3d13f2 0xf408084a50926) (w 0xf407f8236807b 0x35641b2403d8142 0xf2c2528493007a 0x223414188a4807b)))) (q (q (q (w 0xda07fc2f311ae 0x62c0b8805500e6 0x34cc0508229030e 0x92201bc253007a) (w 0x84279805f16ce 0x42c086808102be 0xfb44548bbf167a 0x8601e80a10796)) (q (w 0x69c05884c702f9 0x351c0bf80e713f2 0xfb41f48d59062a 0x20601e80a10796) (w 0xfb46ac8d710cc1 0xf43448bba8217 0x5fe48686c482e3 0xfa400384f302be))) (q (q (w 0x1e01e80a10796 0x2354003815d1945 0x5c412a89651a66 0x57636d88d4800f) (w 0x2ce12a81710165 0x1f8a0c3c2a71851 0x149400f87c50e8a 0x198421d850711f6)) (q (w 0x60c2dc83cb07d2 0x2840c3889f0406 0x210c442824b007a 0x198c1298d3311aa) (w 0x5c412a896512a2 0x1e00380b305f6 0x2cc00380631ac1 0x95469988d512ca)))))) (q (q (q (q (q (w 0xf40508b3702e2 0x2b0429040078102 0x80c0c185b90fc6 0x2cf401b40638ae2) (w 0x227c38782a70042 0xdf447d801f00c6 0xbec4a887a50622 0x1a441f6810b19fe)) (q (w 0x196c32e86950d26 0x23544b28843000e 0x9541298171110a 0xf469980a10496) (w 0x8605081b3000f 0x8429883cb0215 0x1c0508237007a 0x1e050803d166e))) (q (q (w 0x233c446818310dd 0xde2b88c588043 0x178a01eca1900d1 0x71a040c35b06c6) (w 0x8144c681ad03fa 0x1a74400872d0e9a 0xa0433185b90d06 0x177a059c1430902)) (q (w 0xc9a085c35b06c6 0x51c35441718856 0x24c40018846828f 0x31345a84187812a) (w 0x233c01086670602 0x223458b89cf11a6 0x22432183da834f 0x5e40cc8c3f0a92)))) (q (q (q (w 0x63c0c8898a8367 0x213c09c81b30346 0x203c46288c103a6 0x63e4be83210782) (w 0x1b0c0978bbd09ad 0x15242f285e70a22 0x203c46288c10a96 0x66c0c741b38d12)) (q (w 0x2bc427481b3033e 0x1d3c3ba87b10742 0x1e6418182fd0e8a 0x2bbc3d1879b0f3e) (w 0x1ed41e0876d0642 0x13746ec84391196 0xe7c46885670962 0x63e665886f11a6))) (q (q (w 0x74c466847d109d 0x234a0cdc2551536 0x9545f4419f93aa 0x32844e7818e8367) (w 0x104c0cd83d31186 0x67c30b8aa71196 0x63e12a8a9b119a 0x63e0c785851739)) (q (w 0x1ef20cdc5e70a1d 0xed431d419f8542 0xc041e08c4c836b 0x11ec46788d11412) (w 0x27542bd88c31196 0x161c20884391192 0x19cc33a899f11a6 0x6de466826119a2))))) (q (q (q (q (w 0x984332899f1191 0x6ec54e81b68377 0x343c0d388d0836f 0x213c154817908fa) (w 0x107c0e98a4d02fa 0x232c1e088c3119a 0x5f613086750872 0x107c1e08c7f1a1d)) (q (w 0x2a9c46541a788f6 0x234a0d3c261034e 0x6dc2d881bb962e 0x5f446b81a711a2) (w 0x2a744618261119a 0x98456c88cf0126 0x160466888d282fb 0x69e54e817d135a))) (q (q (w 0x5f40d3818f11ad 0x5f44d088c882fb 0x95465a8be8831f 0x37a43e041a791a6) (w 0x234c0c780a6836f 0x1a65d28068837b 0x234c0e0c5871309 0x7162b58c548387)) (q (w 0x276a047c08f0ff1 0x223200dc5810036 0x279461d8279168a 0x193c3ca8cdf109e) (w 0x69c2918d0f0f86 0x142418086670ae2 0x63c41688c3083e 0x4720e4c8c908f6)))) (q (q (q (w 0x12dc06d83fb0f3a 0x2d5434986c0823b 0x1e41d786ed0c52 0x23620eec05f05a2) (w 0x235c0ee82cd0d9a 0x764149819302de 0xa461d82a903aa 0x1604095818b0796)) (q (w 0x23620c9c8cd031e 0x12c425a81f70d8e 0x64c6e08243032e 0x160446788cd037a) (w 0x31c44f287b511a6 0x234446581a7187e 0x64e0dd88c3130a 0x64c21e8e0b1191))) (q (q (w 0x1ed41908c710146 0x6ec468886f1196 0x26142c088cf0822 0x337a0c9c8c311a6) (w 0x235c3e18beb0f2a 0x27940bc81c90a46 0x14242b581a7187e 0xc04333818f105a)) (q (w 0x10c446688c31192 0x1604467819313c6 0x234443788d3130a 0x64e0e189f10376) (w 0x2ea20cbc6031601 0x9540c941a78642 0x6ee46c86d10327 0x6f61df8b03048d))))))) (q (q (q (q (q (q (w 0x16ec0e6836d0a41 0x7263488c668387 0x7763488cc10d85 0x77e3e089950a3d) (w 0x24aa0f0c34507d5 0x16e43a041e38d3e 0x28d20f9c03703d3 0x180c53241fd8b0e)) (q (w 0x3246c241ff8af6 0x1fcc13182c515ce 0x2462064c2630ce6 0x87410a89fb02a6) (w 0x34243198a688453 0x1b3423889250896 0x24bc33f866303e6 0x142411482790542))) (q (q (w 0x24c413181fd11de 0x86444988790192 0xbc406589e48453 0x24ba065c2630542) (w 0x2a7449280cb0d9a 0x2c5c49482291bb2 0x32613180c91262 0x1a7c06489d5124d)) (q (w 0x2012064c26303c6 0x1a141358a5101b6 0x39434587da8197 0x7a46da40e582e6) (w 0x2a467c41e38cc6 0xc72114c2c503d3 0x6044bb423d86fa 0x64c46a418182f6)))) (q (q (q (w 0x284c3fb8a8c84cb 0xc642883e84cf 0x1b6c4ad427791a2 0x12cc06e845a84fb) (w 0x1fec3df8521165a 0x194c286850b0fea 0x16e40c181f30d3a 0x25342af89370cc6)) (q (w 0x27543c789e311ee 0x243c40d89571a0a 0x1b5c240868311a2 0x22dc430889b04aa) (w 0x2344147829f053a 0x256c13c888104fa 0x6c36e895684fb 0x234404a895d01fa))) (q (q (w 0x9f613e82a90542 0x157c2c38b4511ed 0x9fe4ea878f129a 0x104413f86d712ad) (w 0x1a0c12a89f108fa 0xa6e20f8b448533 0x21844ad82991135 0xa7c150829d116e)) (q (w 0x9f44948277051e 0x16dc4ab427784f2 0x1a0c243827f138a 0xa7445b895b1136) (w 0xf04468828f0542 0x20fc49b8003011a 0x954208844b0862 0x9f613b894304f2))))) (q (q (q (q (w 0xc430829f11a1 0x2a7433a883f04fa 0x9f613b894304aa 0x250c13e8c911251) (w 0x954271825504ee 0x2a4520427792b2 0x9fe0498ab084fb 0x1ee2059c1830165)) (q (w 0x11342c442998b4a 0x337a156cdd90ce6 0xf45a842b799ba 0x15402c816c807b) (w 0xb461038780857b 0x1e3a16ac5831495 0x6c40e342d78b02 0xbc410e82ba85b3))) (q (q (w 0xa4435442db85d6 0xa8c67a42918d1e 0xbce0fc861485bf 0x1a543618b0904e1) (w 0x231c10882f084e3 0x62428a8d8c85eb 0xd662df86348663 0x9da1b4c9cf04ed)) (q (w 0x15d413b436d8af6 0xc8e2a1832286df 0xca21bdc5430c29 0x144c13b43298a86) (w 0xe4e28b827686fb 0x9da1d2c5430a31 0x153413b43ad8a9e 0xefe3018276875f)))) (q (q (q (w 0x9da1e1c55504ed 0x155c13b43cd8ab2 0xf862ae827687b7 0x9da1fac5430c21) (w 0x15e413b43fb8afa 0x10062bf827687fb 0x9da202c5430b15 0x150c2c4441f8aee)) (q (w 0x11563058276886b 0x9da233c5fd04ed 0x183c13b44758c12 0x12162a8827688ef) (w 0x9da249c60504ed 0x65413b4325864a 0x12965428276832b 0x264a254ca7504ed))) (q (q (w 0x2dec13b44b38a86 0x13065e38276896b 0x9da269c5431705 0x247413b44d59446) (w 0x139e585827689c7 0x9da274c7e904ed 0x324c13b450b987a 0x144654b82768a1f)) (q (w 0x9da289cb2b04ed 0x1c2c13b45178c26 0x14764bd82768a33 0x2ed2112c5430449) (w 0x79c13b451f8a86 0x148e2a18d1e83cf 0x9da1cbc39704ed 0x315c13b452594aa)))))) (q (q (q (q (q (w 0x14c665a82768a4f 0x28e229dca3304ed 0x150c6b645478a86 0x153e2a187b48a9b) (w 0x9da2a8cd6b04ed 0x2c5c13b45539b2e 0x155e6cf82768aab 0x9da2accce504ed)) (q (w 0x150c459437986f2 0x157657282768ab7 0x9da2b0ca6f04ed 0x150c4f644c38986) (w 0x7c60f882768aeb 0x9da139c27304ed 0x1b413b43918722 0x19e2a1806680db))) (q (q (w 0x2e3a1a0c5430681 0x7fc13b45778a86 0x6ce2a181b283ff 0x31c22bccdd704ed) (w 0x65c13b457b8a86 0x9de2a182ac832f 0x2dd2156c5431be5 0x150c179457d8a86)) (q (w 0x150e320869c85e7 0x15fe30382c70d8d 0x14f22c4c429080d 0x32a29ec37d083e) (w 0x2643d240cb8502 0x25122c6c3cb0b17 0x17a17ac8d305ea 0xbac0f5812100e6)))) (q (q (q (w 0x1e643e3875080e7 0x63406287170243 0x95457382430146 0x164e0bc8d308b23) (w 0x2a6435485dd1c2d 0x161429c459d8546 0x96c1b445a18626 0xbc410e89148b4f)) (q (w 0xbba2d5c25705d6 0xb046c345c7922a 0xd922f3c5ab05d2 0xc9c1e645ef88ba) (w 0x32e2f980ca8beb 0x2f648480bd00bd 0x19822fbc3bf0d81 0x2ae44a445f986fa))) (q (q (w 0x17f649280031076 0x15a300c68d14b9 0xab4249460386de 0xe0459f8b3b1346) (w 0x1a9c13a868d0956 0xa842e9821914ee 0x180c0c542ad997e 0x240a1c0c2a10f7a)) (q (w 0x25220a9c5e702a6 0x179e4a3825f16ca 0xa84301c18b1a61 0x14cc345859d0c0b) (w 0x1aa4698825f0ce6 0x252415089470d5a 0x251c6a489488b3b 0x1f544a446098b3a))))) (q (q (q (q (w 0x4bc175460b928e 0x29dc22e8de309b2 0xa841b485330682 0xce21a0c25f0ce6) (w 0x1e4c3a78987073a 0xc0415683d9128a 0x1fc1a089410316 0x1674238817900f6)) (q (w 0x2174492808d0822 0x182c00f855f0bce 0x97c227867310fa 0x182447989471292) (w 0x25241508d311076 0x1e3c4a342ad928e 0xd0469e84008683 0x25244a382ad0542))) (q (q (w 0x2d42156c94713e2 0x296415643418306 0x17f2156c9490542 0x34643538d790922) (w 0x252c0df82a9182a 0x233404a8949013a 0x3dc42e439d855a 0x11c413d8bbb039a)) (q (w 0x1e5469f83d7001a 0x1f143e180890e9a 0x2740c18341007a 0xe7444b82090b6a) (w 0xf042088667128a 0x25241308aa71266 0x376422688f30602 0x2334001883b012a)))) (q (q (q (w 0x249443e8947055a 0xaac4ec40f79282 0x16543718cc68b3b 0x30543538dd50922) (w 0x3dc4a4894b013a 0x251c15688cd012a 0x2dac5748b788bcf 0x27c4208844111e6)) (q (w 0x2e342f38297001a 0x21f40c1824d0b3a 0x82407b89a11076 0x25244a2839d112e) (w 0x251c15688cd012a 0x3f449240f79282 0x27407b80cf0006 0xab446680951292))) (q (q (w 0x188c36040fd928e 0x11c425885e7944e 0xf046878a87134e 0x10444798a5b0642) (w 0x19cc2aa8933124a 0x2a9c4cf8dd903fa 0x60c07e883b04c2 0x3dc067887d112e)) (q (w 0x252404e894b1282 0x251c15688cd012a 0x3f64f785a681ef 0x31ba0fec94701ee) (w 0x296c19085910ebe 0x38c12a83691722 0x2e3412684110856 0x23cc2b9801f1a42)))))))) (q (q (q (q (q (q (q (w 0xa1c4a2887d14fe 0x3dc00d839d112e 0x24942ce885d1296 0x251c0fe883b0006) (w 0xab44668949012a 0x14407bc94713e2 0x1463f988cd13b6 0x7f607b869b194d)) (q (w 0x7f4162817702e9 0x2e44639417793aa 0x275469041fd849a 0xa2c2c882b103fa) (w 0x252c003885d171a 0x5dc4668095049a 0x3dc43e801f0ad6 0xc842158a5b0822))) (q (q (w 0x144071844111e6 0xda2028c25507a6 0x146028817784aa 0xab60c5829d19a1) (w 0x3dc04c8237046a 0xe761b6894500a2 0x17f612a86730cde 0x9542fe839d0ced)) (q (w 0x6f44c883ec873b 0x11c40c682fb0f32 0x78c0ef8ba90f76 0x1a0c2dc81831b6a) (w 0xa3c14e800d112e 0x296c28480f70cc6 0x272c13c83210ac6 0xe6436941df84aa)))) (q (q (q (w 0xa406280790e3a 0x2d42bd81d90146 0x6340db45fd84aa 0x8dc0448991018e) (w 0x7f415781fb0bfa 0x1644158890d0596 0x252c003816f171a 0x77c4668095049a)) (q (w 0x7c12a89cb04f2 0x104405a80f70d36 0x25042b1842b14b6 0x1104479832100a2) (w 0xf4c4f880e3073a 0xa7c15e405190fa 0x15f41fa82ef05d2 0x100c1ff86c703ba))) (q (q (w 0x38e2438b44818f 0x314c13c85930a41 0x1e4c4c3855f090e 0x1004479830107b2) (w 0x97c33a86730822 0x3dc2438003119a 0x6de0288925011a 0x307a0eec5551289)) (q (w 0x16c40db885d053e 0x233407b825f03ba 0x6de02889250006 0x1d64174811f05d5) (w 0x2f440f3828f057e 0x19f433f86831296 0x233412f80f7036e 0x47e02889250006))))) (q (q (q (q (w 0xba436181cf1611 0x34c415f877d036f 0x19f43418bd1051e 0x1a540db41cf84be) (w 0x97c69882bf0efa 0x252c16286b6836f 0x1444928003119a 0x225c24381e283bb)) (q (w 0x9e414f829d10ba 0x252c0e781dd03bf 0x249400188cd01ee 0x77608f887d00a2) (w 0x29a0efc1df01ed 0x77c11a80b50aea 0x47c07b81dd0cfe 0xc466825f10fa))) (q (q (w 0x1abc5ef8051124a 0x15ea053c0f703ba 0x233412f86e100f6 0x47e02889250006) (w 0x252c16280c700cd 0xd449986750d96 0x16dc34e87fb0f22 0x97c33280b50c2e)) (q (w 0x1a0c14e889704f2 0x2174243828f001a 0x3dc00188cd053e 0x2512063c051124a) (w 0x233412f80c713aa 0x250402889250006 0x25041b4811f014e 0xc466825f014e)))) (q (q (q (w 0x20ea028c051124a 0x15ea053c0510b4e 0x29c063c2610152 0x1552053c0511076) (w 0x9844a280c7818e 0x3da08fc0511076 0x27ac08f80a7055a 0x29e028883b04c2)) (q (w 0x1e543fd89dd07bd 0x15c429087c30f7e 0x350a07bc6650602 0x146028883b014e) (w 0x29e39e8a131b69 0x47e2b383211985 0x2bb428589030a39 0x146028894683bb))) (q (q (w 0x8da0efcb710485 0xb045b841e784a2 0x1982156cb4b159e 0x1a4c05e42bd8d26) (w 0xe7620e83a0817b 0x12441f18a6719e1 0x276c54585810946 0x145c2ca853a8743)) (q (w 0x5c433843df8786 0xe3c2a241718a22 0xc48043e38716 0xfcc32983e287ff) (w 0xcdc3b787990f8e 0xe2c1c4801f0ad6 0xc04456450b871a 0xe2c1c485090ac6)))))) (q (q (q (q (q (w 0x254462438f871e 0x112c36d80508a23 0x15d636b89128a3b 0xe3c028890b13aa) (w 0x15f613184110896 0x90a272c3c109c9 0x111c0284593890a 0x17f61ff8832888f)) (q (w 0x292a260c5d70981 0xdfc2a046098b8a 0x10ee21d80508a83 0x1420b0c16100a1) (w 0x10c4028443d887a 0x112e22580508863 0x14224cc49900a1 0x13ac028443f887e))) (q (q (w 0x1286250805089d7 0x1420afc15f00a1 0x126c028415b82b6 0x127624e80508937) (w 0x14224fc49f00a1 0xeac0284497892e 0x132e26580508757 0x142263c4c700a1)) (q (w 0x133c02844c98992 0x13362668050899f 0x142276c4ed00a1 0xec402844ef89de) (w 0xece1d980508763 0x14227ac4f500a1 0x13ec02843b7876e 0x13e627c805089f7)))) (q (q (q (w 0x142278c4f100a1 0x10bc02844498892 0x10ce2198050885f 0x142213c42700a1) (w 0x59c02844f389e6 0x13de27b805082cf 0x142245c48b00a1 0x123c028448d891a)) (q (w 0x13162628050891f 0x1420abc15700a1 0x544028415582aa 0x5a60b4805082a3) (w 0x1420b2c16500a1 0x13f402845058a0a 0x13fe27f805089fb 0x142280c50100a1))) (q (q (w 0x137426b40518a06 0x136626e84d889af 0xee20b7c4dd02dd 0x13741dd43b989ba) (w 0x113e26e844e8777 0x12aa229c4dd08a5 0x137425644ab89ba 0x5b626e816c895b)) (q (w 0x2c1201cc3a90071 0x9644ef44dd8246 0x176336805c8a07 0x9c20a9c25702a5) (w 0x6c1d04257857e 0x3a61ad80e88037 0x2daa133c66304cd 0x198c0f943a1849a))))) (q (q (q (q (w 0x47609c811c83e7 0x214209cc26104ed 0x19b41ea42778cda 0x32e14080ca87ab) (w 0xc222c8c66d0b21 0x59c28243098cc6 0x124c31d460b8892 0x5a4307c05f1206)) (q (w 0x184627e8505024a 0xd92309c4990d51 0x10043c74615891a 0x11041ff4619922e) (w 0x10045ce86711066 0xffe30c88c5122e 0x107c3c740118022 0x4446289170c33))) (q (q (w 0xd441a9804d1032 0x461aa8049009e 0x240c30dc91505d1 0x18a648c815702d2) (w 0xf04180866b15f5 0x10f42188901120a 0x10441c6838b0712 0x15542af89130da2)) (q (w 0x231412f86750ce6 0xffc4758917012a 0x170448940118022 0x20cc1b2804b0ee6) (w 0x350c24c8491094e 0x134024838d0716 0xd541a98351009e 0x194c436463388e2)))) (q (q (q (w 0xc041c583890b1e 0x3764419463f8cce 0x20ca320c4110846 0x97c46280030b4e) (w 0x190431f881906d2 0x240429889130ae6 0x1a9c43a85a50c66 0x12468c8c1508e2)) (q (w 0xd4c1a8804f009a 0x1a241ff88eb06aa 0x20ca008c011123e 0x245a2d3c8c50006) (w 0x10f44f840118022 0x14c448986dd0c67 0x23140018901122e 0x163a31fc0110542))) (q (q (w 0x242c482847d0782 0x2a9c48084110896 0x9844d08dd906d2 0x12c1c58389122e) (w 0x1341a883530556 0x441aa8049009e 0x18fc41983ff11d6 0xe2c1c484e48023)) (q (w 0x14c448b404b871a 0x1b02008c0111226 0x10f42fe43ff8c4a 0x245c4f884e58896) (w 0x18963f988c48b1f 0x111c475850b10e9 0x4433686250822 0x189452c88328c4b))))))) (q (q (q (q (q (q (w 0x24142c788c50542 0x15c288458f922e 0x245a288c9170036 0x104c4d3462594e6) (w 0x245a1c6c38d0716 0x2684419463f930a 0x23ac43a84190a16 0xe34480863f0b0e)) (q (w 0x14241f187cd0f42 0x44482866d1216 0x106648b86250b1e 0x240400189ad1065) (w 0x160402b8511118a 0xd9202bc9170832 0x297468b85c5044a 0x2314150841994ee))) (q (q (w 0x1b4448f8ad70dba 0x15c489858f0022 0x24044c089168a23 0xf8c3e687a1071a) (w 0x1894288890b0a12 0x2414008866d0b1e 0xe3436e88c4871b 0x15c489858f086a)) (q (w 0x15e00885110c7e 0x245c4758b4f1225 0x15c008856b0ad2 0xa8404e86a6871b) (w 0x21b446286690b4a 0xc043338003071e 0x20cc20889010a12 0x2a9c33a89e31216)))) (q (q (q (w 0x23ac1c5838913aa 0x9540088057169e 0x1b7448943e3922e 0x1062288c38d07c6) (w 0x10d4368891f013a 0x231415086731c06 0xf8c48982550a22 0xe3402b8011122e)) (q (w 0x1274356401190ea 0xf8e2188674871b 0x15c48b841984be 0x127430a45118022) (w 0x10cc21385fc8b1f 0x1444462801100ae 0x15e26586ec8023 0x4600889f1122d))) (q (q (w 0x13f2288c4970e41 0x292a03ac4ff00ea 0x334a2fec3fd06fa 0x18cc48b46258876) (w 0xeac24b84fc8c7f 0x195e24583648c87 0x19ae1e4848b0e41 0x4b4245890315f9)) (q (w 0x9740b380d10a0a 0xd1a34bc3b1013e 0x131419285131892 0x19da289c3b10876) (w 0x1b6c46246778802 0x19b41c1842b0fe6 0xd44027804d0092 0x4448d835506a6))))) (q (q (q (q (w 0x241428589170c7e 0x21d44f185550822 0x97c3f9883311d6 0x244c46289a1191e) (w 0x18fc48b86d70db6 0x231231fc0111236 0x20cc6ec851d0afa 0x1904008891b0a16)) (q (w 0x244a285c63f1202 0x1b6c36c84e509d2 0x242a272c0111236 0x19cc1b4855f0096) (w 0x190427288c504be 0x21d2272c63f1202 0x10c2272c4e50a16 0x246c33a89d50aea))) (q (q (w 0x9842d344e98022 0x142e31f890104be 0x23ac482866d09c9 0x19cc2c2841f09d2) (w 0x16c448944e58a16 0x1924336886d0aaa 0xe2c1c4804b0602 0x246c31f89010cca)) (q (w 0x15d2025c50b0022 0x4448d84470b0e 0x13a628586730cea 0x192c489838f06d9) (w 0x10c44be847b0dae 0x12c19983830ee2 0x242c27488eb0602 0x19cc208855f09ca)))) (q (q (q (w 0x1241c583890cea 0xd4c1a8804f009a 0x2404008891b06aa 0x4648b850b0c7e) (w 0x17c6b483b30699 0xd1a024c437099a 0x142025c325085e 0x2232026c3b302d2)) (q (w 0x1982027c8290006 0xd7a199c46b08da 0xb0c108434788ca 0x16aa1a8c2eb05e2) (w 0x8b4259415382a6 0x1a2c6a8422d8dc2 0x128c53d43538d1a 0x19743458d4706ae))) (q (q (w 0x1643f243558d1a 0xd7e0d98c3e86af 0x23541c1c25506d2 0xe2656b8095033e) (w 0x196c29c89e706c9 0xa841a9868d0d16 0x94425986e08717 0xd54496438f87fa)) (q (w 0xa841c788fa886f 0x16a4398438f8716 0x1a1c4bb81b10bd2 0x17cc06586470caa) (w 0x1d143aa897d0016 0x81c0d2873b0e7a 0x24540c6895f00c2 0x91c1b782810562)))))) (q (q (q (q (q (w 0x1ec2598715048a 0x19f412886e10112 0x108c40f88e50abe 0x221452c8843003e) (w 0xe8c44f83670022 0x5e456b868f17a2 0xe2c15083890312 0x1412005c38f086e)) (q (w 0x444c640cb8756 0xe3e00886ea8717 0x1bda1d1c0110efd 0x4425f44378022) (w 0x11ae008876688cb 0x2782236c0111771 0x4453044bf8022 0x12ee00884ba89cb))) (q (q (w 0x83a274c011172d 0x44007420f8022 0xe9e00883a6801f 0xc22285c01112ed) (w 0x440c043098022 0x4600880b28303 0x2c46a809515ad 0xd4c32d85a08167)) (q (w 0x112c33a451d8166 0x127451e82630aeb 0x1a2c28e836484c7 0x8b41b4451d8d1a) (w 0xd54464825f0542 0xe240598ad7028a 0xd5c09282ee8afb 0x113c20784d9025e)))) (q (q (q (w 0xa841c68a5900f6 0x19d4191836506af 0x1f5412f836913aa 0x1a24346868b0cba) (w 0x624059835306aa 0x152a207c3890a3a 0xc843e38c9d17f2 0xfc035850089b3)) (q (w 0xe6466a8385002e 0x1dbc0d2839d031a 0x261429a84d90e76 0x232c35082ab0da2) (w 0x95425984d3046a 0x5e434486690bda 0x1a2c346836506a6 0x64c2b9818917e6))) (q (q (w 0x5f44168423003e 0xe2428e840f1186 0x15f40598ad7028a 0x6341cb867a802f) (w 0x1d145af81a50496 0xc9c17d83350ef2 0x107c2ac8539063e 0x20b400f8423002e)) (q (w 0x230c30b8bf30ae6 0x15f4207819302fa 0x5e41aa86890cb6 0x2cc56b814506a6) (w 0x5e1c4851d0312 0xda44ea832306ad 0x2f843ea825f0cea 0x62428e801710de))))) (q (q (q (q (w 0x1a24346868b0cba 0x5141a9838906aa 0xe3a00bc0b315ae 0x111c551403f8dce) (w 0x5f62258dd8828b 0x322a1a9c5751259 0x29e41b243559806 0xd621abc3150c12)) (q (w 0xf441b2435988ce 0xe2600b85c50cc2 0xe5e00b85cb12e5 0xc942c483fb0a25) (w 0x122c4b54399878e 0x10bc26a440f8792 0x117c23086608967 0x5a40ab860e89ab))) (q (q (w 0x141458e831c89b3 0x10bc19284d90096 0x2462025c3b107f6 0x2f3a18ec29f02c2) (w 0x1a0c0f14513813e 0x27c12e80d08a3b 0x10340ca80488ab3 0x112405684a5064a)) (q (w 0x2b62468c008093 0xc9a1bcc01706f1 0x3002206c4470862 0x1b04376821b0d26) (w 0x3002252c6c7121a 0x13d459386390baa 0x17c303857f098e 0x30022bec21902ae)))) (q (q (q (w 0xbb22c4c5d50b86 0x864484857d053a 0x584247850085db 0x13b417286388afb) (w 0x30042ff86ed0d86 0x1a9c513849d091a 0x30243e045a18d12 0x1eec3e384191246)) (q (w 0x23bc43c836d1b6a 0x169e2c089270b0e 0x170436084c71801 0x1a242d086230ba2) (w 0x140a2d0c5a7125e 0x133c481805f02d2 0x1e3a2d3caed1366 0x1a4c2c488930b42))) (q (q (w 0x19bc17745a98b4e 0x5a435c86bb00a2 0x224c10c82ed0c72 0xeac2d4878f0b42) (w 0x169c34986911802 0xa7410c86de85db 0x135c20185b28b43 0x15fc57686930cea)) (q (w 0x277a2bfc2ed00b2 0x120442c814f0c56 0x19f4344892f03c6 0x169c45587f28b4f) (w 0x160449385a11126 0x15fc176836d10f2 0x169e22787f28aff 0x3242c382ed0afe))))))))) (q (q (q (q (q (q (q (q (w 0x85450a42ed8c2e 0x22bc1408859029e 0xbb413c825713a2 0x1e3c12c85a11126) (w 0x95e1478cb8829f 0x34c412b82190315 0x1e3c2c0825f051e 0x24644888af484af)) (q (w 0x2b3c22742ed9206 0x24544f8816916e2 0x3242bfc25f0582 0x185c17682e905e2) (w 0x1e3c2c3825f0aaa 0x29409a870485db 0x32425f883701b6 0x64435985f10d62))) (q (q (w 0x81419087c10a8a 0x10643e3874d1246 0x1f144c384790912 0x16e40f986cd0f76) (w 0x24bc42c8183006e 0xa74150829f1126 0x22bc34282ed04f2 0x23bc493850904ae)) (q (w 0x157c2c3858110f2 0x97c2aa86690f1e 0x24c430b881511ba 0x13ec2e34037829e) (w 0x2cc1ee40c9876e 0x170405641358542 0x24ac35386a91a2e 0x2ce0598bfc815b)))) (q (q (q (w 0x24aa0a7c09d0d01 0x5a402f42578db2 0x10bc27e42ed82ae 0x12261928b2087bb) (w 0x24c425286db098d 0x26144648623012a 0x12962c4892d006e 0x1b2c498425784ae)) (q (w 0x242436b81688b13 0x75c17482f10b12 0xa74252892b0466 0x95c464892d04be) (w 0x12964c2892c84af 0x168649782a91575 0x1b0464483a5075d 0x2dc41d645a99262))) (q (q (w 0x5b402a82470cc2 0x232417882e90246 0x75c03d85a9012a 0x44c2ec8a29046a) (w 0x1aa422f848d08ba 0x172460082a90d1a 0x168425282550bba 0x44e12b892f125a)) (q (w 0xba2091c2a913ad 0x75e1628d030422 0xedc08a85e50de9 0x31448682cf0e2e) (w 0x19c0a080a30b22 0x7c1908c3b10b2 0x20dc4778923049a 0x6142af84110862))))) (q (q (q (q (w 0x19cc33a83530aaa 0x1b6449588790db6 0x44c4988123125e 0x24b412a892d012a) (w 0xe3458d86a684af 0xd4e36586d1125e 0x5a4108890905d1 0x85c49786d702ae)) (q (w 0x24ac1a989310246 0x232414e803704be 0x44e089892d04ae 0x7f60a0801f03f9) (w 0x95e2ef83630955 0x9c21a9c0dd0a15 0x25449881130596 0xeb636c892e84e3))) (q (q (w 0x9c64958271052e 0x12966ec86dd0895 0xc322d0c92d1256 0x111c4f8430d835e) (w 0x95421a85928b53 0x16a41588d75130a 0x24b404a89310dba 0x4ec27445ab9256)) (q (w 0x16ac1d081490282 0x70c29081ad060a 0x1d2450981c7039a 0x16a44778c610e7a) (w 0x8242da88150dba 0x60c13888af04f6 0x24ac2b781131126 0x20dc4968879124e)))) (q (q (q (w 0x4ee49583ad0b42 0x19419784e50975 0x17ec37387d88293 0x6b418281490c42) (w 0xe542908c2b175a 0x1f840e381cd0386 0x2b2c3cc87491426 0xa0c2da873b0e7a)) (q (w 0x30240d241498306 0x60c00f84350292 0x24ac493881511ba 0x23bc2af86af1a56) (w 0x1044089889310f2 0x112c41b825f0ce6 0x24b420c89230fe6 0x21e20a4c13b1192))) (q (q (w 0x224c4958149040e 0x52649586d70226 0x24ac0a486d7088d 0x24b409d88c90fe6) (w 0x22bc14781b68293 0x4ec464892d0292 0x180a0a4c92b0b12 0x4ec46482a10226)) (q (w 0x4ee0a4892f125a 0x70409d41498a62 0x2de405180668383 0x2de2138c24d0296) (w 0x216403381410146 0x24c413880ad0556 0x21e441b824d012a 0x36d4497809d008e)))))) (q (q (q (q (q (w 0x7c6fa873d1426 0x9340a481c111de 0x249c0c18617106e 0x232404a88790406) (w 0x44c449813b006e 0xbe403e83a4808f 0x91c05181bd1912 0x4cc2d682d880fb)) (q (w 0x1dd43e085450322 0x1f43d1879f0e9a 0xac4486811d00c2 0x185c12382430146) (w 0x112c20881850306 0x1424339855f1bb2 0x1f613085550642 0x1fac03e882116e1))) (q (q (w 0x368c0e988af10b2 0x80c4938815013a 0x248c089889310f2 0x23bc2aa8aa71622) (w 0x24c40238261030a 0x4ec01b88c9012a 0x1f436d892e80fb 0x23240238dd90896)) (q (w 0x1a92023c13b006e 0x7b40e4407d893a 0xa84116819e815b 0x55c2668050823b) (w 0x4ee150838c8267 0x17da023c0471259 0xf4415e4149898e 0xb0c05782408323)))) (q (q (q (w 0x7260fb81748383 0x246465c84dd1205 0x2dc20e9c251051e 0xdcc31a41ed842a) (w 0x3254496422d8a72 0x3f40234241808e 0x19c0a08c8c84e3 0x21e441b824d10b2)) (q (w 0x2b7415583ac84f7 0x6ac3a18a9304f6 0x93400f835f02f2 0x2544988271106e) (w 0x104420f855f04aa 0x24ac43c820713e2 0x23bc08988930482 0x24b402389850b0a))) (q (q (w 0x140c27986c68227 0x9c616281eb03ee 0x24c4162817516e2 0xa8449786d70d96) (w 0x24ac20f89f1188e 0x232402389850482 0x101a089c92d0226 0x1264352427b8862)) (q (w 0xbe624a8da885b3 0xbe617c809d1775 0x27417c85c10cb1 0x10041d2866085f3) (w 0x33c422f825f0ce6 0x1aa416f8a011a2e 0x2c92197c969013a 0x38243e1879512f2))))) (q (q (q (q (w 0x100449f89550cce 0x97c3398e030b0a 0xcbc45189811262 0x1a9c35485a508e2) (w 0xa844b4809d1112 0x2e2c622432f92d2 0x1aa2048c0910616 0xf1c25e435f9756)) (q (w 0x1c4c28284fd0792 0x211a1cac43d0932 0x19d41258b5f04c2 0xeb63a282070306) (w 0xf4150808d06bd 0x211c0c3893f11b2 0x1f141d6844b0862 0x16d40c18931157e))) (q (q (w 0x4c03a435f813a 0xddc1e383bd00a6 0x12641ca86a50e26 0x146c04e835f087a) (w 0x4e4b48963065a 0xddc45183c91069 0xe5400987130d4a 0x27424c832d0a36)) (q (w 0x18b4352401392d2 0x146c1ca80130ce2 0x25a404e8499065a 0x59c1774013887a) (w 0xdde00b8bfc86bf 0x14021cac3b10c69 0xef61d883ad89b2 0x10ec203c3b10a09)))) (q (q (q (w 0x13fc1d884508977 0x7e42bb44518a02 0x137604a86f2897b 0x5560b2815500bd) (w 0x13a64b386cb12c9 0x21a2281c45d09ad 0x158c66b45779b7a 0x10fc06b45898a12)) (q (w 0xedc03c45a182ce 0x3560b280d48b57 0x16b632a864d04d5 0x37606e80db097d) (w 0xdac5f1846b0f51 0x12fe2f28c8086d7 0x33ba2bccb710af1 0x2b9c02c85790126))) (q (q (w 0x2544b38cd50156 0x36c22bcc253165e 0x176605485c584a6 0x17122f4c25313d5) (w 0x3522f6c0a90126 0x8fc0fa805f1ad2 0x94c2198db281ab 0x17ee04f85d88be3)) (q (w 0xd52301c33308dd 0x49c2374355884e 0x182621180e2824f 0x183e20b85b91999) (w 0x198227bc4f705dd 0xbb417746218ab6 0xd3c21483288c5b 0x1b1c34984d68c7f))))))) (q (q (q (q (q (q (w 0x1572320c2c51436 0x268444f455d888e 0x376444f46479052 0x664591464b9052) (w 0xdb419087c11a1e 0x1e4c3e3874f130a 0x22646e483d70f1a 0x223c1e0825b13aa)) (q (w 0x10e4226847b112a 0x227432584110896 0x1994414886b113e 0x66632388931142) (w 0x66421cc6d71141 0x192e0fb82428333 0x1b14363869107ea 0x6640be4655858a))) (q (q (w 0x20a20ccc829113e 0x226232cc89f02fa 0xfdc61689d5150e 0x223c44a83210a8e) (w 0x19be1508d9087ef 0x19be33786dd1119 0x137c415467b913a 0x1b042f288ad0a8a)) (q (w 0x1424543876d0962 0x275444c8dc90cce 0xfdc45186f30cf6 0x157c20885470642) (w 0x3764226888f0ce6 0x96c55388950782 0x227433788a287ef 0x19641fb867306da)))) (q (q (q (w 0x227c12d886b0332 0x1b4432388931052 0x19cc1fb836d113a 0x224c414886b04b6) (w 0x196444f81990c8e 0x9d41bf82568333 0x4bc28142578522 0x1ea21fbc6c104b7)) (q (w 0xfe402e846b014a 0xf1620e8321078a 0x2d402786331125 0x1fca26fc89f0332) (w 0xb4c5d84545887a 0x9da323c89f09be 0x10f44258893011a 0x223c20e89f1063a))) (q (q (w 0x97c2aa86470b0e 0x227444f84df0332 0x9dc16b889884ef 0x9de44e889f09be) (w 0x137c6218259113d 0x137a13bc277113e 0x3102323c89f04b2 0x9e438f46599842)) (q (w 0x193455f869d02f2 0x1e4432289870ff6 0xd4243808d0f26 0x191c26f81990cb2) (w 0x224c3328431112a 0x111c447856d087a 0x9dc44c85b1113e 0x195436588a28adb))))) (q (q (q (q (w 0x121c04680b90962 0xda4336832117e2 0x223c44986650ada 0x10c4223843d112a) (w 0x227c26f81990822 0x9de32382770c2e 0x15b644f87f309bd 0x14cc0cf427784ee)) (q (w 0x9dc45082d31762 0x212a323c89f09be 0x1914044808d1976 0x157c32388990a12) (w 0x137c16981991762 0x10f44498447111e 0x227c2b68431112a 0x4ec680456d8b4a))) (q (q (w 0x137c2b6868b0d1a 0x15b44b982771142 0x4ee13b88a109be 0x9dc450860509bd) (w 0x137c09d8619113e 0x37340cf413b913e 0x227a13bc0170542 0x137e44f86051932)) (q (w 0x15b623e808d061d 0x305435384910065 0x224c04e88a30276 0x2540cc80b5009e) (w 0x227a019c4df111a 0x2d4027889312ea 0x62a322c19909be 0x7f4106889d13aa)))) (q (q (q (w 0x2642c882370562 0x9544f188950642 0x93444f814b0ad6 0x13c449859d1096) (w 0xcc13c8095016a 0x137c446886b003e 0x4ec322888f084a 0x1b7444e40338332)) (q (w 0x227c09d80330a62 0x1492019c4df111a 0x5c62aa836d02e2 0x7f609d80330871) (w 0x227a21ccbb1113d 0x1b3445144df8dc6 0x4ec01988a1058a 0x4843b784e08a4b))) (q (q (w 0x5d4051818d190e 0xb5c44c852515ce 0x106c00f83210ad6 0x151c09d8199112a) (w 0x227444f825f0aaa 0x223a20dc4df03fa 0x227c12f841b1a0a 0x223220dc1fd113a)) (q (w 0xcc450841b0db6 0x106e43588930276 0x2d4027825f0cb1 0x137e20d889f0332) (w 0x228c37d8ce700cd 0x23466f86cd0f2e 0x226400f84df0286 0x10845a789d5111e)))))) (q (q (q (q (q (w 0x155409d80331142 0x2d420d804f04be 0x7f444e889f0332 0x161c2d3403390d6) (w 0x4ec44f80330872 0xc1e981fd113a 0x66405a841b009e 0x13e22086768067)) (q (w 0x1c8206ac44901a9 0x14b41f6413b878e 0x126416c80990ab6 0x2640f341998cc2) (w 0x106e0ab890283fb 0xba2039c07305d1 0x17e220dc2eb0836 0xa845ec4439802e))) (q (q (w 0x138600b86a889bf 0x1b04361812f09ad 0x14b604f83ee8a4b 0xfa2207c43b081d) (w 0x142a2a3c3c7084e 0x1a2c674447388e6 0x1de03b83ba8b3b 0x184a1ddc427136d)) (q (w 0x10f433a45a7852e 0x37d2323c8590c8b 0x86401940a7814e 0x19be09684d68cb3) (w 0x90a33bc12d0b65 0x135c1b183f51042 0xb1432a86b90cee 0x21343b6467b84b2)))) (q (q (q (w 0x19b419087990f8e 0xf7e1be83de8d03 0x142338c4310ce1 0x12dc08b469982aa) (w 0x12de0c7882c822f 0x2802016c02d104d 0xfdc30946a1802e 0x20f21fbcc151aea)) (q (w 0x6242f046ab8006 0x140426489028d5b 0x33fa359c4d90c7a 0x1a7235bc48d093a) (w 0x1ae6331867f0b72 0x341a35ec46719fd 0xec430546c98d16 0x255404a88ce8c17))) (q (q (w 0x258c04a81928d9f 0x1b5601b892a8da7 0x143c0598ddb06f1 0x182c22e80508167) (w 0xde61d8844909b2 0x144a287c49706c9 0x532289c433078e 0x289a0a6c4650e66)) (q (w 0xec434c44658946 0xed4011834e8d33 0x173e2e78032869f 0xca36fc2a90065) (w 0x2aac01943318662 0x6260c480328dc7 0xca372c3fb0a31 0x1734116421b8436))))) (q (q (q (q (w 0x210a374c36f045b 0xc0469c46eb8b0e 0x153419084b10cce 0xdb4376883d104e) (w 0x20c420a88430b02 0x20dc02b88390dd6 0x289a2a6c4990b1e 0x153426383650ba2)) (q (w 0x179e344854d0bce 0x179c375c5c1144d 0x1a241ff454d8a9a 0x17442e08365098e) (w 0x282434087ba87ff 0x20c441c88370ac6 0x210c2238671087a 0x16942a683ff09fa))) (q (q (w 0xd9426385f70a12 0x20f451385d10b82 0x1bb21ffc68917fa 0xffc2c78a7109da) (w 0x17044b943ff8a9a 0x20b424e858f147a 0x15361ff8847012a 0x4de52e82a1026d)) (q (w 0x13661d883fb09b1 0x254416854d026d 0x163a09bc3ff108e 0x209a1ffc4e10b3a) (w 0x1e4c01989870682 0x163c13183d705be 0x104409b884108e2 0x199c21888390782)))) (q (q (q (w 0x20dc22388310602 0xf2131c7f3087a 0x1f54119808902f2 0x4dc42082a104be) (w 0x10c441c84471062 0x13863f9843d106e 0xa8c54c8d830d51 0x98e13184e10066)) (q (w 0x98c41e82a107fd 0x138621889f084c7 0x30545dd827916e5 0x1d343ca83d708e2) (w 0xd0401e87c50f86 0xf0420a88270306 0xc042da84e11072 0x274423883d0cce))) (q (q (w 0x98c4168209012a 0xe2209bc1371082 0x3562104c5290bae 0x824352858f0106) (w 0x274423898500ce 0x5dc131882d012a 0x16a44184067826e 0x18cc41b406780ce)) (q (w 0x17242c7406780ce 0x211c09182a9182a 0xcc131882d012a 0x1d40bf406780ce) (w 0x5a4108861a826f 0x9440c5835102ae 0x82615083ff033e 0x1b74108c0671085)))))))) (q (q (q (q (q (q (q (w 0x8d21c4cbff04c7 0x21041c483ff8366 0x7dc5b843899086 0xe2201dc03b1602) (w 0x210a1c4c84304aa 0x3662270c389192a 0x1384067854d8366 0xe244218095013a)) (q (w 0xe2408e882c8713 0x98e131882c823b 0x47413185311081 0x164c50d42639086) (w 0x211a1c4c689058a 0x155442083890da2 0x47413182590f1e 0x2d8a08ec2111086))) (q (q (w 0x177415182191bfe 0x74407684aa8433 0x95c13a82910bba 0x345c25540ed9a62) (w 0xc9428b41d194ba 0xec42c1863c84af 0x9d662d803284c7 0x2d5a148c16704ba)) (q (w 0xaa409186a9091a 0xaa604f8db68547 0x352a270c6a10065 0x8940e845318d1a) (w 0xfd20e8ca5d0542 0x30bc34e422583f2 0x179e0ca82ec8ac7 0x1f1c3b686b10a95)))) (q (q (q (w 0x1ca30dc3210f32 0xae46758a37051e 0x62c16182f48ce3 0x1ec6238195048a) (w 0x279438f89910366 0xbd64af878f04be 0xc8430d8bf907f1 0x1e34589879902ee)) (q (w 0x218c0198035199a 0xbd413c829f053a 0x112c223884111f2 0x1e3c3f9855f0822) (w 0x106449c8d810782 0x1b4c04a867f04be 0x1a064af892b12c6 0x33345898b7102ed))) (q (q (w 0xa7413888630066 0x73c6038279053e 0xc49c88d305ea 0x27c442084110862) (w 0x257c340892b02fa 0xbd464d88d285eb 0x100447c468192c2 0x157c44181e3168a)) (q (w 0x24e425f86408d43 0x195447c86770806 0x1a844a783690b0a 0x1cc13c829d0066) (w 0x301c2d9818d0146 0x10440e7847b058a 0x97c339855f0fe6 0x258417a895f0d02))))) (q (q (q (q (w 0x1b344b141cf9256 0x12fe4b082f5039e 0xca14ec29d0065 0x75401942a7854e) (w 0x7660ec803283ab 0xca149c2930065 0x174c01941db83b6 0x174e2ea80328b67)) (q (w 0xaba2e1c5c30065 0x177401942af837e 0x176e2ed80328bab 0x6e22eec9a30065) (w 0x6fc11141b9837e 0x87e0df821e8447 0x177a0c5c1bf0315 0x6fc2f145df837e))) (q (q (w 0x17262e480328bc7 0x10a2f0c1bf0bc1 0x2a640194043837e 0x84e10980328d03) (w 0x2fca350c8710065 0x11401946ed837e 0x85e10b8032808b 0x882377c96f0065)) (q (w 0x2b140194221837e 0x1bde50680328de3 0xca37ecab90065 0x41c01940cf819e) (w 0x4160828032820f 0x3fa010c1bf0041 0x6fc02040ff837e 0x40e0df81028083)))) (q (q (q (w 0xca040c1bf0101 0x6fc1c042df85be 0x1bfe65280328703 0x18121a8c3510065) (w 0x2abc0194605837e 0x53e0a780328e03 0xca091c1230065 0x75c0194115822a)) (q (w 0x42e0df810a83af 0xca0dfc1bf0a99 0xa8c01942198432 0x2543f88c7c8067) (w 0x257c35786d30542 0x23e414c85dc8547 0x1ac5b884010aa6 0x914488890703ea))) (q (q (w 0x1ec03f8351048e 0x1b840bc80890c0a 0x253c076878f0e3e 0x220c078847d0546) (w 0x1b4c15080950fe2 0x3b61e9895f0d5e 0x1fc40768b6510c5 0x3b635786d3012a)) (q (w 0x3b44b041f592be 0x12f436040ed92be 0x42c22e8b4106d2 0x305468c86a70956) (w 0x3f607e895e8533 0x3f4151c18b13d5 0x280a07ec95f04c2 0x258413080fd0dbe)))))) (q (q (q (q (q (w 0x1fc426f40fd92be 0x3f4420800311a6 0x257c4b080ed12c6 0x1a2c2e486a681db) (w 0x3f636f8b590b1e 0x191433a844b030d 0x6cc2f3899086a3 0x12f614e82350dde)) (q (w 0x1a6333830100d1 0x29742ea85c91c2d 0x1a2c16f44df8d02 0x185c69288d685bf) (w 0x11207ec19301fa 0x95425e454d84aa 0x9541a880fc897b 0x187c5ea40fd897a))) (q (q (w 0x33344274553908a 0x233a2eac0031196 0x16c425f45dd8d56 0x14244e284c30bcf) (w 0x1a424385070c9a 0x20c4412828b0782 0xca034c82d1072 0x1abc37980670006)) (q (w 0x112c3228113097a 0xd2019c0fd0cea 0x2b743e1884f0f2a 0x230c46b85b1157e) (w 0x19e00181931196 0x2b7411a808900d1 0x17740198067108a 0x157c11981790312)))) (q (q (q (w 0x10c4223840d0896 0x19d433981130822 0xce25e80fd0c8a 0x19e05282ff074d) (w 0x12fa019c2550065 0x21142aa80698db2 0x1a2052c1130006 0x1e32034c83d13aa)) (q (w 0xf0418083d707aa 0x954052806901fb 0x10c422388391062 0x199424389f10822) (w 0x1b7c0018845104a 0x44c0be8033054e 0xe7400f886e80d3 0x18740c484b50e9e))) (q (q (w 0x16c401a88cf0f26 0x175446588c30b4a 0x9e42088431088e 0x1b7c46b86830326) (w 0xa9c427829317a2 0x1a425b81130066 0xce31989f1097a 0x41c6a380df1371)) (q (w 0x6241be853d083e 0x2966c783e080d3 0x261405286bb0b25 0x1a4c26b80ef13f2) (w 0x10ac19380070cc2 0x29612a8a2d009e 0x1b041dc835b09ad 0x261403683af00f2))))) (q (q (q (q (w 0x29432d832703e2 0x11140b78029145a 0x7540ec8bcf0856 0x272c1e58293045e) (w 0x1c027806901a6 0x13e169803304aa 0xd741b184ad0685 0x30fc4c28189074a)) (q (w 0x13c0198ca9054e 0x156a034c0990cbe 0x2540348123029e 0x1a4c4dc4069809e) (w 0xf1c2ca852480db 0x1634508866106ca 0x296034806d0066 0x34e08a807918a1))) (q (q (w 0x34c1ba837307d9 0x10d40148a2d06ca 0x27c40ea81d90882 0x13c12a8c3f130a) (w 0x198434880a500da 0x32a4153816f00d2 0x13e01982d31342 0x13a069c18901f1)) (q (w 0x198434880d30132 0xf2c052806900da 0x26436f89e4809f 0x25a436d803280d3) (w 0x13e027809500d2 0x235a034c29d1a61 0x29636f806d8dae 0x13c654829d0326)))) (q (q (q (w 0x1b5c0c9404f8066 0x2944f240d391ae 0x12fa06fc0330326 0x211413085550dba) (w 0x1b6c42240f98006 0xc019811d020f 0x1b6c4f780f88247 0x13c01989e50dbe)) (q (w 0x44a06fc0df0246 0x249a06fc0df009e 0xa7411a40f98bba 0x24c06fc0df04be) (w 0x5be36e80328247 0xc09181070065 0x1bda083c04f0226 0x210408386df013a))) (q (q (w 0x254001816f0246 0x15b2083c04f0226 0x19cc20088c3003e 0x7e41fa886f04aa) (w 0x213c46c8b410d82 0x172427088cf0c2e 0x345c255845d0d4e 0x2945ac80df012e)) (q (w 0x64c25b804f0226 0x64c36881070066 0x272052c1070066 0x41c0c980a50da2) (w 0x41c0c9806d0066 0x15fc174406d8066 0x29648c85550cb2 0x742083c25f1549))))))) (q (q (w 0x41c2274123813a 0x2d402780df0066 0x5be036825f0cea 0x11c423d81470aa5) (w 0x1b414e8bda83a3 0x23fc00f830e83ab 0x33c07681d51112 0x7440448553013a)) (w 0x44c14e80b50ce6 0x380c01980df009e 0x67c06d04be 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994135250518020),(1,5704785945),(3,17114505373),(5,1139548711078895809),(6,16711630906),(7,387334858734755856),(8,1393934065102628239501694128520255545387679750),(9,5152348597847037439546965524815913),(11,16980599013),(13,9335174030110769193086),(16,1026926272452075557),(22,140197933621288),(25,16710893612),(26,12544348967910376710169),(27,1121528812595060820),(28,1085498367449604297),(29,140200283406439),(30,279804977465557526442846486548),(31,19948973277235043740205060),(32,66498447197149730050310189),(33,112160656171053),(34,125907034898476),(35,15302557780),(36,70126147114818682179338336),(37,596756015640326151694317305952),(38,8191327256760424734816),(39,16711852076),(40,999917878492004448),(43,1148550411902967904),(45,136349709860892),(46,103366958029716727928602697),(47,11678236816),(49,2535551286409799707734708096147464),(51,1248979221146451674688099403079711829231009798),(52,136902151012396),(54,16711680044),(57,7121298999747529728151),(58,999920078052008032),(59,596759038729728515754388160609),(62,1139548160517578848),(64,1135037413527871533),(71,102762089264516543759458309),(72,59157542118927522824338441170095153157),(74,1040449),(78,16980598910),(82,5050916742488649495358291552960556),(83,2535556246632622053998949011103752),(86,140203504574639),(89,76473708761182023664074854),(91,136355548766273),(92,2393611563733162676467502080901140),(94,1148538314456154256),(96,8892375604549595537584),(99,136905372401817),(100,72845787460067835063435360),(101,8892321554207039815776),(103,75263564938484090780614681),(105,1135044008180719680),(106,60755569920625424339247200),(110,2150123604822501389363800002658310),(111,16711319596),(113,20771662145633012813227876524625338397),(114,1139547061341561020),(116,72846414752968926645887181),(118,1080932087806828629),(121,139654688407705),(123,20771378184468201260301011912183021588),(124,1026937276159164516),(126,3732250600294588077989211480432713),(127,1135012671696379949),(129,56825417187140972093505581),(130,9335178537557613314092),(131,136902688120981),(133,1080994217999425581),(136,693273020434028447872634224648),(137,1736788),(138,8892402629995650072620),(139,846786653761943454492775669791),(142,16979787800),(143,304567405619033304684401311766),(144,8376927351593282970459234346778646),(145,5172640919134425826171149813080161),(147,75566055071195379098968215),(153,7969961828124573556832),(154,1139547061341692097),(155,9408965499559270350944),(156,1121528263912661095),(157,120960776331477),(158,2150175607069896720337866078683142),(162,136904567234656),(163,1139531664621478014),(164,9408965510004562772064),(166,237703832053155936910694285318),(167,139103589875756),(168,88521357631584),(169,132504104698009),(170,95668317397088),(171,106113677910112),(173,88521223381088),(174,136352327770209),(175,88521223315552),(176,106113677893728),(178,88520954880096),(179,106113677860960),(180,106113677795424),(182,5940563246247708852321),(183,136903559315481),(184,1148554810352115814),(185,1139547061341618364),(186,12953567398),(187,16711983206),(190,16711360608),(191,140204511576208),(192,262470491963644308956066914310),(194,136905372541112),(195,139652205051969),(196,15369281580),(197,15302172717),(199,136902083813440),(200,17114611931),(201,136902083477568),(202,11745419366),(203,140203907309670),(204,9335178518315957805152),(205,108203214796076295335501894),(207,16980123812),(208,102763306875729497698246724),(211,157908300304598933639340867190912580878344),(217,16711327847),(218,8892402627796157202577),(219,1148554807130685627),(220,102266259726381),(221,1144051207435460672),(222,846814764497334261260317548614),(223,136904499322925),(224,106115221471391),(225,7221280614359363798183568682098724),(226,732891635790277062173288349721),(228,131404593086639),(231,1148556459552440432),(233,16174817467),(235,9408708775686396190764),(237,130304812818476),(238,9408965510003355557990),(239,104465954095207),(240,70427898945374174793859209),(241,309521885859327508242703425577),(242,108203214755541699262816303),(243,12953354388),(244,12953567385),(246,1085473624948007015),(247,139105067024588),(249,2535603288355037357259617449910313),(250,9335133435034107387989),(254,14295769252),(255,9408961006403526860902),(258,742796666782169733297973993489),(260,16980123744),(263,3726688208735562678276),(264,139098422247448),(265,132503030710316),(267,1148554807130456108),(268,76473450475223849004122156),(269,1085498365838499884),(271,864788446912315437),(272,131954281685037),(273,1080961229026099245),(274,1080995317913477223),(276,17114341529),(278,8892402627798036660429),(286,125358554259597),(288,16174973012),(299,628946084140271243268101578854),(301,1004424227301351521),(305,8892393618947635019872),(306,12885819456),(307,1032479775680835256241600561188),(310,1139541012483276900),(312,77078208456368551001120864),(313,9335178528762594173030),(314,1085473625417711660),(315,139103859155137),(317,9187478466036227424352),(318,140200283406489),(319,101165808427144),(328,1085473623336812588),(329,12685107244),(332,347130056165942898292975850985296344391725),(333,20771662145633013145300801646731165741),(334,12953559084),(337,125356674850861),(339,12684861484),(340,1031443076219478169),(342,118210453504103),(343,9298023808194401501229),(347,2292179710790080396511206837559321),(349,106115691405456),(350,140202900938962),(360,732894659248524229666949767173),(362,8892393618949313044681),(363,136905372770497),(364,1139548160517644384),(365,8892199941622730260640),(366,9335178520515183075512),(367,139103993077804),(374,106114550341728),(377,1144045712696664167),(378,1080980467190988896),(379,12544308438262711230531),(380,1144053409747542142),(388,32522202727454805609121757346289518554658002485252),(390,1703910595355922362895970749956100),(398,132504104444000),(401,13423403111),(402,118210990497894),(403,14362935495),(404,14362927207),(405,1130522268021588116),(407,76775976929407296380829721),(408,129207985799212),(409,15168397467),(416,107598567364772951415431209),(419,15168430299),(423,72846340893919642593206417),(424,1144051206898581569),(425,2150123604822501335320604474130436),(426,1126020867551830112),(427,626467786025566783977530400916),(428,8892389116999154401382),(431,7121298997547969486944),(432,1117002664724045849),(434,15705260236),(436,136904567095398),(437,3791298205339090199059127659341176099041427476),(438,136905372803174),(439,132506789388390),(440,128452353245149422426816524),(443,139104396026076),(444,596757224713670174916536483936),(445,1144045712696524903),(446,15369789542),(448,1139543209828728877),(449,16711983268),(451,1080949678985977884),(452,9408979016403654213734),(453,3166831053069703132748883200831401373210902534),(454,1139540461855670368),(455,1783450743219552262),(456,9408979020804519182438),(457,15772442726),(458,8892402629997261037664),(459,139104396026049),(460,8892299034559366611040),(462,812122821726034709945124069384),(464,2048704128861886609078791503609881),(465,1783483732595408962),(469,132505178579040),(470,596757224824436216000735395936),(472,132505178546272),(473,114912455172192),(475,132505178087520),(477,999917329072046176),(478,596757224824436212152444698720),(479,140203907735654),(481,1071984269831225446),(482,31241002605526448852814686713990772068520819179545),(486,1044959371652808806),(490,1022594086837910571139595911241),(492,12544200349672429617172),(493,1071984269830963302),(494,8191345278856522702944),(495,76775645027645354099114086),(496,1071980969417031782),(497,136903627571296),(506,1080995317913337959),(507,77078356178964670010007740),(509,132506789159014),(510,128108474212454),(511,136901815631975),(512,136904835670118),(514,1117020815994978407),(515,8892321554206771380320),(519,1031444725486919776),(524,136903627645024),(525,8892199942722308997216),(531,119311441764448),(535,119311441666144),(536,136903762042976),(537,119311441272928),(538,1080992018976014439),(539,1765436344710070278),(540,139103590563942),(541,119311307448416),(542,136903762026592),(543,119311307055200),(547,136903761928288),(548,119310501748832),(549,136903761535072),(551,8006850814871858249825),(552,5030634335908050338322650324205664),(553,9150562459340244189281),(554,131407411535974),(556,71637267518373420261245076),(557,124826092304153396034289690),(562,1148557009039827149),(563,132507192090726),(565,1769972933713297474),(566,27404360062709431466254141568975897514718521327620),(569,3791284592382695805292948032270730953062662148),(570,140203773485158),(571,140203772993638),(578,131407277252710),(580,8154447287659701805158),(581,121510733455456),(582,139103053766752),(583,121510732996704),(585,132507191599206),(587,121510330736736),(588,139103053717600),(589,121510330343520),(590,139103053652064),(591,121509793472608),(592,139103053258848),(594,136899466240065),(596,1031441426146426982),(597,8154442781860312612961),(601,118210989703264),(603,136902083084312),(605,8892321552557503938656),(607,138554572963952),(608,1139536613565079654),(610,122610245099616),(611,140202699612256),(612,122610244640864),(613,140202699579488),(614,122609976205408),(615,140202699120736),(617,14429913191),(618,15168413915),(619,1004422578033639521),(620,8892235973166782791776),(621,1144036915530088606),(622,139105065934913),(623,139102986444844),(624,139103590383660),(625,106113140916326),(626,215421515808933400127878594564),(627,1148550411500175462),(628,139654890193009),(629,122610379333728),(630,122610379268192),(631,122610378874976),(632,122610110832736),(633,122610110439520),(634,122609573568608),(635,66801158289935445884534880),(636,121510061940832),(637,119311038685280),(638,999920078052524128),(639,999920078052130912),(640,999920077515260000),(641,1004424227301081185),(642,990910679237263456),(645,32039854976030798694629380),(647,1053963823471042656),(648,972894631594926176),(649,8412683688642851577952),(651,76775645036654204500361318),(652,8781695138458540515430),(654,309516143387856812470385877033),(655,76775681939150651088568423),(656,13134568226422339960868),(657,131956697014375),(659,9408924969360372056166),(662,990910679573102745),(664,139102919295133),(669,1062977070777794662),(672,1044961022464073892),(673,63145226128568818185899969870798749716),(674,136903493427296),(675,990910129816895584),(678,136904567169068),(679,963875881360351296),(680,1148519070318067814),(681,76171514163692631424467029),(682,136905372401766),(683,76473450452709699896279142),(684,7969952812676766965910),(685,130307430572135),(686,136902687375456),(688,1085496718383431782),(689,20771662175345689523848798709425340436),(698,136901546942560),(699,1144046257217216540),(700,10671562817),(701,136901546917991),(702,8191340771407597641824),(708,13134545706773861965860),(709,130306423800013),(711,139103926198368),(712,338952808727780242388947167120295844847624),(713,1076488416798376038),(717,1067482317055295675),(718,139103993372860),(720,64382421166437909448949856),(723,1139548158973927520),(724,16711753824),(725,72844274606351017906864224),(726,11585001168741595570202),(729,139104396091436),(737,132507057872940),(738,118757524684948),(739,869295894964732048),(743,132507057823788),(745,132507057627180),(748,14496768148),(749,130307497500716),(751,8855504637150434525229),(752,9298240007368015970349),(753,9298226494919463764013),(755,9298239993616804978789),(756,1343641),(757,18777597010780121137247816918254010372),(758,1769625),(759,128657827537100),(760,118207768854624),(761,94905362591999278646140963),(762,8560307181378184986726),(763,1148555360108003430),(764,137454323122278),(765,14497259673),(766,1062975420436652134),(768,139102986657985),(769,9224389972431117967570),(770,1139547610224795693),(772,20771662145633012702493361739007238169),(773,8892321545959897243744),(775,2535603288354631497357650615836697),(776,596757224750631225307387707488),(777,1139548158973935712),(778,1139539363417915488),(780,136904567169126),(781,8376949638745267436997527479066662),(783,76171514163677233965932569),(784,1126030214273056871),(786,125908377215072),(788,1085473625686343776),(789,9408924973208125767857),(790,7121298997547969658976),(793,16711852128),(799,574468561203061794159583101031),(800,9408911451963882979425),(801,8892330561406831796320),(802,136903493353568),(803,9187307296807142981660),(805,131404391710895),(808,309517654655852345188011106340),(810,9408920463561184444519),(811,1053963823135424608),(812,132504104607788),(821,120411020501088),(823,1004422578033582177),(824,12953542840),(827,1148540513479491743),(829,631424684523328584216902164577),(835,8377477000597060416286307802914836),(843,4888635186063865384951494271508576),(844,72845971959038166925779040),(847,136903493427353),(848,1139547059932069932),(854,76171182140358788508123301),(857,4888645092304410363104644838506592),(859,1139547060871864416),(860,114852638899389978756218925),(862,9150670559476404813926),(868,139104396075196),(871,139653279121508),(874,1121512868400726100),(879,16980090924),(880,12953550996),(881,139104395952172),(882,8892402624498562048102),(883,1787965338231554052),(884,8892402626148567720038),(885,1148557009375551708),(886,864753254150807593),(888,125906699059244),(889,139105066270805),(890,1022571721747150195846537592854),(892,15237474508084322050083),(893,3547417),(894,16979796012),(895,14295769132),(896,139104395681836),(899,883923342897642492283918254105),(900,124825206662251983023669283),(906,16644218908),(911,16711647396),(913,120406859235476),(918,3547421),(922,124826092376219787239112746),(930,3547433),(932,3416365),(934,3547437),(935,3481929),(938,3383611),(946,3547457),(948,777463219196379063835288641562),(955,3514697),(957,131403519107230),(967,16712007873),(968,3449173),(970,3514709),(972,3383639),(978,1067470223769706644),(979,72845197015620544632070284),(982,137454725931218),(988,2190750330402161762012256058769428),(991,3449189),(995,3383655),(1000,1130524467246309524),(1005,1139547060871864533),(1014,8560320698774942449828),(1016,1121528261026644032),(1017,16711876801),(1019,3416445),(1030,1121523864859910328),(1066,7221379650771432515789579843346473),(1067,1139543212782600410),(1153,132504104607902),(1158,17114325136),(1162,12953575568),(1164,132504104698016),(1168,1139543212447015100),(1208,1135036313546424476),(1209,139105000063169),(1210,16711852233),(1214,3416405),(1218,2040040),(1219,3481957),(1224,12349390997),(1228,12349391001),(1229,1360025),(1232,16711852185),(1235,103367511432038939215175750),(1236,109958746939495),(1237,968380035106193552),(1239,106115221536912),(1240,120960776315028),(1244,137454121869525),(1245,1139547061073256666),(1247,16712007896),(1248,16779067605),(1250,2535603290470436162648534027829268),(1251,16644554776),(1253,14295728312),(1258,136905372770488),(1265,136903627808952),(1268,16779067541),(1271,1253479),(1272,2040024),(1274,2535558722512516134796365530431500),(1278,119310501748820),(1279,8892393622246639665327),(1281,12617973913),(1282,14295449750),(1284,13134568225872584286281),(1285,990912329042010260),(1287,1135009364772757533),(1289,3416421),(1292,2924885),(1296,118761551593620),(1299,140204713017564),(1301,139104999809221),(1311,136905372664009),(1318,12617719956),(1326,139104999932097),(1331,1085496718383685828),(1336,9408979020804519690448),(1339,140204713017537),(1342,8449599696438547857613),(1344,122607426191521),(1359,1121528263913046119),(1360,693272114366956623696335413268),(1363,136903627571353),(1366,102762421346446116274118676),(1369,1144046255203950657),(1370,117110606332057),(1374,102762421346442267177754644),(1380,2292130184724847454198364400459796),(1381,3449129),(1382,693303849223123828823946371080),(1383,14429913254),(1390,12617973917),(1395,16711663766),(1396,16710623255),(1398,1148555360107765935),(1401,136904768684225),(1406,8892375600152220139696),(1408,17114710203),(1415,1085493419445952713),(1417,1080989263283986477),(1425,812119194395164532798566768648),(1428,9298154428528259072029),(1435,120960574849172),(1441,118210252177567),(1442,20771662145633012960815346511126167597),(1445,14429962424),(1449,886400735498763035597200875593),(1450,1053962173263904832),(1455,732894658104826098746225098777),(1462,16779067607),(1464,11678310503),(1468,16783288479585856710620094892066676758),(1470,139104865165356),(1472,102762974748764479068282905),(1480,8539350036507128457588257256054792),(1481,881448370804924729788666847273),(1484,103065206253218178899132452),(1491,7261949420227588158694346490978342),(1494,107598678076773038303813667),(1495,9187455935386055524416),(1497,139104865165340),(1503,125357748953229),(1505,8707854107422026203217),(1509,16711868617),(1511,8412688192243150422164),(1512,1523770),(1513,16711688349),(1516,1148557006153941176),(1522,12544308436063486500884),(1523,1139540462795399294),(1525,139100905013276),(1526,16980123796),(1531,693273020434064475570141560849),(1532,12348350487),(1539,17114341542),(1547,140203706269889),(1550,12953567382),(1557,107598678072269438676475945),(1561,16779067611),(1564,703177749821822150881258446868),(1567,16711450772),(1570,107598235323386772274356229),(1572,1053962173867958469),(1577,20771662155537440301522509057554415676),(1584,89464679944441726964629529),(1585,3992279881050162409759403015751275290189701128),(1586,1042378157802076468892043608100),(1589,1022435876964696212),(1590,1130522268021661844),(1591,96721112518173455911616544),(1596,19275996696640531701791573239889805380),(1597,71335183677961896250147016),(1601,125359158362309),(1605,137454121836757),(1611,9371783744745506840637),(1612,139104932896961),(1613,138554572021825),(1615,16980123801),(1629,12953297044),(1638,2535603290470288584192343247396889),(1641,125908578640073),(1644,138555108892737),(1645,14899929286),(1648,1139540461855711389),(1654,841834289289466077568756686868),(1655,7379557918178389729428),(1661,1144036915731415198),(1663,136355147104460),(1666,1121528812662235320),(1669,72846340916446986914766993),(1672,102763306790159455309299732),(1674,1085498367650930864),(1675,139104999809212),(1676,140204712763580),(1677,1080989268317118505),(1681,1135043461647204461),(1686,74962293200718758890127561),(1688,136902151209124),(1689,14295769245),(1693,139104060408001),(1694,16711647335),(1697,1540249),(1698,11007107220),(1699,1053968221517553861),(1705,139104127590618),(1707,1139539363418030293),(1708,140203505000658),(1710,1139547060871864477),(1712,136355548995649),(1716,905319193217540233),(1719,9224403481030506987717),(1721,1085498367919587473),(1725,1117025214645706970),(1726,1117025214645616684),(1732,8892393620597372362897),(1749,977366891314708508),(1750,136354744402037),(1754,13134644787066249257001),(1757,14497276057),(1759,1026939476592099476),(1763,1117002665797935205),(1766,9335178529312349847717),(1768,1117002665797935145),(1776,139104396091610),(1786,732891031327407791653662302216),(1787,136343804387353),(1789,14899937495),(1793,136903627710648),(1794,1116976274834137129),(1796,107598678076772488548032553),(1801,6673368352971174778585110137741320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6c36b80a5097d 0x97c05a8e03019e 0xcc027806d053a 0x154c36b84be819f) (w 0x33e067816e83a3 0x97c14e81d7042d 0x1b5c2a9416f80da 0x25544ea814f12c6)) (q (w 0xcc33980cf02de 0x97c027811301be 0x1b2067c0b500da 0x1b44067414f8a9a) (w 0x2940a78033129e 0x2d4036825f053a 0x1b8c2a9414f809e 0x1e545568d1108e2))) (q (q (w 0x2242aa85890f86 0xcc21080b501be 0xc04036825f0ce6 0x5be0a7804f0226) (w 0x11c423d84df0aa5 0x97c339811301be 0xcc05a804f00da 0x75e36881f483ab)) (q (w 0x14840eb85e70aa5 0x7545568793130e 0x224019817902de 0x157c06780b501be) (w 0xc04036825f0ce6 0x1a40a7804f0226 0xa74052414f80da 0x2d4027806d04be)))) (q (q (q (w 0x29436888f8814b 0x2960678033029e 0x1b4052810701bd 0x114049883c814b) (w 0x294036825f01be 0x4742c381d0819f 0x37c089825f0ce6 0x294036804f0066)) (q (w 0x210436b8844820f 0x261c2c48555023a 0x41c4188abd0f26 0xcc412806902f2) (w 0x25c02781130112 0x37c036825f014a 0xce06f8093019e 0x1d4a027c49d144d))) (q (q (w 0x10ac3f940018002 0x1a636b86db04ca 0x195433d86770c81 0x1b1a052c25900db) (w 0x33e16286410cee 0xb1412c878f0b26 0x1b6c1328069014a 0x73c36b86cd12c6)) (q (w 0x1b3436b869b12c6 0x29612c818480d3 0x33c0ff860703bd 0x2941628259064e) (w 0x305c2018674819f 0x181c5b840df84b2 0x301c12f855501be 0x33c138862c81bf))))) (q (q (q (q (w 0x1fcc5738c0701be 0x19cc31582c504be 0x111c51f40cf84be 0xc319811281bf) (w 0x33c0c98831020f 0x37820a7c17d0c2e 0x44c21e82d90cd6 0x64c34482110006)) (q (w 0x5be0be8617019e 0x33c0c981071089 0x41e0b7817d0c2e 0x20e43dd83c107a9) (w 0x9042dc80031412 0x191407c84110862 0x9544ea85550cea 0xcc0be814f020e))) (q (q (w 0x41e30b80cf0326 0x41a0a7c56b16a5 0xc49740df81be 0x11941b24107908a) (w 0x102a0b7c6af17ce 0x6fc01941858162 0x44c357801b02e2 0x33c0c9811d0006)) (q (w 0x95401d401b8c2e 0xabc1ff403b832e 0x5c40198255000e 0xee01d801b019e) (w 0xec08386db01bd 0x185c06781930036 0xee13080c68037 0xa3c0a9401b8036)))) (q (q (q (w 0x33e1418032818f 0x93400f8df50065 0x211c3af8acb1112 0xec0c38d0511fe) (w 0xb4c4ea86cf012a 0xa1c63740df8036 0xc8401985910406 0x52c2128869127e)) (q (w 0x4c2aa82f913c6 0x211c00f824d12d2 0xb4c4ea86cf0ae2 0xec0c38d0511fe) (w 0xd42009c01b012a 0x1b6c00941718036 0x25444480df02e2 0x62c0f340138036))) (q (q (w 0xcc28d81b301bf 0x185c00981930aaa 0x1e3c302861e82e3 0x181401941bf8066) (w 0x7460c58232839f 0xd940eac68b12e5 0x64c251849104da 0x75e0b886170026)) (q (w 0x9b20eccd3b0325 0x64c0eb81d90c02 0x75e0b886170026 0x5c40eb89d512a5) (w 0x5c416b895283af 0x76630b80130326 0x9b43538ce103dd 0x217a0f7c2a50a62)))))) (q (q (q (q (q (w 0x20f430b81ef037e 0x4c0c986d50076 0x75c0ec89d50c2e 0xc74424417182e2) (w 0x4c3f98192837f 0xa3430741d78c2e 0x7be0b8803303b3 0x1b540f789d511e9)) (q (w 0x4c0c981d7087a 0x19fc01d88310c2e 0x23c400d817111fe 0x4c0c9831d10a6) (w 0x191401b41d78c2e 0x1b341f181d683df 0x2940b8801b11fe 0x29630b80130326))) (q (q (w 0x1d3c00f83211645 0x19e43c9888906da 0xc041e0844f07ae 0x198c19683d308f6) (w 0x10940b889d512aa 0x24fc052803b108e 0x1a0c0f941d78036 0x21a45e88c970902)) (q (w 0x22240198d3303a6 0x75c01b85550a12 0x27544aa80a502e2 0x6c30b80130326) (w 0x23465d8868806f 0x16e40c187b90112 0x211c05288890066 0x6c4ea89550076)))) (q (q (q (w 0xdc4f186d508f6 0x5c430b80130326 0x60c0d3893e806f 0x142400f80330832) (w 0x19cc2af836d1112 0x191436a84230602 0x27544aa8663006e 0x64c01d801b108e)) (q (w 0x2940b886170026 0xde14686088037 0x69e15d816905b5 0xcd4190831d10b5) (w 0x1ddc01b81bf003e 0x10642dc8a090f86 0x185c00981930066 0x108c0b8801b0cfe))) (q (q (w 0x294180836d0abe 0x186c5fc86f4806f 0xd405c878d0d62 0xc8442f8487011a) (w 0xdc20c8935063a 0x157c2c0836d0cd2 0x6c30b80130326 0x29421181710cca)) (q (w 0x4c0c981ef0ce6 0x6c0b886cd0c2e 0x5c4366801a8027 0x120c6228308806f) (w 0xf5407e878d0f76 0x20bc40383010a12 0x15ac1e084150cca 0x3f44ea883c81fb))))) (q (q (q (q (w 0x20e40b880a50aaa 0x296009803b104e 0xec0528645106d 0x6c0b886cd0026) (w 0x4c01b83e28027 0x6e12f81928027 0x302009c2550025 0x1b7c30940378756)) (q (w 0x6c4235403b813a 0xad415984370062 0x1bc2052c1cd038e 0x126452e40c18132) (w 0x5c603c891481fb 0x60c2dc828d04cd 0x1a346ab86e2837f 0x16cc36f86a70d16))) (q (q (w 0x235410c836483af 0x1374345868d0026 0x1a9c27081d7008e 0x1a2023c5b30dbe) (w 0x62c61f41d78026 0x954009806c83df 0x218c36b817c80db 0x1b5c32341f18026)) (q (w 0x95439e8a130682 0x212400988630066 0x301c365886883eb 0x694630818d109e) (w 0x7c4412801f03ea 0x954339840110a6 0x4c431856f040e 0x7c642480330306)))) (q (q (q (w 0x7c428d832d153d 0x1a422341f18026 0x7c442982550cea 0x9c40ef41f18026) (w 0x21a43f98c07058a 0x1b6436b86cb109e 0xda412a801310c6 0x77e12a81f110be)) (q (w 0x219c04a8605109d 0xcc12a836903be 0xfdc23a85de83e3 0x213c5f58a771a32) (w 0x7c4434809d0dba 0x219c00988630066 0x278c322836903be 0xe2442741f584aa))) (q (q (w 0x7c443488250006 0x21640ef88670ce6 0x2faa0fcc25503ea 0x7e40be82990dba) (w 0x95400988630066 0x21640f886f310d2 0x7c60ef886703ea 0x213a0fac013070d)) (q (w 0xf4c0fa81238246 0x77c43381f10d5e 0x93470941f58026 0x7c427839d041a) (w 0x278c412885b00da 0xe7c0fa88591b56 0x218c42481f10ad2 0x95433a84110026))))))) (q (q (q (q (q (q (w 0x2164001812280db 0x214c2268441104a 0x1abc0f8801300da 0x77c43382550cea) (w 0xc13b884e80db 0x112c42c8435104a 0x19d40368645088e 0x219c12a80130ce6)) (q (w 0x10d2036c1f103be 0x19cc33a844704ee 0x25442781f10026 0x77c433806d10d2) (w 0x4c036857704aa 0x48e0c5819e80db 0x1b820cfc25304fd 0x77e1be801713d2))) (q (q (w 0x452036c06d10c9 0x109c6fd41f18756 0x69e0d3841a83eb 0x1a0c6668bd300d9) (w 0x34423893f019e 0x19c40be84190822 0x16dc128806913e2 0x33e019801312c6)) (q (w 0x7e600986d712c5 0x5f40fc8c9f12d1 0x11c43dc88fe83ff 0x22434d8147065e) (w 0x85c1f28112842f 0x7e44b482a1028e 0x22240c185b50cea 0x97c00989630066)))) (q (q (q (w 0x1b5c4b4414792ce 0x255400989631932 0x8c20a3c967028e 0xa84339809d1b9a) (w 0x85e12f81f912d2 0x85c0fc860512d1 0x51e4b38033028e 0x23644b380131565)) (q (w 0x18cc0c34147828e 0x259c0a380b5030f 0x85e65d806c83f3 0x23fc01e8089011a) (w 0x191449f84471262 0x236412f84190cea 0x4c4b1818303f2 0x51c4b380331112))) (q (q (w 0x9dc067896883f3 0x97c33986451262 0x7e44aa818711b2 0x33e4b380b5028e) (w 0x33c42381ff01e5 0x1c0402340cf92ce 0x3ce0b0806c808f 0x51e21d84d9080d)) (q (w 0x18ea0b0c49b00d9 0x33ec028418789f2 0x56c03641f98a0a 0x7fe1c0804682b7) (w 0x209a10cc149019d 0xa844378003094a 0x8c644280131106 0x4c1188069110d))))) (q (q (q (q (w 0x5f44134069910a 0x209a119c8850006 0x1fec3c880350aea 0x21ec24386830d3a) (w 0xa3c20c806d17a2 0x8cc437825f053e 0x221c33285b700d2 0x4c01988830462)) (q (w 0xd7a034c279110a 0x8744d742319206 0xc8409042358926 0x9061e583e68243) (w 0x191206fc09901bd 0x21e400988830dae 0xa84443825f00d2 0x984016426d910a))) (q (q (w 0x21bc04a80cf110a 0x1b74322427184da 0x220c136886f04e2 0x1a443c88850026) (w 0x21fc00b86a680d3 0x16942db85b5110e 0x272a136c0131106 0x21bc138c25f00d2)) (q (w 0x21ba13fc0cf012a 0x350c13f8271005a 0x1b2c441402d80d2 0x1a469842718026) (w 0xa6600b8dcc84ff 0xad613f818b0065 0x9fc15a82990ce5 0x9c60348271110e)))) (q (q (q (w 0x209c6668add00d9 0x1b5c20c844b10f6 0x4c44182830d06 0xb443c803304da) (w 0x6dc5e887f30822 0x6de0348271019e 0x33c0db8bd9110d 0x8ca0dbc06904e2)) (q (w 0x220c0db886f0dba 0x95401688790026 0x286050806c805b 0x6de44280131105) (w 0x234a119c09511a9 0x289a136c2030dda 0x6e2138c5c109da 0x18e405681151602))) (q (q (w 0x133c2ff85c104e2 0x101464183488373 0xe442d183290a2a 0x1bc37584eb0372) (w 0x29c431c80ad00be 0x15c00984cf04e2 0x1a242e082d90bfe 0x15e34485ff0d82)) (q (w 0x1a2408983c90331 0x17dc02b85d106ca 0x5bc08940ad8d12 0x1402056c057015a) (w 0xc10881650b1e 0x2b64868057015a 0x1b14056801311a9 0xedc0bf40ad8d12)))))) (q (q (q (q (q (w 0x289a056c689015a 0x131c42b80ad09d6 0x4da056c057015a 0x1a241b284c7091a) (w 0x1744056c0ad00ae 0x4dc02780ac826f 0x1852056ca77009f 0x297405685d100ae)) (q (w 0xd92027c689009e 0x15e42b82a1071a 0x9a43b481ad01b9 0xbb427c89fe815b) (w 0x15c2e081d481bb 0x33c009823280af 0x15e02b804f809e 0x142a09bc2530545))) (q (q (w 0x29720b7c1af0362 0x15c0bfc68d091a 0x13141ee404f809e 0x18e4202849280af) (w 0x5220ccc0130c7a 0xa3c17541498d26 0x41c46b41b984ba 0x9a60ca83da83ab)) (q (w 0x69a138c49714f9 0x25406741a7851e 0x198423083ec84ff 0x1b214cc3cb0132) (w 0x1b3406742b5892a 0xb5e18e806c8577 0x141401284891a15 0xc942178049069a)))) (q (q (q (w 0x21a024c3b109b2 0x34cc03640878162 0x119c03b835885b7 0x15ac4d488f885f3) (w 0x23ec2b889508613 0xa62187cd1b0026 0x35ec1be81fd0a6e 0x9fc30b82650026)) (q (w 0x7f618780131ba2 0x114a14cc28317a1 0x28141f480a90162 0xdf4330833308c2) (w 0xc3c6e880990796 0xbe46a3432f8026 0x7f429d8317065e 0xc3c2af80131ba2))) (q (q (w 0xc9c26681f485f3 0x119c31b83c31206 0x7d629d837d1a8e 0x17c07580af1409) (w 0xc9c1db83c30926 0x7d424585470d66 0x185c132809905f2 0x37440fe837d04fe)) (q (w 0x2be187855f0026 0x3ae47d857312bd 0x9fc2b986191185 0xc3c057830901d6) (w 0x7d430c826483eb 0xc24075830f04fe 0x15cc46140af815e 0x334c46741f591a6))))) (q (q (q (q (w 0x9fc2b782590882 0x1fc42af80af101a 0x4c13f855f101a 0xa3c2cd41fd815e) (w 0x235415080e484b3 0x26ea17cc27f03fa 0xdf42fe80171372 0xbe44af856f12a2)) (q (w 0x270217cc1fd015e 0x257c2b7895106fa 0x162c67f430983fa 0xcbc1ad86ac865f) (w 0x17f4184865d0b32 0x257c2b789510952 0xc260fe82f9015e 0x7f417c82bb12c9))) (q (q (w 0xbe636689648577 0x2542151c25d0545 0xcbe4af856f19a6 0xd0e161812d1839) (w 0xe6426c81f900a2 0x10ec13f88d50612 0xc260fe80af0576 0x10ec18483b1065d)) (q (w 0xaee0fe80af0576 0x4d44b286cd0c49 0xcbe31f834a8613 0x15a44a8830912bd) (w 0x7f446a82bb0aca 0x2be13f80cf015e 0x18a20fec3b51b11 0xd442142bb84a2)))) (q (q (q (w 0x1fec02887910892 0x16946bd869d0992 0xc2624383b10cca 0x18ec2df82f30391) (w 0x55c176890304c6 0x131402842f38762 0x11240fc4351885e 0x24ec01a83091086)) (q (w 0x1a743fd879106a2 0x19fc33285a51af6 0xc2624383b1019e 0x1404096812f0491) (w 0x240c10a8b7112e2 0x3c418482630a3e 0xbcc1d8813512ca 0x3840814249925a))) (q (q (w 0x7f404b89030cb2 0x102070c29f04c6 0x123c2be84690e2a 0x3842e685cf1af6) (w 0x1061d8806d053e 0xa342e7865904c5 0x259417980410492 0x4d417c4041826a)) (q (w 0x9940578041019e 0x157c2b4895f04fe 0x2bcc07684468083 0x1b5400984bf0d36) (w 0x15a4132804101c3 0x106057827f0abe 0x386057855f01c1 0x33c07086d10ab9)))))))) (q (q (q (q (q (q (q (w 0x6ea081c04101c3 0x26fa081c10304fe 0x40e08184470abe 0xd1c2cf8d2d04ad) (w 0x14641e78cdb0cc2 0xef209ac37d064a 0x2c23089650d9a 0x6ee1e883470cc2)) (q (w 0xdf4587856119fe 0x32ec25742498abe 0x33c36882ed0a02 0x257c057827f11aa) (w 0x17a12bc66100fe 0x95c1d989150262 0x1b4417686610106 0x9fc46a80cf12be))) (q (q (w 0x14c12889ae84af 0x2fb412bc25709b6 0x167c330808500fe 0xf7c28b831306c6) (w 0xf0c1e681950492 0x9fc46a837d019e 0x40c2af8041026a 0x198404282568493)) (q (w 0x157c09a827f11aa 0x216081804106fa 0x4d60ca845507b5 0x198403f8bed0109) (w 0x4d4081827f11aa 0x157c020837d06ca 0x2e00584e880ff 0x257c13f88d500fe)))) (q (q (q (w 0x1304274407f8206 0x40c4af804100fe 0xf44005866080ff 0x23541be895f00fe) (w 0x2e081804104fe 0xd9429d833b06b1 0x6ec1be8b0f1af6 0xdf406782490016)) (q (w 0x157c020827f11aa 0x1b3415d400b8206 0x33c2af892112ca 0x2c075827f11aa) (w 0x35ec19987228083 0x67c05480710c7a 0x1fb40b1821d045e 0x24ea03fc37d09c6))) (q (q (w 0x333419983d1010e 0x18f2042c5a51af6 0xdcc1be86e9046a 0xdf40428c7b0a76) (w 0x24b447d842304a2 0x21411787ec810b 0xa7c036807f1086 0x157c33f827906fa)) (q (w 0x3ac13f88d5019e 0x1040058dd1015e 0x5c13985568083 0x2bc2af804112ca) (w 0x10600580eb1ba2 0x245417283b70c79 0x4c3c781f480ff 0x9fc2af800b0082))))) (q (q (q (q (w 0x148c070830e8017 0x233a020c00b0026 0x2c13f88d30ade 0x5ca020c0130082) (w 0x1b22042c2a51aba 0x1b2042c085054a 0xc7413a82790c1e 0x259449d82511232)) (q (w 0xc3c26c804f0096 0x2bc496827f11aa 0x25442b7895f0aca 0x2f44342800b0082) (w 0x2144b24087819e 0x21623e847b00da 0x1b34070c1ff12c9 0x235406780870207))) (q (q (w 0x15bc4af856504fe 0x21e005804112a2 0x235414781030575 0x15942b7895f010e) (w 0x33c13f800b12a2 0x54c4af40878082 0x235400589510ade 0x104043884304fe)) (q (w 0x10413f88d5053e 0x1e9c11e834a8207 0xed40b18023043a 0xc3c057855f09c6) (w 0x257c04388430aca 0x235400589510ade 0xe2a09ac27f0082 0x2240d681af029a)))) (q (q (q (w 0x1d3406881c7040a 0x43c09681fb0e5a 0x1ae40fc8afd1002 0xde402881830b72) (w 0xec413a84490c16 0x4d419286cd09b2 0x121c0638bd1050a 0xc3c067855f01c2)) (q (w 0x2bc496881f11ca 0x25442b7895f0aca 0x974081806d0016 0x10446a80871086) (w 0x106114800b84fe 0x8dc0c4827d055d 0x1a6c0058a030126 0x1042b7895101e2))) (q (q (w 0x1542020c25312be 0x7740ae408784a6 0x572057c5270cb6 0xefc31d8087043a) (w 0x2c020855f067e 0x112405785ed0892 0x10600580410bda 0x21e4a881891a89)) (q (w 0x8e011816501ad 0x8a057c10d00d9 0xefc08a40238892 0xc042438c531a46) (w 0xc3c47d892d00e2 0x594011843f033e 0x9e402d80870a36 0x221446a857903b6)))))) (q (q (q (q (q (w 0x25941498bd10d06 0x8cc067855116fa 0x10441298a4d053a 0x27bc6a280a90b8a) (w 0x293414e88d50db6 0x16e0498b7d12ca 0x45431e8405077d 0x257c02980cf076e)) (q (w 0x1594020830e80e3 0x257c0a48d7c8083 0x1dc31a4087819e 0x11e405282e080ef) (w 0x1d24133875f0282 0x1c39e8acb00da 0xc00f892d1bea 0x8cc067881f11ca))) (q (q (w 0x235414485b90406 0x2940cb8bd0814b 0x1b43a482051ac2 0x29c6fa80070e7a) (w 0x33c001801f125a 0x235414485b90466 0x23ec187829a800f 0x11ec34182830a36)) (q (w 0x1c240ce81c6814b 0x14340d78227175a 0x132c06740a78306 0x3a432f82708153) (w 0xc542c18a6706ca 0x33a070c40f0876 0xaac03641038596 0x43e14a806c821b)))) (q (q (q (w 0xaa2074c35d01d1 0x178209ac3d313fa 0x2643d283571ab2 0xdf42fe81890796) (w 0x257c07585690952 0x1b12075c00b0abe 0xea4197414985c6 0x7f405e802519fe)) (q (w 0xc5428a837d0a5e 0x52205ec65b15da 0x8e411b8cff08ba 0x1b6c46a80bd0a82) (w 0xc541f687db12ca 0x145404c8dd101c2 0x157c32d865f06fa 0x35ea05ec0eb0016))) (q (q (w 0x2db20a4c2d50322 0xaf40748cff0d22 0x5362738327078e 0x3ac05e81491ba2) (w 0x53205ec00b0abe 0x2c2af8dd106fa 0x2e07580bd026a 0x9440ba80730489)) (q (w 0x239400988e280e7 0x210c0098840817b 0x4d626380ce81d7 0x52640f80131039) (w 0x53647d801311f1 0x2f3a0b2c43f0a59 0xcc02d41738cba 0x6460098d7a80b7))))) (q (q (q (q (w 0x6820cbc0131af9 0x4c072419d8cca 0x23e211808e81cb 0x169a0d0c36f06b1) (w 0x94433841bb8d1e 0x7763338cec83b7 0x2ca06ac23b01a9 0x112434c40b38026)) (q (w 0x77e15081de83f3 0x2120a7c66d029d 0xe6402540858026 0x7f620b8ccc8097) (w 0x4e2090c66d0241 0x19942a141398026 0x2463338090844f 0x1142071c28d01c5))) (q (q (w 0x199c63c42298026 0x8ee2218696846b 0xf1211ecbe506d5 0xa0405642498cda) (w 0x95e34a80ce815b 0x33a133c691019d 0x1afc06742718d26 0x9fe1df80ce84fb)) (q (w 0x33a141c5ff019d 0xb1406742938c0e 0xa6e15f80ce852b 0x33a152c477019d) (w 0xb3c06742a989a2 0xaf616680ce8557 0x33a15fc2c7019d 0x183406742c58592)))) (q (q (q (w 0xb2623a80ce858f 0x33a165c4cf019d 0x1b0c06742cd8d8e 0xb5636280ce859f) (w 0x136a067c6c1019d 0x1abc1bd42e38d5e 0x39e073806c85e7 0x1b2080c10100d9)) (q (w 0x25c036409b8136 0xa7e14f806c812f 0x1b217cc4a700d9 0x123c036415982b2) (w 0xc4e24f806c8613 0x1b218ec4a100d9 0x544036415f82be 0xa9e153806c82a3))) (q (q (w 0x3ba036c10900d9 0x3c402140ef81e2 0x426078816a8087 0x5b20b5c0f10955) (w 0x3c4157416d81e2 0x18f4202827e81e3 0xabe21d84f10c72 0x30fa192c5c30229)) (q (w 0x63412a824700f6 0x64c5af81a902f2 0x7c196801303ea 0x1f1c0cd824880f7) (w 0x8f20d4c3210f32 0xfe40cd81190176 0x153c1e0832100ba 0x1ec4f884311196))))))) (q (q (q (q (q (q (w 0x159c437826d0d96 0x64c00988c30846 0x1fd43e387990cca 0x1fec3c888010e8a) (w 0x1760a284b70066 0x14ac33080830af5 0x1ee00b82550ce6 0x10d403d81b3046d)) (q (w 0x4c365867311ae 0x2a7a03dc2550326 0xaf45b840bb8026 0x19840418ae7048e) (w 0x95461f89850a56 0x14d40158bc28107 0x26140e683370a66 0xc840d487470ede))) (q (q (w 0x2304465854f0782 0x2ec0c985670846 0x7c019801304da 0xd9c03d88c3096e) (w 0x2a413d411982f2 0x5142388118828b 0x2d5402e83830d3a 0x95c133827101fe)) (q (w 0x1ec191865d0cfa 0x235c2db86650176 0x20a02ec0330326 0x2ec02e80838366) (w 0x5c041405d80f6 0x17605d807b00ba 0x1ee0c7844f13e1 0x20e067822505a9)))) (q (q (q (w 0xf4c03d825509a5 0x1ec02e886e80f7 0x2e0203dc5a900bb 0x16d43338e091432) (w 0x21bc4c28585119e 0xf0436b88d7021a 0x12dc01981931196 0x17203dc07b00ba)) (q (w 0x17669e807b1796 0x62c03dc25506d2 0x2eba05dc0330e3e 0x1004461803d056e) (w 0x12dc33a86730042 0xcc46785b500ba 0x2ec11580890326 0x1ec01981ef012e))) (q (q (w 0xf8405483268043 0xf61c982c9019e 0x108c00f81111541 0x844ba811280bb) (w 0x19842958c3e80f7 0x2ee12a81bd1322 0x2e9c2f284b1019d 0x1f1c05d818d0a96)) (q (w 0x153c1ce876f0f32 0x20b400f83690642 0xe7c4f88411130a 0x9544f188cb0326) (w 0x7ba05dc0210226 0x95432280bb0132 0x1ec46181f50066 0x4c04e886f1342))))) (q (q (q (q (w 0x191203dc0210226 0x8408981930da2 0x10f4069825500f6 0x864f880210226) (w 0x20a03dc103059d 0x122c50540bb826a 0xc8420e833481a7 0x4461fd839481ff)) (q (w 0xf1c21380a90811 0x8601088d48233 0x1da0a2c3fb0369 0x172c1b7827308ce) (w 0x1de02780170166 0x11fc01882ff06e1 0x4b409340b38b76 0x63e14a82ce824f))) (q (q (w 0xd920c9c29912c9 0x7f20cdc27104ce 0x259449d80eb0cfe 0x25945e882850353) (w 0x33ba0d9c0130c2e 0x6d609781f90136 0x27020dec0690575 0x23520fac5970b32)) (q (w 0x2214009824d05ae 0x7d459488430026 0x4c1bf804f06ca 0x8ae14a82d4844b) (w 0xb941db82f30c75 0x210a11bc9150582 0x61c177423d8026 0x2d0c5b8890303ee)))) (q (q (q (w 0xdf4294823702ea 0xa740d980810cc2 0x23540d382bb0456 0x8f4442892d049a) (w 0x118422f848b0612 0x4c112836308ba 0x61e12585a5009e 0x10fc08084631651)) (q (w 0x138a080c0510262 0x64433f895103c6 0x2ac080845d0596 0x8c432c821d0c62) (w 0x25941bf847106be 0x9e40b3804f0026 0x36ec171410182a6 0xa54161845d09d6))) (q (q (w 0x412742258202 0x254400485cf0be6 0x1e443df885507ae 0x27143fa87fb0eaa) (w 0x24ec33283c10d3a 0x104421f8433125a 0x8940fc805111f6 0xb0433f83b717a2)) (q (w 0xac414a89150572 0x11c40a982790202 0x259405a824b0b4a 0x4c40f88e5009e) (w 0x240a000c16705a6 0x106c1788215036a 0x61a004c167053e 0x600988850002)))))) (q (q (q (q (q (w 0x2ad4167810301e1 0x33fc59485990b2a 0x40602d823306fe 0x6d623089ef0431) (w 0x8c11f81e30079 0x2f4402f80d10d06 0x33c08182bd09d6 0x25440ad809b059e)) (q (w 0x64408085990b2a 0x16c14481b519fe 0x446a82330af2 0x13c0098965110a) (w 0x61c125837f08e2 0x59c09882308003 0x14406681e681a3 0x8dc1db80790a66))) (q (q (w 0x54c0b3891505ca 0x8c405580d0819b 0x6d402185f9019a 0xd8c23084630102) (w 0x13c14880091652 0x156459440ab86fe 0x59c028845d025a 0x13bc14982cc819b)) (q (w 0x34614a82ef0c5a 0x4060cd821906c9 0x40e16282bf00bd 0x185c075800311a9) (w 0xc241b2412d8026 0x54e14e82ba8263 0x61e096848b0225 0x4c0a98cff00b6)))) (q (q (q (w 0x4b210cc59506fe 0x122c0898233036a 0x8dc32541b58026 0x6d406882bb05e6) (w 0x178c31386230bf2 0x165467f845f08c2 0x13c009821906fe 0x8661bf8656836b)) (q (w 0x8964be87f7044d 0x16541bf818706c9 0x6d412881b504a6 0xd3411d8024830f) (w 0xec421d8d0b00a2 0x7d410c40258916 0x13e41db85c6836b 0x135459441f58c62))) (q (q (w 0xdfc027813106fa 0xb5a10cc1b50b7e 0x20604082279652 0x7d431d86590432) (w 0x6d40c3837f009e 0x178c0a941f584a2 0x185c1b080ea8433 0x13c10c42318026)) (q (w 0x7d60fa836f06fe 0x6d40fa8363044d 0xaea0dac37f009e 0x19fc1808c5304f2) (w 0x4c4b2895111f6 0x8c42d28471009e 0x7d46e3895083eb 0x22120fac1b50026))))) (q (q (q (q (w 0x4c6e882198026 0x7945c84227836a 0x1745fb800f04a2 0x1c6432987fb0186) (w 0x271434e81fd0f92 0x7c146808d044a 0x2214332867f0612 0x25940c880eb11f6)) (q (w 0x8c40fa85cf044e 0x11c402780130c2e 0x6d433480010b4a 0x142414681f2801f) (w 0x6444a888fb032e 0x4c4b280130cfe 0x122c0b0888500bb 0x13c009800f0226))) (q (q (w 0x172007c1b508e2 0x6f40da8471009e 0x176007825d0012 0x117422f848b0155) (w 0x3e007825d00ba 0xf1c04f81e10b41 0xb8c4818b2915fa 0x2402880cd08ba)) (q (w 0x13c12e81670892 0xd140b8405d8762 0x4cc48182ef07d6 0x18ec04c843b0762) (w 0x10ec1d881331206 0x4bc317862c8157 0xca4171802500b2 0x13bc13a80430156)))) (q (q (q (w 0x122c1bf8187036a 0x78c4a840ab801e 0xb3403489650cfe 0x245402780130836) (w 0x30e0d3804f141e 0x5a406185c306c9 0x6d41bf847109de 0x3840b0848b030e)) (q (w 0x2ac1e382e28187 0x4bc06881610916 0x18bc061805105de 0x92055c43b0762) (w 0x240c17681330652 0x10ec1d8863b042a 0x9412880aa804b 0x54a012c187036a))) (q (q (w 0x2061bf804f0102 0xb9415d40ab804a 0x61c05585830c76 0x74c0d940ab8762) (w 0x11741a881f9059a 0x85417681311652 0x942c181130c76 0xdfc2d2804f0762)) (q (w 0xb32061c1870b7e 0x61c061800f0bde 0x2ac04085bf06fe 0x61c0674025804a) (w 0x3a040c46108ba 0x204055c233004a 0x4c05540818026 0x30e14d82588157))))))))) (q (q (q (q (q (q (q (q (w 0x64c34181f30431 0x23ec28480c317a2 0x25942388025036a 0xdfc67f8197009e) (w 0x4c040819112a2 0x63401e40c38156 0xc3c0c182030346 0x4442828903c6)) (q (w 0x2ac1bf8cff0b32 0x1a0c34e88010e8a 0x65c06188d50512 0x2040c889510cc6) (w 0x11c4027801312ca 0x584089403d8b4a 0x354075812d0282 0xf6c16582b105c2))) (q (q (w 0x80c1fd80cf059e 0x1d9401e821903c6 0x2f44341869d1002 0x42d284710c2e) (w 0x33fc2cb85950b32 0x6444a8866306fe 0x30c46a82890156 0x4c4b28081032e)) (q (w 0x1654055807b009e 0x4c0408cff0b32 0x2a4067400186fe 0x20605483ba807b) (w 0x44a055c2bd059d 0xb8c13e40c38006 0x4028863908ba 0x3365df80ae80a3)))) (q (q (q (w 0x26c2068c43f1b7d 0xbba06ac0a102c2 0x9fc1674131852a 0x3be19980ee82d3) (w 0x5c61e1803d064d 0x2ca0c3c0a905a9 0x66c0b440b38736 0x84c0cc41a38206)) (q (w 0x6546b4419980be 0x6d61298999033e 0x17ea0dec18b0471 0x18cc07c41e1887e) (w 0x4c4a786dd02fa 0x233a07cc2d312a2 0x5aa0e7c0f9039e 0x75c4a941e58216))) (q (q (w 0x1a0c0fe41f3839e 0x9e4147829f116a 0x19144938419126a 0xcc5898575107a) (w 0x7cc0e789530026 0x3e607c88cf04be 0xcc07c818b0e3d 0x62e14a807281f3)) (q (w 0x3320e7c43b0481 0x3540b08b370876 0xb1448140cd8142 0xa7c0ac82eb05e2) (w 0x14428240d584ba 0x566037802680a3 0x62a07cc0f912a1 0x4d411541f38542))))) (q (q (q (q (w 0x7e614d82ce83eb 0xfec08880010c21 0x34540d142198762 0x67a0a2c3fb028a) (w 0x23ec1808063002a 0x5f446a888502b6 0x2f42031c0f900b6 0x4440f1868300f6)) (q (w 0x467f82670506 0x141423883090626 0xa240ad84490762 0x344089419f9ac2) (w 0x2354442819f00c6 0x3e404d805b02fa 0x346065831a80c7 0x1aa203dc25700f5))) (q (q (w 0x27418e819f821a 0x89e0be8965044b 0xcc421406380c6 0x23ea115c0210006) (w 0x15bc10685210e0e 0x348c21d817905f6 0x8e459b884312be 0x28415380331362)) (q (w 0x8ac08981610042 0x11640cc420d81f2 0x10ec27d815102be 0xa9c4d880cd0796) (w 0x83408981610142 0x33603182250456 0xbd20ccc2111089 0x3aa106c3d30db2)))) (q (q (q (w 0x18cc6b042118db2 0x836010820d0226 0x23ea115c2930155 0x3e40c1830f000e) (w 0x8ac02f42318026 0x10ec0a8815f0fa2 0x58405082310976 0x185c09680eb0226)) (q (w 0x2860668063041a 0x284083863312c9 0x18e0318021044a 0x18c050c02d1109) (w 0x16c0198e0480c7 0x82066c0630042 0x4b60be81079ac2 0x17c06b806f00a1))) (q (q (w 0x33c05584eb09da 0x33fc1338283059e 0x1be0ad83090626 0x11b400e80650671) (w 0x43c002848317a2 0x2bc0ee83d7033a 0xac3a687770f2a 0x14844fa87c50f86)) (q (w 0xc3c47d8301082a 0x3e42dc86630306 0x101a002c3c111ca 0x3440b2401d8892) (w 0x740028113087e 0x17c449d812d00de 0x56c04d817d0af2 0xa2403182030496)))))) (q (q (q (q (q (w 0x93410880cd0042 0x662002c02100c6 0x841268005044e 0xb1c055400580c6) (w 0x1600280a0803b 0x18e08a85d306c9 0x4d41098197055d 0xaac03140658596)) (q (w 0x33c166827104ce 0xc9410d836480c7 0x99c141803c80df 0x13fc03a8108807b) (w 0xd94138848b024e 0xf1c2138643007a 0xe1201ec0a90232 0xa0c1b28c490ba6))) (q (q (w 0x42409a806b00de 0x1ae25d83b1024a 0xc045a2864d0469 0x10407c40758b72) (w 0x26e09b805a8083 0x3ac00186d90331 0x8408980030136 0x257a057c1e10137)) (q (w 0x179403d40cd809e 0xb34032817281a3 0x19604d8033059e 0xaf4109807100bd) (w 0x44404c80650556 0xcc4af808704fe 0x7c41b240658136 0x9c413382cb032e)))) (q (q (q (w 0xfba038c2cf059a 0x34c1b28c49092e 0x53c47d80990876 0x2b340e240879276) (w 0x1aa084c01f083a 0xd92035c1350a1e 0x1ac32182d504e2 0x1d1408488fb0876)) (q (w 0xa0c04387cf0df6 0x3ac0a080710bca 0xcc4af803d1276 0x1bc09a8062821f) (w 0xaf4155805f076e 0x190c32b84fc80c7 0x53c47d843b00df 0x18c2f2828304fa))) (q (q (w 0x17c3ad83b70f8e 0xac415582bd05c2 0x24ec0758141021e 0x43e019895f007a) (w 0xcda031c06300e1 0xc8407f80c500ce 0x1ba033c01f083a 0x1ae21d83b100d6)) (q (w 0x1f3437d877700cd 0x53c100820b0f9e 0x1ac2b288fb021e 0x142403185e50506) (w 0x257c01e893b00ca 0x52404d80f90066 0x8405780eb0282 0x18cc4af4063800a))))) (q (q (q (q (w 0x3c404c81bc80cb 0x18c34d827f00f6 0x8436c80650516 0x21a033c09b000a) (w 0x66c16785e50506 0xac400a83490622 0x10ec1d882e10356 0x23ec3e387650e8a)) (q (w 0xca400387bb0f8a 0x19c2b285091b6a 0x80c0328013007a 0x3ac0a080630306) (w 0x26c07c80af0db2 0x1e00280210516 0x5612586451c09 0x8404d80af000e))) (q (q (w 0xf620e8b78800f 0xee019803b12c9 0x70c29082d10619 0x1d245098acb038e) (w 0xb841d0875d0ebe 0x60c0a082cf0562 0x16d42b782870406 0x71c0d784e480c7)) (q (w 0x2b243a4808b040a 0x107401e873d0566 0x60c0a08c610742 0x1962da82870406) (w 0x28ac03281cf11f5 0x24ec03185950bbe 0x541e980f906aa 0x1264319881f11ca)))) (q (q (q (w 0x27416c81bb17a2 0x18cc4b280cd0c2e 0x1c04d803b0332 0x160028021015e) (w 0x160028885005a 0xa34071864f00e9 0x16c4214007890e 0x99c67f40158066)) (q (w 0x16e14f818a8077 0x19345cc4063800a 0x20c447881d9006a 0x662003c667000e) (w 0x104422380070c3e 0x19d433985b50ade 0x5f420c84bf0306 0xcc089825f005a))) (q (q (w 0x18c00280f90026 0xb614d81b8800f 0x23ec27180930045 0x1fec3df85210602) (w 0x2f44341869d03c6 0x59c12e8041005a 0x210c0c185b9051a 0x121c00280f9002a)) (q (w 0xb614e818a8047 0x1344d54065800a 0x24ec0ca80a9085e 0x2f4434181d903c6) (w 0x94414a81db02ea 0x16e414680f711f6 0x8c04680650306 0x36b44b2892d090e))))))) (q (q (q (q (q (q (w 0x1407c8007110a 0x122c67f400780c6 0x125c67f4023892e 0x19406f800480c7) (w 0x125c0654007800e 0x99c16482ce80cb 0x1a6034818a80cf 0xbac17481570ef5)) (q (w 0x108c180856280d7 0x1be331808d090e 0x177a028c3b700a1 0x1c63538d170b2a) (w 0xb3a03ac2510009 0x1414a809d00d6 0x141508075000e 0x4c64d4005800e))) (q (q (w 0x1436d8965000f 0x35a403c406b8042 0x1bf4035407580be 0x1ee4168137105a) (w 0x18da043c27f0dc9 0xfec0558d73043e 0x2a9c12d409384fe 0x26e13082cf019e)) (q (w 0xbe46f080ed0225 0x1a6c0cf86a7056a 0x1aa2055c10d013a 0x2be68b86a703ca) (w 0x1ec062c6dd0009 0x3ac09b801480f7 0xa0c067407b80f6 0x32e04e87db0a06)))) (q (q (q (w 0x412062c0c50041 0xe82066c6df0066 0x5345e8803d15d2 0x10ac22082dd1272) (w 0x52c00989f104aa 0x60c101824d000a 0xf607c809d019a 0x115c017803102dd)) (q (w 0x16946f081cd038e 0x5343ae80930e92 0x5a415883a105c2 0x80c0a480bd049a) (w 0xa5c5e882870306 0x2ac066895f01ca 0x840a580030226 0xaac167402f813a))) (q (q (w 0x2743ed80cb0506 0x37841e486208127 0x27400280930d4a 0xfac19e81848157) (w 0x17c0a68d730852 0x264158812f0742 0xa0c00e82cf019e 0x2f4406687db0d46)) (q (w 0xf1c4af80e5052e 0x156c352401d813a 0x2ac1e38661003a 0x31401e895f005e) (w 0x84001814b0226 0x1ac04e800501f2 0x3c200ec0a100f6 0x3d4137402f81a2))))) (q (q (q (q (w 0x120428e403d8396 0x7cc00e406b8502 0x4c038809a80f7 0xa8404e8a5d000a) (w 0x1ac5e8409b803a 0x1b5c4af80d5018e 0x1ec050813912ca 0x2ae07c801d000a)) (q (w 0x10d2062c08d08e5 0x6c33986750882 0x6e00e82d312be 0x16c03581d317a1) (w 0x3e400989650142 0x1ae03d801d000a 0x7200dc01b097d 0x1104089405b80b6))) (q (q (w 0x19cc33a84350c3e 0x1b5c422896504be 0x1ec035801b00b6 0x6e002801d0156) (w 0xb140d18c6d02d1 0x5142218903043a 0x95c0fc406b84fe 0x32e14a8b4a8157)) (q (w 0x740ff809b12bd 0x4c4b0409b8036 0x4f44d340cd92ca 0x24ec0d6831f0826) (w 0xfec043826f0786 0x244052830706a6 0x1e6c328827f0026 0x1e443fa8755037e)))) (q (q (q (w 0x30ac400874d040a 0x141c0c18521175a 0x1fec3df8b930c92 0xa3424086830d3a) (w 0xfa043c6630b72 0x1044216893b022e 0x9bc0b481ad0656 0xc1405683530562)) (q (w 0x27c03588fb0166 0x194c17d8087125a 0x2eb45c985210c92 0x1d343df82051856) (w 0x20043fd87fd0eaa 0x1a0c3cd869d0fea 0x1045e881bf0ca2 0x354063828d0902))) (q (q (w 0x6c00e80050026 0x16e433180a10306 0x1a7c25f403f81f2 0x26c066803f12be) (w 0xfe0a480bd003a 0x19d4089842b09ad 0x257c07682c504be 0x1c416780cf0216)) (q (w 0x2744b982a103fe 0x6c00e8005019a 0xa7c1bf806c80d7 0x3140948a810c6a) (w 0xac0d882cd0752 0x68c053830b060e 0x31940e681c7058a 0x8543a687910f7e)))))) (q (q (q (q (q (w 0x1fec0fd8903043a 0xfec0a287f51002 0x21421080a50d3a 0x64c2dc86630306) (w 0x2f44341869b0026 0x18d2015c27f0156 0x5a41d4865d0b16 0x240c10e82c50346)) (q (w 0x2842af830f028a 0x1b600d827f003a 0x46c018845b041d 0xe3c06d826b01f6) (w 0x22c01e86e7035a 0x29c5c980110ca6 0x1cb43a687bf040a 0x1fd440087fb0eaa))) (q (q (w 0x12040a1869d0ca2 0xac496806d00b6 0x2ac5e881930d06 0x74002801304fe) (w 0x2f405081830036 0x1a6c01f80eb0292 0x3e403585b90cc6 0x440eb895e8023)) (q (w 0x72008c00500d6 0xa84057402b8546 0x185c00e8005013a 0x187c33940318022) (w 0x2594422803d84be 0x7401581130062 0x9c4337402b80b6 0x5d424282cf059a)))) (q (q (q (w 0x19cc4f1829515ce 0xac03d896504be 0x1b5c00d801d000a 0x20a002c011000a) (w 0xb400e401188ba 0x9c401d4005800a 0x99409180cc8037 0x1200ec005012a)) (q (w 0xc600e802b8d9a 0x1201dc097042d 0x138a01fc0130466 0x23ec22483fb069e) (w 0x1efc29082fb0602 0x121c35c81e30ff6 0x64c002867f0b72 0x3e40c1869b018e))) (q (q (w 0x4c00e80a10082 0x26018825d0012 0x142020c05d0c15 0x5641af80270256) (w 0x35c03280410a26 0x24b421f809f0ab2 0x210c0b3825d0012 0xc401f8013000a)) (q (w 0xc416b803e8013 0x12c0f181b6804f 0x9c14684870352 0x19fc07c85b90d36) (w 0x2d40098005003a 0x106018803f0012 0x12e07981610975 0xb8a028c43b0275))))) (q (q (q (q (w 0x13f40ab80510cd6 0x3e40f184710976 0x10ec1d880050cfe 0x24b4025828d0142) (w 0xc401f80130082 0x122c35e404b803a 0x13640a3821900ca 0x104496843b0096)) (q (w 0x106018803f0026 0x16e4013828d00dd 0x1400e867f01f2 0x26020814d0012) (w 0x4c00480df1259 0x15144af4009807e 0xbd400280950042 0x26004801d0062))) (q (q (w 0x254010812312c9 0x1b44004401d800a 0x1b2c00e4027800a 0x8200ec009000a) (w 0x111c00280950fe6 0x742018c01d004e 0x8412f88fd0542 0x740188005012a)) (q (w 0x6344c881ee8063 0xd043e28745034a 0x10f40898031003e 0x97c0be87f30332) (w 0x1404a8021004e 0x15bc1038183003a 0x1b2c00480f90142 0x1bfc004c009000a)))) (q (q (q (w 0x9e04a8020803b 0x1a8200ec005003a 0xa744b282df0d6e 0x25401080090066) (w 0x1b2c17a4031800a 0x840048153007f 0xc4002801d012a 0x257a015c02b003b)) (q (w 0x244b286d1008e 0xcc00e802b000a 0x6419a40058012 0x6606080048013) (w 0x4d424583c90c05 0x66c4e0401d84e2 0x141be836f01d2 0xc613881f48057))) (q (q (w 0x2c450282c301dd 0x264370828f1696 0xdf449d82db04a2 0xedc1d64041800a) (w 0x124c2458347135e 0xc9c2b083c319fe 0x1041f886cd0c4a 0xdbc1be80e904a2)) (q (w 0x16140024041800a 0x12e18a8004808f 0x12028c5cf0009 0x14ac002405b8a2a) (w 0x19629a800480bb 0x12035c5370009 0x175c002406d862e 0x1c62ed800480df)))))))) (q (q (q (q (q (q (w 0x1203dc5cd0009 0x14cc00240838b06 0x21e29f8004810b 0x12045c7ad0009) (w 0xddc0024091961e 0x25e6318004812b 0x1204dc9bb0009 0x31ec002409d9a8e)) (q (w 0xe601c8004813f 0x12052cd6f0009 0xdbc00240a78a72 0x2b61fe80048157) (w 0x12057c37d0009 0x189400240b18982 0x2d60d080048167 0x1205ec40f0009))) (q (q (w 0x8b400240c1872e 0x5e00b8004818b 0x12063c59d0009 0x9dc00240d18872) (w 0x35e6a9800481ab 0x1206dc1770009 0xcc40024045808a 0x38e131800481bf)) (q (w 0x12072c1890009 0xdc00240e98322 0x3ae0ef8004806f 0x12005c00b0009) (w 0x38400240498092 0x3b62fc800481c3 0x257a002c0770009 0x10602080778d96)))) (q (q (q (w 0x19c04e806307d9 0x26436b80310796 0x10414a802b12be 0x2bc56785f48083) (w 0x106020896480c7 0x2741b28071010d 0x276133850e80e3 0x2594013802b020d)) (q (w 0x62015c0db0082 0x5c07e40198dbe 0x5c1e580ec8083 0x1b44066402b8056) (w 0xe410e81a2819b 0x3a2076c27f028a 0x66c04f80cf0552 0x2ac1e180c5064e))) (q (q (w 0x27e01580af04fe 0x5c2077c45f02d5 0x66a078c0af04fe 0x3c4057827f018a) (w 0x1964028863c818b 0xc0c00440518762 0xe405a81008013 0x9fc05580c50762)) (q (w 0x5c037807c8073 0x5c61980d680df 0x2bc152826880fb 0x58c02981b4818b) (w 0x1f4352405389c6 0x1f405340ef81de 0x121427580ce80fb 0x2144cd85d90d4a))))) (q (q (q (q (w 0x5c1298a03045e 0x1f618c807d0bd2 0x257a042c3470759 0x1b3407680a78dae) (w 0x29a076c96502ba 0x259407686cd013e 0x11842d286b2813f 0x12467f81b31866)) (q (w 0x257c1d88091016a 0x27c015892d015e 0x1260ed803b015a 0x16dc0fe84b31275) (w 0xac49688430092 0x11401d828d013e 0x14c4b2867f04a2 0x16dc0fe893a8093))) (q (q (w 0x7a44af88431696 0x12434182950072 0x11414681db17a2 0xac49682510076) (w 0x6d2024c09f12ca 0xc421857902aa 0x12411988d5018a 0x27c015892d015a)) (q (w 0x1e401b80428093 0xbb44d783b7043a 0x2ac0148063032a 0x11401d8049013e) (w 0xde4b2807704a2 0x1fc000808501d1 0x138c05780ab076e 0x1dc0f482511406)))) (q (q (q (w 0x64b2809f006e 0x5ec0c085eb0e69 0x1a1c0d2816f0ca6 0x7c61c808f138a) (w 0x15cc103808d0846 0x20043a2872d0fea 0x16dc34e87fb0f22 0x1a0c1468665090e)) (q (w 0xdc0f48842806f 0xd9c098822300c2 0x6340ca8cff05da 0xc40ba806712be) (w 0x2f4400082950072 0x94401d804503b6 0xac49688e5103e 0x23ec04f8965110a))) (q (q (w 0x35844b240018092 0x235404f82330072 0x2c407740018002 0x2ecc0688017015e) (w 0x3ac46a80031086 0xe6000802b125a 0x3ac46a8003138d 0x126015892d0002)) (q (w 0x235401c8005016d 0x1d2002c00101d6 0x1f40aa805f0766 0x13c110806f0086) (w 0x15e402482bd000a 0xc42180151766 0x4075823311aa 0x36c01580af125a)))))) (q (q (q (w 0x44c001811c8003 0x1604180508007 0x1640f5816d05dd 0x90c0008b7100aa) (w 0xec12886cd052a 0x44f789650057 0x11e023878e8073 0x12605980398072)) (q (w 0x18f4012805701d1 0xec421781331206 0xd0c11440258106 0xbcc1ae83631652) (w 0x18d410a890305da 0x940d485a501c6 0x141d88083051a 0x24b401c803b097e))) (q (q (w 0x1636580010092 0x3a400081ed01c5 0x12fc14a803102ea 0x960248039000a) (w 0xb3413381c907e9 0x2a40268103030e 0x185c0028039085e 0x62a026c001004a)) (q (w 0x16dc0164051851e 0x1a0c026893b03fa 0x940288bd1050a 0x12400281131086) (w 0x259400089ef0076 0x2c0390b52 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102),(1,139102449238081),(2,16913080513),(3,138555176001601),(4,812120101089529243770447798277),(5,136353736892457),(6,16711630906),(7,72846525383877827868221536),(8,75566719217033527541350503),(9,2040049),(10,360472),(11,2072827),(12,16980287532),(13,138005353955454),(14,1017933926604193888),(16,1572928),(17,1117021365281136736),(19,1572991),(21,106113073651809),(23,76169411036695548729335837),(24,120409476284512),(25,2039852),(26,12544348967910376710169),(27,93546427592376565174535338287858978919944358889390086),(29,1581084),(30,76171513983533248871112729),(31,1080980467325313120),(32,139102516682848),(33,112159648751645),(34,12953518124),(35,16711753921),(37,14295834821),(39,16980516960),(45,1925347),(46,15638225061),(50,15637979301),(52,12953042984),(53,15906414757),(54,14295867589),(56,8634094159872918847532),(57,12953567420),(59,136355549012093),(61,16175177933),(64,968391031161602144),(67,129757540286628),(69,16779141330),(73,626472622171544582815480791137),(74,16980517084),(75,487338852667256153530434728885080683782152),(77,139104865853658),(78,9261260940380906438752),(80,40),(82,1126019767905960133),(84,122609975935072),(91,136355548766273),(92,2393611563733162676467502080901140),(93,75566719217032421788409952),(94,120410819076192),(96,16980517057),(97,14227611673),(99,16980467900),(100,72845787460067835063435360),(101,118210453504126),(102,138546988941409),(103,137454927200382),(105,986407079945338976),(106,16980451521),(107,16980484314),(110,596758434229875671898508238944),(111,15772188716),(112,132505446981728),(114,1351724),(115,14698111004),(116,16175177946),(127,812120101642940573180854738952),(132,402940849268156479434927390813846646292505),(137,1736788),(143,304567405619033304684401311766),(144,1022569908321459731210250272790),(152,869295894964732030),(154,122610244370528),(167,108202919603130170765549609),(176,121510329843740),(186,12953567398),(191,139102919336032),(195,1126018117094326368),(197,12953550974),(199,137454926962814),(204,83571205996568),(205,16845996158),(211,1085473625619234912),(212,41875712434690836292000632142438039581),(224,106115221471391),(234,1135023667216056444),(235,16711131233),(237,1581243),(243,12953354388),(249,16980123774),(254,309521886043731894736724926489),(260,16980123744),(264,83571272851480),(307,16846250110),(312,16846119038),(329,132507191599230),(330,12953575550),(335,12953559068),(342,118210453504103),(349,132504104697952),(358,130856783429758),(364,1139548160517644384),(378,1080980467190988896),(379,12544308438262711230531),(401,13423403111),(434,15705260236),(462,812122821726034709945124069384),(465,1783483732595408962),(492,12544200349672429617172),(506,1080995317913337959),(541,119311307448416),(553,9150562459340244189281),(581,121510733455456),(587,121510330736736),(631,122610378874976),(633,122610110439520),(634,122609573568608),(635,66801158289935445884534880),(648,972894631594926176),(674,136903493427296),(725,72844274606351017906864224),(726,11585001168741595570202),(783,76171514163677233965932569),(793,16711852128),(883,1787965338231554052),(892,15237474508084322050083),(893,3547417),(930,3547433),(935,3481929),(938,3383611),(946,3547457),(967,16712007873),(968,3449173),(972,3383639),(995,3383655),(1005,1139547060871864533),(1017,16711876801),(1153,132504104607902),(1162,12953575568),(1209,139105000063169),(1218,2040040),(1248,16779067605),(1265,136903627808952),(1271,1253479),(1282,14295449750),(1296,118761551593620),(1326,139104999932097),(1435,120960574849172),(1464,11678310503),(1512,1523770),(1567,16711450772),(1589,1022435876964696212),(1605,137454121836757),(1644,138555108892737),(1663,136355147104460),(1675,139104999809212),(1712,136355548995649),(1768,1117002665797935145),(1787,136343804387353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x257a012c2ad0001 0x14016c0c10da2 0xe600282a10316 0xe40bf80d712e5) (w 0x42002c005002e 0x12008c00106c6 0x1ec31c4005808e 0x345c00883648073)) (q (w 0x5c1508a5d018e 0x2ea008c00511fa 0x11ba023c00106c6 0x94401240498916) (w 0x1b340168964804b 0x332026c1d7005b 0xb4026878f01aa 0xb412880ca805b))) (q (q (w 0xbec5108112809b 0x2fc07f80350112 0x48438b876f0f1a 0x7c02684531276) (w 0x23ec6e884250286 0x1401d88851086 0x9140518175031a 0x40168251052a)) (q (w 0x1340f98964809b 0x4843b7404d805a 0x44c4f1893d073a 0x21141cf861f003e) (w 0xa7c01589610022 0x157c06a80690822 0x4c33987f30316 0x28c0ba818d009a)))) (q (q (q (w 0xb41288295048a 0x4600089ef0002 0x16aa015c00511f5 0xaec48a82e505ce) (w 0x364502402d8022 0x194c1f986b50b5a 0x4842a4854b0146 0x19a43aa87990f8e)) (q (w 0x69c5e888850ad6 0x4190801104a2 0x13dc021802c809b 0xf2c0fd83ed092e) (w 0x79c5108179034a 0x2640088251008a 0x1cec3b780ff05f6 0x210c00f856b009a))) (q (q (w 0x221400280291276 0x1ac31e404d8002 0xfa41f680c900ca 0x1460f3801104a2) (w 0x33fc01680dd05dd 0x3c24b848b0086 0x140e0890300a2 0xf2c0088251008a)) (q (w 0xa4026818d0132 0x24373400f800a 0x12e41d186f90e9e 0x16f42d7878d0f26) (w 0x23424380350172 0x3c49686650352 0x2f44012893b0642 0x1a6c0088617034e))))) (q (q (q (q (w 0x11401d828d0cd2 0x239440f884304a2 0x401588850ad6 0x1074012893a8013) (w 0xac42180770012 0x4c2a2803e8013 0xd92004c0110012 0xb3413384f50072)) (q (w 0x8541498131031e 0x94414a80110062 0xa54128824316e2 0x13cc1f4400f8002) (w 0x7dc09882cd09de 0x445b883cb03d6 0x412882950486 0xfd2009c0090132))) (q (q (w 0x61c166826703ee 0x7f2012c0010152 0x23ec49d8423023e 0xbd408985b71086) (w 0x9e402280050026 0x9140518073053e 0x90c0078025031a 0x44004829504a2)) (q (w 0x7f447840138002 0xbf401b40299062 0x23405f83d9027e 0x48441c8817003e) (w 0x1bec3c882f70052 0x1a743fa88010ff6 0x1a0c2db8665090e 0x1a420882f50226)))) (q (q (q (w 0x1fcc2a2800d0abe 0x3c01280130ce6 0x9e414f80a3031a 0x1cc122824303b6) (w 0x1140028009052a 0x16000801104a2 0x14004c9ef0001 0x15140208964800b)) (q (w 0x2592006c0050022 0x824002803b007a 0x440cc800d0226 0x1600089ef000a) (w 0xbc11c400d804e 0x21c2838099029e 0x3e0008005001a 0xf2c330809d07d9))) (q (q (w 0x1c2008c05d003a 0x10ec06f809918d6 0x4e072804b017a 0x42200ec0050041) (w 0x1bec3a282e10562 0x22a010c0010eca 0xf1c28883650336 0x6466c4025801a)) (q (w 0xcc00e80150186 0x53c2f280ce8033 0x19843e381350a0e 0x6c1e5876f014a) (w 0x2c17d806d01fe 0xc8c040893b003e 0x6400988fb0142 0xcc00a801d0186)))))) (q (q (q (q (w 0x2cda009c001001a 0x26400980df0046 0x7400a80c30066 0x37dc00e40138032) (w 0x6636d801c802b 0x1f6c02d8c8b0125 0x2dc00b800d012a 0x8e00e801912ca)) (q (w 0x30fc4c2805d1381 0x8c00e8007002e 0x7400180078132 0xc00c81d48007) (w 0x3582001c005000e 0x74001800581c2 0x4d40738048800f 0xc00682710792))) (q (q (w 0x1b400d80a48033 0x641e5800d07da 0xfb200cc00302c2 0x6e00183c90916) (w 0x3a404b8011001d 0x1f3c07f82fb0036 0x640a080210ef2 0x2c4af80150512)) (q (w 0x7c00e80130406 0x20449d869b0142 0x1c47d80030646 0x604c8001001a) (w 0x18cc00086d90039 0x18cc42140018006 0x1a005c003000f 0x23ea000c0030002)))) (q (q (w 0x9449d841d000a 0x74000841101a6 0x26400186330006 0x11c04d40018016) (w 0x259400b804f05b2 0x18cc0018001001a 0x8440cc40018006 0x4001801d0186)) (w 0x12 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h73 h84 h90 h91 h122 h123
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3879,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1187,Z2201,Z2836⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R Z3994 u84 84),(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1508,Z2345,(R u57 Z3111 57)⟩,⟨⟨Z688,Z4114,Z688,Z688⟩,Z1726,(R Z2485 u128 128),Z3373⟩,⟨Z876,(R u101 Z1940 101),Z2684,Z3666⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,(R Z1230 u84 84),Z2236,Z2882⟩,⟨⟨(R u90 Z485 90),Z4015,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1539 90),Z2371,Z3194⟩,⟨⟨(R u71 Z736 71),Z4131,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1773,Z2564,Z3439⟩,⟨Z991,Z2029,(R u101 Z2742 101),Z3722⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3956,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u91 (R Z1388 u89 89) 91),Z2263,(R u57 Z2915 57)⟩,⟨⟨Z569,Z4065,Z569,Z569⟩,(R u91 Z1584 91),Z2406,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z770,Z4147,Z770,Z770⟩,Z1852,(R Z2593 u122 122),Z3512⟩,⟨Z1079,(R u57 Z2067 57),Z2781,Z3780⟩⟩,⟨⟨⟨Z334,Z3975,Z334,Z334⟩,(R u90 Z1436 90),(R u101 Z2310 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u73 Z626 73),Z4091,(R u73 Z626 73),(R u73 Z626 73)⟩,Z1627,(R u64 Z2443 64),Z3318⟩,⟨⟨Z800,Z4163,Z800,Z800⟩,(R u101 Z1896 101),Z2648,Z3617⟩,⟨Z1129,Z2143,Z2803,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3897,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1197,(R Z2219 u123 123),Z2843⟩,⟨⟨Z440,(R Z3998 u84 84),Z440,Z440⟩,Z1515,Z2349,(R u121 Z3132 121)⟩,⟨⟨Z702,Z4119,Z702,Z702⟩,Z1730,(R u57 Z2490 57),Z3385⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1962 7) 37),(R Z2696 u84 84),Z3690⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z3941,(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,(R u90 Z1325 90),Z2251,Z2891⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z4053,(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,(R u90 Z1544 90),Z2375,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1814 u67 67) u97 97),Z2568,Z3452⟩,⟨Z995,Z2049,Z2757,Z3752⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3960 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2267,(R u57 Z2920 57)⟩,⟨⟨Z579,Z4070,Z579,Z579⟩,Z1589,Z2412,(R Z3263 u123 123)⟩,⟨⟨Z775,Z4151,Z775,Z775⟩,Z1866,Z2618,Z3528⟩,⟨Z1100,(R u121 Z2096 121),Z2788,Z3786⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3979,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1469,(R u101 Z2317 101),(R u57 Z3010 57)⟩,⟨⟨Z635,Z4101,Z635,Z635⟩,(R Z1654 u128 128),Z2457,Z3324⟩,⟨⟨Z804,Z4167,Z804,Z804⟩,(R u37 Z1908 37),Z2654,Z3632⟩,⟨Z1151,(R Z2166 u122 122),Z2808,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,Z2223,Z2855⟩,⟨⟨Z458,Z4007,Z458,Z458⟩,Z1530,Z2361,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z710 7),Z4123,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1749,(R u57 Z2503 57),Z3424⟩,⟨Z924,(R u101 (R u71 Z1988 71) 101),(R u37 Z2710 37),Z3710⟩⟩,⟨⟨⟨Z267,Z3948,Z267,Z267⟩,(R u90 (R Z1335 u89 89) 90),Z2255,Z2901⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4057,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,Z1553,Z2382,(R u64 Z3219 64)⟩,⟨⟨Z754,Z4139,Z754,Z754⟩,Z1822,Z2577,Z3464⟩,⟨Z1032,Z2054,Z2764,Z3758⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3966,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 (R u90 Z1421 90) 91),Z2273,(R u57 Z2925 57)⟩,⟨⟨Z595,Z4074,Z595,Z595⟩,Z1603,Z2420,(R u64 Z3272 64)⟩,⟨⟨Z788,(R Z4155 u60 60),Z788,Z788⟩,(R u37 Z1873 37),Z2627,Z3551⟩,⟨Z1109,(R u121 (R u73 Z2109 73) 121),Z2793,Z3801⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z3985 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1495 u89 89),Z2329,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z652,Z4106,Z652,Z652⟩,(R Z1658 u128 128),Z2466,Z3330⟩,⟨Z809,Z1931,Z2663,Z3653⟩,⟨(R u71 Z1167 71),Z2170,Z2817,Z3866⟩⟩⟩,⟨⟨⟨⟨Z157,Z3927,Z157,Z157⟩,Z1223,Z2228,Z2862⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4011,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1535,Z2367,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z723 7),(R Z4127 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1760 u66 66) u97 97),(R (R Z2537 u81 81) u97 97),Z3433⟩,⟨Z973,Z2011,(R u101 Z2734 101),Z3716⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2259,(R Z2909 u128 128)⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,(R u91 Z1580 91),Z2394,Z3251⟩,⟨⟨Z762,Z4143,Z762,Z762⟩,Z1844,(R Z2588 u122 122),Z3501⟩,⟨(R (R Z1070 u69 69) u81 81),Z2058,Z2771,Z3764⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3971,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1427 91),(R u37 Z2278 37),(R u57 Z2929 57)⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,(R u64 Z1615 64),Z2432,(R u64 Z3279 64)⟩,⟨⟨Z796,(R Z4159 u60 60),Z796,Z796⟩,(R u101 Z1889 101),(R Z2644 u123 123),Z3613⟩,⟨Z1119,Z2139,Z2797,Z3821⟩⟩,⟨⟨⟨Z386,(R Z3990 u84 84),Z386,Z386⟩,Z1500,Z2339,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z675,Z4110,Z675,Z675⟩,(R u37 (R u1 Z1678 1) 37),Z2476,Z3337⟩,⟨Z864,(R u101 Z1936 101),Z2676,Z3660⟩,⟨(R u71 Z1175 71),Z2194,Z2831,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1193,Z2203,Z2837⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R Z3995 u84 84),(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1509,Z2346,(R u57 Z3112 57)⟩,⟨⟨Z699,Z4115,Z699,Z699⟩,Z1727,(R Z2486 u128 128),Z3375⟩,⟨Z877,(R u101 Z1941 101),Z2685,Z3670⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,(R Z1231 u84 84),Z2238,Z2886⟩,⟨⟨Z493,Z4016,Z493,Z493⟩,Z1541,Z2372,Z3204⟩,⟨⟨(R u71 Z739 71),Z4132,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1788,Z2565,Z3445⟩,⟨Z992,Z2030,Z2748,Z3724⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z3957 u60 60),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2264,(R u57 Z2916 57)⟩,⟨⟨Z570,Z4067,Z570,Z570⟩,(R u91 Z1585 91),Z2407,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,Z1858,Z2594,Z3514⟩,⟨Z1092,(R u57 Z2070 57),Z2783,Z3782⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3976,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1439,(R u101 Z2311 101),(R u57 Z2951 57)⟩,⟨⟨Z629,Z4095,Z629,Z629⟩,Z1633,Z2444,Z3319⟩,⟨⟨Z801,Z4164,Z801,Z801⟩,(R u101 Z1901 101),Z2650,Z3618⟩,⟨(R u7 Z1132 7),Z2154,Z2804,Z3829⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3899 u84 84),Z61,Z61⟩,Z1199,(R Z2220 u123 123),Z2845⟩,⟨⟨Z451,Z4001,Z451,Z451⟩,Z1516,Z2356,(R u121 Z3136 121)⟩,⟨⟨Z703,Z4120,Z703,Z703⟩,Z1732,(R u57 Z2493 57),Z3386⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u37 (R u7 Z1971 7) 37),(R Z2697 u84 84),Z3696⟩⟩,⟨⟨⟨Z247,Z3944,Z247,Z247⟩,(R u90 Z1326 90),Z2252,Z2892⟩,⟨⟨(R u91 Z525 91),Z4054,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u90 Z1545 90),Z2377,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z748 71),Z4136,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1817 u67 67) u97 97),Z2571,Z3454⟩,⟨Z996,Z2051,Z2758,Z3754⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3961,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1394,Z2268,(R u57 Z2921 57)⟩,⟨⟨Z585,Z4071,Z585,Z585⟩,(R u91 Z1592 91),Z2414,(R u64 Z3266 64)⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1867,Z2619,Z3530⟩,⟨Z1101,(R u121 (R u73 Z2100 73) 121),Z2790,Z3789⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z3980 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1470,(R u101 Z2320 101),(R u57 Z3011 57)⟩,⟨⟨(R u73 Z638 73),Z4103,(R u73 Z638 73),(R u73 Z638 73)⟩,(R Z1655 u128 128),Z2462,Z3325⟩,⟨Z805,(R u37 Z1910 37),Z2657,Z3644⟩,⟨(R u71 Z1161 71),(R Z2167 u122 122),Z2810,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,Z2224,Z2856⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4008,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R u90 Z1531 90),Z2362,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z716 7),Z4124,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1750,(R u121 Z2516 121),Z3425⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1997 71) 101),Z2722,Z3712⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3949,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2256,Z2904⟩,⟨⟨(R u91 Z538 91),Z4058,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1555,Z2383,(R u64 Z3220 64)⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,Z1839,Z2580,Z3472⟩,⟨Z1034,Z2055,Z2765,Z3759⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3968,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 (R u90 Z1423 90) 91),Z2274,(R u57 Z2926 57)⟩,⟨⟨Z596,Z4075,Z596,Z596⟩,Z1606,Z2424,(R u64 Z3273 64)⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,(R u37 Z1879 37),Z2632,Z3586⟩,⟨Z1111,Z2117,Z2794,Z3803⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z3987 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1496 u89 89),Z2330,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,(R u37 (R u1 Z1666 1) 37),Z2468,Z3331⟩,⟨Z810,(R u101 Z1932 101),Z2666,Z3654⟩,⟨(R u71 Z1171 71),Z2191,Z2821,Z3868⟩⟩⟩,⟨⟨⟨⟨Z158,Z3929,Z158,Z158⟩,Z1224,Z2230,(R u64 Z2867 64)⟩,⟨⟨(R u90 Z478 90),Z4012,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1536,Z2368,Z3158⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1761 u66 66) u97 97),Z2541,Z3434⟩,⟨Z976,Z2022,(R u101 Z2736 101),Z3718⟩⟩,⟨⟨⟨Z289,Z3953,Z289,Z289⟩,(R u91 Z1372 91),Z2260,(R Z2910 u128 128)⟩,⟨⟨Z549,(R Z4062 u60 60),Z549,Z549⟩,Z1581,Z2395,Z3252⟩,⟨⟨Z764,(R Z4144 u60 60),Z764,Z764⟩,Z1845,(R Z2589 u122 122),Z3508⟩,⟨(R (R Z1072 u69 69) u81 81),Z2059,Z2772,Z3775⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3972,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 Z1430 91),Z2299,(R u121 Z2939 121)⟩,⟨⟨Z602,Z4079,Z602,Z602⟩,(R u64 Z1616 64),Z2434,(R u64 Z3280 64)⟩,⟨⟨Z797,Z4160,Z797,Z797⟩,(R u101 Z1891 101),(R Z2645 u123 123),Z3614⟩,⟨Z1120,Z2140,Z2798,Z3823⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),(R Z3991 u84 84),(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1502,Z2341,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z676,(R Z4111 u60 60),Z676,Z676⟩,Z1712,Z2479,Z3339⟩,⟨Z865,(R u101 Z1937 101),Z2678,Z3661⟩,⟨Z1182,Z2195,Z2832,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1194,Z2205,Z2839⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R (R Z3996 u60 60) u84 84),(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1510,Z2347,(R u57 Z3118 57)⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,Z1728,(R Z2487 u128 128),Z3382⟩,⟨Z880,Z1957,Z2687,Z3675⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3939,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R Z1234 u84 84),Z2241,Z2888⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,Z1542,Z2373,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4133,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1799,Z2566,Z3446⟩,⟨Z993,Z2033,Z2753,Z3733⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3958,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2265,(R u57 Z2917 57)⟩,⟨⟨Z571,Z4068,Z571,Z571⟩,(R u91 Z1586 91),Z2409,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,Z1860,Z2615,Z3515⟩,⟨Z1095,(R u57 Z2076 57),Z2784,Z3783⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z3977 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1459,(R u101 Z2313 101),(R u57 Z2952 57)⟩,⟨⟨(R u73 Z631 73),(R Z4097 u60 60),(R u73 Z631 73),(R u73 Z631 73)⟩,Z1634,(R u64 Z2445 64),Z3321⟩,⟨⟨Z802,(R Z4165 u60 60),Z802,Z802⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2651,Z3619⟩,⟨(R u7 Z1135 7),Z2156,Z2806,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,(R Z2221 u123 123),Z2847⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,Z1520,Z2358,(R u121 Z3137 121)⟩,⟨⟨Z704,Z4121,Z704,Z704⟩,Z1734,(R u57 Z2497 57),Z3388⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2700,Z3707⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,(R u90 Z1328 90),Z2253,Z2897⟩,⟨⟨(R u91 Z529 91),Z4055,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1546,Z2379,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z749 71),(R Z4137 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1818,Z2573,Z3458⟩,⟨Z1025,Z2052,Z2760,Z3756⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3964,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1411,Z2269,(R u57 Z2923 57)⟩,⟨⟨Z587,Z4072,Z587,Z587⟩,(R u91 Z1597 91),Z2415,(R u64 Z3267 64)⟩,⟨⟨Z783,Z4153,Z783,Z783⟩,Z1869,Z2621,Z3534⟩,⟨Z1102,(R u121 Z2102 121),Z2791,Z3791⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z3983 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1471,(R u101 Z2322 101),(R u57 Z3013 57)⟩,⟨⟨(R u73 Z644 73),Z4104,(R u73 Z644 73),(R u73 Z644 73)⟩,(R Z1656 u128 128),Z2463,Z3327⟩,⟨Z806,(R u37 Z1912 37),Z2659,Z3645⟩,⟨(R u71 Z1163 71),(R Z2168 u122 122),Z2811,Z3854⟩⟩⟩,⟨⟨⟨⟨Z141,Z3921,Z141,Z141⟩,Z1217,Z2225,Z2858⟩,⟨⟨(R u73 Z470 73),Z4009,(R u73 Z470 73),(R u73 Z470 73)⟩,(R u90 Z1532 90),Z2365,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z719 7),Z4125,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1752,(R u121 Z2519 121),Z3427⟩,⟨(R u91 Z961 91),(R u101 (R u71 Z1999 71) 101),(R u101 Z2729 101),Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3950,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2257,(R Z2906 u128 128)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1556,Z2388,Z3231⟩,⟨⟨Z759,Z4141,Z759,Z759⟩,Z1842,Z2583,Z3477⟩,⟨Z1038,Z2056,Z2766,Z3760⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 (R u90 Z1424 90) 91),Z2275,(R u57 Z2927 57)⟩,⟨⟨Z597,(R Z4076 u60 60),Z597,Z597⟩,(R u64 Z1610 64),Z2427,(R u64 Z3274 64)⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,(R u37 Z1880 37),(R Z2641 u123 123),Z3589⟩,⟨Z1113,Z2126,Z2795,Z3808⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z3988 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1498 u89 89),Z2335,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z657,Z4108,Z657,Z657⟩,(R u37 (R u1 Z1672 1) 37),Z2470,Z3333⟩,⟨(R u1 Z821 1),(R u101 Z1933 101),Z2674,Z3656⟩,⟨(R u71 Z1172 71),Z2192,Z2824,Z3873⟩⟩⟩,⟨⟨⟨⟨Z160,Z3931,Z160,Z160⟩,Z1228,Z2232,(R u64 Z2873 64)⟩,⟨⟨Z479,Z4013,Z479,Z479⟩,(R u90 Z1537 90),Z2369,Z3183⟩,⟨⟨Z728,Z4129,Z728,Z728⟩,(R (R Z1763 u66 66) u97 97),Z2562,Z3436⟩,⟨Z977,Z2023,(R u101 Z2738 101),Z3719⟩⟩,⟨⟨⟨Z293,Z3954,Z293,Z293⟩,(R u91 Z1373 91),Z2261,(R Z2911 u128 128)⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,Z1582,Z2401,Z3253⟩,⟨⟨Z765,Z4145,Z765,Z765⟩,Z1847,(R Z2591 u122 122),Z3509⟩,⟨(R (R Z1075 u69 69) u81 81),Z2060,Z2773,Z3776⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3973,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1432 90),(R u101 Z2304 101),(R u121 Z2940 121)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,(R u64 Z1619 64),Z2435,(R u64 Z3284 64)⟩,⟨⟨Z798,Z4161,Z798,Z798⟩,(R u101 Z1892 101),(R Z2646 u123 123),Z3615⟩,⟨Z1122,Z2141,Z2799,Z3824⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),(R Z3992 u84 84),(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1503,Z2342,Z3105⟩,⟨⟨Z678,Z4112,Z678,Z678⟩,Z1723,(R Z2482 u128 128),Z3352⟩,⟨Z868,(R u101 Z1938 101),Z2679,Z3663⟩,⟨Z1183,Z2197,Z2833,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3895,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1195,(R Z2217 u123 123),Z2841⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R Z3997 u84 84),(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1514,Z2348,(R u57 Z3124 57)⟩,⟨⟨Z701,Z4117,Z701,Z701⟩,Z1729,Z2488,Z3384⟩,⟨Z883,Z1958,Z2690,Z3689⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R Z3940 u84 84),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u57 Z1253 57),Z2250,Z2889⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4051,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,(R u90 Z1543 90),Z2374,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4134,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1813 u67 67) u97 97),Z2567,Z3451⟩,⟨Z994,Z2035,Z2754,Z3739⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3959,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2266,(R u57 Z2918 57)⟩,⟨⟨Z572,Z4069,Z572,Z572⟩,Z1588,Z2411,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z774,(R Z4150 u60 60),Z774,Z774⟩,Z1865,Z2616,Z3527⟩,⟨Z1098,(R u121 Z2093 121),Z2786,Z3784⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3978,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1461,(R u101 Z2316 101),(R u57 Z2954 57)⟩,⟨⟨(R u73 Z632 73),Z4099,(R u73 Z632 73),(R u73 Z632 73)⟩,Z1635,(R u64 Z2451 64),Z3322⟩,⟨⟨Z803,(R Z4166 u60 60),Z803,Z803⟩,Z1905,Z2653,Z3620⟩,⟨(R u7 Z1139 7),(R Z2164 u122 122),Z2807,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1206,(R Z2222 u123 123),Z2850⟩,⟨⟨Z455,Z4005,Z455,Z455⟩,(R u90 Z1527 90),Z2359,(R u121 Z3138 121)⟩,⟨⟨Z705,Z4122,Z705,Z705⟩,Z1735,(R u57 Z2499 57),Z3390⟩,⟨Z921,(R u37 (R u7 Z1974 7) 37),(R u37 Z2703 37),Z3708⟩⟩,⟨⟨⟨Z264,Z3946,Z264,Z264⟩,(R u90 Z1331 90),Z2254,Z2898⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z4056,(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,Z1550,Z2380,Z3211⟩,⟨⟨(R u71 Z751 71),Z4138,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1819,Z2574,Z3463⟩,⟨Z1028,Z2053,Z2762,Z3757⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3965,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1417 u26 26) u27 27) u60 60),Z2271,(R u57 Z2924 57)⟩,⟨⟨Z593,Z4073,Z593,Z593⟩,(R u91 Z1598 91),Z2418,(R u64 Z3268 64)⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,Z1870,Z2624,Z3536⟩,⟨Z1103,(R u121 (R u73 Z2106 73) 121),Z2792,Z3792⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3984 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1472,Z2325,Z3098⟩,⟨⟨(R Z649 u69 69),Z4105,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1657 u128 128),Z2465,Z3328⟩,⟨Z807,(R u37 Z1915 37),Z2660,Z3652⟩,⟨(R u71 Z1165 71),(R Z2169 u122 122),Z2813,Z3861⟩⟩⟩,⟨⟨⟨⟨Z155,Z3923,Z155,Z155⟩,Z1222,Z2227,Z2859⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4010,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R u90 Z1533 90),Z2366,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z722 7),(R Z4126 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1755,(R u121 Z2525 121),Z3432⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 (R u71 Z2000 71) 101),(R u101 Z2732 101),Z3715⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2258,(R Z2907 u128 128)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1557,Z2389,Z3237⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,Z1843,Z2586,Z3485⟩,⟨Z1058,Z2057,Z2768,Z3763⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1426 91),Z2276,(R u57 Z2928 57)⟩,⟨⟨Z598,Z4077,Z598,Z598⟩,(R u64 Z1613 64),Z2430,(R u64 Z3278 64)⟩,⟨⟨Z794,Z4158,Z794,Z794⟩,(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123),Z3593⟩,⟨Z1115,Z2138,Z2796,Z3809⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z3989 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1499 u89 89),Z2336,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z670,Z4109,Z670,Z670⟩,(R u37 (R u1 Z1677 1) 37),Z2474,Z3335⟩,⟨Z833,(R u101 Z1934 101),Z2675,Z3658⟩,⟨(R u71 Z1174 71),Z2193,Z2830,Z3874⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3933 u60 60),Z161,Z161⟩,(R Z1229 u84 84),Z2234,Z2875⟩,⟨⟨(R u90 Z482 90),(R Z4014 u60 60),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1538 90),Z2370,Z3193⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1765,Z2563,Z3437⟩,⟨Z978,Z2028,(R u101 Z2740 101),Z3721⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3955,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u91 Z1384 91),Z2262,(R u57 Z2914 57)⟩,⟨⟨Z568,Z4064,Z568,Z568⟩,Z1583,Z2404,Z3257⟩,⟨⟨Z769,Z4146,Z769,Z769⟩,Z1849,(R Z2592 u122 122),Z3510⟩,⟨Z1076,Z2064,Z2780,Z3778⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3974,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u90 Z1433 90),(R u101 Z2307 101),(R u121 Z2942 121)⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4087,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,(R u64 Z1624 64),Z2437,Z3317⟩,⟨⟨Z799,(R Z4162 u60 60),Z799,Z799⟩,(R u101 Z1895 101),Z2647,Z3616⟩,⟨Z1126,Z2142,Z2802,Z3825⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),(R Z3993 u84 84),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1504,Z2344,(R u57 Z3106 57)⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,Z1724,(R Z2484 u128 128),Z3372⟩,⟨Z871,(R u101 Z1939 101),Z2681,Z3665⟩,⟨Z1184,Z2200,Z2834,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
