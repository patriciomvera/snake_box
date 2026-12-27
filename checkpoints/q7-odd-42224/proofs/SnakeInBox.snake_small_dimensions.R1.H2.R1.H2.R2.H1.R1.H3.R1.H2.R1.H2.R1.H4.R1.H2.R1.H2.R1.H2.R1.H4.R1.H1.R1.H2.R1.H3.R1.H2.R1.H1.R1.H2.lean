import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s1851985 : Store4 := (node (node (node (node (node (lf 1335429) (lf 1013431976714764496) (lf 1335429) (lf 1335429)) (node (lf 8117414157133615890572) (lf 3514795) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11879702701) (lf 139649252048936) (lf 11879702701) (lf 11879702701)) (node (lf 869298094524989600) (lf 14362280022) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 92918464454789) (lf 66527500738601) (lf 92918464454789) (lf 92918464454789)) (node (lf 123705863938201) (lf 3490133) (lf 123705863938201) (lf 123705863938201)) (node (lf 104465954168982) (lf 105565330604086) (lf 104465954168982) (lf 104465954168982)) (lf 1053962173398220994)) (node (node (lf 7674638256168252833928) (lf 15906480301) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127004935774371) (lf 1835143) (lf 127004935774371) (lf 127004935774371)) (node (lf 33539064504365) (lf 13087801408) (lf 33539064504365) (lf 33539064504365)) (lf 122060287959238)) (node (node (lf 1253401) (lf 991287) (lf 1253401) (lf 1253401)) (node (lf 837765199746654370) (lf 10201530392) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 140200686117047) (lf 15034024008) (lf 140200686117047) (lf 140200686117047)) (lf 1810525))) (node (node (node (lf 1335443) (lf 1013430876934635680) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 3490077) (lf 12819095707) (lf 12819095707)) (node (lf 97318390276241) (lf 15033794604) (lf 97318390276241) (lf 97318390276241)) (node (lf 55531042054213) (lf 1835128) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 95118293082253) (lf 15638257833) (lf 95118293082253) (lf 95118293082253)) (node (lf 123705863905425) (lf 3482023) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115288719513) (lf 12214501430) (lf 106115288719513) (lf 106115288719513)) (lf 1827023)) (node (node (lf 46731190542357) (lf 17114718383) (lf 46731190542357) (lf 46731190542357)) (node (lf 6715398561535624495238) (lf 17046757502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 103916399599773) (lf 126456722931776) (lf 103916399599773) (lf 103916399599773)) (lf 1777753)) (node (node (lf 7969822190145161576584) (lf 843863) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6936768500368374268044) (lf 117658213859356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 105015911309471) (lf 1695828) (lf 105015911309471) (lf 105015911309471)) (lf 15101305037))) (node (node (node (lf 10000343173) (lf 1892455) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 3424565) (lf 1318945) (lf 1318945)) (node (lf 11879653521) (lf 1695796) (lf 11879653521) (lf 11879653521)) (node (lf 127008023060679) (lf 17046683748) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 927837191354318982) (lf 1925227) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 93469629776035) (lf 10201653272) (lf 93469629776035) (lf 93469629776035)) (node (lf 1414164371881812010) (lf 126456051843126) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085556881)) (node (node (lf 83572884127876) (lf 130857723298000) (lf 83572884127876) (lf 83572884127876)) (node (lf 10920940888539839889416) (lf 105563317338136) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12684992669) (lf 1597524) (lf 12684992669) (lf 12684992669)) (lf 66526426865689)) (node (node (lf 102815008792731) (lf 15839494332) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719403) (lf 11274715176) (lf 3288719403) (lf 3288719403)) (node (lf 140200551833775) (lf 14362001492) (lf 140200551833775) (lf 140200551833775)) (lf 123710025195735))) (node (node (node (lf 1368199) (lf 127558852591782) (lf 1368199) (lf 1368199)) (node (lf 123705863954589) (lf 3359035) (lf 123705863954589) (lf 123705863954589)) (node (lf 169328347742228) (lf 15435874356) (lf 169328347742228) (lf 169328347742228)) (lf 8560262142083443769540)) (node (node (lf 11879456905) (lf 15906726061) (lf 11879456905) (lf 11879456905)) (node (lf 95119098552483) (lf 12886007872) (lf 95119098552483) (lf 95119098552483)) (node (lf 104466222637210) (lf 15033909306) (lf 104466222637210) (lf 104466222637210)) (lf 15101206673)) (node (node (lf 118209782145171) (lf 129757943038128) (lf 118209782145171) (lf 118209782145171)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691405487) (lf 983107) (lf 106115691405487) (lf 106115691405487)) (lf 123709622395033)) (node (node (lf 85837127663781805736280084) (lf 17114579134) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (node (lf 11806208975238779502624) (lf 17046683732) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 140202699612375)))) (node (node (node (node (lf 1597573) (lf 1013431976714764448) (lf 1597573) (lf 1597573)) (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 106114751783081) (lf 11543150636) (lf 106114751783081) (lf 106114751783081)) (node (lf 1614019) (lf 139652339056726) (lf 1614019) (lf 1614019))) (node (node (lf 92919001391241) (lf 57731139051561) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677893777) (lf 3539285) (lf 106113677893777) (lf 106113677893777)) (node (lf 101167352037526) (lf 13087719478) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277)) (node (node (lf 10403094675) (lf 16040943847) (lf 10403094675) (lf 10403094675)) (node (lf 100617059377319) (lf 1106020) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064504349) (lf 13893107776) (lf 33539064504349) (lf 33539064504349)) (lf 122060287959190)) (node (node (lf 10330573015638421454868) (lf 1040487) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 140200686117039) (lf 126457259802696) (lf 140200686117039) (lf 140200686117039)) (lf 15101305051))) (node (node (node (lf 1597587) (lf 1603340847951945796) (lf 1597587) (lf 1597587)) (node (lf 14966579355) (lf 3457321) (lf 14966579355) (lf 14966579355)) (node (lf 106114751766673) (lf 11543707692) (lf 106114751766673) (lf 106114751766673)) (node (lf 55531042086981) (lf 17047486590) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 95118293049477) (lf 128108608430249) (lf 95118293049477) (lf 95118293049477)) (node (lf 123708011454617) (lf 3219847) (lf 123708011454617) (lf 123708011454617)) (node (lf 101717107875993) (lf 117659958689846) (lf 101717107875993) (lf 101717107875993)) (lf 1958095)) (node (node (lf 46732801155093) (lf 140203773485287) (lf 46732801155093) (lf 46732801155093)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 12685107373) (lf 12885884992) (lf 12685107373) (lf 12685107373)) (lf 48934106603545)) (node (node (lf 7969822190145161560200) (lf 843831) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8707709976289488486540) (lf 126454307012636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140200551866551) (lf 983119) (lf 140200551866551) (lf 140200551866551)) (lf 123709890863261))) (node (node (node (lf 13221666949) (lf 130857454854342) (lf 13221666949) (lf 13221666949)) (node (lf 18144022470681) (lf 3473717) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953460881) (lf 688180) (lf 12953460881) (lf 12953460881)) (node (lf 7896134315035445444742) (lf 15436021862) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 1187857) (lf 130857723322538) (lf 1187857) (lf 1187857)) (node (lf 1351717) (lf 11275395112) (lf 1351717) (lf 1351717)) (node (lf 1414164371881811994) (lf 12214796342) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 15101206729)) (node (node (lf 1237015) (lf 130857723297968) (lf 1237015) (lf 1237015)) (node (lf 128105521225897) (lf 13087473688) (lf 128105521225897) (lf 128105521225897)) (node (lf 864795044787617948) (lf 14362894422) (lf 864795044787617948) (lf 864795044787617948)) (lf 123709622509769)) (node (node (lf 102814874558611) (lf 140203773386943) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (node (lf 140200551833759) (lf 1835092) (lf 140200551833759) (lf 140200551833759)) (lf 140202833862875))) (node (node (node (lf 1630343) (lf 130857387475110) (lf 1630343) (lf 1630343)) (node (lf 123705863954585) (lf 3440961) (lf 123705863954585) (lf 123705863954585)) (node (lf 1387141674136010772) (lf 983092) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7969930299079227113608)) (node (node (lf 11879587985) (lf 15906726061) (lf 11879587985) (lf 11879587985)) (node (lf 95119098552453) (lf 13422878792) (lf 95119098552453) (lf 95119098552453)) (node (lf 103366643761306) (lf 126456320278586) (lf 103366643761306) (lf 103366643761306)) (lf 1531274456747122708)) (node (node (lf 118209782210711) (lf 1040505) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816082665643) (lf 15033630744) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691405471) (lf 1597560) (lf 106115691405471) (lf 106115691405471)) (lf 119311374549144)) (node (node (lf 8117288054694580748428) (lf 140203706269886) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16040583343) (lf 15033761832) (lf 16040583343) (lf 16040583343)) (node (lf 869299194305118384) (lf 15034138710) (lf 869299194305118384) (lf 869299194305118384)) (lf 123710025212121)))) (node (node (node (node (lf 1204359) (lf 1013431976714698912) (lf 1204359) (lf 1204359)) (node (lf 14966595743) (lf 3211535) (lf 14966595743) (lf 14966595743)) (node (lf 11879702697) (lf 100067101294636) (lf 11879702697) (lf 11879702697)) (node (lf 1630403) (lf 1835108) (lf 1630403) (lf 1630403))) (node (node (lf 110511187435657) (lf 66527500509225) (lf 110511187435657) (lf 110511187435657)) (node (lf 123705863938193) (lf 3457381) (lf 123705863938193) (lf 123705863938193)) (node (lf 104465886920854) (lf 109963377180726) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501)) (node (node (lf 10403111059) (lf 17114718443) (lf 10403111059) (lf 10403111059)) (node (lf 127005875314855) (lf 983047) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738221977645) (lf 117660629778496) (lf 35738221977645) (lf 35738221977645)) (lf 118761685827734)) (node (node (lf 7969714099905612644488) (lf 1040471) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 59926672416811) (lf 100066027552796) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200686117023) (lf 13422755912) (lf 140200686117023) (lf 140200686117023)) (lf 123709890977949))) (node (node (node (lf 1597603) (lf 1603340847951945764) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 3375413) (lf 12819095703) (lf 12819095703)) (node (lf 11879686289) (lf 139649520484396) (lf 11879686289) (lf 11879686289)) (node (lf 112713432342661) (lf 15435874404) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 112711552966797) (lf 15638012073) (lf 112711552966797) (lf 112711552966797)) (node (lf 123708011454609) (lf 3416479) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288604825) (lf 15033876534) (lf 106115288604825) (lf 106115288604825)) (lf 123709085556937)) (node (node (lf 86321931657363) (lf 140203773485231) (lf 86321931657363) (lf 86321931657363)) (node (lf 10920940892388331929636) (lf 100065759117336) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12685107357) (lf 139650862661696) (lf 12685107357) (lf 12685107357)) (lf 66526426865737)) (node (node (lf 32437673631771) (lf 712759) (lf 32437673631771) (lf 32437673631771)) (node (lf 8707709974640019669132) (lf 10469965852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 140200551866543) (lf 1695864) (lf 140200551866543) (lf 140200551866543)) (lf 15101304989))) (node (node (node (lf 1122439) (lf 130857454854310) (lf 1122439) (lf 1122439)) (node (lf 35736342732825) (lf 3506485) (lf 35736342732825) (lf 35736342732825)) (node (lf 169328817643556) (lf 14362001460) (lf 169328817643556) (lf 169328817643556)) (node (lf 8486430125394151096454) (lf 139653412798566) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 11879456909) (lf 1941613) (lf 11879456909) (lf 11879456909)) (node (lf 55528894308389) (lf 1105972) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559979) (lf 139650191573046) (lf 105016045559979) (lf 105016045559979)) (lf 123709085524113)) (node (node (lf 100615985504407) (lf 130857723101360) (lf 100615985504407) (lf 100615985504407)) (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1564735) (lf 1835203) (lf 1564735) (lf 1564735)) (lf 123709622509721)) (node (node (lf 120409073885339) (lf 17114710238) (lf 120409073885339) (lf 120409073885339)) (node (lf 11745452199) (lf 13087604776) (lf 11745452199) (lf 11745452199)) (node (lf 7084410014100092207262) (lf 15435874388) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 140202833862871))) (node (node (node (lf 1122313) (lf 1908841) (lf 1122313) (lf 1122313)) (node (lf 123708011454623) (lf 3195211) (lf 123708011454623) (lf 123708011454623)) (node (lf 855785096552431766) (lf 17046683700) (lf 855785096552431766) (lf 855785096552431766)) (lf 8560262142083443769480)) (node (node (lf 14027071633) (lf 1941709) (lf 14027071633) (lf 14027071633)) (node (lf 92370051022980) (lf 1106004) (lf 92370051022980) (lf 92370051022980)) (node (lf 1548349) (lf 12483231802) (lf 1548349) (lf 1548349)) (lf 1531272257522401300)) (node (node (lf 6715326495144419672198) (lf 991335) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102815948431523) (lf 10201366552) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691372719) (lf 17047249022) (lf 106115691372719) (lf 106115691372719)) (lf 14967070875)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (node (lf 869299194305118368) (lf 14362116182) (lf 869299194305118368) (lf 869299194305118368)) (lf 123709890961617)))) (node (node (node (node (lf 1335431) (lf 1013431976446263456) (lf 1335431) (lf 1335431)) (node (lf 10671579287) (lf 3408153) (lf 10671579287) (lf 10671579287)) (node (lf 12953460911) (lf 117659287601196) (lf 12953460911) (lf 12953460911)) (node (lf 1613893) (lf 15436873830) (lf 1613893) (lf 1613893))) (node (node (lf 6198790635083801870468) (lf 15638257865) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106113677861009) (lf 3539301) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288719529) (lf 13893025846) (lf 106115288719529) (lf 106115288719529)) (lf 1695943)) (node (node (lf 1220629) (lf 17114718439) (lf 1220629) (lf 1220629)) (node (lf 127005875298467) (lf 1106040) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738221977629) (lf 15033958464) (lf 35738221977629) (lf 35738221977629)) (lf 122060220711062)) (node (node (lf 7969822190145161576596) (lf 1040439) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 130303739076749) (lf 102265050841116) (lf 130303739076749) (lf 130303739076749)) (node (lf 105015911309487) (lf 139651399532616) (lf 105015911309487) (lf 105015911309487)) (lf 14832853149))) (node (node (node (lf 873787397950718084) (lf 1603338648727093284) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966841503) (lf 3391797) (lf 14966841503) (lf 14966841503)) (node (lf 106114751733905) (lf 1597492) (lf 106114751733905) (lf 106114751733905)) (node (lf 112163408068740) (lf 983140) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 9961593105864873607174) (lf 128108541313192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (node (lf 105565532897448) (lf 12214632502) (lf 105565532897448) (lf 105565532897448)) (lf 15101206733)) (node (node (lf 86321931657349) (lf 140203773452463) (lf 86321931657349) (lf 86321931657349)) (node (lf 89464347790445215167578120) (lf 102264782405656) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12953559213) (lf 13423370312) (lf 12953559213) (lf 12953559213)) (lf 48933972287513)) (node (node (lf 50031738724379) (lf 1941725) (lf 50031738724379) (lf 50031738724379)) (node (lf 8707709976289488437388) (lf 139648446742556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140200551866527) (lf 17047347326) (lf 140200551866527) (lf 140200551866527)) (lf 14832738461))) (node (node (node (lf 1237127) (lf 1071984270166769830) (lf 1237127) (lf 1237127)) (node (lf 106113677910173) (lf 3522869) (lf 106113677910173) (lf 106113677910173)) (node (lf 169328817643540) (lf 1835060) (lf 169328817643540) (lf 169328817643540)) (node (lf 8486466157489704943750) (lf 17046683768) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 10805715081) (lf 1941739) (lf 10805715081) (lf 10805715081)) (node (lf 55528894341157) (lf 12214919222) (lf 55528894341157) (lf 55528894341157)) (node (lf 104466222637226) (lf 117660227125306) (lf 104466222637226) (lf 104466222637226)) (lf 14027399313)) (node (node (lf 118209782161559) (lf 130857454665904) (lf 118209782161559) (lf 118209782161559)) (node (lf 8560081976655523119240) (lf 10201235480) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405495) (lf 1597540) (lf 106115691405495) (lf 106115691405495)) (lf 119311441666201)) (node (node (lf 981886983952621714) (lf 17114710206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226795) (lf 13892911144) (lf 12819226795) (lf 12819226795)) (node (lf 9371810785588483047582) (lf 983124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140202833862815))) (node (node (node (lf 84122371432581) (lf 57731273498665) (lf 84122371432581) (lf 84122371432581)) (node (lf 88521223381137) (lf 3473749) (lf 88521223381137) (lf 88521223381137)) (node (lf 104465954168998) (lf 102266795671606) (lf 104465954168998) (lf 104465954168998)) (lf 12175328519692063703106)) (node (node (lf 14027202705) (lf 15906480301) (lf 14027202705) (lf 14027202705)) (node (lf 1368103) (lf 14362402902) (lf 1368103) (lf 1368103)) (node (lf 35738222026805) (lf 139650460008506) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456545656852)) (node (node (lf 7895918115861830975622) (lf 991319) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691372703) (lf 117661166649416) (lf 106115691372703) (lf 106115691372703)) (lf 122060556427418)) (node (node (lf 8117414157133615939724) (lf 3482023) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106114751783085) (lf 11275272232) (lf 106114751783085) (lf 106114751783085)) (node (lf 869299194036617376) (lf 126458199326806) (lf 869299194036617376) (lf 869299194036617376)) (lf 123709622460577)))))
set_option maxRecDepth 524288 in
private def p1851985 : Prog := (q (q (ReplayFast.packedGroup 6 0x4141b28377071e0604045804b039e02bc09e830b054602dc1d8401184b6005417f82630726099c199800504ca0e04062805900be0044082836506ee0e3c00dc1cf01ba0a22008c02d018a05140a3813f06160bb419e80c100e2035415e4005805a02c412d801505fe099c19981270696098c1c98265070204141b2806106ee0e3c02581cf015e0624151829f05060a44144811901fe04f40a2814701660cf418582ed018207b4008821d01a6082c11a804101de01c401580050579004601680db018a086400d818500e20264084807f0102035c021801100a103761d080ae81930d7c1b8811106f900de1c6811106c5005612d83770712096c132838104c60e4c1c780cb00c204441b2819103a6089c0cb81b303e202e40ca819d031a06941d48037002902f60c880b9844e06cc0cc40b184b60e22057c1890551022605780c8810f07b40a68270805b0db412d808706dd001e06e8149026e04ec044802d000e0b0c08080b9017900b606e8007058605240168029001a05640b6813b011201c40bb80b101f6039c11940b981ba001c0a480b901d204ec0588089006102f6075823f01790b0e0a48075075906ee02581ba850b08dc138412182520482121c1f503aa080a11dc07503bd006600c801b042d025e093809681ab042406a4197844e090a0cac36d058500ee00d803a8327006c0cb417d8036065203ec149010201f40158073050105ee1b7800302f5042e05580a1021505ee1b7800d00160a020a8c151047609c20abc157023d035605d80d4820b03141158284812f025c08283c68207006c0c9409782f605f40818096851f048c046811e835705ac13b405f802e00640914045808a017a0d4c163049209da043c1ab035209d202fc08700bd0a1e19182db06e60bec12bc3850223088c08840f986da08f411b82c2816303dc07c80b0849b0314095812c81470cf412e825f06760cdc19e825b067e0eec19c40978146025a121c2430779025e04b8030836f095c0db81c1848e09d40478276830707d40e041118312024a087c1a503050416051810f0301024e0258092812b01cc09c406382220412024c1cf009202540a38063050e0a3c1444093816a0c3a03cc24d04ed01b6036809300f10c8e1b0819106f50c46122827485ef089c11cc0c70429069e0b083ae81fb0da411c40cd81fa03320a7c2f70006003400581a68117053c0454239800608e2187c20f054e0a0c08c408b830205f40af808a85730d0c15c42d386220b4a15dc327001a000c00582ba85eb088c0c4820e8587000c16142d3801a002c00182b2857300340058003057108e600682388587003400582bc858308d410642138496084a15fc38504420bea074c149005203a2020c1490739008601080408473002c0cf40bd81d603a411c800d000602f2038c14900e1052e0eb814a801f0b0400742b185620b4a15ec2c706a50aee15b832285730ae41a042b3856a0c3a0cfc2bd033d0abe15f834e855b0b0c17a428185920aba0d3c2b30559068615d82808077069c01d4197834e065a0c9c1a7032506560d38194801b00340d0400380060682005c00b0341003e1aa800e85a70b4c007435386b6003a191c323001d0d061a0800e861f0c3c007434f86a6003a17ac357001d0abe1ae800e855b0bd40074281869e003a061c12b018506160a482808297096c0a540ed847603b201dc1850559009e0d4803a802b0054013405f802e017a064c0190191065e0c28196832706140c94195830a065202ec01700b9035601080d485330abc14c43cd83e609e2086c1d30401040608681010061016e02d81208797005c00c81248793092412a40df81be04da19ac2cb016a0b72195c25b0669063e12f82610655060e0c1818e84af089c12382568187048408f805501850e5612d8394878f057c0ae8030878b09841984297821e0a5a0b9c17102e600c2060c0b90182037405843b5848e089c10a42a58052027c040428b848e084a08bc117074206ea085c2ef028e0d3207fc13f022d022e08580ff006101de045807684ff09fc14541bd841e0a940de405980b2048a19ac26106690e7e02b8120872b09741ca42a9809606f20bfc2a90765052e12e8261072a0ed419a40ed8296037c076409b81360e7a096c05702450216053810f025a05fa01dc085007600c21e1c1f504e90f0612283bf846e09420f8c1f1038108660628218877b064410942ab848e0aaa1ddc1f50773091c13a43b783660802089c113020e00c20dbc1b700610ed602b81c4876704fc08a42ad832e08ac0c942898096045a140c02900e105a610782ad0229059e18d80b5071d01c606d803100e205a409c40db81b6059c09b416f85020a220b6c16d02de00c21d8c28302350ebe0fa8278875b037409d415b829a04e20acc15902b50eae12f837a875306b410443a782c6059401843a582ae0482061c0c300610e8e0b9812086a3091c13b41c583220712155c16104ed0aa6156820e82b7056c01842a5854a0aa414f4105820a00c214ec15d02390a5e0818030850b064410c419f86a2003a017c02f033e0a14155829c80bb021c022805c85070a0c14b43a185420a521cfc0a900610e7601480ee87370274056803085430a04150439983720812156c29305230aa4152427d84fa0a42147c2ad051d026605280990061036611480c501b1) (q (ReplayFast.packedGroup 6 0x34156401980360064021800505c201340254043800a0b8402580570256010c011806901520e22026c1d50711012e00282e1012604ac163804d00aa012a026c09302560b1c1d1804b8086008c03180d8808704ac02140198032006c00282e100ae0e24022c1f503aa070a01fc251007e094a00cc34b00360bfc0b3838f01260014170838906ee006408a829305220bd41b281b301d20b0407f4019828e0bb409e8145027e0064185833d017205ac06f4019828a04fc00c830b067a013c026800705790066163813d028a04fc18580190679010e02f80d3016100ee05a818902d100de012802a8037006c1cb82670665006e002801b072e0b84131826502560e4c1c080c5025900be09580c50245008600282da80370d2c17f8389000a0b841cb82650702075402b82630726006c1c78167022a0a4c148837705ea07141b2401b858e04f40a38145027e0bb4185833d00e202840f6800700fe0204039804f057900661528030800b011400c802104ba0984002801b0126069c198401b806e011400c8021000a0eec017818e800b00141bc8005006e0064010832b024e0e540628157067e097c1c1810500760e4400d836680770b2409e8143012e0bba010c019008a00141cb803b01260e4c0fa826b00420cca01dc019008a00141cb803700760eec1cb403b870209b4199802f818a0584093811e8043058413c4019808a001401080190126010c017825d071a0dd402581d10512045c14a81e1054202bc1b1803383a607d41db402f871e00641c9826b06660d2c16382c506b20dac02280050086024c0fa8021075e0ddc0aa816b02e2034c0258289067a00cc146829504fa0a640b782a1053604cc09880af06ca074c0da82070402024400a81e103d2078c0bc82ed037e0654078806d00de062c118802e803300840228037000a006403a803b04c2063c19481d105120a5415082a9030e0cbc057832503a608ac0c881f1042606640d682ba8077001400c8075066609b41c0824707860112014c21b0076085200cc045005201841dd8019006d01860148037018a00841bb8289052a0a841da8365015e0e3a014c005072e097c1c1803700420de41448295054204141c880af06cd008602280210052029412e83c48053001401080430126011401b802904ba0d2409f833b02d60eba021c395072d0086002802100ea011401b8061014a0984021832103ea051c0a2813f04ea0b94182831f049607b4043824104760aea052c00500ea0d2c1998147028a04fc13682ed06160cf41c081ed02a2021c0fa82410476065203ac32b072d00860228037000a018401080290776010a020c147027e0b9a014c0410695008609e82c9069a051c0a2813f05de0374186833f018200c40528109005201fc03a8073050202ec01080ed036205ea066c1e703de0aea021c25f00860d12020c2c7027a051c0a2813f05da0c2c19e816b01be001c01880950272042415e80750176065412080408173079c0f781948127024c12e825f06fd024e1c08269072501161c4825d070e0984196803701d608a412380c50429006611482470032063c0628351042e07040b8810300c6035a021c25f04ba063c1bf80c5028e04fc174833702d6056c0228124806f001401b804305fe0c0412f826105f20bcc0b083af0199010e06680370126040413080b903ea0ebc0b0816502c60cbc19482b70222010c0158325036a074c10340b984be097405c837e82030e3c0808381075e0ddc0b0811106660d9413581d3072606440c1410184d209b41c982ab0665024e066800501250326001800b001a0aba05cc2ab031d00de0808037019a02e412f82f903ea09741dc82fc806f040401b80cd0172074408940378202033405c803704be0d140fa825d07720d2201bc0cd020204dc12f825d0172052406481f504ea091c01b414981720334080813b019a074c05c81f5026e012c080825d04ea06cc123820103c207b408b814705d504ee12f825d031e0dfc1138247036608e41df827501fe07cc11e800b00060aba09bc101019a02e4089c25d026e07d40898274826f097c1b84113848e0dd2080c2ff019a02e41c7837702220d9408081c903960e040fa827503660914100810d83d2078c0ca410185fe059c06680b9071e0ddc025811905260a4414a82a102220d940dd81e1036603a4106823501fe0e4c134838103ea043207fc247044e0942074c21d043e0e4c123827504a207cc07c40cd81720e241b9804b04c20cb412e838705f6097c030838501d20afc14380b506c204641498247044e0d4413f8019042e05c406b80bf019903be113828a81cf00340d040b9800a0c04075809381ce00141bc8005072e097c1c181d3072a064405c81870722088404940eb800a0e2a074c25706e5039e1b38301072204441bc40dd871607b417740db848e0852057c1cf015d00b60168296800f00b40034097805a025a06bc02d036d018e0168062811700b40454003805a000a005c02d00150036016800c81ab00b41e340d3805a05ca061c02d02d902ce01683a6816300b4061409b805a040204cc02d022501c6016818480b300b404d4043805a0e6a018c02d00e100ae0168030802b00b404c4011864209ac1a44005805a096c008834b0162099c199800500be098c1c9801505fe031408f815d07360a3c14b82650702) (ReplayFast.packedGroup 6 0x2ac00b817500c20024000803b0042011403d807100a1006603f8237010e006401540a5814a001418a409780da01cc064402f847a01cc12a80ad005e009a02bc00d00ad004e009810e80af002c00180570561017602e8096802f038c00b40af81c60382051c2e100ca096c171406585c20134170807704be0b62026c25d007d006e18d803f00ee006a025c0810145011e0328278805f03cc13b402d809a00dc023802f005a094a01dc049009600ea055c245046604d413b405580aa02540504097800a0c0a020c07d015d008e0118037008200ee081803a80c3038c0a9402984ea09e4032806101f600a2046c0a1013e02040ed4071810201c4046809a811f09ac1944067811e019a041c06d012d019e040807701060154055806680f303cc03c409780e603f202ec05d04a9025604a8097005502c60028312815f01b405040a7845a029a056c075013502ae04a802a8107020c04b8066813b021c02f403d813e00f404e40a980ee0c42053c08104b1029603b827481470234049809a80cf081c03340a1840a019a04fc20300cd027610080668137082403340998152019a04bc0ad00cd025604e8066812702ac033409183aa019a047c1d300cd02360ec8066811707f4033408983fe019a043c1b900cd020e0da8066810306cc033407f83ee019a03ec1f300cd01de0fa806680eb06bc033407383d2019a038c0a100cd01be0fd806680db078c0334069835200aa033c005062d00fe01b8274805f00dc023827704ea094c01f808f00c203cc0328174805b00bc0164063805e018a032c02f01a5018601780c280bf00bc059405d805e026a02dc02f0131009e0178026805700bc0154059800a0aca02bc015033d0156124816304f5008e06d802280a70844049404f81fe008a008c211002101360e0802280970bdc0114049818e008a023c22900450116108822e8083089c011403b8436008a01bc247004500ce1088192806308440be402f800a0ad2011c005063100860ee80768037001412f8314803309dc07b8232802f04d407b80e0802b00840128005003a097c18a8005062e00541dd800504ba0c6200ac38903ea0eec00c83af011a005c1e182490056014c188831b002a0434176803300920d9200ac2c7002a008c00d83988033071c00c81c2803f07e400f4029810605d2012c0050639008e00a81eb0731008612d801c803f071c02e81de803b001418d401b83ca065200cc1d302f9003e07a8088800f002c00180e6800b001400c825d04c2001c049839505be0cc400e8386800f006400d800f000e0eec0c740078036003c1dd8007003603141238028800f003c003801b0032097c00282cb05f2007602b8044801f0064130832d0042009402b802f05f6001e003801b003a00641308005001e063c16681f503aa02ac13a82070406092c0d181e30575007600c8261065a003e00d82ab000f006c00783bb068e00740078007000a0b6c1c281d706e6007c1b0401d827e006c00c8261065a007419c400f800e006400d825f000a0d1416c802503b20dc41af800f06fa007e00c82250075003e00c8147028a04fc00740078032006c130825f0046001c0188345003e0c82018c0070046006c00c8261006207d413a824b049e00dc00b805700b2090c0f181e9057500de0fa81c28063008c00380310032006c12f837106fa088405a8169031204ec1af4031803600641308147028a04fc00781f504ea092c127801f056e0b9406680590405007e0fa80570385003e12f818f05d20c1c19b81ed02a205ac04383cd04820322003c34706e60094011801904c20cb400c80cb0036097c00382bf070a02d40b4818906c20c8c077400780ae006c09e8145027e00c4184833902d6001c1e58095003e003a018c01d0081007e018804f003e027c032402587560062011c00505ae001400c825f05b2008416e822101960cd401182a7041e061c17a80bd05a9008e002801904c20b34168801b05060ecc167801d82d60d4200dc01904be096c002832b05c60e0c00d824d0601006e00c801b04b60014171825f070600940858391044202d40b483790312052c1b3401b8032096c00282e304be0e0c02680190656096c00282e3009604a412f838300ae0b24034801d0602006c01180d4803b006412d800505c60cac025812904be0e0c02b806706f2011c034801d059201541c88221016a0464149827f0522034417a80bf06ce0a7401b40558252057c02d404b8032096c12f8383000a0b8c195824d0602012c026c1d50715012e00c825b072202d4110834d000a0b8c12f83830656015c1bc804b039a06240b4817f037a051c0a280a3008e0bbc06e830d000e01f2025c25b04be0e0c0e28366804b006412d838a803704ac062811c8033001400c82e10036024c1c9826304d60e5c199816102520e7a00dc025000a0b8400d833304da012c1c0402580320aac00dc00505c20b1c00c839704ce099419983810252015c02a808b06160e3c02680b7003200141708267066604a4132838100360cf40a0805700aa0b1c090806900ce055406a801d0046011c01282ff0246046c1b280bf051a0a4c111829904fe0a44106813101ca033a02ac2c7014e0354090401b80ae0e9200cc019066609b41c0826b07260014170801b00970e240fa82c704ea092c1278059021a090a021c0030016))) (q (ReplayFast.packedGroup 4 0x1fc02d802b04aa096401b8273010a0112002c009000e0034005809500260154007807f00b6029c00282f080270034004800b012a0104003800100e606540a7825d005900360068008800f0024003800d810e017c13c807f00d1001e00680650012000400580950082003c039808305a6001c0888042801f015404d807703b50036004808100ce003a005c10707910026004800b00e601d4009802f00ee014c01b400b802a0004001c00d0006002c02c40138012004a00ac00900fa01b4009c09f007a00a2008c07d01f2097c064400f80a6013a004c009000a006a004c00900ee014a004c03f0012021c023800f0122014a007c03f002200fc00480810062022c03a800100ae007c004808b01120232004c009009a0d2a004c009007e000405880150146024404c80a104d2025a004c0b10002002400a80a30122003c0368073012e097c0ca400980020024007c029014100260368073057100061228275046e0914119807f048a08dc00c825500c601e402e80a90002008c0078049035602ba000c00900de091411b801904aa01fc03c802b0072009c031805b078201740548033008a066c009810f000202bc0d5812f00d6019404780a5002a097c1a54009848a08dc00c825500fe01e40158035004e018c02d805d078202a4142823304ee) (q (ReplayFast.packedGroup 1 0x92000c001000608f4002807700210016002800900aa027413c400584de000e0068009000a024c0008041000e01cc00140078012002c00280550096) (ReplayFast.packedGroup 0 0xe800104b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1851985 : (runProg 5 (evenMask 217) (s1851985,get4 s1851985 0) p1851985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h59 h120 h122 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1851985 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z2482 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z704,Z3337,Z704,Z704⟩,⟨(R u120 Z1212 120),Z3998,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z1658 u128 128),(R Z4144 u124 124),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z179,Z2662,Z179,Z179⟩,⟨Z797,Z3713,Z797,Z797⟩,⟨(R (R Z1390 u89 89) u123 123),Z4035,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨Z386,(R u126 Z2799 126),Z386,Z386⟩,⟨Z947,(R Z3926 u48 48),Z947,Z947⟩,⟨Z1505,Z4066,Z1505,Z1505⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z546,(R u59 (R u57 Z3003 57) 59),Z546,Z546⟩,⟨(R Z1070 u69 69),(R Z3957 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1586,(R Z4107 u48 48),Z1586,Z1586⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2487 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z3456,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1220,(R Z4010 u48 48),Z1220,Z1220⟩,⟨Z1726,(R (R Z4150 u48 48) u124 124),Z1726,Z1726⟩⟩,⟨⟨Z287,(R u120 Z2680 120),Z287,Z287⟩,⟨Z802,Z3830,Z802,Z802⟩,⟨Z1426,(R Z4041 u106 106),Z1426,Z1426⟩,(R u101 (R u71 Z1999 71) 101)⟩,⟨⟨Z453,(R u120 Z2841 120),Z453,Z453⟩,⟨Z964,Z3938,Z964,Z964⟩,⟨Z1534,Z4074,Z1534,Z1534⟩,Z2223⟩,⟨⟨Z597,(R u59 (R u57 Z3013 57) 59),Z597,Z597⟩,⟨Z1123,Z3972,Z1123,Z1123⟩,⟨Z1591,(R Z4115 u106 106),Z1591,Z1591⟩,(R u126 Z2369 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2594,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,Z3566,Z758,Z758⟩,⟨(R u120 Z1227 120),(R Z4024 u90 90),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1799,(R Z4157 u114 114),Z1799,Z1799⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2700,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z859 u89 89) u113 113),Z3896,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R Z1469 u25 25) u61 61),Z4045,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,Z2052⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R u120 Z2906 120) u128 128),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z994 u28 28),Z3945,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u126 Z1546 126),(R Z4086 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2239⟩,⟨⟨Z628,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z628,Z628⟩,⟨(R u7 Z1132 7),(R Z3981 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1597,(R Z4132 u106 106),Z1597,Z1597⟩,Z2409⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2644 u113 113) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z788,Z3589,Z788,Z788⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z4029 u90 90),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z1865⟩,⟨⟨(R u71 Z366 71),(R u120 Z2783 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z891,Z3910,Z891,Z891⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z4058 u48 48),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u120 Z2057 120)⟩,⟨⟨Z535,(R (R u120 Z2911 120) u128 128),Z535,Z535⟩,⟨Z1021,Z3952,Z1021,Z1021⟩,⟨Z1581,(R Z4097 u124 124),Z1581,Z1581⟩,Z2267⟩,⟨⟨Z675,(R (R (R Z3260 u123 123) u125 125) u128 128),Z675,Z675⟩,⟨(R u71 Z1172 71),Z3991,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1627 u28 28),(R Z4139 u106 106),(R Z1627 u28 28),(R Z1627 u28 28)⟩,Z2420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2484 u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z739 71),Z3339,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1213,(R Z3999 u90 90),Z1213,Z1213⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4146,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z184,Z2663,Z184,Z184⟩,⟨Z798,Z3715,Z798,Z798⟩,⟨(R (R Z1391 u89 89) u123 123),Z4037,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R u101 Z1933 101)⟩,⟨⟨(R u65 Z418 65),(R u120 Z2833 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z948,(R Z3928 u114 114),Z948,Z948⟩,⟨Z1506,Z4069,Z1506,Z1506⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R Z569 u28 28),(R u59 (R u57 Z3010 57) 59),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1076,Z3959,Z1076,Z1076⟩,⟨Z1588,Z4109,Z1588,Z1588⟩,(R u126 Z2358 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2562 u49 49) u58 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z746 71),Z3512,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1222,(R Z4014 u124 124),Z1222,Z1222⟩,⟨Z1729,(R Z4152 u48 48),Z1729,Z1729⟩⟩,⟨⟨Z290,Z2683,Z290,Z290⟩,⟨Z803,Z3868,Z803,Z803⟩,⟨Z1428,Z4042,Z1428,Z1428⟩,(R u101 (R u71 Z2000 71) 101)⟩,⟨⟨Z456,Z2843,Z456,Z456⟩,⟨Z970,Z3940,Z970,Z970⟩,⟨(R u126 Z1535 126),(R Z4076 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2227⟩,⟨⟨Z598,(R u59 (R u57 Z3014 57) 59),Z598,Z598⟩,⟨Z1126,Z3975,Z1126,Z1126⟩,⟨Z1592,(R Z4126 u124 124),Z1592,Z1592⟩,Z2370⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2641 u113 113) u123 123),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z759,Z3568,Z759,Z759⟩,⟨(R u120 Z1228 120),(R (R Z4025 u90 90) u106 106),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1813,(R Z4159 u124 124),Z1813,Z1813⟩⟩,⟨⟨Z334,(R (R Z2748 u113 113) u125 125),Z334,Z334⟩,⟨Z864,Z3900,Z864,Z864⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z4047 u124 124),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R u120 Z2054 120)⟩,⟨⟨Z493,(R (R u120 Z2907 120) u128 128),Z493,Z493⟩,⟨Z1014,Z3947,Z1014,Z1014⟩,⟨(R Z1547 u90 90),Z4088,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2254⟩,⟨⟨Z631,Z3257,Z631,Z631⟩,⟨(R u71 Z1163 71),Z3982,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1598,(R (R Z4133 u48 48) u106 106),Z1598,Z1598⟩,Z2411⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2646 u113 113) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z791,Z3616,Z791,Z791⟩,⟨(R (R Z1313 u25 25) u58 58),(R (R Z4031 u90 90) u124 124),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,Z1866⟩,⟨⟨(R u71 Z368 71),(R u126 Z2788 126),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z902,Z3916,Z902,Z902⟩,⟨(R (R Z1498 u89 89) u125 125),Z4060,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨Z538,(R u59 (R u57 Z3000 57) 59),Z538,Z538⟩,⟨Z1051,(R Z3953 u48 48),Z1051,Z1051⟩,⟨Z1582,(R Z4098 u124 124),Z1582,Z1582⟩,(R (R Z2273 u106 106) u124 124)⟩,⟨⟨Z700,(R (R Z3262 u123 123) u128 128),Z700,Z700⟩,⟨(R u71 Z1175 71),(R Z3992 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1654 u128 128),(R Z4140 u48 48),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2485 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z740 71),Z3384,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u120 Z1215 120),Z4000,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4147 u48 48) u114 114),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z185,Z2667,Z185,Z185⟩,⟨Z799,Z3780,Z799,Z799⟩,⟨(R (R Z1393 u89 89) u123 123),Z4038,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u65 Z424 65),(R u120 Z2834 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z952,(R Z3933 u124 124),Z952,Z952⟩,⟨Z1511,Z4071,Z1511,Z1511⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z594,(R u59 (R u57 Z3011 57) 59),Z594,Z594⟩,⟨Z1080,Z3963,Z1080,Z1080⟩,⟨Z1589,(R Z4111 u124 124),Z1589,Z1589⟩,Z2359⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2563 u49 49) u58 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z3563,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u120 Z1224 120),Z4016,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1751,(R Z4153 u114 114),Z1751,Z1751⟩⟩,⟨⟨Z293,(R u120 Z2692 120),Z293,Z293⟩,⟨Z804,Z3875,Z804,Z804⟩,⟨Z1437,(R Z4043 u48 48),Z1437,Z1437⟩,Z2048⟩,⟨⟨Z467,Z2847,Z467,Z467⟩,⟨(R Z992 u28 28),Z3943,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u126 Z1536 126),Z4078,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2237⟩,⟨⟨Z602,(R u59 (R u57 Z3015 57) 59),Z602,Z602⟩,⟨Z1127,(R Z3977 u124 124),Z1127,Z1127⟩,⟨Z1594,(R Z4127 u124 124),Z1594,Z1594⟩,(R u126 Z2371 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2642 u113 113) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z770,Z3569,Z770,Z770⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z4026 u90 90),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1814,Z4161,Z1814,Z1814⟩⟩,⟨⟨(R u71 Z363 71),Z2753,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z879,(R Z3904 u90 90),Z879,Z879⟩,⟨Z1475,Z4049,Z1475,Z1475⟩,Z2055⟩,⟨⟨Z525,(R (R u120 Z2909 120) u128 128),Z525,Z525⟩,⟨Z1017,Z3948,Z1017,Z1017⟩,⟨Z1553,(R Z4090 u48 48),Z1553,Z1553⟩,Z2256⟩,⟨⟨Z635,(R (R (R Z3258 u123 123) u125 125) u128 128),Z635,Z635⟩,⟨(R u71 Z1167 71),Z3986,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1600,(R Z4135 u106 106),Z1600,Z1600⟩,Z2414⟩⟩,⟨⟨⟨Z141,Z2647,Z141,Z141⟩,⟨Z794,Z3663,Z794,Z794⟩,⟨(R Z1388 u89 89),(R Z4033 u90 90),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z1869⟩,⟨⟨(R u71 Z369 71),(R u126 (R u120 Z2793 120) 126),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z3922 u106 106),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1500,(R Z4062 u124 124),Z1500,Z1500⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z540,(R u59 (R u57 Z3001 57) 59),Z540,Z540⟩,⟨Z1054,(R Z3954 u114 114),Z1054,Z1054⟩,⟨Z1584,Z4102,Z1584,Z1584⟩,(R u101 Z2317 101)⟩,⟨⟨Z701,Z3333,Z701,Z701⟩,⟨Z1182,Z3994,Z1182,Z1182⟩,⟨(R Z1655 u128 128),(R Z4141 u114 114),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2486 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z3433,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u120 Z1217 120),Z4009,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1712,(R Z4148 u48 48),Z1712,Z1712⟩⟩,⟨⟨Z188,(R u120 Z2679 120),Z188,Z188⟩,⟨Z801,Z3783,Z801,Z801⟩,⟨Z1425,Z4040,Z1425,Z1425⟩,(R u101 (R u71 Z1997 71) 101)⟩,⟨⟨Z440,(R u120 Z2837 120),Z440,Z440⟩,⟨Z958,(R Z3934 u124 124),Z958,Z958⟩,⟨Z1512,(R Z4072 u48 48),Z1512,Z1512⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z595,(R u59 (R u57 Z3012 57) 59),Z595,Z595⟩,⟨Z1121,Z3964,Z1121,Z1121⟩,⟨Z1590,Z4113,Z1590,Z1590⟩,(R u126 Z2365 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2565 u49 49) u58 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z751 71),Z3564,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1225,(R Z4021 u90 90),Z1225,Z1225⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z4155 u114 114) u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z2697 u114 114) u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z849 65),Z3881,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z4044 u114 114),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u120 Z2051 120)⟩,⟨⟨Z477,Z2850,Z477,Z477⟩,⟨Z993,Z3944,Z993,Z993⟩,⟨(R u126 Z1541 126),Z4080,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2238⟩,⟨⟨Z609,(R u126 (R u122 Z3201 122) 126),Z609,Z609⟩,⟨Z1128,Z3979,Z1128,Z1128⟩,⟨Z1595,Z4131,Z1595,Z1595⟩,(R u126 Z2375 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2643 u113 113),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z787,Z3570,Z787,Z787⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z4027 u48 48) u90 90),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1817,(R Z4166 u124 124),Z1817,Z1817⟩⟩,⟨⟨(R u71 Z365 71),(R u126 (R u120 Z2781 120) 126),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z882,Z3906,Z882,Z882⟩,⟨(R (R Z1495 u89 89) u125 125),Z4057,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u120 Z2056 120)⟩,⟨⟨Z529,(R (R u120 Z2910 120) u128 128),Z529,Z529⟩,⟨Z1019,(R Z3951 u106 106),Z1019,Z1019⟩,⟨Z1580,(R Z4092 u114 114),Z1580,Z1580⟩,Z2258⟩,⟨⟨(R Z651 u69 69),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u71 Z1169 71),Z3989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1604,(R (R Z4137 u106 106) u124 124),Z1604,Z1604⟩,Z2418⟩⟩,⟨⟨⟨Z178,Z2651,Z178,Z178⟩,⟨Z795,Z3712,Z795,Z795⟩,⟨(R (R Z1389 u89 89) u123 123),Z4034,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨(R u71 Z370 71),(R u120 Z2795 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z917,Z3924,Z917,Z917⟩,⟨Z1501,Z4064,Z1501,Z1501⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨Z541,(R u59 (R u57 Z3002 57) 59),Z541,Z541⟩,⟨Z1058,Z3955,Z1058,Z1058⟩,⟨Z1585,Z4106,Z1585,Z1585⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z702,Z3335,Z702,Z702⟩,⟨Z1210,(R Z3996 u124 124),Z1210,Z1210⟩,⟨(R Z1657 u128 128),Z4142,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2479⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1851985 ok1851985)
