import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 57349) (lf 57349)) (node (lf 56628003282983) (lf 125356540198966) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288241712) (lf 62129454243881)) (node (node (lf 1433735) (lf 3277151) (lf 1433735) (lf 1433735)) (node (lf 59926672416781) (lf 15436734566) (lf 59926672416781) (lf 59926672416781)) (lf 5436448781) (lf 132507057823917)) (node (node (lf 84628054252200188107210760) (lf 11543085063) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363464596172608667668) (lf 53332287348809) (lf 8658034793)) (node (node (lf 53328528777241) (lf 126454307012636) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 69825364451415) (lf 3416479))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 136905372803303)) (node (node (lf 11879456905) (lf 3457383) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 17046683732) (lf 7449485359) (lf 7449485359)) (lf 909391) (lf 69826438324327)) (node (node (lf 50029859659795) (lf 14362402902) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 103972048137830297584074776) (lf 16980345020)) (node (node (lf 123705863938193) (lf 123156577386536) (lf 123705863938193) (lf 123705863938193)) (lf 106115557073053) (lf 106389051217826615441096736) (lf 3293455))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824421) (lf 139650862661696) (lf 97318121824421) (lf 97318121824421)) (lf 1035941177416278150) (lf 8855486620552901755048)) (node (node (lf 46730922074117) (lf 3457393) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737416622121) (lf 136354743648356) (lf 35737416622121) (lf 35737416622121)) (lf 132506252353737) (lf 70926084202577)) (node (node (lf 121506840682645) (lf 94568200896536) (lf 121506840682645) (lf 121506840682645)) (lf 66524816023605) (lf 6241869851) (lf 140203706269886)) (node (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 1925351) (lf 3522841))) (node (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831894059) (lf 123158724870216) (lf 58827831894059) (lf 58827831894059)) (lf 630851) (lf 62129722662989)) (node (node (lf 84023517438318590189256710) (lf 3506557) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607919) (lf 1540282755513507862) (lf 1085498367919587504)) (node (node (lf 14966595743) (lf 138548666662936) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 68725718556701) (lf 70926620958785)) (node (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 1612349146718330918) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228420168508112928) (lf 66528037642341)) (node (node (lf 927837191354318982) (lf 3408225) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307602444) (lf 16644694136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14027432133) (lf 139104127590605)) (node (node (lf 119307817394327) (lf 12214255623) (lf 119307817394327) (lf 119307817394327)) (lf 12148048020) (lf 48934106505241) (lf 16712007896)) (node (node (lf 35736342700049) (lf 139648446742556) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187765) (lf 123710025195735) (lf 3547567))) (node (node (node (lf 581639) (lf 3277119) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 12885450816) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 136904835915945)) (node (node (lf 14027202705) (lf 3211625) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 120409073885339) (lf 15301927012) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 136903762043081) (lf 2089087)) (node (node (lf 123708011454609) (lf 136350717116456) (lf 123708011454609) (lf 123708011454609)) (lf 139100905971885) (lf 123710025212121) (lf 3490065))) (node (node (node (lf 79791760605864921497911300) (lf 3375433) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 14362001475) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 44535120437257) (lf 7449960491)) (node (node (lf 10470228117) (lf 3178869) (lf 10470228117) (lf 10470228117)) (node (lf 62125695672361) (lf 136354877866086) (lf 62125695672361) (lf 62125695672361)) (lf 8855446076609906966728) (lf 111225898279995991999184976)) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 66524816023593) (lf 14832853147) (lf 70927023841345)) (node (node (lf 1368227) (lf 136350985551916) (lf 1368227) (lf 1368227)) (lf 69823216705591) (lf 1876069) (lf 3277083))) (node (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994736881380318601250) (lf 136352864600136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 876635) (lf 68726792429613)) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607917) (lf 122610110881943) (lf 1024121)) (node (node (lf 12819095703) (lf 98966515908636) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 139103053766813) (lf 3162371)) (node (node (lf 125905692565667) (lf 136351522422836) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 15638257831) (lf 3424553)))) (node (node (node (node (lf 1327238) (lf 3359031) (lf 1327238) (lf 1327238)) (node (lf 88859811120685952352403462) (lf 109963645616186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115624304800) (lf 57731139051561)) (node (node (lf 5435957261) (lf 3514795) (lf 5435957261) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 17047347326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 7969714099905612644488) (lf 12886007872) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772698647) (lf 53332287332377) (lf 16712007896)) (node (node (lf 106113677910173) (lf 102265856147496) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 140202699612375) (lf 3227913))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 12885590080) (lf 26940786647049) (lf 26940786647049)) (lf 15302492357) (lf 132506789388457)) (node (node (lf 1234000593027235859) (lf 3178861) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (lf 53331750395921) (lf 140203907735727)) (node (node (lf 51131384569883) (lf 16643981319) (lf 51131384569883) (lf 51131384569883)) (lf 35737953558569) (lf 123709622395033) (lf 1720445434923434046)) (node (node (lf 8265006124671624773776) (lf 100067101294636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 1013431976714764496) (lf 3227927))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915941000) (lf 16107044931) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 119311039013063) (lf 15906726059)) (node (node (lf 30238247673875) (lf 3424633) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446953) (lf 138554572243056) (lf 62126769446953) (lf 62126769446953)) (lf 51132995510293) (lf 111225898279995991730552880)) (node (node (lf 2080595991) (lf 13892780056) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 53332555817045) (lf 70927023743073)) (node (node (lf 55528088969251) (lf 102266661453876) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 15906676901) (lf 3440925))) (node (node (node (lf 385041) (lf 3473751) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 1695828) (lf 129205167055019) (lf 129205167055019)) (lf 1925325) (lf 132507057873125)) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (lf 132503030800529) (lf 122060287959190) (lf 1024101)) (node (node (lf 18144022470681) (lf 10469531676) (lf 18144022470681) (lf 18144022470681)) (lf 33539064504349) (lf 1008927827197264028) (lf 3227907)) (node (node (lf 125906229469349) (lf 105565330604086) (lf 125906229469349) (lf 125906229469349)) (lf 7084410014100092207262) (lf 15503777959) (lf 3195179)))) (node (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 117660227125306) (lf 100617059377319) (lf 100617059377319)) (lf 581699) (lf 66527500509225)) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 15435874388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1695823) (lf 62129856929839)) (node (node (lf 1269787) (lf 1695879) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 53332287234073) (lf 14020102025498287898684)) (node (node (lf 123708011454623) (lf 11274936360) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021021) (lf 1843297) (lf 3162383))) (node (node (node (lf 40133315338245) (lf 3547567) (lf 40133315338245) (lf 40133315338245)) (node (lf 89464347790445215167578120) (lf 126456722931776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 98531217785703672605851654) (lf 136905372803273)) (node (node (lf 46731190509587) (lf 3309935) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62128917192721) (lf 9372026984762365821102)) (node (node (lf 85837127663781805736230924) (lf 17046683655) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524279136297) (lf 1008925627905540248) (lf 140203773386943)) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 1013430876934635680) (lf 3408153))) (node (node (node (lf 900812294652502150) (lf 3260747) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 32438613270563) (lf 13422420040) (lf 32438613270563) (lf 32438613270563)) (lf 8560226109437932765320) (lf 62129722712165)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (lf 52232775720983) (lf 132507192074449)) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (lf 1414164371814563866) (lf 53332555767837) (lf 70926889525313)) (node (node (lf 55528357437477) (lf 12080242740) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 61029942616103) (lf 3359011))) (node (node (node (lf 1302673) (lf 3359067) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 15034081376) (lf 1417261) (lf 1417261)) (lf 128657491869900) (lf 130307900350637)) (node (node (lf 84626873552489231146975240) (lf 10469212167) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8855234388183685070992) (lf 53332287348821) (lf 827445)) (node (node (lf 53328528793625) (lf 10469670940) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 69825498701915) (lf 3318163)) (node (node (lf 1368103) (lf 13893025846) (lf 1368103) (lf 1368103)) (lf 9371810785588483047582) (lf 57731273498697) (lf 3391789))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241696) (lf 66527500755017)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (node (lf 90671650296583557193433100) (lf 16107044943) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 5167947789) (lf 139104396091597)) (node (node (lf 84628054252200188107194376) (lf 11543830572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103366241058964) (lf 66526963769431) (lf 8658034777)) (node (node (lf 35736342732817) (lf 131951865233436) (lf 35736342732817) (lf 35736342732817)) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3449251))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 136351925076026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734143692805) (lf 132506789404873)) (node (node (lf 14026940553) (lf 3506535) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (lf 1712335) (lf 61030076833839)) (node (node (lf 10404368998033204142098) (lf 15033171975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752183462) (lf 103972048137830297449857048) (lf 139104060407996)) (node (node (lf 123708011454621) (lf 125355600674856) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3326223))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 13422362691) (lf 128104447402149) (lf 128104447402149)) (lf 1035945575865442438) (lf 1925227)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 138553766936676) (lf 62126769446959) (lf 62126769446959)) (lf 123709085524113) (lf 70926084202545)) (node (node (lf 121506572181645) (lf 98966247473176) (lf 121506572181645) (lf 121506572181645)) (lf 31339638497305) (lf 6376087579) (lf 140203706269886)) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 1892515) (lf 3162395))) (node (node (node (lf 9887797112474236461060) (lf 3342673) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 58827831861283) (lf 125357748158536) (lf 58827831861283) (lf 58827831861283)) (lf 745549) (lf 62129722662957)) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766697) (lf 1540279456911376406) (lf 1085498367919390896)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 68725718491165) (lf 70926084087873)) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 1612345848116068390) (lf 3260711)))) (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421873) (lf 62129454227529)) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (node (lf 130304007577771) (lf 16912449615) (lf 130304007577771) (lf 130304007577771)) (lf 14832771277) (lf 139104127590573)) (node (node (lf 119307280507017) (lf 12214919222) (lf 119307280507017) (lf 119307280507017)) (lf 103366241058964) (lf 66526426882073) (lf 2040040)) (node (node (lf 53328528744465) (lf 94569274638376) (lf 53328528744465) (lf 53328528744465)) (lf 106115557187741) (lf 140202833862875) (lf 3383707))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 128108608430249)) (node (node (lf 7674638256168252833928) (lf 3359083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 102265185861787) (lf 15436144742) (lf 102265185861787) (lf 102265185861787)) (lf 35737953558581) (lf 119311441666201) (lf 70927023726687)) (node (node (lf 7084274890716363292816) (lf 138549740404776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971869) (lf 123710025212113) (lf 3358995))) (node (node (node (lf 92919001391241) (lf 3424585) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560081976655523119240) (lf 15033172035) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527523827993837576) (lf 1630363545496281130)) (node (node (lf 12080873621) (lf 3252619) (lf 12080873621) (lf 12080873621)) (node (lf 35737416605713) (lf 138553901154406) (lf 35737416605713) (lf 35737416605713)) (lf 8265082710607389065360) (lf 111225898279995991999184944)) (node (node (lf 8117414157133615890572) (lf 10201096216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 66524816023577) (lf 14967070875) (lf 70927023808625)) (node (node (lf 1400995) (lf 138550008840236) (lf 1400995) (lf 1400995)) (lf 69823216705583) (lf 59930162274341) (lf 3326235))) (node (node (node (lf 112160656195725) (lf 3539285) (lf 112160656195725) (lf 112160656195725)) (node (lf 102815948431523) (lf 138551887888456) (lf 102815948431523) (lf 102815948431523)) (lf 12175328519692063703106) (lf 59930162339885)) (node (node (lf 819742003801809030) (lf 3441023) (lf 819742003801809030) (lf 819742003801809030)) (lf 132503030833297) (lf 119311441649815) (lf 991333)) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 139103322218701) (lf 3187075)) (node (node (lf 125906229436579) (lf 138550545711156) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 131407277777095) (lf 3457321)))) (node (node (node (node (lf 872488965) (lf 3408183) (lf 872488965) (lf 872488965)) (node (lf 96218610196643) (lf 12482895930) (lf 96218610196643) (lf 96218610196643)) (lf 106115624206496) (lf 66528037642313)) (node (node (lf 2214731785) (lf 3539297) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 14362001492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906611405) (lf 1957999)) (node (node (lf 972865490711134356) (lf 13422362631) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638307581975) (lf 48933972287513) (lf 16712007896)) (node (node (lf 123705863954589) (lf 105564391079976) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021045) (lf 140202699579551) (lf 3178765))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 117660629778496) (lf 57727649128457) (lf 57727649128457)) (lf 1630279) (lf 136904835899593)) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 85835946946058649289785356) (lf 16644104312) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953558553) (lf 136904298930329) (lf 1720445434923302974)) (node (node (lf 8265006124671624741008) (lf 102266124582956) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244535) (lf 1013431976714764448) (lf 3277079))) (node (node (node (lf 756688309946753158) (lf 3162443) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1400875) (lf 16643981379) (lf 1400875) (lf 1400875)) (lf 128107132035271) (lf 1958123)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446929) (lf 139654083887216) (lf 62126769446929) (lf 62126769446929)) (lf 6241820693) (lf 111225898279994892218925104)) (node (node (lf 4228112411) (lf 10201235480) (lf 4228112411) (lf 4228112411)) (lf 34638576050203) (lf 53332555816989) (lf 70927023743041)) (node (node (lf 55528357404707) (lf 105565196386356) (lf 55528357404707) (lf 55528357404707)) (lf 106115691405487) (lf 130307766132901) (lf 3473693))) (node (node (node (lf 647185) (lf 3490135) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 14362001487) (lf 129205167022243) (lf 129205167022243)) (lf 1794255) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 3178881) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607889) (lf 118761685827734) (lf 1024085)) (node (node (lf 35736342749213) (lf 109961632350236) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860085) (lf 1135028616763637916) (lf 3252619)) (node (node (lf 125906229502117) (lf 12214362166) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751548590) (lf 1071984270166769830) (lf 3260715)))) (node (node (node (node (lf 4630618117) (lf 3522871) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 108807751488355205487820872)) (node (node (lf 82209907429036952849055752) (lf 3359079) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8707709976289488437388) (lf 16107044948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 663631) (lf 69826572574823)) (node (node (lf 32437673631771) (lf 688135) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 66526963769369) (lf 139104127525053)) (node (node (lf 88521223381137) (lf 13892911144) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138605) (lf 53332690018385) (lf 3211535))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 22541666164741) (lf 22541666164741)) (node (lf 89464347826474012186542088) (lf 131954281152576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98531217821735768159698950) (lf 136905372803241)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 88521223397525) (lf 17046757502) (lf 88521223397525) (lf 88521223397525)) (lf 66524279136281) (lf 1117012018962432152) (lf 17114710238)) (node (node (lf 2885984291) (lf 13892943916) (lf 2885984291) (lf 2885984291)) (lf 35738356211759) (lf 1892581) (lf 3424537))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 13893173320) (lf 58827831877675) (lf 58827831877675)) (lf 8560262138234951729288) (lf 62129722712109)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849709) (lf 48934106488855) (lf 132507192074417)) (node (node (lf 86441664369572614550798358) (lf 126454038577176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 53332555702301) (lf 70926889394241)) (node (node (lf 55528894308389) (lf 13893009460) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 57731273252903) (lf 3391779))) (node (node (node (lf 1433745) (lf 3178845) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 15301640271) (lf 26941055131661) (lf 26941055131661)) (lf 1679437) (lf 139104127639725)) (node (node (lf 84628054144109948558278664) (lf 10470088732) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8855301943827497320592) (lf 48934106603593) (lf 696373)) (node (node (lf 53330676293663) (lf 117658213859356) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 69825498701911) (lf 3326211)) (node (node (lf 30239321546787) (lf 12214501430) (lf 30239321546787) (lf 30239321546787)) (lf 1581121) (lf 57731273498665) (lf 3440941))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 131953610063926) (lf 30239724199971) (lf 30239724199971)) (lf 96718788228421268288176160) (lf 66527500754985)) (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 16107823216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315628109) (lf 139104396091565)) (node (node (lf 84122774184073) (lf 12080021511) (lf 84122774184073) (lf 84122774184073)) (lf 12617949348) (lf 53332287348761) (lf 8121032793)) (node (node (lf 53328528777233) (lf 136349911810076) (lf 53328528777233) (lf 53328528777233)) (lf 68723570745373) (lf 105785658228184424664121374) (lf 3482023))) (node (node (node (lf 188423) (lf 3195197) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715013) (lf 132506789404841)) (node (node (lf 11879587985) (lf 3539303) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 1695943) (lf 69826438324271)) (node (node (lf 10404369013426501148690) (lf 15033491552) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12752183446) (lf 123709622509769) (lf 139104060407996)) (node (node (lf 106113677861009) (lf 126455112319016) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472861) (lf 106390194929471083827036192) (lf 3408145))) (node (node (node (lf 40134926016521) (lf 3260743) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289447) (lf 1695811) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 7449976939)) (node (node (lf 46731190509573) (lf 3506545) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416605737) (lf 139653278580836) (lf 35737416605737) (lf 35737416605737)) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 8117288054694580748428) (lf 100065759117336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279119897) (lf 1558297154291458074) (lf 70927023841393)) (node (node (lf 1351843) (lf 126455380754476) (lf 1351843) (lf 1351843)) (lf 34638576148527) (lf 1925283) (lf 3195163))) (node (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10994520702001000833058) (lf 126457259802696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 876621) (lf 68727060930605)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 97318390276241) (lf 12617996333166656798742) (lf 1085498367650955440)) (node (node (lf 12819095707) (lf 92369446043676) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 105181121531399715726983244) (lf 116061638510497148122693696)) (node (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 13208364209916567142438) (lf 3375401)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 105565599039546) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421857) (lf 62129454227497)) (node (node (lf 1140957193) (lf 3473761) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 16913129596) (lf 130303739125925) (lf 130303739125925)) (lf 15906513101) (lf 130307497500845)) (node (node (lf 119307817394325) (lf 12483354682) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 53332287332425) (lf 2040024)) (node (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 140202833862871) (lf 3178761))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 12885549120) (lf 57727649128487) (lf 57727649128487)) (lf 125907840344261) (lf 136905372803301)) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 53331750395977) (lf 140203907735787)) (node (node (lf 119857371906203) (lf 16107044871) (lf 119857371906203) (lf 119857371906203)) (lf 31339772813353) (lf 136903762043033) (lf 69826438225983)) (node (node (lf 8264866511433774596240) (lf 139649252048936) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905906333) (lf 123710025179297) (lf 3162391))) (node (node (node (lf 110511187435657) (lf 3457353) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 15301640259) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 99135754527527676485877768) (lf 16040960235)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 139653412798566) (lf 62126769446957) (lf 62126769446957)) (lf 8855378520966094717072) (lf 111225344864161882050265136)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 122060556427418) (lf 70927023808609)) (node (node (lf 1351717) (lf 139649520484396) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3375389))) (node (node (node (lf 112161730035853) (lf 3359063) (lf 112161730035853) (lf 112161730035853)) (node (lf 129204227498147) (lf 139651399532616) (lf 129204227498147) (lf 129204227498147)) (lf 1695949) (lf 68726792233005)) (node (node (lf 963857191877664902) (lf 3473791) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751733905) (lf 122060287959238) (lf 991317)) (node (node (lf 14966841503) (lf 102265050841116) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 139103322218653) (lf 3195139)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 131407277777063) (lf 3506473)))) (node (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707747) (lf 13893058618) (lf 100616656707747) (lf 100616656707747)) (lf 106115489988768) (lf 66528037642281)) (node (node (lf 3288473609) (lf 3375461) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 15033172052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14832738445) (lf 62129856929895)) (node (node (lf 972861642219094152) (lf 13422878792) (lf 972861642219094152) (lf 972861642219094152)) (lf 1396149973103861798) (lf 66526426865689) (lf 2072701)) (node (node (lf 106113677910169) (lf 11274838056) (lf 106113677910169) (lf 106113677910169)) (lf 103916399599773) (lf 8265145767599913156766) (lf 3195149))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 89462576903014139050622984) (lf 123158187999296) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 29138736029715) (lf 3244399) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 131956428636256) (lf 16040452263) (lf 16040452263)) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 85837127537679366701088780) (lf 16912449543) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 66524816023607) (lf 136903761928345) (lf 14093889002892771967038)) (node (node (lf 8265006124671490523280) (lf 105564659515436) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244527) (lf 1013431976714698912) (lf 3326231))) (node (node (node (lf 900803498022609030) (lf 3195211) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32438747504683) (lf 16912449603) (lf 32438747504683) (lf 32438747504683)) (lf 128107668906183) (lf 16040943787)) (node (node (lf 30238650343447) (lf 3506553) (lf 30238650343447) (lf 30238650343447)) (node (lf 91882494582086001678942224) (lf 138555109113976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12544200349672429617172) (lf 132507192107241)) (node (node (lf 6375596059) (lf 117657945423896) (lf 6375596059) (lf 6375596059)) (lf 1414164371881812010) (lf 53332555767885) (lf 70927023611969)) (node (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 1062977070777794724) (lf 3522845))) (node (node (node (lf 9961593105864873607174) (lf 3539287) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 14362992726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1925327) (lf 132507057873069)) (node (node (lf 13745439023113) (lf 10200743943) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 122060220711062) (lf 1024053)) (node (node (lf 53328528793629) (lf 10469629980) (lf 53328528793629) (lf 53328528793629)) (lf 33539064438813) (lf 1826911) (lf 3260675)) (node (node (lf 1026915284316102818) (lf 109963377180726) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9371810785588751548574) (lf 1908841) (lf 3309867)))) (node (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 125356808634426) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 108807751488355205353373736)) (node (node (lf 10805715085) (lf 3408231) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 16643981396) (lf 3288719399) (lf 3288719399)) (lf 647239) (lf 62129856897071)) (node (node (lf 32437539397651) (lf 1106004) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973036613654) (lf 66526426767385) (lf 16980476124)) (node (node (lf 123705863938201) (lf 11274977320) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 53332690018337) (lf 3244303))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 89464347826477860678582280) (lf 136352327729216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023060679) (lf 132506789159081)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 126459138850916) (lf 26941189365801) (lf 26941189365801)) (lf 123709085556937) (lf 1974385)) (node (node (lf 121506572230805) (lf 85772107743256) (lf 121506572230805) (lf 121506572230805)) (lf 35737953542185) (lf 1117015867454455960) (lf 17114710206)) (node (node (lf 2886000675) (lf 11543412780) (lf 2886000675) (lf 2886000675)) (lf 35738356211743) (lf 1925349) (lf 3473689))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (node (lf 32438747488291) (lf 13422461000) (lf 32438747488291) (lf 32438747488291)) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 52232641372183) (lf 132507057856721)) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 68725987057693) (lf 70926621089889)) (node (node (lf 55528088969221) (lf 12080283700) (lf 55528088969221) (lf 55528088969221)) (lf 140200686117047) (lf 61029808136231) (lf 3424547))) (node (node (node (lf 1695889) (lf 3211615) (lf 1695889) (lf 1695889)) (node (lf 59927477723179) (lf 15302516836) (lf 59927477723179) (lf 59927477723179)) (lf 5436448837) (lf 139104396091621)) (node (node (lf 84628054252200188107210772) (lf 11274616839) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855301943827363070096) (lf 66526426882133) (lf 13724936103171109584948)) (node (node (lf 18143888220177) (lf 123155772080156) (lf 18143888220177) (lf 18143888220177)) (lf 35738221912093) (lf 53332690001951) (lf 3350935)) (node (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 66528037642343) (lf 3457325))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228421268019740704) (lf 57731273269289)) (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (node (lf 90673421184014633310388236) (lf 16643981391) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 7315496973) (lf 132507057627309)) (node (node (lf 119307280507029) (lf 12080701492) (lf 119307280507029) (lf 119307280507029)) (lf 12617949332) (lf 66526426882121) (lf 13872528070709319761976)) (node (node (lf 53330676293661) (lf 138548935098396) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 105785658223678075989245982) (lf 3522821))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 139650460008506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412128261) (lf 136904835915977)) (node (node (lf 14027071633) (lf 3178857) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1827023) (lf 69826438291503)) (node (node (lf 102815008792731) (lf 15301640199) (lf 102815008792731) (lf 102815008792731)) (lf 12282282134) (lf 136904298930391) (lf 139104060407996)) (node (node (lf 123708011454617) (lf 131952670539816) (lf 123708011454617) (lf 123708011454617)) (lf 103915996946589) (lf 106390194929469984315408416) (lf 3457297))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 688195) (lf 792726454291169416) (lf 792726454291169416)) (lf 57729796874309) (lf 7315742763)) (node (node (lf 99516339658901) (lf 3539313) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941055115281) (lf 131956831289446) (lf 26941055115281) (lf 26941055115281)) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 8117414157133615939732) (lf 102264782405656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 14967087323) (lf 70927023841377)) (node (node (lf 11476983971) (lf 131952938975276) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 128658297356450) (lf 3244315))) (node (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736874783114616866) (lf 131954818023496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 876611) (lf 62129722466349)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 122610110881991) (lf 1085497268139327664)) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 139103322218715) (lf 116061638501487749844697152)) (node (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 16040927463) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 12482797626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115624304816) (lf 66527500738601)) (node (node (lf 3288473613) (lf 3490145) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 17046683727) (lf 130303739125901) (lf 130303739125901)) (lf 14832738501) (lf 139104127393965)) (node (node (lf 720660063086346376) (lf 12885426183) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638441930775) (lf 66526963769429) (lf 16712007896)) (node (node (lf 53330676293649) (lf 100066832859176) (lf 53330676293649) (lf 53330676293649)) (lf 103916399665325) (lf 140202833862815) (lf 3211529))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 13893107776) (lf 31339370061861) (lf 31339370061861)) (lf 13691846853) (lf 132506789388489)) (node (node (lf 1812127763) (lf 3506539) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 1286173) (lf 16107233392) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 136904298930377) (lf 1720445434923434078)) (node (node (lf 8265006124671624773784) (lf 98967589650476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7084401006900703232156) (lf 123709890961569) (lf 3211543))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957384) (lf 15435874371) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 99135754527527676485861384) (lf 1941739)) (node (node (lf 17044108140563) (lf 3408249) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737416572945) (lf 136355548954736) (lf 35737416572945) (lf 35737416572945)) (lf 8855446076609906966672) (lf 111225898279995991998988336)) (node (node (lf 2214846487) (lf 10201194520) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 1810525) (lf 70927023808577)) (node (node (lf 24741763391523) (lf 100067638165556) (lf 24741763391523) (lf 24741763391523)) (lf 96114251522628260181950494) (lf 15906709733) (lf 3391773))) (node (node (node (lf 253969) (lf 3424599) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 688207) (lf 129205167038635) (lf 129205167038635)) (lf 1794253) (lf 110016824881924623630630988)) (node (node (lf 963870386419851398) (lf 3506559) (lf 963870386419851398) (lf 963870386419851398)) (lf 132504104607913) (lf 999917878962077846) (lf 991285)) (node (node (lf 1318945) (lf 105563585773596) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 139103053652125) (lf 3219847)) (node (node (lf 125905692598437) (lf 102266795671606) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 16040911047) (lf 3522857)))) (node (node (node (node (lf 2483101701) (lf 3473719) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774371) (lf 12482936890) (lf 127004935774371) (lf 127004935774371)) (lf 565315) (lf 62129453998121)) (node (node (lf 5435957257) (lf 3391845) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 15301640276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15906480269) (lf 69826572574827)) (node (node (lf 972865490711134344) (lf 1695751) (lf 972865490711134344) (lf 972865490711134344)) (lf 1396149973103861782) (lf 66526963769417) (lf 8389501021)) (node (node (lf 123705863954585) (lf 109962437656616) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 9371954918371161129118) (lf 3244301))) (node (node (node (lf 22541129293829) (lf 3522881) (lf 22541129293829) (lf 22541129293829)) (node (lf 89464347826477860678582308) (lf 125357211287616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 98530627489893313900199942) (lf 128108474212521)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (lf 62127843385361) (lf 8855513644349823500462)) (node (node (lf 85837127663781805736280084) (lf 16912539772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 1117015867454570696) (lf 1720444884026638398)) (node (node (lf 1335331) (lf 11543273516) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 1013431976446263456) (lf 3375385))) (node (node (node (lf 900812294115631238) (lf 3244363) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 58827026571307) (lf 17046683715) (lf 58827026571307) (lf 58827026571307)) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 47830836387863) (lf 3539321) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526761) (lf 139654620758136) (lf 97318524526761) (lf 97318524526761)) (lf 1761367) (lf 132507192107217)) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (lf 1414164371881811994) (lf 68725987057749) (lf 70926889525345)) (node (node (lf 24741763391493) (lf 109963242962996) (lf 24741763391493) (lf 24741763391493)) (lf 140200686117051) (lf 1892455) (lf 3440927))) (node (node (node (lf 1187975) (lf 3178841) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 15033172047) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1925339) (lf 139104127639781)) (node (node (lf 48929945346057) (lf 10201653272) (lf 48929945346057) (lf 48929945346057)) (lf 8855301943827497320616) (lf 1777753) (lf 827477)) (node (node (lf 35736342749209) (lf 13892812828) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 53332690034775) (lf 3285391)) (node (node (lf 1026919682631049378) (lf 12214460470) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9371810785588751483038) (lf 62129454243941) (lf 3375405)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391803) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (lf 55530505183301) (lf 136904835916005)) (node (node (lf 10805715081) (lf 3424615) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 16912449620) (lf 4228259887) (lf 4228259887)) (lf 778319) (lf 69826572574767)) (node (node (lf 50031738724379) (lf 14362001415) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 103971162662587912732344344) (lf 16980476092)) (node (node (lf 106113677893777) (lf 117659019165736) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472885) (lf 106390194929471084095537232) (lf 3260687))) (node (node (node (lf 40134925950981) (lf 3227973) (lf 40134925950981) (lf 40134925950981)) (node (lf 89464347826477860678565896) (lf 138551351017536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 963883583378350214) (lf 136904835670185)) (node (node (lf 29138736029701) (lf 3441009) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416622125) (lf 131956697071716) (lf 35737416622125) (lf 35737416622125)) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 103914654638229) (lf 92369177608216) (lf 103914654638229) (lf 103914654638229)) (lf 35737953542169) (lf 1794139) (lf 17114579134)) (node (node (lf 1306066984232058915) (lf 117659287601196) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823350956087) (lf 1876131) (lf 3490073))) (node (node (node (lf 24740957888517) (lf 3178833) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827026554915) (lf 117661166649416) (lf 58827026554915) (lf 58827026554915)) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 84022336846697872777953286) (lf 3416479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849705) (lf 1540282755513507910) (lf 1085498367919587536)) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 51132995575837) (lf 70926621089857)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 1612349146718330950) (lf 3506467))) (node (node (node (lf 1302663) (lf 3244383) (lf 1302663) (lf 1302663)) (node (lf 33538393350181) (lf 15435874383) (lf 33538393350181) (lf 33538393350181)) (lf 6241787981) (lf 132507057823949)) (node (node (lf 84628054252196339615170568) (lf 11275395112) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1482805) (lf 48934106603545) (lf 2039929)) (node (node (lf 35736342732825) (lf 125354795368476) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 69825498701855) (lf 3391749)) (node (node (lf 30239724216359) (lf 123157516910646) (lf 30239724216359) (lf 30239724216359)) (lf 96716463925156082222497824) (lf 62129454243913) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fca242c55f0f0220bc1ff851f060220343c187d10ff612122afc7cf0ff2121609c84850511147e28f82890ffa1e143e981390a9e156c2af85630e0625844a489430ecb0e7c390474b8c7a1d2a382c9d7131a279c31e87f68e07297454a8a310a4314c4290466d929a256449f85858c6e2ec2291cbad14b914860d381168a3f19ac33384850a3e04e43e8878310d2135427b84fd0a4113660378071006a00dc1068311012a024c0398017002a004c0038005000600043d687af0f621ecc3b5876f0ee61ddc3e287f110aa21fc45a87e3108a083c5d48469024a2eac12d837511e6229c43b806f00e200d401b820d06220c4c0fc8095012600e40398017002a006400980330a4604e43e687cf0fa21f4c3c587810f061e1444d88e5105e233c43487fd07fe0a2433586670cda136428f84d509ee143c290c5850a42275a2c2cb290b0a18bc4d18633135118be395861d8c7e2b022c2c5850e2626a22c2c72b049e2afc1778a3689b71c3c56044d983f2136c28f84d50dda1362290c61d0fed1366290876709b21cca28fc51f0b0a176c30ec9e30c5e279a2c2c99714c618c4533451f8e0a1fda26dc5d7019a1aac3b2861d0a3e135426d86ed0a41136e26d84d48a3f175c28f85850e0e136e26d85de8b0b1c0c4eb89e313d218cc3fb451f8a3e1c1c2c247038e0a176c5d9461d8bea18745d887f70e0a135427b84fd022e2bfc12681f10e052bfe4c981a713411c0e57f87028fef274c4c689e70e970bbc12747058bb6265c3828a628bb72e9454b452391e6232443b806f00e200d401b820d06220c4c04b8095012600e403980170032004c019854f090a156c2af856305121fdc3fc87fb0f161e043c1886d1136239441788bd119e22641ff85db019a148c2c1851f0e952ede4a6895912be18cc5d845858b0a2eb45d9c997175f298c31a8a68975b2eb454b474b83f21d2c2fa85d90e6e2ebc37e85f7176624fc4ae8b1f12bd2ece5d98b2b176b14d42958aaa97671c4c08b8a3d034e2ada5d7c5f50bae1bac2fe858597622ebc2c24bb192b224fc3828942975f2bfc5d689970e0a275a5d6c9dd174b1cac4ce4aff89522afc51b892913462b143588afe8e9717342ef86fd0d261c1c2c2874b14e22eb45308a6b14c62e945364bad93ba2eb44d5872b15852eb6381872b134226b45d2cba50e751cae31b870583e20932381cab1158a2a94380c58d0e7516163808997145629ac5318a670c621612380c701157226ac51f8ac315a2130431b82ef0dc91c0654b899d14622a6c31b858585de19f437045238b0a148c26c87050e06177c39986d30d55161626f85850e021bf42e685d90bee1d9c39847018e56176438087308e57177c39587068bb701bc0388035006e08341888313012e025401c8073002e006400380010bba176c21b85cd0d9a137426d87370eca1c1c37e446988d2047c1344bab90aa1f14039806f000e000c092825b08d52ea61c18301101a1e0c3e887fb02720a2424285410c8e11aa106c0050006000406f820d0f662e9e45b87e2974b162c38e8b4d8cee2d325d1c61f0e112e8631a8712973f2d242024b9d87662cc25cdcb6d110d2e6659687e482cf059c0964b9780222e560e28304972707040084b9187921cca5c7c31701fa2e3640888e70f6d2e2e34e8695171301d4235879b11b621525c3c323064e05a40764b8588062cbc18b4b838c5a1c225c0c67d0e3d2dfe1d885750e7d2df6316870a96f7187c3854b798b462dde41a888f9122223a46ec8dd16eb237c4444b7396da22ea5b8c1f306092d265a488e4913f234c44f481b8f12206a5b7c559030e168a592cb2506112db647388e496d70d1c2034b6995e20c125b3c89f11a623aa5b2c35d039600425b1c8d311a12d8644d85e096bf058c0754b5d825215325adc78b10da13825acc2c516af05fc2044b5591d62056469881496a713845a8c8eb169f234c4374b4d8d1211e25a5c6570e3d2d26473882c968f1b5c2da4b4187ba1cfa57fc2ef15fe2d1c5a0841295ff0f7457f4b4785de06542094b4580ea01243cc88d90f192d0e42387a380ea1df43d14b41834a022259fc55d0b452bfe1f082ef0112012c57f429781660c1a13bc29b052e070c13b4b3d91be20ba59dc8df11b9028e0f880a296732bc41234b37873e103a59ac12b0a992cce473889a96630cc4162820307fe0c54597c82d165b239c4084b2b96462ca65318915164f16fc00840a38c620bc412880a30dcd2c960f5801096471bdc52e4b21838a171a58fc63b0e152c764688b1b91a620c258cc139026e017c08e811b162f003403a876d11b61e6a3cbc065023a1e5c58ac00d0ee31dcc3b84b1393ae2c4637d8a5c961f1be453148378f1220da586c6fb13ad2c2e3768a5c9613237c4334b078ace15ac23c4b0580f201ec1f84857801a11ac3b888cb10ad2c0e1cf871e960311dc2b94aff849e09440e0822695fb131c17886e48ef700343be877a95f7204418b4af991be202a402c07505aa1e6446c880495ef07b41824af58342064c0444af38d621cf2578c1e300212bbe0e1801095db080c2f04aeb8ad215bc23c4ae981ba15f42704ae7895e2b962ad85a695c7154c2bb85a28a0f141c281851714bd141e551850714c12b86549850315291826500860914092b7e166840095bb0cac19a89e895b7242c48883351265) (ReplayFast.packedGroup 6 0x93c16e8089032a045c27b85350a6214ac30e89e113ba277c2ac875d090a21162d38b7510cd099613285dd94c621dc1268635161629a2132c5db0e5624a42ee866c82630994098803710171bdc4ce47f38c7e1fc6375895e8cdf0b8c0f68246826301c401b813104ca01bc01a820d06220c4c0fc8095012600e400b8015006619bc3f884d90f5b26f452e87f30f5a09323f9c63f0dd62a723f8c1f900661be43f1c9bd14620b8c12387ad83da078437ec907002119be37b82648cdb2bc41264265806e09944d1855f91fe2c9a291c68b0e3d099600a8017012602540378071006a00dc10683130622099426c813103f200e401981ee89b30de426c827d86022be441741ef8a4609f42af81ef03ca159648180108abf270c494854183c2004213ec66f04f9148e5158a6313720b8c0f7824689b30de41ff427d946e09f44e14265806e07e401c803304ca148a1a8c8f7164d09f6171824684cb04c4129806f00e200d401b820d06220c4c08c80950126005400982651316268c4c681f304fa0d442af836506d61bf21a8c54f0ac2150213ec99307360c12132c13104a601bc0388035006e0834188831303f2046404a80930072005400980330aca0992134c6ed12bd0996134813103f203340498037007200d403880150032004c0198005000209f426c8485041e21a43f087830ede1f443f8813906a209922b2c5650abe158433689d714d621dc38bc9b90d9b0ea4182466d88ca19b2337c637049919b612685dd8dda18ba2b2c36506d619bc1b185648abf04e41ff8521967a1f3a26cc26903f2033404b8093006e00e401a807100de005400c8013006609f4242886510ce21a43c587810f06226c44487d102720d941a8852084d304c40378071006a00dc1068311062607e40668095012600e403980150032004c0198007000a000c00080e10f5e1ecc3b787770fe21f8c422826504ce083c21b83510c9209a41ff882d105e1e2c3c0889b0f9e177c09c854f0ac213644c589a3131a15064d583a909b71a2c39244d989b2119443b44d98bea0932232c46513c607bc4d744658e5607b44e1426984d2264c4c589a3131a118e1cd8b7084d309f413487ac84fb15842ac866c84d304e43e687d10f161e0c44d88690bbe13542fa824d10ee093c13489d305c626ba134c4f708ca1cac28784da8263094c0378071006a00dc1068311062607e408c80cd007200cc00280030002136407084630a820d941c1837d06ea04c413e86fd0e2e1dbc3f0820f1016148c0fc8097012a00dc01c807100de005c00c8033000a000c2af85f70b9a225444b878b0f0221b445e86cd0d2a177413487f30eee1f24092854309be1bac27b8a5d0e062a72405c1f9019a025c0498037007200d4038806f002a0064019848510ca219c3c587811136222437b852183f214843d6c94d0b0b16144ac471780e200143f8846917551bf61b189908a431484337c9d710ee0c12290c0cd0cde1194290466f800a000c27c85a10aee137409287c90eee1fcc13486490bbe1bb42fa861d0c8f14d4389461d93d21cac5604565943a1cac4e84541819a07e40378071006a00dc10683130622000400184d901c2118c13c812f012a024c01c808b00e6005c00a8019002600cc00380050c3a0fec1ff882f10621e043c187cf0ff2202c468813905120c042a785410cae191c5d5846b0ede214c42c87e10ed61ddc107887b116223243e48125069e19bc3b386690dee15942cc86eb0dfa254a381c63f0e251bf652e899d11321bf431e863f159d1bf61268117036201fc57887ac8cdf09e438187170cde15943b186fd0a0617f438347038cae153c1fd812f0ac2156433786bd0dda1c0c4a68959127e257c4ab8637114f14bc38747038e06265c4d089a3135214c428f47038e062ebc317c62f0c6e278a381c24d0e0621de4eb81f114c51c0e127824d05f60204381872b0f5b0ebc39389ea8e072bc44f1461d819a07e40378071006a00dc10683130622000400184d901c2118c04a80930072022c0398017002a004c0198007000a1c0c1808ba9101a214c42d87830ed61de43e887fb10f622c43fa8139051211a432386f903f2033437d895304f204bc3d686bd0cca15942cc86ef133a297444c88770c6e187244cc535153921de127811710ee0bec04181b090ef0b740ca87b1923a29c404447ad8dea19ba3b9c4c10b711c1648880108e0703340fc806f00e200d401b820d06260c44000800309b203842318095012600e400b80150032004c01980050e0615045d5876f0fc2083c3b985230ece157e382855f122a265c5158a6705de2ce23b3c6630bee0a243b385cc8ee700dc00080cd03f201bc01a800309b2038401980130032005400b80390126025438185610ab21bdc33647678ff6234c44c474b921a0042336c66d0e96275c290c9d30a4227823a5c465132e28ac5358a63073e07c4182446588ca1cac4d08aff0e95119655884650e9714c408b470382721f443e987830f0a21a43fe8289090a148c33486630e0a157c48a8997145629ac2b1c39f16d1157e4ce8a310e962a6a242c4d509ee13e427e86f7176e12144eb89e913c6147e3198712890b045c57f84650e562caa232ca37034e2ac2231c095012600dc01c803500e201bc00b80150032004c01980050006118c232848506ea049413487c9116e)) (q (ReplayFast.packedGroup 6 0x1fc637b89a2800300dc0008039132e1fc459487ad935218cc3d642658d0a09925bac3a30e411fc601b80010072265c01a893f16521fc259ec6e913552ce61d481e706152cde377898c965323fc3758b2713452c1e0f386cc91e7237c3e747f18c8e26a2248c6fb1319000601c80350002253424886370c7e1fc44ac472787521a14393485b83920042248c03500021c2c26c448f8e3a16f458342d78922123c38e427d83da1b32125c27d0811085e01a8290800300e40008b1105ad000616b86ef000107de33e871c83c31a2c38e40038d5e1cf2000c2d710b60b5c47980010e2624ca000c03305ae000c4798b2707f604bc066808b022e00440fb81b102c2057c0f081310001078617781e1049a085c31784f1088507de01980cd00220b5c00188f3022e2c9c17782ff0116065c044824b042607dc155832100031c3c503800113912c8e37d8a9c963b14842044aff8df2244637d8a9691e71bec44c400186560002334c46d09461294218845685af0b5c33488e58dda2472468caf10611233e21e84f291932c7420448bd964e1bac4f148b58dda2772334c2d70dd60b5c593886685af00e416b876716550b5e01c80330cd20b5c59548b18dee2b02334c02f0062241c48a89330e560b8e29a862e85af0b5c323866885af191c5938ac08483093c5c98250800700cc0098015002e022c01a803901260254001824105231bec4a942419292250c120895f11ee2da41cf86e912c109064a18949129a18fc4a9824112820b8c0f682508483253431f88f7128625244a8812f0522022416b866d03e209044ac81ef12c20e7c20a815f081d19b6064830885af250c4a6863f0cd90a4616e8251049e07c4159895903de2cdc4b040038072000c1488a2a8497078416b821304950a46148866f8dda28c2148c7fb1479000e001812f0072022c0198291122a01ac4eb866f0dde29a2337c0390066022c097891500d6275c33788978c6a2c3a44ac1a70a66045a337c039122a0b8c019854104a101ae171866f03da0e6c0358859838e0042148c00300660a4442c449787ba1cf21c1c21500210a461c1863710f501ae1488293092e01aa43dc6eb10cf1bb454b485b8c6e18fc37c8ac087ab0f5404448598066000c1c187678c6e18fc232c66915810e0e1718251049e07840178010800700e40018a2b007226e404a8093002e00540098469162504c610a83208007033404a808b002e006400980330262119401980130032005c04a81310006274c1c188590c7a18ac31b8a3b14721d9c51b48598066004c00c8017012a04c400189d30c8e1bbc51e48118556202e0af80888eef244459340038066004c00c8017012a04c4001863d0c5618dc31f87770dd61dba3fec0110fab0854193477795822b244f48acf07061d9a001c0330026006400b80950262000c37587768fa7045c0ca82ef01111dde37c8866800700cc06680130032005c04580950262000c3bb876e8ef3032c08747778dde00123b7c6ef13c5000e3e9880b00050bbe25184a508b9000e00186fb11321c4c44c8117032a2a2404482dd00220794128413185de04c22afc7890fa9121646187fc88d3245452e8b69073e29ac0f78b2888cb26bc23286370df2270a232c9af120626ec4da84650dde2722232c53508ca157a098c7fb137a01ce37689c880e30d945b4400791be225a002c907164d000e23289e880030e0c0988095012600d4039807100de005c00a8013000e00140018001090a0c045d4880910aa216442d878b0ede1ddc3bc88110f5e1f243fa80df08d20c541a9812490cf191c4f447d3925229f451b8ac10a6a157e08b819501120b740fbc251049e07040fb42ef8fa6157c177863f0dd619a2406c1e3060919a637b8a9c85df1f4c2af86eb10160bba0f7c3850cd215840f782889017191c49942ef95e20934128830506ca004410b82ef0c8e28f2177c7fb05de2b3c3b38ac88fa71cac0178b268abf2a5c3fd86ed158104c601b81310abe1eb640589a28c5f117422d8489086116163c1888a8223032c08844658a6a147a106c6850e3d07be09c87fd11861f4a098c13100de01c401a8037041a0c4418981f9019a025c04a80930072022c00b80150032004c019858508ca07ba26cc4d912bd176e2dd895a89b31bb44a94465802a005c049809500de01c401a8037041a0c4c18884d903f200e401985db08c9177658e84068bb71bdc3d64465802a005c049809500de01c401a8037041a0c4c18884d903f200e401985dd002a005c049809500de01c401a8037041a0c4c18884d903f200cc232862f0c6e278c37685da88cb00cc0fc8015002e024c04a806f00e200d401b820d06260c4426c846504991fe62dd89e484cb0e8c38f41ef8066004c00c8015002e022c01a8039006e024c04b80cd03f201bc038820d0622025418981310b0a099437c80330026006400a8017011600d401c80370126025c06681f900de01c41068311012a0c4c098858503dd1f8e3d787c591b61f12132c26512822524337894284cb099437b87e28b0b12142c2837d07fe0a0c41787f391be1fe2242c38306020a0c242880c8b0b219c4a689430b0a1fcc336c8f70cd9219e433826490ef1bac4f4486796461bdc3758a9d0ff718fc32347f7925e00423aec9330021121646987fa84cb09944ed890713ae278c4e986370fee) (ReplayFast.packedGroup 6 0xc822a0ca1512190a562a08294990b1ab439e45d58916124c371442f8c9a1cf214dc29b085e1752641c5bb1255320634986e098ff129c25185b698fb1a6c2f24c7b8d3617822b9c46d08e615ca63cc76b10751e7e45b879e89fb143c27e8aa298ef15241af4c758c461abc3724b6191ce2d82639c6ad0cea1b8a638c26f06b931be495801098db1b9437384930c9a11e2635c5bb157d17f62fe861314c909ce139836298d30f6c1ec808898cf00bc01885f298cb16342764c6387da0fbc0444b0188e22c02630c4a909461b9262fc2ed01113176192802d00210906025824098b716ec5594c59843a0c9a62bc5bb154d2436486808898ab03342ba84f08d7716ec2de86ba98a7195413a4c518e8e1cca3b4c8d90ed2003241fc8cb107d1e464658790989f03640c084e110df168c2c2c58510dd313659987e48e2718ec389485d90ba11aa625c38f061531260808bdf0811311e37d8aa0988b1bec4f64c438dda2a82620c4b50899202e19383250566202a61fc88b0b4d30f629a863f00a2116a61dc333076630e61ff8c37965e30ba453c639114d30d606a80d1162d30ce2ba84f49863149c3864c2d8c7618d46168ad2970f08545c34c2f81b20c5a616c65f15892fde21a85e285b30b9c16c80888f8314645fb47bb91a61eea3c4c7890f811d7e166834b0ebd30ae19f8a408f371e6c03a4c298a360d2c1668c1c95f710d42ef478b8f16036457d4c27906220545e74c258c4e1c22611c52f0e19308629a870c8fd7143c60e47858f0a1faa3afc75f1191307e41b8404983b1d840c388c991921c1a60dc25910ad306658d823e8fd3234c3f44c17817a2fda60acb770b4d304e1d98203179e2e6411e4c11847e303e2038b1b96361fa2606c4b3031a113c2038b1b1095302e25985a698130dac0bf8402980f0b441a38047047e040c602c7eb11861ef2601c0e909e53006288818d01f92ffe2ac8bfd8a1a108426a4bfb8a5a1c325fbc18117ed2fe62898bf7808e040a5fac5330e192fce10a832297e3075c11f4bef86d210025f6c0cd119d2fae0fc85e2853701a414d4be983fe0f1418a4be78406178a5f2c70701fa23543dfc8910f7d2f8e1938323019a0ec407e8be187fe2f7e58d87ba97bb145c383451d8a3a1c1a5e7c20306292f0e2fd8203046d2f06101860704752c761df8753080121b6473886c96271524096482987120c121e7c075079e1e7c45b882882c30584052808896171d944b74af78d5a19cc36f49038b7625fa434c8fb164d0b7e16f808890a7170c00847d38d5e1cea3e8c2f305c202223e7c3df0e791ed633987828f5b131404447838d0611e23b5c76b10a611aa3c0c69b0af61cd23bec2d309721b4a095c165025506d634d860115d906be0d78079036900de04a8093080d00d61e48316800300dc0008b290069158e135835c8a63049c1f2835e80731bcc4ce4035806e000401c8997006a24fc4d485350f5a1c3a26cc5910a9911a634d86c885df195c3924217887a13d2109c0c9060d065e42a846a8003000401a8039129a04c426c41338cae1c72098c63f0e1501ae4a986fb128500060358469000223943768a310ac62f32000c06b00722c2c234806b179e0002038c1f1061100561d58306800311a403588e500e204c4066806b00020254049801500262f2429881330f9e1e0441786ed152a1d8410b8405066a0ec419289fa826311a4098836500e223ec1be8af7120504c603588e50066033423482ef022e01ac00080950126022c00a80130efa25e4578801102621d843af8a951536065c31e808904260932098c1330f9e1e044178217080a0cd41d8813113f51df6376806a8ecf0fa41f580888cd3163439f461d8dd227aa234cbbd00d50f56135836285df0bbc31b866887a71ed4235877d10b90c3e1e983d483df15ec399406b8002033404a80930072022c00b80150032004c0198b13178601aa09ac0c7060d01ae0668bc1061e04d448a8a2b00d611a44dc413597821fec4998a9d147a01ac3b3856313922b542b081ef026a2b043e881f10f06094443482dd17ba1f4a187cb2b019a2f043fd8933153a2c7409987d10f0621a45ee811700220c3c30e819702c2057c55b87550e7e2b5a30ec93300220bfc54e8a890112084c37b861c97bb13dc29884d50ab22ada58ec93300e10c3e0668133042e1f3c3c0882f080a0ec41878b1c97630e643904b1380722ec45894b1d8262281a10bcb1d026500060198037019a085c01c8997006a24fc5ee898d000225940638b29135214d408a4bdd806e085c5ec4bdb8ada1c825ecc6fb13392f562b68bc587561c8210bc035178a085c0008bd512792f5e47b8b6897ab23dc4a98b6907562f4e379896097a318fc4534bcb8dda2a525e2c0cd0066085c5e5803900022f145e7c6ed123a2da41d58bcd8dd22a7a5e5c033007203340008217178a2f26376897885af0b5c2184bc787620c925e2cbc11787031c08a8b2b0a6a226449986f316d20eac56a4bc192e61fec4c24bbf874a1c8210bc217177b1bbc45a4bbb86ee0d9c4d94bb987be0f840444b11849e070412842178072085c4eb80391621085e01a8bb1042e250a5d8cbb10c6e18fc56086f913d12ede37d86f5153d2ece1bb837b139517162e284789763191c5d7cb2313d12eb657f89dd17571bdc4f14ba983ca09325d2c6ed1351))) (q (q (ReplayFast.packedGroup 6 0x25a44b78765130d32665068a250eca274264bc80109c532563b289d698db12cc61fc7bb187d240e05e855909aa105c2d3849b12060f146364c9383f6073c11d4c9184060c6246dc8c1141e236c4d88a07131e25144b58c930a263242649c347058a05fc20488310f7602f40818047192327d4509c51f11cf1bdc50048db941e29fc47388db12ce25b44c2893d12ca0b141d985130802284c4b948db94fe236c4c58991127e26a41d98c090a261444419899713421f74384851f0b7217d431c89a30956269c3318bed859a1b4a46dc8db139226cc4a083b31812144c41689b9165a2f3c38486271389236e1628bed128e257c1d98401105a20cc59687dd179e256c46d89570a1a30944a64bed858a05fc289840910621fa446c8a2314221c2428f8627143a287c0ec8bc291b30b140bf840910661f7441887e9105a2db4596851109fe144c1d98b4511b22fb45558ab70b66323e2ba858d0e662b5a5f6c31701ee1c242fa86270c6608fc0ec8abc91b329a45308a650b72237c3848ba30956299c2fa88d914c529fe1988333127d283e647896706d225b2473c8e7141e259c4b6898512ca0b141d98401142720b45968bcf184a2602507ca0f1352147c3f84a0f941e25044a3895f058a0ecc200882d165a2f3c612895a941f02f40bf8a0f13660ecc604882d10622cb43dd8c2f179e03f44df8bed1389283e0bf80bd058a102441887bb01fa033406c87a514462aac5a288cf15911e9605e817f058a102441887bb01fa040c020803b0fd21e941d983bb0626283c5098c29039e1c242fa82368f4b02f40bf82c5081220c43dd80fd0206010401d882d165a1e9453f81fb062929fe5098a0f118630a23d2c17f017a0b1420488310f76040c020803b01fa20b45968b45118629fc0fd81cf04b21e9253fc7090c4e29fc5278c28920702f42ac85a709aa126c20b8c2891cf239c4b3896d130a24f44b28973058a0da41d98047080220b44188b2d0fd22f3c4c088df1306185c11f81d91205239e4738c8f86d60df44d948e791ce262c4c88999132a265c49f83b3181202f40bf882d106220443dd80fd020600f40218c6d036e212a636cc2918c309541aa48e79662239c4af4b31817a05fc48cc919076626cc50882c5008e10245ef81029233100c416882f10622cb43dd80fd020600ec0238041148629644dc8a11118630a447dc1fb039e09643d048e79282251c4a682c5076610044168833106a2cb43ee888f179e256c46d89570ab2237c0c385a70966257246fc6210e11236e2dc8709174612ac2fa862112b2257446cc6630da5230650b89dd153e23044fd48d383b208fa460c9bd11822672465c1fb039e08d2460c97906ea254c0648883118228c41d9817f1662170c54c48c383fe0c52460c39f060d22de4cc8995162d22163d18884915f09ac44148ad924a0042455c9370021228647b80109123242c0084883923a004243cc921002121ce47d8010909f24a4008484d92760042425c8ff0021210e48a80109057246423c40218042004224ec0310021110e2528442887f129421f4441894a110221cc919002100a624e8028886f127421c4419893a10da014c419005110e620c8438886f106421b47cb90561f2a03ac88300e9003645b800c907b232c421419791b6065a3b6c8db0ed920e646d883c904b236c412479591b61e523c3c8d90f0d1f0e46c87c2803f20e400f47ef90721fba3ffc8390ffd1e9646987a4903f234c42547ab91be1eaa3d0c8df0f411dd646f87749007237c40f479991221e62400c89110e51f7e448884e8f53230c3d4479d91861e723eec8c311811f6e46188a08fb3230c42647d791ce1f5a2a2c8e70a890a9e47382a68f4f239c3d340b191ce02c2325c8af0c951f5e455864a8f5722b4325454590f21512153c801054d1ea640182a6837f1f7c0df47a78fb206fa3d2c7dd037d1e863ed81be82b71f5c0ad40b18f5602c204dc7a501351e763d3809a8f331ea404d40758f4201d23c3c79900e91dfe3ce8074803f1e1c00f47758efe007a006c77500192c661ba8b18986b31846364c29804a30d2603c617180d11ae250846a982f143460b4c138662304a5cec37d18512d161b48b9c95c3008c5a248b389fe22ca3bec7630ef91e063a887808e5714a446746ab80a21caa108c0270421037e01280de841f009c10746a989421aaa25dc49b097510ae20b842a8b0f12843544583893e161a21dc49f0b0510a620b84288093008c0244029805210ea21cc029087110de014843681c7009407140e1804a038235dc4a90d750586253816080af00ac02b40538056014a02ac02b00a9133625184cc8997128c26544cf8946133a264c4a3099103b601680ec81df00b407740eb805a03aa112c02f04491ade25486b6844700bc1114227805e089a27ec4fd15c1165e25385968d7312a435c4595894e165202cc02b00b1314e1588c52962704f45894b5f805a2d7a646c3dd082522ce06c84e08f3f1e7c03a476d8eda003242ac2030475208e10186930bc1207641c88229023239c40e40a5814a20423b8c58b0e7d1a362c684c10a4a16c216dc2eb05b6022233cc68d0cf211e21fac123001a1dc43e343f387ea020c1f9446b88d61aa442a88db1165322e5b688cc991315d42764c878a8e1cfa3bcc02d00561de244dc8e71136177a486c02d005e) (ReplayFast.packedGroup 6 0x52e02382d10c2e3032056c4f7074e0ecc4b08a8b126a2a7c4098819102a200c3df880111d602b455c85270a5e2ab453580d91166011c27180ff0aea040421a80b30b6a05dc0c48acb028e052c08c806700d2133435e82a30fa62b62151c73106b20a8c32480751172161a056cb2d105a206440087bf025e0ecc4b08a8b14aa24d454f818d080e0b3c16082d1015a32c406c88b3180215f405b80c10efe230458a4cb1911e1efc27b8a8b14aa24d4556852914d6011c5fc8101016e03044608cb8815b205447588190f7e205c3c28813100613dc5458a55126a1ccc398857b0afe15e455680750f3e14a445c87c914d602b40238bf906b2040406086491852161c0dd8bc0995f22ac0f38304994f329c08148c1836e22aa06ec0dd118232b61d6872099532c1c44140ad824602b406880fc994f1ef43ec844a98db12bc5c448c191820372268c81f111e13423d2c7a512311b762fa86570b7216cc25586dd0da62b4c2c68aa881bb03746368bc513a131b663683b30e1a29fc39083ab135e27745f4882d106220d459687bb103e223c6178bcf13be2794294852713ae27840c684d113ce327e310870a993b06342684c9b839a0c12636cbc51285134628880470c2e12cc5fc844f09a2169a5f7cb2d179d2fa61628bee81bb0c3406e4b31830215642888c6d182d243e5e78b99046d240e1e48337195200d2460ca7f166228b448788c11206261c51280bd06d605fc1d98403105a20c459687bb185e2fe4556852914d5240e5f48902992b2c1c3a54c558a5225ca5f4cbe90eea25a25f4c3b3017a05fc604882d10622cb43dd8c2f17f21c841d489d70a52277a598c70d145b2b544f48a29960e1d72487c9610eea250a481c77513a1236e62a85a29183277454f877587521c8206ec8c111b603744c68991131e25944d589a90eea1d944c94775927e02f427b8a7f076605fc604882d105e20c441a8b2d16121eec4478c2f0206267c2948527132e26842ac85a70892135206ec8db118203744e489cb135e25044d88cb3066e259c05e89b309ee283c1d98b31181214bc2948831138226fc3dd80d91801037646d88c101ba273c5038a09128a27bc4b58cb508470dd405e89f7121227cc27b8347058a05fc204882d105e20c441a881111e62c243dd888f020603f401d8047008227d4297852913fe27f42ac80d301ae169c2d1813909aa15d42bd84810dee282c215873f10760ec43c3876904ba0d5206ec8db1182240c4b08947128624f44af8cb114fe0ecc1ba82c5080220b45968bcf12b6230c41a888f105e23cc436894f11ea252c27b80dd0a5e14a44ab89550ab2061c57485a70b460c5c18a85750af6036c0fd89630e761abc4ae84b90efe2c640628b1481bb0ecc1ba82c5080220b45968bcf1022230c41a888f105e1fcc5b6894f11ea252c27b894d121e255c2938955062e0c5406e80db03f61c742118b150efe060c5144423818a017c211803f03ae1dd2514c657008a01743cc8289096e07644ae867d12b1243e4ad83b306ea252c2ac81870b4e168c25684b30aea257448787d312c5243e1aa87310af2096c2354903918223ec0548c9e888f07fc65340a9993202a41ba8c9a8153111c64c833709ee261c49a8a55151602f4054852f0a522ae455685590302036407e87b70f7232bc59688f3078a32b418c444799320cdc27b8447015214bc2948903121e036405e8cbb0ab2060462780fd0aea15ec3db8b2d0e4230bc1cf83b10e7e27b2487c0d9017a0cdc4878a29145a28d42ac8181189e03f42ba857b195e2904585c3b10e7d111e5858968815302f419b84f7088e29ac49a8a55151628fc023870b0bea2fa455c8527155a036464e80ff15b21edc596886d185e0c6445983b1040615d43a08413159616d436c86b501520be25f4c047017a0cdc2ac81810f821edc3dc87bd165a23cc3c28139192601745f44447817a13dc2238cbf066e325406c8c9d01fe1edc3908b2d10da0e7c61788b316fe27b265fc0d9066e28ac0238c9d01fe290465ec7b7165a21b46178b7f1165111e27b89030a4e32ec65e8447192b011c64a44478302156405e833702061edc3dc87bd0f762cb44798b090f0a222c09c84d50b46169c02e8417093e1d944eb8905088d32f60c08559017a0cdc4878a29145a28ac02387c10f6e1ee43de87bb165a23cc5848785111604e426a85a700ba111e2238c9317d32fa458c4cbb946a1d944f0490394661d944ef48fb866e13dc50782c511f6294c5438a23130a0ecc05e817f080220b441887bb020632ac07e48fb858a283c27b8cbb0a5e14a447d896d12fa25ec0c68c3a91f70b1419b80bd02fe1024416882f106220d44088b090f76223c08180fd0076010406c8a19154623ec4814cbb858a283c19b84f7166225b447c897512e225cc1d98047080220b44188835165a20445b687bb0fd2223c61788c312f6149c4be818d1232040405b80c101aa32dc465c8cb197303546148b15096a21fc2d385a50aa2160a65bc35506ae1ccc12c854307e9236e46d8ca0996b1d944f84cb38eca26d2658c765129132be3db87b9165a23cc18a88c3195b04e40fd805d1631117e432888709aa169c20d84ab08bd32ae020803b165a32a618a88c3194f07ec6144ca58dee2b0a651c6f7146d32863868c9f947a2b543b289e8993b03fc5c680349937)) (q (ReplayFast.packedGroup 6 0xd1c4f7872106ca0ea41d589b112d60b1421140dd80d6326410886951426274c4e880dd135e1c3438582c909ee17d43908365074a25a41e989df181a14bc4eb80470266279430f8bac82671b7465981330d9532ce349869b092e27b2606c5390c662eb21e9c0bd09ee27644ea84d70a4e14a44f083d313ad284e1088721073e328c647870a911b1b7465986d08dbb10d445d88bf10da207c34ec4df181a1132322c69b086a22942ef44878fde1e2466943d38302156402384b30b4e224c446855f0f121f7409b813901f61b4c36880af0236047c24380e30c8a0f4a34accb5139d084664c82d1068e08444f789d10e1a1c2c27b85f50d2a20c43dd87e919a6011c508863319911a561a382d10e420d941d5840902fe25b2108cc99068e0b4450986dd0e420d94670890713be339c416883110662db43f487dd0d2a278434e852f13ae10fc0238617047e08f40dc821113da1c7432b86cb0d261cec2c587e1975a1606344867719c508460fc89d913aa0ee465689e50e621ccc34982a50d2e15d42c085f3042216d430f87e10956278c0cb86610da51a7638485b90bea12ac09986d28d2b339c41987dd105a2db443686dd13be33a44f6871d175a195c27f89d913aa241416886890cee338c29f85bb13ca180436586d30efa1a4c34e8695095e1cec42e85750f4633ae06b84e099d30ee40f74ce786ca0d1c168840108120ec41dc818d13da278439e871d0e7e19342c58ce30d122eaa671c9db08f1338636e872106ca0d1c16886bd07561c3438584f70bea3384416883110662db43dd87e90fba334c0238ce30e3a195c36984ab19ce14bc2da8a6d14b61c5c2c58b4c99cf17d427b834719b614e43198ce5017a2f8c0fc8237039a19b2672c6f712fd338e38585f50e1a13dc1a382d1077232b4671852f14ca2dec38b4cd3847e08f40e681f906120c9c05980cd01fd1c5e1a389730e2e05fc05e8cd299c714e43138aa703de2aca670c40108120ec41dc817f0646262438e873d0bda0ad466fc64d0d6d3376191832702d203b236ec34705a2135c390836519ba337c4188833103e1f74670871d19c6278429386dc99c732744eb880f175933861a382d1077232b44f2864913ae011c289861719ae278429385b9174612ac4f18421089d337e2048401031a0ec41dc89e10cd227b266ec365068e0b441d5870d0a4e14a466d840910621eec66e8a6112fa02f45fc4cdd993a2caa66dc18d02fe25f2509c34705a2273c390836507520eac4d8896b0847108c0bf80bd081220c43dd8a1317f227d266cc9f908f1335e1a382d1031a32742034cd58dee2afa669c23719a307e45f14ccf8a2230042708ccd90da1eda665cb0909a9332637b8a1c998f0acc662c1c10449134625986d1118e22fc462878909a12ce659c86d09987223c4624cc18566089265fc6f71589327641a888f1062207c3dd834719391c5e0e689d714c6076438b4cbb996e280a65cc1ef13f932de2dd88e6996712ac2da85750e5e2d465a884de996315442aa885c995b0ee4655c40119432d240374c998e161bdc4ac8c8f8b9e1c72606c575095616d25dfc4b5095a202259cc8c5111e169a516c305061226d61d580c881531bdc4ac406f8d361cc2035c06f00d62a7c4b08ad50df602a248cc5bb1595161e31c85869187207c45f480f8a52147a054ca3f13d61c34407839b073a02a44e5480f93d62e54455406b80de01ac50b86fb193101ae037806b147a1d945d747f5959216ec560426780ea1e7c3fa87c904ce048c1ac48098af215fc5c447a58082062c0814485808e185c11f43c58b762b22058cb390eb901ae037806b066e1e9417f88c30e421c741b286570df6246c5238a6f14622dd44de83a503aa25e405d83011012203c242891901620b2454d867d175902c61e383c50efe0a24142805f06a6096458a8c29016123ee12c87a691870cdc46087210e3a0d941d183a50cae1bec5238a6f137a25e40ea88fb10262f3c54c88c3136a0b2464f8a9a936b02ec180880f090a0a24142805d00be0964614831692330b1c02e82888dbb1b7438448fb96ea26f41b788d995f20c045df80bb12f1232e4dd8783138d230637d8a308f4b1e94460876513ba26bc39083a501521c32460c7a5146226d44e98721075602a465047a58eea03765ba89d280d725243b2806a80df01bc54e86fb00de288c1d98a8712be2a7456a8a5314fe27a406e89c906d22fa44168831165a2db43dd8c2f179e2aac5648bc511f626140bf80bd11b2246407e87a5087a033455b8c8f09dd1e96288818d07663004655810281bb28b4037c06f01ba2eda148c5270e11037606e86fb142d037653f83b305221bec4de80dd17d10a461d98a7f052232b437d8979181203764168aff165a2f3c5bd8a98815b149c46f406f94fe037454f8961144a27ac05689cb06d201bc4c388fb02fe02f446c87a480df25841d98be9105a2cb46178aad10220da44618835111e20c43f487bb16da0b145458a55126a2a7c09788c109ee14a42938a6b1572011c0c6810102060344060806f119523061d98be9105a2cb45e78acb153e2e8c652462f806616ec317406f996e01bc48140ad8766258454f8a7f015a261c0bf80bd181220b44188b2d0f7630bc5e78bf9155a2b2c53586498c4e161e2948708815b0ecc53f870d015a2f3c56585c31155) (ReplayFast.packedGroup 6 0xdb41b989d29a5f34bc55846a58d4a1cc2699c2cf03121022698c5bf109934be2df88ac9a5b07cc0f5856497e32fe408184d5007610aa5f2ca7b149a249c5c4406b869a2ca40354b9d8a4a16ca5acc04302050f6e20a83db0821235e01d8bf08ee7048c1ab4447862a111c18b475f8076077411f46158c1e181448c8ac2837308fc0dc823c869b01ac1a685dd8dda2a7a1e3c3c7062d14761ee83228a172a3423c434d80d62f9450b834d0c1e185454b81f715350d364a9834d0e42142c54d851d11ae20dc6928365073e0ea41d58a31137a2d644bc451d8e0e147427b851b14ba1dcc54a450b9a4a142c1a6839f07520eac51889bd12f20ee46858b9d02fe17744168a9509ee2db42d985750e65142e5508d2506ca0e7c1d483ab146226f44bc8b9d02fe2a543af84f70a1616cc2c68a929a572a5c694c5bb1531349e0c684029a4b1bbc4ee4d2394e211e23c1cd210f0505f6020817d0205347e342868f1a3d348633e86891a3f2a1423c4783957e29f43c14cfd8d0a33f268ec4c10b69346e4e3867d138534661d8873c9a2f168c68ac5750e752f96376806a82af05e40ab8be49a2701040c481029a2304bc0644d0f86d634360c384029a170ee45f44d098aa2168a683c02500460402682c1cd0615340e24d84a10da1340623f847d09a933fe1d483ab12cd33f63458abe8bbb185416885dd0e0d33ee24d849f0b4933e65e782a288771db443e843a942705dc0ac80fc8a8b15442bc8544879b15fc1e643cb87961a7c398406b80d626ac50989a899ef266c23c4cf591da1f6c2ef4ce7806a2e346004ba781b215ec667420f8766100c4168b2d10222db401a831506aa0d5c34e87330e62034406a82a5037a150c091820f174e1f22659c9a7191f1c2c31687f09427267438586f7191e268a3cbc98b160e212a34ec3b900dd02d61d18a1280d701ac05a8a9f15aa1a743cb8ad0911b18b4652479796fa32921edc3db0fa11a765048a2512c22a7c659870b0e1a17d427b888d147e0d1c1688cef0f2e29ac023848710a221d437b8ac316f62b2c64e8ab90a4e2ab421a869c993b0b441a3818d193a10223cbc4f7147e339c56c852f0c662ae43cb8ac299cf33bc16883470bea0ee46568401159620c431387bb0fd229ac0238cd2911b2a7c4b08cb5111a2b641ee841306461044154839d0dee2b0c5bd822503d619b265ac2bb059232d420a488d8e1a13dc38585f50dee2b0c5bd8ce70c662b2c4c38a6b0d36011c59c8ab90a4e2ab421a888c967306042ac84b3167133ce56185bf11551e5e51f82d119de0d1c0c6840910661f7441887e90f7620bc3f985110d7a24dc546860d19a600cc3cb80b3017a0c241838987039a0e9c11b89cb03f2198c19186d305120fb463184ab00b60bdc055479785a233bc1a3818d081220c43f485110f7618346698041007620d4447882f11e6295449a8be303f208dc0e681d903a20c144e583a7130e156409b8ae70f2e04e2678c52f184933be1b28369060a272c676c1e71155339e1ce8ce1860a33260f588aa996b0e6c4e54cb3953e329e37d89ea8a3f14bc28f40b5816a22fa5bac5a50d8a1cd25b9c6970cb21b2a1e6c3cd0e652be60e2875c91b319f445848bf953a1dd606e88b086df1a6c0378b730d950c062e1875c83c300cc08141458cee1c9206ec5bf0eb902d603580dd142e254c4fd877513ba02d4518870b16ea26f41b781450d2a2a6a0a2c9dd175a2dd44de82c903aa0d0c3198a5d090a23643f340b5942e254c05a83d3153503ce1dc8c08816b27745d6834305a207844de81d506ce02d43848ba30a3e17d454c8a5d195a121455087850fd21c7441988bf0cae100436583b10d261cf205ac34305a207844de81d506ce29bc523891b09ee03cc2428a5d101e14bc5498a95031a1024125882d105e20d405980b5017602fc4088b6d0fe6223c4bc8ce915421c7432b8289050a016c12c8255028a1db408c835707620edc39f879b0aea12e42d240f389ee07541b383430fca1f9c3c2886d15f220cc1808409080203cc0c683b107722a5455085270e7e2a4c2ba84e083c3078457f4c7998f22a6264cc5bb152d31e62dd8afe8eeb254c50b870b0bea1dd44de8c79153618e43168a5d152e011c0ec8c990eca28c264cc775137a0d1c1628369047e1e14419840902fe2f144bc4c79942e254c3ba89bd0e1a13dc38585f514de291c3908365073e0eac1648a3112f20d1c0bf8409105e20c441a87f3000e1eec3f4888f19a600ec0238a5d0c6614a42978a9715262a5433181d915c62b9c14285cd04b631e421440dd8df60372606c289050a018c12d876b0f25284e20a841107b60b62275c4eb064d236e46d80fc8e2f20b45b687348dbb0754125413387820f0c3bf40dd80d6037409984228d2b2df45d6442393ce0f4e0fb8bac842302f42ac83d3182d04ce099870b0e420e7c51d862d194504ce64c834702661c3438584f70bea108c390836507520eac34a852f0dba18b43108211058a270c4dc89bf12ce2714210804702fe02f421a8ca684231b74316821102fe339236ec9c713060b140bf82108d2b14e431c863319a9108e38684f70e160d1c29385290e420d941d483ab19b6084416289c1138e26e44b3862d182e02f42ac89c307a71ee45848bfc842317d41a3840910621eec3f48cd3008e299c31687168267)))) (q (q (q (ReplayFast.packedGroup 6 0x3b270cc057022d25264a48993067e24fa4a4c33d0686252270bce1513260cac4c74e15867a0cb44f84e138eb61d8c56840a18492028412644eb843a13ac6ec497792ee11e2708c37b05a20cf42004d99886a14042bd8d98995b1d4c6564b1d86662c725a6ca8916991ed654487b48c5718ac21e85f29c1f011c28c810286eb0dd41ab4e0d802221e424e802d09e9382e25484a70e7538261ee840e8f9f154c2bc85a28ed31da441d84288d6b1ad43e74e07887a14ac6014e0581ca045a701c2a1053a1782700c56f0d061c92380c6af0e0106460cf819101111eb663a8dff0f5936762a38c871b3a1cea6ffc6af0e7605b439e4093812e024c2d24dfd8a4e31f438486290c7e11020b0c2ed05ba2ee420881610e7d37ee3508b889bf32d245fe4df783fe07ec58b4df58c4e14e26f3c0d90a1210d461a84e29ac335842f14c359bce21c22dcc6211be106d60378b670369014e29784c108ba014c04f80a10b7216dc2a38c349be706340f781010f1223c26f8c6af000617cc2e182b3044537be3998b9b0b452e6606c843509c52d0e3f28b2d0629230e11e8b990635113e05b80c10ed908ee36988c3089d07761dd833710361fbc11d823d03ba07441678b42844f16fc1134ded8c521c3a6f5c69b1ba936461988d909bd32ccc2f24de78fb6178a6f2c57d0aee2e226e6c15d064931a60cf819118d2373261fcc3f0205378e31a870a9bc31cfc6efc4e9064937761e18b889bb71a7c34b8b8898a32db46284469896617fc2344dd98c5217ca6ebc5290e0537560378b670bc911362ff8435089916162c284de98f717dc63d4afb8d362bea6e9c37f080137466c284e49b9f17ec5764dcd85b2103a6e5c4b30b49371e2798dc709d9372634787249b8f05ac0754dc58d36177a6e1c6c50e61370647581ee9b7f20646dec80109c136ee5bb85a496a70c8c19383b1019a2d4c39a40638f0e1e4c0314db9880e35c43674db787820b0c20348258f3620941c34c6d897231b26dac6851b670ea438f46bb858a0ffa156c6e70dbe0ab435d4db18a0a2ff46d7cb5b105936b6314870a9b571cec39e8575076216946d4cb77080d369e25986170da1369633186ca9b47124c3904da18a1a169a5b5c18d16d5367e2a787209b3b0f7c35b4d9b8d261cea6ccc5df1146200426f44698ea211a26cbc19f05da105218cc319171a03fa6cac2c51785364e33d84789b230b441df8c271639363e6b886ca99871564259850d0ec6061c6614d8d965a2ccc6ac4d3583d60c12666c4e1199a03f250ecd35143a1bdc50b4d8b830203f26c4cb6d03dd357e21a8d5e9b0f2f3c59784069b0b20044514d8390620ffa6c0c64d0e3d35fe3088047047e30140804d7d83c61d2a661c5a719861b4a0a5c519029535ee1a382d1090935e658d823c9aef2ccc2f14c19983210226bac37b06da2742065c117022a066c0654d73880a1b4c6b8c7dd106533be677836713d50ad615982b50e7935ae2b188aa9ac730bc6a288b285bf0bc416f4d278e12188431c844097fb1d5469346c38d862ff265ac3bf062d31f62938c64911b07b41c783048d8708a4361812f01e21bdc561861f0c662b2c5358513111a1efc4008d47147e1bec4f58c31155a10d427180cd01b228240648d66911b1bec3f686f7158618cc53580470a26187c565888d15a202f42fa89eb18fa28fc1a3817f05a2301c11e81cd03f2080c504830506ca2f8a63ec9eb11461bdc561863314d6144c30f8acb111a2b4436185f518622ab421a8cb50f6e21b427180cd01b231f45044cb5955a1fb445186f7158618cc535888d15a202f42fa8cb50dee2b0c3198a6b0c3e2b2c5568435111a2b442fa83371412178c2ef81f90d36358c1914d6982d603b263ec325064e0f740fc8c7d15b132d6023851317f203fc0b78cb501b2334c5044b4398520c620a9c1370272054c03287950f352d062f085df04022d0246dc7bf111e236a5a0cb4308311b0e55c8b4114121b0c5fecbfd13551b0e4468ad1017a17d419b86f71586187c3198acb14d6080c59880470f821edc3de8b330f0a08f436185e096832ae44468ad10ab2060428880bd17fa26ac5a08d691ad5359e1848325064e07041ec822497fb18d46524b41911a15640c080bd068e28fc6b38ad10a22011c2598b41110e224c4448b6d0f122c2407d8bfd019a2b0c192861f07620f745658ad91adf1d440374d6d84222b0a6b5cb410966359a6b4c8930f122fe46b3c6f714d618cc5614b4195a216842d385750ec61d4451f8b4115b1359615a86b69ac70f7456c4d618fb6205a069c0d701a62c5a5e1c1d917862fbc3f24d5f8c0e080c1988d5d8bc622946adc81b179d32161f38c849ab30cdc10185e10d26346418a4d578f76222a6aac607086a113425586df0d26177a6a9c3a71aa30c146a7c1e7110535362bd872e9a970cdc6a04d498202040c06680b3064e0c240fc81cd046916e6260852f0b71351e1a380bd02fe2fe2173c39b05cd3516400881896af0b445ab4d43866e0d1c4f84171823605c409b4b8b8da61b2c25c84af171535061e481ef16aa30ba69fc9d70c4e279269ecbcf16aa01ba2a2c11f0a8934ee2dd85bf18dd00a6014844c85cf104420a82e71771056600289e2829f053c0ac85a2878f03541e34d398d5a1cea5cec58d173934de16083c1080134d62df874a86e7) (ReplayFast.packedGroup 6 0x2b12738cbdf01f939061c987209c5f080c7174b17807e2c5a077c079009603bc08b4e2f8c0e379a634ca9108f12d5e4eb884513bd2c8e531884515492c064188406917b203442648bb868e2d5a0d0c6b70882130c2db85b103422c0221fc4f70a3214044af8c0315550d165f9875c816b02d421f83451645225e1808ac8888b111427a4455842a1d72222c45509e110fe05a8907117a27a21f1c06904ed08ee37689e8816b02d411d8bd90476378c57f43a3805a00c4279434397e6213a19dc031087d08ee11d8bac843308641f18322847702d46f1898c816b1c2c05a83431c5d02d61a183470676225c4e989eb088a27945bd89e313b6241c30b8047096614643a888bb04760b244d783a3016a31a44b4818113b908ee2598751047610844ee48bb8cae198c72044458452111435e85d70c8222ec4ee4da7874a35a62b7872291771a6c30b85190ea2369c45d8b6d00de0ec46b48b3912d20e94390871f0ad216026b4c2bb059235a42074da78c2e12cc3648da70cae0b24720c71f1ad30e8c4d7489786761d4444b8d691c821c3427b852913be1c2c3198d3f16a6278a720c3430df2268c71dc6330e1538ce01c89aa9ad3265c1a189d6912f04c44eb88970e150cee6b4833b065e0d14503433b93d20cec4e74d698e1635a431a8bac9ad335a44e78337131935a61978343131d09166f18d69048921162ff869b1b3106060c08559108a389e05e8bfe9bbf21b426f40a19d1a004202ac0a100a913ae275870e9b9b12d40c785a69b3b12d42d24d978bf22fda02ac05504991cbe193816906450e0e0b684f4848b28dc1998a00835b1d1c3974161963e365c0d68e71125e2a14568838302c209141cf8e26870706b46cb8ad11b5a1c347388a3b1c760ccc1c18a049b2f06b46f186f11b032c7c55f41ad85ba06b262fc6f714e1247637b891c85bb1bc416e47a1841209640e985e30f42227216ecde31c9106b635e8e711bc606b44948a7d15860b74122816114020e7c19789e285bb378c0d68ac31b5a1c3435e8e711cee28dc1998383140106b673881ad05ba317c6b4c6f71ad135ce2cc85389ad327ec1998a30991b1cfc39d82b71919317e6d6870d0d7a378c5d6838387063a242938c5f0e76323635b847108ee193438e871f075615c262fc70d0a4e36b43858de309d2164419382150486171c18284710c9e0eac2b8871c8b5b0fbc076438386420fbc0768383064d0c861928d690e7d0b760d6870b0e1a39c40988a6b1c6628fc74582dd064a1cfc2748e5685bb17d41d883e7143a33bc1908aad0a4e2ae454f86c3130e38f418283a713960b3433182dc8643135c72b42dd8ec606342598d72835b1c2c35e8e71048a06b41ef83e105ba24dc5468a0917720cbc4f585ad064116be40688aa8b5b0e746cb42dd9c160b740b080770dee1ec216ec39f05b90bb637b89dc85bb1bdc72041ad8d7a09143868e7102620bb416e840f082616bc1d2873f0b5a06b22d7c2dd081e1c2c7388a09065e27ac1ce8321930e1b0c54f42ed8d7a36b4190870d09ee1c2c2fa8e0b0e7e1cf42ba86930d6e11c423b864d0b5e29ac5658a0918be2ab42c98a9f01121b0c17689870322104a62fc43501b237442ef45af9c161c340b0871d074a16a42b843218102242c49b832f120e1cf41cf8d810d6d09161ee890d07ba3a2439f84a70e1616bc1908191048a104a2d7c70d1d120f7439f84a70b5a163c62f8c8c86430f740d6873f094e0c820d6c07b01060b740d6432187ba1c2c39f85af048b0bb4122808902d60c822d7c3dd0826373439f8dad0e1a125c35b84771bbe1652273c5eb0e75124e273873a82c336b43868b1f02c21c7c3908415081e124c2d78d9c9ce3378c74889589b3b2ee46cb8e711b3a11e2738c4931ce13a4e39e873b02da1652748c6f712a51b0636085de9d1f36142ef48dd8aba061c46e4e339c6627aa746c02d005e0c9a46ec5a711ba1c62745ca09066628fa17dc24901420bea744c21907da0c8a743c1cd06113a1632986b69d072fcc37e4beb96662faa740caa11cff1bcc56c4e7d86460e0e01783829cf72edc4ee4e3f9c7e277273cc6fb152939de4f1833f146d39d61e086a70e6139ce0f188a09ce311dc2b84e6f8de62ab271cce39064539b60f188789cd7375c72b4e6987220c1a733cab31ccb32842024e6386ca0e4c50e8ce907722e7a730c39306bd397e4b583ab1cbb0c140f188909cb7153c2ac8bc512d539660f187f69caf24dc5c388aa9cab38c41914e5383c622b2728caad0de62a4a727c6f3158536f651982cd137d2d4e2bd8dbd0d3607e45a94e4d94620b344de4e4b8de239263798a969c8f28e416689c49c8b28dc16689c2843b08746374e2396221c126dec69b1c4636f444f80cd11d60c941d887809c871bcc4f54e4193f60cbc4ee4e3f867e28c21e8c3d1081d38f60f188aa95e70f7c5794e3b94760cfc4f34c2b985627b271cc21510f138de2bd8e358ab237ba719c33f147d38c610a88aa9c5f1bcc4ee4e2d8de628fa715c6f3141138a61d383029c4f281419789e6835b06b42094c4f8ab2313a712ca090de627ea6dec57b0d36388c6de88a2863b0f2418e4e238bee178270fce1f1c422a542828a929c43144427f8aa29c3f254c4ab84f912a938763aa81ee9c371e7c3b9c7c90ee5288e1c9839f14460ee451e416382c6)) (q (ReplayFast.packedGroup 6 0x29c40a08a5b0a3e3af20a0c1a712a2068c4fc8eed13b629e4397843914ea0504538476585f2105221cc1a703463b820a0c22905ea1af4239808700fa11d423687510af6352c6278a1d12ee0e2441486f3060e3b7c54682f90eca050420a41a7834e308453c41a38e1a068c4a881a70a6a29e459c8a5a83473b44548870d0e16068c53c843915030bd4294862714ea29c454088dd0c6629f221cc46d08e611d477689db087225dc7688a9105ea068c53c87511376296c5988a709d9b121c4494439873a0c140e2843883473b445488eed13b61c34114852f14b6011c0d149bb9de225441a38337145e27e476c8eed13b626ec53c8ef112a20d1c517833713f23b6c52d80470452068e766870b14b630c453a850905ea1af4043807d1502190432284630f120be4779816f03453bce25184a70b6a10541cf839d0ae5068e5388473010e11d423681a312ee02f407d80cd064a0c9c2068d3504493bc64dd8bf514f13b6e4dd8c2314f126ee4dd89f9066e2544610cb391842296a59cca7117f629d439782f5108a3bca4ddceed13b61c2c38685f51de229d4294852d14e2296c4a88347145e3b445488ebd05ea1d44239847508da16ec2318a8113761a6c1648b3912ee0e7476d4ef18e5e1c2c17a8ef914b618cc3138ef114e13be617a8ecf908a3b3a62fcc5f14f93bde1d581349deb38bc779c6f7150216ec53e4ef194fa23745404eef8b762eb2776c6fb14e13b4e1bb86671d813b2e1cb85229d8f35c43684ec396d62a165a48e1c834f14cc0d342f59d8e29f43788a8d1d960bd45178ec714fa1c7c1cf8ec285eb2a247658a85094612a417a863b0dbd0bd61fd8ec714fa3b4c54682f51d85285654883fb010e021450a83f707720c8c20081f91af10bd67658a85010e01f425184a90dc636cc17a4ed39d8e3b4a775c6f115193b1e5448ecb150a128c254862d0dbd36266c4882c95132a243758ec714f93ba6063830a894b129425384ec9a1b0de46864ee787260c1a772c18f0f453b8e101831a9dc3129404284a701d613d21c6c38d0e3d3b7e0f384389dbb0e7c1094ed995223b4625384a91da13b2e76c8ecb1511069e0d38c7e9db734d421c4ed9950a317c5be8a7c9daf16fc1124ed583920892196c32d179d3b4e3788a7c9da30f743a04ecf95023b362e184389d9711cc23a86e90dd61e0c5464ec9876207ba763c5bf08713b160bf8c3a9d871be44ed4ec1858a075414246c98b8a1b225aec56916b917162e28a711d7f378c75ec6f714f90bb637c82ec9d6f1bdc4de4dc19d6e1be45ab4b23957a2c8c55845c58732368c39085690b891cbe25484a70e762a42364c6c913d616fc6e046c9872220320f2c1e50c6a0bea33cc72f043202221eac52f0a4e0cea1cac4b30d9109ae3788a9681872a5c061895883d31bec4f340698cf20e541ea826b00d207a472540f997be03e22d4c5a90e75183e4ce8a970c1e2a7270ace1513a60cc44e74679838a0e541ea826b00d207a414c8d93194a2a7a0f4c1e90cf20a6275dc9e705a2263275cc9a105a22ad275bc6f913c12c3e58789d69d6b0b446dc406987aa01a251dca35147628ac52088451471364e3478d9280d301a42e24ead9342265c4cf8ead13493ace4f3806f13c932e665c89fe9d633ac47598abd0c022afa759c5fb0c1a2b1a758c9a3134e17dc4d24eaf9d5e183430b8a629d5f2afc3088a66849702ec0bf824a9b47368c38f4c41808a3102756c9a7108a26b2372c3c906290f561ca812907a91b86372848d0dc1016602c80aa9d571bec4fd42ad8c5a0ab2754c5470e753a9e0c58041020122e603a88b89d4b105420882f317713a8e0e588909d43070c4484e9f82520d7a734c65106b9398e2b487209bef1c7c70085690ce633626edc79f0f66038a628cbfd18a220b2457c8af06b92f761a48bdc981f15740c3857b0a0237ba420ce8d10a5207e0638e688d6b33bc65642238be6170c24b86b50445142e33f86710a1512de5c683168053185c1688047068e144c2038c0f1062080c0ff81fb0f76207c08181010182113c06c8c29108212dc0144dc38fd2360a6aec2030bf63572469c61111a5356e0808b8d0635303e607823c83bb080c02381dd1ab5370637c8ac296a71d4c6e041a180f6068246ec4f916a519162ff8644841f0ccc107414b868e052a275c75b11b90bf631484ea85ef0bdc03d82fc9a071d446e141a1806206825a9c75116a52e2e6818b8a841f1d4c10744d18c2e1342223c337088d36c63aa8e6296eb1d445ba4c6d8af636c259cc51316712efe24f8bbe989f14446274b8f8942376a24dc49b18d90cbe1978b8e9bcb127c6f24d87804e37da069c02501a5146e1988d8682af146c0ab4ce78666339a0a5c7630295202624f88088303144c0c048dd870223723b4c4170ed135ae1ca8d6a99af1d8c66b4c9d8ec632721a6c22906992e9e1998ba6916f23f445b480b9d1a202a5c3c00f170d2bee2fb8afa973313ec5cc4db78ea636da029c63900a5349e0188d269a670d1c6994d13868e344a674c75519d11a763a9869c99df0db467748cb9a3e232a690c0c71141347e33d8d1e9a3719dc6904cfd99fa346a74ec9bb08f13a6e5448478888700c42214441806211020e3c1c704493a661cf8b809d2f180416882369d2b19ec38f4e918eae1c626c5c0d90a0a362a745cad30c5a) (ReplayFast.packedGroup 6 0xabe5be8afe838f0d7419182af038d3c965de852d175d0ff639983fd0b453c8e2bd81aa81bf1ecc06f4f21888213d278fc57b130206ac4b94f1d930210d44b94c1d858a307278dc6ed15253b061bb8ec0809b00ac0264f198e0e1bb43028a989e2b061c687840306e30dc44e84f139e263c544d78f1786fa25a278acf1506f2259a0a3c569028d3c561bb82c50801177637485dc9e27100420182c5030e259a664c6e90dd60c246648ac29e23170c37e4d9d8dde274a0c2c1851b393c3e37789e09e1b15ec26f496d92f633a44b641338efe04cc16084068c3b1bbc30e4f0b80d2220a4d9c9bf19d226ca784c34106922632783c59709e92ece5d989eb06fe26ba5ddcbbb13a20da44d74d7582f6168a1b9cd7506e627aa782cedb06112e7e1b2875514460ea41c989c9143a0b145cf8ce880af01e40af8057021d3c0e0f5875c9e033bec54a4eff981e2a7a77ecb4b15293bee3798ab89df332a454f4ef584d62a7a779c6f314d53bc63798ca49ddb1bcc4d54edf82123b7a775ca151395326637986f119313b866878b4919d11b7616286dc9dbf066c4054edb83c61d7276cc80d0eb93b4669a80a89d9f28cc1a3899e98af368c23c4bdd98ae2a922e0c5c108f1186630c8bdc898b131463a4829943a20a44e44ecd8b221d0a414c829130917c607484f30be20c9a763c1a5032a022260dc25b18353afe2c8873a9d7b0e5c38f4ea99d1e270222ac455064d3a962de8d929d1f19ec23c4ba9842a2ea2632c5271a4e3192743c5270b1a0a4439d85eb18c9382e70584f90a1a297a705ca930a022972026c04d011137862ca87429b8f15a463446298c5218fc2204dbf947235a62e1870493f31c846d1871f131227e44e64a3f8d1e35a2506c7711d350dce17f8a3f06e60dec5064a3f9b7e28fa1b8c37106f20d9c4b64dbf86ce28926ddca3106ce285a4b7c5690ade33621b8ca0d06e225ba6c9c5690ade3a6a292c5250b6d352e2b58d4a9b1f1ab423c4d4b8d121c72662c5bb0881330e1108cdc8c471abc31186de98ff19f42474c63934a170c4254c5f9d1a2c9a627c5bd1d3530de538873f0e7a164c3588088834306840444c2187ba3782605c2b50449301e5628bb98dee2a825a5c6f715612ce654a856d12f12cc63b18c0a91971af438f87210daa19cc75488ca95eb08344dc4aeb8ad211e256fc2cd152306343b18408951b047c5c445f9951a265c2fc89a4951b18442fd8a64951306346dd8402950310f46444a7d80d22132014c02915d519e6014867880d300a40344a798052364a53ac0291d491eb601487ac832300a40c842e780520b9a16fc02905bd0f6e01483da85b300a416c4479805211e2052c029014929c60148c628ecf00a43b34a5b80522ee216dc02905b5202e014880a8fa300a43e8448f8052123a187c029061d02260148088948b00a457a4a2f805201a40084a15805201a445549f98ad219ec63449db8e42368c38f8bdb0ace25dc33d8966937714442898a60933718a430f89a292a310f46e349178dee2a92391c723157d20a601480690eb91f8e05781230fc6038a3a0c6931b1d1cbe56a8ab90a4e2ab2396c5c11d351c8e37b8a9a8cc333f44e5868115a115ce68f871e89db08ac080447f8b4611fc2d244d187720d9c201402980522a22253ce8f173112962bd8dbe894714b427644999d8e101a014ca711d7e00a223ac2d305861964330880888e70064570441b88361162236c37715bd10e60c782d308110bd65a586ca83eb005c57040298052266a0d5c43509bd069e29684ee83470b44200419d870222ea0a0c657050d021e2bd84e0805300a45444085838a07d203ec28d061500a60a08a2f010e27e439783bf05ea1d4c16889bb005229e40d38a7509522544252870c80530504517808713f21cbc1df82f50ea611b42398475033a25dc52289170932021403e8bf512a206ac0bf8c7f0a5e296c0148a70810f067417a8141145e0b444dd8eed13b6021403e84a3094e1c2c38685f5034625440d5843914f230c429785b5010e296c2b98365008e0e4c705872f0ea6285221cc141145e11b42398475033a25dc77689db13760bd416881a312a205fc38684f70e1617d43b181a7010e0d9420488310f761fa4669804714b618cc62f4087828228bc236847308ea06744bb8eed13b626ec17a82d1034625440bf870d09ee1c2c1148087010a0c1421c80ed14b60c9c3138cc483471c3427b870b0bea11b4239847512ee0bd45fa853514f229c42b88a5b0ec6061c2ac84b31986169c32b8893106e10241b283810e462a320cec70d033a29e40d38a7505ea0504517876305a226ec0d189f90e5e0efc2528951095330dc5b544a5834e29d417a85351d9e296a0d1ceed13b612940638a71060e0eac0d144a59dda276c385819d14f20bd435e84a7094a2a043138633152229f46468eea894b067453c8539034f0bd40a08a2f0ec60b444dd8eed13b6129c2548a71094a13dc294852d14b6254430b804719ae06341d884d10e822a441df872d13f23b346e5419d828228bc4dd8eed13b630c453a81a7033a25444148c2314b520a60b782f50a1210e441483ab0eb22a32414c0470c2e05bc168843906ca04fc7438c1888730c1418381cd0166301a0d3c4a3094e16d42b68a7103471bcc5464141834e25440a08c3114ea29c40d189f91dea))) (q (q (ReplayFast.packedGroup 6 0x3c444f240cb81961fae5e58ab68197032c337437188fe2b8c5c4421f86d60dc2074c6f11581032e06587eb0eaa2e7c54e8a1d01d22aac2bd84f919d223bc4478b6f130a031c59240e981962e7c074821f0eb92e7e5cf805701d213cc074849d043f072419340cb819622d42ee80cb81962a745d7875d072634d445840cb80ae175c02684fd0dda267437789dd1dee3cd47968f36809b03a42798e8d19820c9c1928441043e07041f28089009a032c684c39306091fae3f589b2973f1bb44ce8a93142e18141a488d09367177445acbb515391fae02b8c8b116a1fac4d489e91dee044c18389851556061c5cf47eb8bae015c6848ef702260c1c27e836507521fac4ce8f3312f11fae3aa87eb132225944cf83b9030e38da3f5c7550bae18141a48f19179226cc3f54d0980ae263478489d10c0a234408989de916b3b9c4f48ee71169322e17f8cc705fe2c92089c0e9022a044c04f880a924b2b5437a89e891a31d542818ce919161c1a3fec5791a11079676a832882171a6c44d405780ae042c0f28c4713da2a8418481f1197d0e0e3b18b1f15a5079608387d51099042e1c181e500ae210455988d10a5a2a8c29a8a61086a249427b80cd01ca042c27188710fb61ff469282df156a37062ff8dc49a4b2c4445647fd8c6a18ec5588afb156907961c18057108207946928e8d020e1ff2692c30903e2078c29a852d163e1bdc59145c58de22a7a172c6fb0df907961c185350a5a015c4208e6d005a039408581e5146628ec31d82df1c450796736838300ae21041728e6f019a14d429684f710de079437d8a5d14de246c5238bc712f10b9673680cd070614b402b884109ee0b9454c8aa71e4e15ec2708b4f11d633a450e85c518dd0b96736810b01ca00b41c1853500ae21040f282e514ba211454d863b1a490b962bd80cd0a6a14b427b84e110e21f6c172832303f21c2c2fa86350c762c8c46e85e3086a299a172c4f7019a15ec2708b4f11d61d5476441e58216039429a852d1cea38e4016831f049e0aac16f808905ca37040f288789ceb18d431d8dc090df1d544ef89d713ba25a42bd886e96af2d5c4f34e6d80ae1f547364e6f93ca1bec54c4e6d8dfa394e37d88829c6b0dac1b389689c3b33a421a88ef10023c326fdc8450fed2c8e5918abe9b832a946e08aa88707015c1c18dfb1c6a041c70e4e358706234402b4e1d9ca60c226fdc3831bbb3c3c55b48d18faa22b21c1c3830cdf19bc51e43839a9a015c1c1802d020e23420f1c1e31105115673683088707015c1c184548ab7288c56a438380ae0e0c2a9c0510dda1bac54b86371752220a29bc6f3130d0e0e6a683830a6d0fde3758abc8707015c420852b064e0c9422081f905660e0c61983b10eaa13dc3768a9914de246c5238a5d12f2180c0c386e90e6637bc7988a9f11e223bc476855b0aa60d947948837111e1f6c20283f7030a1784701814d1bf50e0e06383829b3b367451e4d4d964a331e6638a9c978f10d42bd84e5169e23ac43688870eaa061c3e7818508fe35343998e750d4237725a8c57b086a2d445e38e1c9c6710d45a84d2585be2c444414cc79a4a2c963768bae90131d543988e750d4220221c1c0e91d1a0c941938edf0566043c02583830111015e4208f2500ae2aec5668cc7154239fc5508a411dee26240c38b250ec62b4c60fcb7d197d2c9677b898914823ca450e836b154214b4557853514da10d44d6860712761bdc5628b25020e00441928327160e0ec40fc89cd0bc60b1460f88a4998f015c550805716531bb456b40579082015c5948a3d0a5a14d45198a3114761bdc5be8a36965319bc02bc057123f2a5437b8d2e8b0b1bb455b40579e4a210427b8057134a16144d4852d0a6a267c4cb857b086a137c5a788eb19d228747948e328b0b2ca402bc7551e4a210427b80570a5a14d448f8a931e62297454c857b086a331c54f8e350b0a25e271ac57b103e3ce2663cef7075225e44de8187058a36c248fc5350eaa13dc48f8cc70af638d43798acb14d6261c437c435030e15644378f0c9c6b207c50e8ce90de623bc5658a6b10023c8a663c91f0a5a39ba48fc5350eaa13dc77b8f29143a0ee448f857b19d223bc4008f0d1e3a061c71a491f9e5228741dc8ef70a6a14b43aa84f7198e247c5248aa714be25ec0c385591bde3cbc1d489bf058a1014416883516da223c73a87310b4e1a845df4f2f8a5a0c1c18281071e5e21e22c2c1870b0a2cfa79cca1d16a233a202bc057153a21047928057179a2a7477b8f2d09ee3cdc79a49b3919a0b145b689b29e6f220c5838f329e6b3bdc5e44f3386922a644de860518393cc61838305020e220c797c1c1064d3cb64418979160e0df44de405780ae3cae3768bb58de62b5202bcf2510823bdc3768985030e156402b8b9f060a1d740f588b080af3bdc4c28187159224c45298a870eaa13dc5558bb5198e03a45348f29064e0c9450e82b307620fdc1128057036e2c1c05989c9058a1014416882f106a2db4479888f1cea373458c4f2987260c1c18281070141331e1b28307060a041c1938cc70649028619381c101413c967928e7913c12bae3398aea9e4b2ef44208f2513d227b44f2852d0a6a2d5c34a89e699830c9c66083249e4f1bcc5654f259e4a311a6e3c6731b8d3c965de88411e4a1bec54988990a6e2a6452e88451536) (ReplayFast.packedGroup 6 0x7fc116884702f6101a082ca6f12360efc54c82030c0a04141fb8619062a205c59688150fb620b447585e30e6610642bf859d107a101c1678132924b025c2d348dd9362158c44846318406365a29bc2d11b52372a01fc03f009a14dc4ff89a1146a2a544be88dd0a5a14d45518a611cf2278431886f30dee2ae4558892518b518c61df87530c622ad24c9cb07002124961018993124a2d2a4c9c331077e0e4c1d48a1b13822fa459786e4924b24946c8837d16e22702492cb81156923763f5853789ee013429b89f1132628c4337852d0a6a28cc51586f7146e16ec51c8203086a181c61a8f0c90cf1bb451e4537807e13dc02687550a6e263c4ce8965077e15640c384550a5a23744cf4537807e13dc02688670a5a14d449285371c4a0efc3aa89b315263bfc52e49b3830e1d542ac86f311ba2ab229bc53712f1249629a852d0eaa13dc492833113f625ac4fe89f50af617c4443886d1e1a10d465d49258a6a14b427b89b313a60efc2a989fb13fa1bec4e78393124a239a4e9c75513a62c445498a8515d12c460c387550ab21bdc6f7857b154a16ec5538d3d16fa2aa2574c187080e100c16282d106ca26f41068a9a94533c4c1068eba93a7061c3aa89fb1c6e27f24d9c5350a5a25ac4bc897b12e60efc6af89810b7633920bdc17b1dc9219e43389b291bb15ec6f74867807e219c4c281871a9a13f43aa846511ba28a44e448dd877e0b1428d83c490cf13f41df804d06721d5427b86ed0dd62a5c2dd83f689fb01340c2403f807e13f47804631993e357c55944fd9cf23bdc4f0403f809a00fc70b84fd1462274c06380151c5913f6026803f1c2e13f401c898d1dee26aa27ece150662031c4fd80151c5500fe01f899d0de626ac5ec8ef7131900fe27e804d007e28c471684fd009a00fc4608ef713a500fe29a852d0eaa23741df803f0c62031c7288ae9153e07bc478883710cd2ba677983bf1ca21bcc6af8a11959627be2dd8ca48c6339ec022c6fb1c8500fe46e85350a5a3bdc1df84f713de27745238a6f152629746af8a99193e16ec54d8eaf152e0b445a981db0fd220545a7823f15d2011401f863093df0efc33c86fb13ae357c5cf48dd93f62374715492593ea16ec50188451702281246ecef70d4227ea19cc8dd13e20ce451e48dd86620d2450344fd9a9a23740638a9d09fa0c1a46ec0c70dda00545e6486790ce26f41d38d4f06051d363aa874d14790fde54e83f71531234637d89e8919b3a9439048778df62782433c2c51ba5051e094814690a7174c38f48418e42368c38f85690ce633da405ceef15311dbe33d89b08d431bec4e746798df6277a318c315062e036c6c3462983ce1d72307cac90bfb1bb454c4105877e04122a9c3bf077227ba27ec3ab176911565d2899c87ef041478c4185940e1bb44fd410597de2332072c1eb109501360268aa10c1e0134594405794fa289a026c0570e1a19bc072802b10a6015c02680e500a21104601818507ee041455b86eb15610416028804b0056382c082861d0dd62b2459e875d042a19e2082c8790faa041422a43f780562c9a072c84101c90bc63758a9681cb03940268e8d0ede0bc437b855315390bc62a98ac081cb1fac02b804d0882300c746818501ca0bc4591862907ee1bac56443f787ee297446e8a6687ef21143758ace85e316fc2fe40e587ee03941288b1103e23b6c375884e81cb0b7c17880e5101638121fbc63109fa0fdc56444fd8c621874314857b09fa1bac53444fd90ce033407284fd05be1a82433c7d50dee220a350c1f9048e1bdc0f146298dd62aaa30ec8671581180e5d08ca28bfb21e44218dfb18dd141e314870e830b015c0268185087f2e845d641859bba0614492861d030b3674420818484830e64390871f1cd2364a08ac02b022906160c286f910ed06160268e8d048217f402b84411806284421f857b0eaa27a448289d513b227944eb89690a0e180c21a8e33030e36646ef86a10d4e221c399818507860dc221fc4410dde2a1c5298931159229a44c2843f178e03345a84241809a3a3412085fd8bfa1dbe028863717520042120c2410bfb1dbc560424180ae01342208c03048223544688b4907321c8438f8569169a17f468d42418882300c1208b499cde28447058bbd167b29a470e8a1c94232ef455542418732090246acb5713c9234646a8e6f167a2d244228a6911a228425a4cacf144223461a088d0967b0e64390871f0cee00a246acf1b1555090631882191d1a14c404482df0481183e02b870c8be313e45b745dd99ca25e2287c36506d234b418244fd9b2e140421a8dd082270e5c4d7404d80ae1c3402640cb85a232b2026c0cb009a2104559404d809a032c6df404d809a032c44b404d809a032c631404d8226032c02b8baf018e17741a4804d0dda220c54c8b070be22d22026c3490eaa0e4c02686ed0c322f244418a991e5a29745838d351c0e26f430784fd1839013646a888f10821d544c08a99009a143c5b78b378af62a9a089c05717ba2cdc089899f0a062cf4089899f0af61d547738ef7132225941dc81871bde15644ce4b37966e2f76065805719822ebc0898cc90eaa0d2479a86eb143a0ee4687882d16da33a45ee4b498eaa285c54989bd19d22d246854dc587722872692c9d119d2277a660cbaf1dce33225e5c38f13952ebe06586ef173f)) (q (ReplayFast.packedGroup 6 0xfc00080e706ca03bc3898a9b1bda2a6428381ab13ba0eac1d4832b92f239340c38e6483571a6c51883bf0eaa0cac0d589791a1a20b45968b6d196a1cd43c080cd0aea13bc54941ab86ca28c41cc83ad143a393465640ef86ca0efc3aa8a6f148e246c2968535152629742bd80ef13ba0eac1c983a912f228744de818719d236c447888ef05960afc40e888f06aa0d5c12d811b06e103be1df8755065603bc2bd875507320eb450e89bd19d223c44778837100211b454d8c9f03562a62073c04b007e00040738b53057300fc21f800081df2c8c4bc40e78a6a29742968a9316a60384422880a81c32c7c54d404b81c2012c01f860300010386025803f000214b429a8a33163e35a451d404b800200fc0cd804d0eaa0efc025836501ce13dc27c850d0e2637b407081870df609241d480ef15522a9c6de8e6481df375c3878ba114ce29944dc85f506ea298a070c50d09f2091c1d580e081cf012c1b2819b077e1d5401f80010572061c37d80e70e2637b41f980ef147a0ea42bd89bf15522a9c213c2cd1cc903be3aa89df13ce03bc4f243f3877e375c2208c8914790dd6166866306dd039e3aa83bf030e1bec2ac83650a5a14d40738a3d075215ec4df8a5f16822c7c55442b9807e000402582b9174233941d5843e85731d5429685350df60ae41d5839319fe25cc4bd896d11de23b440087dd1e3e16ec64f897f049a260a15cc75512d2277c4eb84370732349447788ed10021f74786843513ca16ec64f89e313ce0936305866309662fb2025c001007e012c27c850d0df6092440688791bae210a124c9df1bae275a123c9731bae25ea070c4f70e2614340708dd71619038627b8e0b08860382025c19b077e000401f804b101a127409a8873147a15d42bd84a310f1012e000803f00961bec073843e81df1e045cd822c81cf04bc296853510de2e7a025c03f0002012c21f40e180a218fc61e845d091203bc267404b8a5a14d437d896907ee3bbc46a4001833600fc3a6800114622a741df83350096145c52e80e116a60eac1c98979142e343c4168b2d0dca07e435582f081c30004663409b8ad216f4691404b807e066c3a6800114622a7419a83bf177a2d4c1d5839312f2285c687882d10622cb45b68b630dca1cc438385d90dd634aa000c86708d61d340cd803f009a0efc592879d15b60cd41818ed9130a0d941c983a9030e0fcc50e89c9009613e42868a6900a23b6c04d8405105a2cb4000409b85760b34128863d159d00060288aab030e24c45298a87077e03c44088b6d06ea0d541e687330e62047412a82590b361a4c76d809b03f20c7407087af0f661db43cf805f00020b2c3cc88350809026e315824d159218f40378ace809715640c38ed906ca0efc76d809b165a012a04dcedb1db20d944988a53150e1f34416840505960afc3ae8309036e02cc58c404b8ab20efc0c38def0af615fc2bc893114a62a1c078881116da0dd41aa8731023a094c12a825904b61a4c02581f9063a03843d787b3032e1db43cf8061084e031400082cb0962332c04d404b8af62aac2bf85790aea24c4529804b080a20d444785a7177e126c5348acf00a218f4126404b85760b34123824905722b3c025805101121894073479d877e1d3401f80f1117e0d941d5839307521bb45438a531262261450e89c9030e2c44687882d10662cb44088b6d0a8a00d41ba8355079a047412a825904b603843d787b3032e1db43cf806109620004165879c917f1bb476c47cf8afe35d2309c4070b4e0a8403a452b831e101c04c85a688d71d340cd803f09ee322c45f8a311236291c54e89dd077e0cd45a9836507560e4c1d48979142e26f40c38b111a1e2a4c4168831106a14ac596881116da2d8c4478a5d0dca0d5439987310e0e1f3c152825b0bb2184c2358bbf15c92d4e406888296a315bc2de8ce296830b3459889f196ee10124e9cb770be122fe37688be86070eac0638edb06051bbe250849f0e6913f63778a9c828f0e640a3419b807e01344f889fb09fa066c4e78b411cbe28742a98b510e2628144e982cd1691274e1b58559030e1d54202882d16da15141e689d319712d4627b852d147a15ec4fe419b809a3aaa077c19b01dd2d2613e89b096830e4c72e47eb830e0df420141b58ce611e2082c3bf036900fe01f81050fd52cf647687db0c0e2fda591cd891a1926ce1ae89b306c528a64b48f1512d2061c7898407072e28a2588c7551dc12ba60e2884a950b1d546508d0e947b15640c387551bdd28d65c787309457143459849d393e624243aa8405105a20d45b6888f00de1cc41e58a030d2e192424d8da113e926ce0b2812c908f1a6c168857b0afe1d542038499105a12cc25c8b331681201e1c9835d1d420c1238bc2d10d361c5c20340e78882039c2774105820a00fe01f870c8cdf1c846d1871f0ad219cc6914619886e26bc302c20d13cd16764e2820d158d140e55f820d138511563138646886f0eac1d689ae80d301a437e43f79c021c8438f85690ce6338a16ac20d140905ee6fb8720820b19bc082845480eb026403a8d03100e0b52082c10502f61192116c57b0be105ee06e810589fa013419c874d0dda05ec08282f082f729bc48d83bf02f62a4a082c4d70b7604120bdc1ef0a0615ec1df88f111de23ac41b881b10022d8c78c86190e0e175c26f8315086e) (ReplayFast.packedGroup 6 0x15fc6f745078eaa27544828b6d146913460c6875517fa101c6db82cd104912c62c08b510e490ff63aa840705a60ff224ec9d70eaa287469283b90a523acc540873282a702f41a387b90f7623cc58488310272135420484031a6e34cc00d8483058a054a138c347017e27840c6851104e22eb2244cb811759051e3aa8146870702fc002c005175909c64f389e10eaa27644828def04e21fe20f5c0bf0002250c4ab81eb12be1224059849d127e2c7c1c1813112ba24f44a681870ab228ac4448b0917fe378c4ac449d800207ac4af8957093a00040f5895f017e250c24480b307e6255c3aa871509620d941d583a9072606bc49e8941069a061c51e82c50e3615ec202870d12aa20bc41a85291612223c4a68bff12b21564156c5a7145612ac156895c8963000405f894303d6257c24480c91da23482244c3f312ae1d54244893f163e0e0c098830712ba24f44a683650752061c2ac850d16822502244c3f312ae1d5447a894b060e0d941d583a9127a25040c38559058a1c342028db109ee20b441a8955147a2db444785290b4e25342598dcd095a25744048c9f12b507ae0f58001017e250c1a4893f091226d45eb44899ce60c220f5c001017e250c0f5895d091212c458f893e896313444ab8371127a156425844d192ae387c286858712990dc61d5837089630fcc4ab875511ea252c38a84b107560e4c24d81af127a28741a6882d106a061c588871b16da223c6f789550e62169c2c386930956253436f8dcd095a1884404895a89632e0405444af87260d740e188a089370d941d48401058a25021c1c3ab07060c1a0f5c001017e250c4ab83f303d6156449e83ab09362e54690449b800202fc4a1895707e607ac2ac893d0756126c05441eb891200044ab81eb093b387c286894d101e02a20f5c0bf091200044ab8755128623d44a5849d016607ac49f8383127a061c51e85790afe15ec4aa8dd7129a2cc4443889311122db441b8b09080e135416984a3883a28d21c1c3ab101a34820f5c49d091200040548001017e250c0f5830506ca0e4c1c18a1c83d700044ab875511ea253c0f981eb1282348449e818706fa28f45a0857b04e225344aa864912b5127600080a9017e122400089570eaa250c24d836507560ea41c9893d128228740c38b1116822554407894c89370c2c0f588a08913000413443f387620ee44a3824b8726398438f87211b4615247348478803f00ec00f42198d121c9205fc0bf1181077e3e2879a83ab1cc41f98732817f02fc5db41b38076040a05fcc8b05fe000437d8953152a38fc0c68755017e2a6c0d98a1d07721344416883516da223c398869315fe18b433e87090dbe13dc25585a70a9e07da0d9ca950eaa06340a4897901760de40ea8397036507560a4897906f202ec3aa818d041a06ce4de86dd163e26720a4c3990cdd02fe37d8a950eaa00044a9818d05fe38fc64580bf02922874268882d16da1a74405414986ca1d540c682ff1c7e0e5c1cc8149137a39344bc83b1077e2b7c12580bb13f620c40ef81d50f762a5c4ce83251742033427b80fc817f1bec54a800112a60bfc71f80bf12f206cc50e83b9150a202a0d9c979152a1d544a9814907620efc4fd88af06be04641ae83790176063417f8e3f137a393456f86dd049620bc4ce81df11e62a5c09b821917e6153c0a28274829325e43aa82ff1c7e34344168b6d0911051e1388716817f1bec0008953017e287454a818d05fe38fc3aa84d1105a2db434e8c7880cf04a40a3814900ce06ca05fc0bf0df63c2a138c601108d02fe37d8a950eaa00044a9818d05fe38fc6458715137a39341bb8adf106a223c24d83b1077e0ee41e183c113f62874298835f06ba04a405f899d0d920864192827502c639a46eb872514ba153c28c8b30817f094c17f8e3f06ee2a5456f882f0fe604bc0c68a6f1236075436e8ec11da60a0c05f865700c61c94045856f0f6209c4691449b80021bec4a982ff1c7e26f41bb8a9515be20b45b6875509132eb40378d2888db1c846d1846c84df19ec137829288db31dc2b8446b8c161834570445d8aaa12bc2d3443f8eaa28d21fec755080e28d42bf8b7487e715fc5c743838196176a17ec69305f90dc6700872115d61c7a1b0c129028e0524033828f0366057c1b0432b8c261cc215cc7550af20ff2026c0c71c510006000804d1d0103be53e89cc809b01340008a0b14822aec07789ed05722a8419589ad117a2c7c1c1836507560ea41c98ad31312273451382cd030e15641d98405106a223c51587fb14d90cae198832b06ca0eac1d483931312273451381870ab20b141d98b4507fe2b3441a8c9f111e2b4c515845514d90cae65f8d3510990ae60008c4315ad06ae18581c31099066e2b1884c81df311c000c001123d039e1668cac80e30d04503403f940628144fe884513e9000601f800101ce2f3454e87fb01ce28c402689fb077e000454f8755007e2f3454e819b13ba2fec5498a5d181e25e406386f100e22a5a073c0011c5a00fc07387fb01ce00045fd8e0b0de61d5407783bf17f62ab453586f703de2b0c47788011e1a10d448c419b80022eda077c04d1c55039e0008f2a80971bb456a4001807e066c000804b14621d541df80e709ee1c4c54d8ded153203bc5a983ab07520d9419540ef81ce13dc15c40e78336012c51883bf0eaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341c41787f30182134c00f85a700c61afc14440378a221d5477380b3014203d414e8267012a14440c68755058a00da07acee7016602845d3830d031a14443aa82cd080e20bc41888330fe61eec3ee810301fa00cc06680f5003e12e404a8043011a153c0a087250cae1df46dc82870bea1a6c129836302ca0fe415982ab049e267c4cb872b134903d605980f481433b9c10e817b01420a764068b1f0fed0286059818d0a221d5413382c5080e20c43dd80fd019a028210ecee7016606342888755059a101c41887bb01fa033410e801f097202542a787250cae36e434d829d101a31bc62c8890853b02844c7421d831a144405988310f7603f40668755106a223c22e87fd1a0e20b45b6829d101a397c6b7821d064d0a7606687550dde063405089f3131e051c21f8cd71406035c4fa872b13f902860508304852720d4447818d0a221d5428b8624806f101c41888350f76223c07e80d5006d03d60c6851110621eec07e80d50eaa20d444780379b3e1892013c18d0eaa14441628407106a223c41887e90f76009c37f80f500823a9c11a8dcd019a036410180370c35099e4d3884112c903d628886a5031a03043aa82c5080e20b44188835165a2db43f4888f0dde03d43fe844708c2119c5288b810dee2f920bdca0502f625aa00cc38300320ec41df83b9143a0d7446e8133860a3a345774095831a1e9416780758f762c0200cc00103d60e0c05f8d9f003100de5278a490e56290a00cc18d0a221d5400c8297004200dc1c3852a804320c441a87bb111e2494081401f85a612e460a8406803300644808b070041006600f8a1d0eaa063403a840717fa14446f7857f0af2127c14b8095110e224c4448b2d16da1e245848731020603f426a82a10032105c3bf87910266098c402890305a9098e20b801905a22e3c20e804882670334182850f064e070404cc6f7109d025604a8097901a09f42b240958a2206343aa85a7003e0a5c50e8075080e37bc2bf849f0132025404b898f100a0a8414e873116aa1b9204bc755031a01d42888def0afe127c3aa818d080e0b043cf87c901e615e4288866f19ce034409180970076040c3db8b2d10222db467c40958eaa063420385111bde127c168898f0656339c47888e901a21e2458480950206006426a40999d1a2e5a04bc59b01321d540c684070cde0aec079857f0af2127c16081330f3e1f240918096813326dc1068a50812f20f42bd857f093e1d543018d871026205c40a88030fb623ac15183591012094c25684190bc617ec2818cfd17021b2414989c6812b1d542d384071bde15fc2bc849f05860b4422e86c50d8e1e8c45b89950656217447482630f5501d62888def0afe20d444782970c49002e3988def0afe15e424f869f08ba1a5c0ea800b04cd007e0c685110eaa025c14b851700ea007c04c8095187d0e1e6ab810280eb2404446820d11fa0b44496401f812e0a5c1a784a3003e20344468564803f063428887550cde007c443889311122cb45b6878916121bbc08184d5082e18f200fc18d0a221d5467d85a70c4a2ff400f898b041a269c1618a2b00ea23c447487891612040c23984d4803f19bc0c685110e2a0b04168879f104e0e1c25d84611a0211f4240886510d6007c2cecb2d088d12ee3d188630a22184c25d810304221ef428187850b762f042ce463d803237bc3988579054218f43bf841d0f22111c02446c9970207cc4e344a3812e3a345b48307052e063428887550dbe221c449888916da20dc3c48b090dde2ff408184d5082e00646f787310af21b241508ae10946201236fc307060a0a5c0c685110eaa33ec3128bfd0d92262c0f987f08d930d3c38a82c10f3e209c68883868c4b14442d387fd105a20bc4188b6d16121eec3124027804a008c0138d5a8d4b063428bc7550a2d19be4c782d585a20b5204bc18d0a221d54203882d105e20c441a8b6d16121eec44787cf0b4e19bc04b82970205186e11f8235040607ec22788a90dee186a337c5110b4e1ff414b86248c7b1bbc51a86028c4b144468386ef0206135468084170c49180e16a84470b37262c10689a685ab0b544d840f583fe08d407a831a84830e0c0f582410696180a120c59b07720ec412085590dda18f450e462b8026018a0a0c35d0e4a094c0a042418c5607ac3aa818d0b360ee41d883830dda287473081191db226a41628241130a02f4290463d84822612290c37d0812148409b462b8b360ee41d883830dda28744e48c711cc21c842a48d931b4615c2309c7a310c6201402384ba8b3707ac1c186ed0c06166c37689850ab207ac05e893114a62a1c0c685110eaa184c1be87eb105a20bc418883516da23cc58487bb111e04e426a81030ffa1f3c2d3848300ba189622481d50a61184e37689c90a461192301c3470bb73b644d445d98e423a546c9432b8eaa1f3c195459b8dda119437688cc8a6312ec430885f032e1a943c3445f858a234a116c6ed126107861b2898d031a1d541168969163e279c05a81e105fb2ddc201422d86ca26340c68755025e0e6421b8a1d163e279c05a82cd15be083c656882d139e27945b6873105fa34920f0c559017a02d40c685110eaa1ff411687cf0b4e117459889df0972275c294863f0a0e1edc0f0845e896327842ba89e7016a12c450e84db135e2eec1668cad0ff112c65ae84b08a2f) (ReplayFast.packedGroup 6 0x2544b482290a2206344ec89d5120a1d541fb89e71d76051c5b589e5105a20c4419827116da1eec3ee854f0aa215540d987250b76195c4f181d10c1a2dcc3be8cb1087e1dec05b80cf01cd025611485110eaa0fec09780bd0ab228a404a8292816b025c4a180b5077e273c1d88e83131902d61dc89d107860f041df8511031a27644ea89050eaa02d41b28399072e25a44d780bd0ab2054c0eb82c5039e14843d280fd015e034c14340b5816a07640ac413f831a02f42ac8520816b0ec41dc89d1135e158c37e4097928602d41a589e8806f1ca41fd80090de60b5409f8263000208b402586ed006e08bc1d58a1d02ca025a01bc13f006e176a013c511031a1d540134231831a1d545fe827f080d08b60e68a2d079500de131813f05aa1bcc39483fb00020e0c025822d07520eac37689c9006e025a116c00905aa04fc13183fb0e5200041c181cd0de6012c18580b31b3e1d542888095031a08b411885170526040c5fe8b6b0f6e1ee43dd82d116da2c2444586ef057213542d385a30dda105c6808531101210843fa426387f61ca4000813f04d107d63aa8511031a007c1498db70f0e1e342038def0af207d4443889311122db43c48b090e62040c13184d483eb06343aa8511003e0a4c6db8a2b08ba0ff4478878903ea040a117c393071e0e444e58037130d050e0a18569005229e41368298827f04fc3798009039a0fec3948001145a26ac6f18ca4827f0b0c117813f05590e1e64d8008827f144416a86f3001207343aa83fb0e520004182830906ca02cc5fe80950526153c1a6813f035d0ab61fd87290002252c379896111ea08bc1618a1d05aa00240e68755060a0c2436683650756126c0598941127a20b441781d9030e15645b6854511e6256409c8b7d00ba01840ea895c845f0b0c16a86f3001207343aa83fb0e5200041a3822f12c20c1436683650756250449e81af03b2061c2ac834d12b236c4202871b12aa20d4386880f111e13dc156894c85871bcc00481cd07f61ca400082c285ab0fec394800100121bcc16a838687f3342450e43cb92c20d2c56a4387877228740e68d0900950e0e1a3834912bd0b561dc8a1d039a0b0e1828393072225844c386c30e150a964b08347163e26aa14dc6810c5a0a6a05ac0b5128508c62888755012a08c41498b6a80131ca41fd86f300110a8e1c885ae85430e9c657429d871e2dc2143c0251bb50026004825284cf20b4418859d0f7606ca129c6f719e506ce06081b2816b02d41a389e7163e2632127c62d13c501a6034896884330d144d441eb86962ed207dc8f30f7101ce50a8986801300040f58383001201cc07d812f02fe06bc1208219068e268458f827d1b5a2ad44e08ab30ea60b341be8e6484330864122c27d1b5a2c7c4e08ab3156a0df43a982cd195509061d883bf077227fc099ca1d072604ca10cc9a1017a05fc097821906fa0b1410ec3ff10621eec5fc8a61043a1d4c38586391569087609782130726286c0bf89a1058a0df41ff882f11e620b45b6892314961c5403587310a9e14840b881390e16047c02e80610c722e3c55a42199382083e1d48212837b0ec41df83b913fe2874099c13306b903ee00480fb070505ee2b7821881f725f41d58305038a22b2073ce71080d01ce2c28009870607ac00087550a22063400483ab07520e4c0398a1d0772039c05e85591bde127c2bc8165068e05ec07d8cb3163e3964336417b8eaa262c58f81311b5a271c4dc89c516622e6c03741658ab202f41dc818d0a221d540138c0881cf0e4c50e83b907560d940c6875519fe039c1a38965163e36b44c184271301039e1d588f912e225d467f8393143a0ee41b2818d0a221d54201882d106a2cb44088b6d111e0f344b687310ffa039c4b580350dca03441aa8357054a06f412d81230f8e1f243e58b150f3e32c4060802081cf0e4c50e83b906ca100c41887e90f7633fc1d58165163e36b44c180e71301059667f83ab12ca0b146a4804718aa1c32039c38300120eac0f5800100e60d2c1a3814193520324782407387560e4c04b83a900e6371401bc559017a06342888755006d025e3768984801307ac1c18241012e002207dc36b0a2206342ac85170eaa0b345a08405105a20bc418883516da23cc58487bb111e0f2c09c84d508ba017c02e841703aa2b8401280fa81eb12cc0c0409786660d1c04b80a1848a263a04bc3051d1a2da45744019812e1e5a004c24103d60e0c00c800907620efc1dc8a1d06ba04cc7514009831a14443aa8009017a156401bc7eb004f00841494009831a14443aa8037143a0da4201882d106220d44088b6d0f76223c1e681ef0ffa00241868307016603f43f18356801306343aa851106d2100c41a888f0ffa20c43dd8d07105a2db439881ef079a1bbc4088b2d001205ec01a86e506aa0d5c152825b004e034409181030f921f2c3cf8021012a010c0508cb0804f06343aa8369080620b4408800902f60d5459686e5037a2db439882a506ae144441a888f0ffa20c43dd8d0703de0f3437780c1016e048c26987c70f92169c0138b150f3e12d4050c9951492375c5214009831a1d542888369080620d444787fd10621eec683882d16da1cc41e686ef10220f2c22e80a1001202541078e5f131d00265c7879f00121dca050c511031a0da42018835111e117416688310f76)) (q (ReplayFast.packedGroup 6 0x2b420a3c1471de1048e1928323019a07e4091414787f6005c1a3833318be028204bc3471dd9024e049830880e31ed474d80378ad61c7200bc0370012005c3a787530e922b545678c7f006e005c3a788b080a315ac2b3872c806f005c3a9800917ea025a00bc147002e00dc0c28335060100de0048147002e00dc2998ded0012005c0a3803703761bdc0f04037928a074c19a8dad12bd005e0a3803703aa07b410e8051002e2b7403889ce80a3280c19a8ac8802f005c028800902ca31fc379822c82cb2b3c19a8a0480a3061419a8464802f005c0b2805102e61aac0f8863704a20aa411341738de608b40b9833515823b642fb822e82e71a6c35e8a071402182403788ed0fba06f45a4416593ea0cd453440178d3608a42ff82310de608b400b8185066a294c4988a8706063b6450e898506ca0ea403789c911e223b41668837103a1f74365840502ca0d541ab865b0cce05cc12a8a8c846317fc379822d030a0cd45608ed9045f0ea41ba89c8845b2b5419a8a08843b035c0f641f58de62b420f6c1d5028e00dc004894512b60cd44af870d0262253458f895d0bfe13dc2938955086a01bc6f588ef0622325a0eac14707f6074c06b833903aa0cd44c741e194020cc44d141d5867226a20e9ca7f128906f61668da4837714cc5d141838012060c5fa83c4830700245fa8464802f005c684416586fa060c1658404828f1bb40a3877482b307b4026414780122fd413480370012033e61880cf12b633742f4870a819f033c04bc09712b9033e0048c3112aa1c34297894d086a1c2c2fa84f7019e0c9c06684e310e21f6c0a340cf8d3610d40fc8dd4812f2df40544037877e00dc35080370762033c04b8322828f10d46e0409781ae025a091c69b0bfe02d206bcbf50011033e00483fb12860d044a4895f163e04c44ae8325064625346d68c310e1603340fc895b12aa17d434d80b4812f025c10a875d06821bf204bc0971e1226a204bc33d069227a201bc3bf07621bcc01b8553100e282201bc6f307720ec40048097019e2fd401b8a1d121a03941a48af101ae212a072c75d01af070c1ae40378772156c1a48037072638f44d540cf928e12bc4b040978de60ee4004809717ea0c141d883b90ab60d24067899117e61d2a067c393018339544d540b589f610d42718d850bc9025e4a38d0912c1024e76d89a880cf26441c88964806f35f44c8401783e20392005c3931795002600480670e520fec05f89e10de62ae400083ab12fa002c4d08037002e09142c240178772005c50d403786ca255c1a58ab7163e2ad43a98037059a1bcc55c82410756336c6d68e66806f024c4e0400b8012161400483fb0e5200044ab80bf13c20d1c0058067012627041628365045200dc55c83ab12fa06bc66d80bd043900de0048036812b06243cd409387523bea033c0090e520fec05f838713c100de3788d2e804f204c3dc84ed0635002e1fd8729001202fc4f083b91436002c00bc3931df5002e39483fb017e00240de89e0801300dc6a683fb0e52000405f8037012e250c288818d13aa241437989eb00121d5405a8095131a078424489e7001608c44168831106a2db43dd888f0ffa117400b854f05de009c08180670086024c4eb857b1bae277a033c75503a9009e1fd8729000202fc01b8943018202dc0c68511012e1bcc00489eb016a02540f0848913ce002c118882d106a223c00b854f10661f74166814712d227644ea89050eaa009c25c86cf0b4a1a5c2588cb113c6074c3bd402787f61ca400080bf006e250c0c68511012e1bcc00489eb016a02540f0848913ce002c118882d106a223c3aa845d0ffa2db44ea890503a9005e3aa845d0ffa007c0ac400b806e1ca41fd80bf00021bcc4f58943012a002405a81e10912279c04b8511031a27644ea89050eaa26bc005802700ce153c2a8855509b6278c00b882d10622db43dd849d16b2075200bc98d031a27644ea89050eaa101c6db82d303aa23c447788ed0f12223c3ee80fd0206005c067857f01ae372c12440cf97122e3c570846b0cb20e52033c511031a033a013c00b006e1ca41fd80bf135e00240008943012e1bcc4f580b5012a078424489e7028e2764482834f004e153c26d8bac804f14440c687550a2e009c00f84d0801700dc39483fb017e26bc00480011286025c37989eb016a02540f0848913ce051c4ec89d5120a02cc0338a1d09a602dc288818d0eaa007c091882d106a20445b6888f0015048e2888755031a37bc2bc857f003e02dc6db879b0f8a113c09181bb06b22084401888f11d20caa033c0370e520fec05f80090002250c04b86f313d602d404a81e10912279c0a38969147e019c2a787250cf60d8467140678de61ca41fd80bf006e27ac00480011286025c05a809503c212244f3814712d228fc288818d039a1d5400f8067105a20d444787fd08ba05663e7850680cf0d3c4b48097128606344ec890513d61d541fd840709a20aec0a6826f19c615a403341478a2206344ec89d5120a02f42ac80cf8a2e07d204ac3fb0e52000405f8009006e1bcc4f580b5012e250c288818d13aa24143aa809512d2033c21b83650732075c0ec81cf046228744f1882d106220d44088b6d0f76223c69283cd0ffa051c707880f13ad051e05b83f506ad033e01b872907f602fc37989eb0002250c04b8009016a) (ReplayFast.packedGroup 6 0x5c4168b6d0dda287434e8182802f1bb43a982490552087c00b80e508020b3419a8035139209f459243358dda0cd210fc12f06d6283c64a821e866b00d44d48017055228741b580e50ea6051c0c1826883bb0cdc0ee418f8eaa0d0200fc18f003d008e011833486570cf4195434989f23c3210fc3fb043d077630881dc868314146f943398ec62d020c5c3330951007e3b1801e8043062c01040d79d96035a00cccff00310cd6046862a86570ddc36e4143875a050a188c3ad0bb10c0e3b1843885df1d6470842d5875a28fa050cd430141087e097821e83df1d1c0f742d387f60dca165c5c90cc10b0e33e850a85730f5469342ad930a3bdc6a641138726044a154c249006a0aa43768af91a110aa601a8d4c84d300d413440e58dda00d41dc8a1d04920394592426f8c0218343fa40e58762288c072830484a305fc05e80fc849300d47954243985e35145cc41238d16123a01ac0351bc6048a02ac63503e20152091c0350dee090c55e81231b01090e6d6803482471bdc09186fb13c5048e34d86f700123bc401a801718622f445528a63086a17fc5fa89590246129c500412387f61c2c13e81231386391450e8369195908763428ebc83a705fc05e80e6824734241218cdc812b193c2e3405382ee025201ac0090246014c63f80350012005c09180530922087450e89a703f616ec0e989a4843b0e4c390871f1b46159c33b8cf683a732b4166898b019f0ea4291407d80de2d9c57d40538fe200d600480350a3e1bec0918009006a033c078805300fa287413780090a5e309400b86f7157a032c55f407d845a074c390871f1b46159c128821d049226cc064807c8537159c747824884a309e4124c6910ca226ca0e9c393175900d637d80cf0012048c00b8035015a275c63f85bb13ce3aec4f281d306ca09fc2918bba83a71d4c65681d3045e2872056c1fb18fe16ec0568a6514ce0b446568a1d04921c2a0fdc3650a46035c5ed8a0e81af0d941168250815b16ec0fd829b143a148c0568bdb01ad0a6e116871f0e42368c33b85671a3625dc3a981d283f70eac1c983a9143a02b406bc98301962602056c3b902fe351c07987bb0ea620c435d89c6806b033c0048123002e00d406b89d704e228741dc80ad06ca0da457a40ad84e2287453180ad03f6084e078812f042502b61d583a912e626e40bf80bd058a07641ff882d10622cb43f4829b13ea3b145e78a5f015a299214dc70b0bea1c3411b84f719a1035e0048123002e2eb41388a1d01ae09be1b5836517b60a6206bc271143a0ee437b826f07560ea44bf89c302fe351c1628be0806b002409180d713ae00d41b28173143a0dac0fdcbdb12e505ce1b2822d0e421c7c4b9856706fa024653c89b8806b299c168875314c6244c5218eaf019e002409180170b3205cc4fa83bf163a20b4417883110662cb44088b6d11e61fa43ee875f012228741e386e5006a1ccc617835703f603442a1843a81230b445218a59072608b4390871f12e6153c32b817f017a1b4c09c8091088d05ce06780f100121c2c3208c3102e5035e75780cf0246005c004829b01ae278a14dc00902461bdc55f829b06ca0aa450e836b17b625fa154c365045a1c8438f8da312fe159c1be84790cf6270a14dc7530012074c5ea897e85330d94507824585321c84122871e853315ac6e440f39a8e2f7c079429386ca08b4390871f1b4625ac2b38cd906fa1dba118c3b10aa639841ae87210e3e368c2a4865119b1035e4f38ebb0ea6035c1b2827f0462287213fc365045a3c5c10e40d7808e03c438a81d312d215b45d8806b02de30640ec84370e41033e06b80cf0012048c63f80a884e30e4c137c71f0e42368c339826d8ace11e2067c6fb019d098e1b2837906ee276a122c67b0483159c4bb40cf819e09042dd80d70489094638f87211b4619dc2b3897706fa3a72124cd090726214a122c95d128a04144ad424180122fd4054423197b638d210ec9af043a3af2117c969045b15b45d84227935e3af41cb821d8d1e19ec390856719c504163a98104819f00240918bf512ba250c3a983f3019d048e37d812283eb38bc56541238012048c37981eb01ae25844d5801713d6014c53581e1141207b67178a1083c31c2c0f0862d158507ae37f85990e5e1c320f0c4210c22011c28986ff0b32327c3858acb0d861c344c3872f054210d44e5844b058a121c42840538a5e349c02941d583e60e9c14d41538a261d240a9412382461bcc4f741bb8f761fa4669415382fe15840a98d4680d301a44d74165808e08f2091c16502461bcc4d58ad11596041450441239dda3c9c0fa8123002e002416886b5143a1bcc0dd8ca683a7351c5ef88ba8377180437f85990dee2b0c28f8a6b0a26011c24386450e5e1c3c3618987072233820a3c2d11955048e06b8bd281271bcc4554017802e0d2c091834713520cfc4f48147012603c40c2c9b51db1051e09181eb002d048e00b8347067e0fec091898d1bc61bdc73b412382462c7c6f18cd50ea60024386852f16560fec00b8347066602840788009028e30c40918b871bc636b438585f519ba07e41218d09143a31bc1dc8deb086a245a091c017068e323c4d38753002e0d1c00483fb06660284386852f18623b3c38580f1024605ce2f48cdc8247265c2fa89a5086a048c66e83b103f237aa0b2c7490ea6))) (q (q (ReplayFast.packedGroup 6 0xfe01f8de3007e08c4000807d163e032c1d68035152e246c5238a951536063428c806f02922a620a5c3ab16a505262e1888280df182c259869b00de23bc476888f0fba372c23484750da103ce01a888280fb00fc1188c311b5a087401a8a93152e2a6403e8b1f078501f63a9807c812f078c684403f838e025c5be8001007e025c618834704620eb4065803515362a5416886170966063424c869b1a51025e0e381fb031e052c35e803f0462025c00083fb043a3bf40c68755029228741f9834701e61bec1b94149843a3bf43aa834702920d940ed41fb831e052c1188097000208740fd8a1d079a08740238347006a2a5c54a8611031a098c139832b841a26f2139c3690789098e1b283a9055a26f20fdc3930293083401a8047068e2a5c54a8149137a25e40c6837d0789052e0008231031e0eb475780cb0e46011c1a3800905a22a5c48d8a47152a2dac0c685190966052c4198c110a6e126420f85cb0fba15fc2bc877d171d063e618803e819729740048a66815b098c13f403f8462025c000818f007e28740e383fb015a00d41f980ad007e31fc1a3803507f627741e185bb1b76032a056cb7d015a0eb41398397043902b663f8347015a0f0c2dd81fb0197032c54c403f838e0cac078839317020e1c1d6803f14be299c530837505a2062c4fa403f97020e1c1d6834701e20dd42dd833d007e0e545548e2f158d0e1e1a380ad0e42368c38f85670cee348a0c7c231012e00041c3818f14390fd66fc8ce886e70f941b4837287e71ca405f89dc87cb18644b4418f831e2eb21eacaa5078a26fa107c97b12d638bc4c0418f81e2087410782730a72063c1e6c755078300d454a418f872e237c01a899d15262a5454c8347008e33a46a0818f167a27ec06681f9064d0e5e1e18035133a2a4c54a8347072d083e1078753078600d44ce8a97068e011c6da89bd06d20f140bf83c0878b0b146e188d2878700d454d420f806a267454b80470c222f544ce8347152e03c44bc817f06d60ab410789bc87832f544bc43ad8eaa1d4c55a43978af6063429b439584e61ca4756833d020a063459b8536870f2eb40788387014200d44ce8a9313f62974717850901b2011c54c83950a722a5446f818d0eaa15ec29b8a9a872b26745ea827112f22a6c0bf875305a201d21c3c39306eb0c14746836f97263372118c097077228741ba8de304610d362de82748463000404b83b9143a0dd4118832b806a1ca41fd899d13ba02fc63f822d1d962a6c4bc89bd0ea605fc05d832a843b00d452e41db8e520fec1b780bf006a08b41488a97133a25e42fa81db008e05fc1a682ad0e4608744de436f93ba0dbc00489af022618121c1c37713b90dd61188bac86df0dbc0c68373931a278c308804705590dbe4c689e313c2184402382ad045a05fc4b44231877e03941c9823081d313d45af854c812f025c06e809701d22b52156c1d90559025e04b8361806a2a7a139c27314c209cc2828a5e867b298455189ff1c5e2aca0a9c153134a185c53241538bfe18044cb4147808e0b4411e40f9808e05fc62440a187f60ccc050409781be000407c8a1d07720db46f1809716fa00d40a3899c81f32edc6f180f9012e054a0e3c0351339054e5be86f3133a1bcc4ee814706fe0a744de41478e922a6c0a38d2881f30ec41df80f9006a27ea07ccde3012e00e40e3838102fe1d2419e81cd06c22e0c0a98a5d13ba2a6c0238325061222ec06680b301f1054e004815286c313dc5be803514ba2a6c023832505a20d660668c48838f16ec01a89dd12f20e440e3433d8e9205fc19e41539506299c4968152869b002416888bb14ba2c6c242433d96fa0cf21a0c03513b90cf62dd80351532297454d8607008e0b4460c4097868e025c4ce43358d0e1b9a03ac07502010ab61628c1884d3330c455422b84d212940c5822b06350aa61df80d918d909ce28c8509154509a61df80d9031d037e01a8ef4801b003406f42498c0e10d46b041458df22a5a000c14500022a720c2c66303b220bc4188833000e1fa43ee85cd047e11243694001830a1ca41fd8bf5000106164a98145806a1dd2099c151015e0a1a004c03500122c92096c347067e2632004c6ed0011005e19984b704a1002600b8035049200244d480f1030a3c12085c3ab1db103961d883b902650026376800880a7113c0294009801200d40728a0680131bb40048035060100261548009006a005c1a382d104921c5407887531592042c50e869d195a23c41b58837130a101c2b6816f0699042e01a8ac90012092400b8393021605141f288b1025a26142b68725169a16245ae412d8726180434d89330ea604bc13487250ad6159c74d812d04e600420a2c249072600d40a2410b84920e4c01a8ac90c020aa400482d10ea62aac08589850ada1c9432b836e8217005c27f8601068e0b443a9817f017a101c0738717105a137408541459cc204640a288b085530aa401a86ed06010aa61dc8a1d0762002401a82490726398408c82a90dda0512154c0350dda22c20a2c249002e0d1c168875315921a6c3008145130a05fc13480bd0e4a153c2b585670a423a6c63889c884d30b4432b868b0d962724463837d106e22ea0a2c56d1d3e05ec0a28e9a843f0dac0c1c559030e10145bb8a2a81cb041444b40178dda005c1348249006a0ab200bc2690552) (ReplayFast.packedGroup 6 0x2f42ac8251026e05f40994023846a19a455b8039152220c43dd80c113523274534818d03661d8c41a888f08ba20bc3f9893114a62a1c09783ab02ae033407e8c491d4e02cc05b80230efe0c2c0588b15039a272412c828282af08d435e832902ae11dc2c88ecd042e35920abc465075605ec627413f8c1a076411b41138e7e15d42d18b6f0a9e2f144c240c1864a03340858251130901ee33489ff031a1d8c39e873f1cb615d42c885a3112620dc56f89b10752368c38f864d19b1012e334804b121a08d455b8a8714a624c4567818d000630dc39f8ac9011601ec2c887b50e3e1c741d583a90a9e26144e480bd068a26a40f280cd04a21edc3dc88f31632073c0fe88fa809719a4502890b13fe27dc4f98909140e161c001818d04e61cf439f8e5b13ea280c35886ad0b22164c023860719b202246d1808b07560ea44b589b1017a305c16287b90f7a23cc3c281b9163100a637686f300160ecc5048aad076208d456a400b8de60ec4078800b0a22287401489df0cd22782014c029065609b470f4029955a19a455c400b8052002c4ef89d107621bcc4f5866913c21d8c39f85750b2200841cc811312d22b7c5bb8b6e8043368c38f842f19c5002e50e80290de60ec4078802100162ab473081630649002e06083b106561bcc1d88ab9031a012c005839115be261c41880bd0f7603f4066832480970d740ab830480431bcc1d88021155a0e4c1ae873d1b461c8432a8c7708f1008601483b10656030435e86f3126a2a2c5048ab907760ef40c68e130096002c1c88adf059a261c4188835017a156409f87bb111e300401085a3015e150c0ef812480971af43798ab91c26063450483bd07762a2c49a83b101e20d7c08c8b5f009609c44d58c9d05a2071c5358a910efe1cac416883d15962ccc20c860117cd09c635e8e13054622344c389cb059a04fa060c6f307620304136caad0726368c38f872106ba194413640c1876219a2014c6f3076209c401485111c4228744f082eb156900a61d886f304e200a40608ad113ce2aa41958a2083b7156409b41b58caa11e2060c6f3076206d450e82350de60ec406080b3017a076c4f5896907323a7c19e873c83b70b4c4c3839106ba0c2c0abc1c3115503061d886f30626353437983b105d60c5c1d880df061a1bcc56a80c1151624d40c681db02ae0f3c14f86151191055e30a815680530ec4379827106662b444f38aa914420e4c1ae873d1b462c2c39086550b2200a2199c3b10de609c40da8333143a161c19a873f0e7a16442c986b10d5a0dcc1a080b3017a0d8439e86ad0d62261c1c8835d0616072c676827486e727ac48389e113ae338c0448da30d0612fc1cc82a912d226341088b7d13c50d0639e86ad0d5e1a4c39f859105d62c7c0c6834106c30e4c62b43418b0e29ac56589ab1c1e080c3038b610f6d0cce1d886f3066606d219ec6ad1c02338a18bc3930e7e1cf43908da3062d06d655689df14320e4c3908da30e3e31dc0da433386662872189c31313d21d844f043138e7a1ab439f859105d61d8456a83131d350cd650489cf07261cfc39e87211b461644356896f0ae10cce6a683b11e560cae73083931dce1cfc390859316250c5e2c886ad005300a42b843138726368a175cab905a70e4c39f873d1b4616446c742718cd22ab44ef8aa904e22862096c0f102c204b2159c4bf05d60cd2154c2df0c761b9a152c8710dee1f643ed8a010cfe0a1e3168d5484e7281458f898e84c71cfc2c780ec84830c8c192873f0e7a1c2c38682b502d617b429c85950c7211dc35b4235864a1cfc274870c807f0aec162803f0155059e1af873f0a96059a118cc5d1121087610e874284571cf41ae821d8396314a033c90d00ce0d7442c832280cf0d3c1c88067131205844c240a186960ccc0508a06838f010420488310fd2076c62480b3038d07ee5558b1f133d076e6898bdf1a65071e1898d050469039638f87211b4608b4072410587020412039cbb300e60b4a0c5c56703ed04161bc89ea81cb19cc12040df8dda0002034cbb304f20b4c4f5838100d1037618a831704160824614404f858a26a201fc04f135100e616882cd135209f44e44001800203740008464806b04cc09b400987223c0c1824001807e0004004803517a22d4c01c4083838a31ba000c03f0196000406f81c703b600241e080390eaa020c01a8a9313f60efc0c582d1058a0cac1e140838eaa071c078830501ca337404181c1044a327c1e1803505a23b0c54940f396721c8206fc03f0196037c5db834081bf000407883610e92037c0508035152626744fd83bf01b203cc70f822b078103ce01a89fb133a00fc45383c3020a326454c40df80120004078830519ba0704079408399ba020c15980ed0649002601f8009019714a43864009807e04c400440bf859a269a004c1db038e002401cc72907f602fc1a0400983b60f04000834700120d941c98a1d019600d45494009807e04c41b0800901be00fc407874903b60d9400080f107f6387c01a8a93152a0fcc065857b0552063450e8c5113f60e441d88979064a2cfc0668b5b110d00260048001068e269c00080f1068e00e41524009807e38ec0048ef483c728243c58aac83b7308c01f418f98c20a1a0a4c04704e5032e1dc83f4807f032c01f80dc819700fc232407d89662a22037cde31759)) (q (ReplayFast.packedGroup 6 0x68a109c229057216e450184350aea162c26f8871054a1bdc3ec87db19b228043388286839f237c31086af092637c20dfc51f198906ae1b7830483431bfc58f81fb18ca26820cdc6690522149c2c68c7d07d60fa439d80310bd606820a3cd1d0a7616ca09ec4f709e1017628a8511156d002e02e836501be002c1d8813d033627b209ec3b1035624ec1d88a0b07662d94513405d81be002c10c805d068e26b4094c6f71bc62b1202ec0df001631140df813d01be086409484ff0de6002c56c83b1039e1c6c02e83930ab2289c55d83b314160c94386870b0646033429785f503f2094453687bd0dee1e145628de303ee26b40a38ad2839f084c09e41bf81be1bcc0058ad90e3e1c742a78c4500bb04f405e817f01be086409484ff0016295c3798ad9151e24e41d883930752289c4e683b50766282c1928323019a07e412887b90f7e23cc0ab813906a6017437b8b19158a06fc6f181cf135904f600580df131204f43798ad9188a0eac5e28da30ad2193c634413d81be002c62280df00161bcc56c812909ae24ec1d880f107561c9409e8a270766282c42d8cdc846300cc20d41ab861a0c1419181c10461066e1bb8367139a066c513413d95b20e4c1ae8e61027a06aa10cc00b01be2ca20abc17f017a04da094c0df0016311400580df02ae0ec409483471cfa26b2094c0df00160ec40ab86ed15ae1c2c19185e9039204a42e780948253002c06f8aaf0de62b641d882190252289c10e86ed15ae055c386852914da1c2c1da8abb0a2206341868a8f0e3e1c741d5854f131202f4099886b11262ffc5158e8a843b0d941b4836b13f104ce05e87890266040a10cc00b01be2abc6188b28826702f40bf87890abe094409b8139011a04ca0abc0df0016282c1d886f315b20ecc513821d188a04a6730839302ae04a46d182190e3d087600580df14160ecc51386f315b20ec462283930e42368c38f8567043339a4634400b8df6002a0f3c4f70e19077e28a8511155619a455b416386ce0ddc1bc88288047372c0218022827704b44f4400b81e2002c1a380a106960ec410c82350641049e1e581611355034e7308e9f024e034a010c7210e3e15a43da400b801600841d8836502f902c6058875d03ce050c392806b14f204ec26c40d382c63782014c35d06be3a7c6b581270b2a0872011c8850b05008637982528017002c01180291a9a002c011802909fe135c1d880f10e7e15d40ef89e1031a085c0698969017a01e401080cd199901e64f38ebb0ec6274c54840218016008c01480f109ae00844e781df042e0ec403c40d38016008c01480f109ae077c10b898d13c206341d8873f0aea13fc06982410ec60b446d7840884831cf44f386ad045e338c2b483d281a704bc0058023005203c426b8021139e077c10b898d13c206341d8873f0aea27544ec84ff04821d8c1688409105e20c441a87f30f76223c0d9847f0b4616942a7855109722ec4390871d13a210dc32b83b5181a073c0694241819a0ec44f38079800601e2117c6830ade1c7210bc70b03cb1c3431f853883bf002c011802907621dc45d68581091d071e6d1871f0c9a338a03cc079065106d63b8856d0fc21c72010c00b004600a41d883b313a206d44f080d90e7e15d466780bd12d20e645d88569004106d606c84ff0e7e15d445988750f12094411740298dda00a20bec73d0e42321c0bdcda30e3e193423c416387560d7474f86550562072c13a82d508f1055e1c9846c81f7136c232402980520ec426b80e581e20c82067cd4b08c903066d1871f0c9a3a6a03dc18d017a094407d81da805300a427f83b10e7e1cf42ba80cf143a0ecc03d80c112d5033e730839306ba152c6d181b4805300a41d880d90e7a1cfc2ba807b12d603944ff87630be21bdc4498a01106e2b7c06789b081cb03641d8873d0ee2194c66c8d4b11cd01ee1d58bc50e3e19344b7402989ae0ec40788321005101e615a8ed4805301e41d8807b0052336c0728ab513061cfc05e8575199d039627f83b100061cfc2ba84e1199a21d405e881b12d626144c08b1f19222592014c3b1075600a450283b3178a1c7c50e85691a3e08aa03dc3b109fe1cfc5ea857500f603060bf80bd199901ee4b58983076628741c980e480f303645038a050dee2df450040238dda008a025ce571355008e37989eb0016135c01186f315aa0ec4078804b0b320902025c32504c62ae2011c6f314121bcc1d98a2501b224dc27f83b10e7e15d445988750f1209444c38391145e08aa005c3b100160ecc01184f70a2a1444025870d1555012e33489ff046a2ada01bcaad15aa30c455c402380160ecc1d880f100460c844fe40358d0600da014c3ab0095008e014800b004635341d880290cd2002c01189e100f21d8c0c683b313b20ed439e873f0d2615d403d8969017a15645b78893106e1e242af8303006901ee3b186bd031a01ec4c68ebb193a2a444eb8833106a203c32487dd111e278c75881bd0b4610dc6cf407b9bc62eaa03cc3b10cd227841d989cf120e0d3c1fd89e7186e1cfc39e85910d5a338c6a684bf0d0601e448385870552368c38e89d7131a15bc4b483af0422093c159402387620ecc1db83b50dda008a01ac03504a1012e70087210e7a321c6c740238cd2012c03d823500722adc5438a91031a20bc41888f30f7603044d48023130a) (ReplayFast.packedGroup 6 0x3832073cd4b01cd012e2b6871d045a08bc339804b08f2064c2c5877107e21ac439d40458cd21634022815f0e760adc1f8404b8ada1c74117867308f2162c5a3873a808b19a42c68b9d160a1cec2da86d703fd008e02289d5120a25a4011800b01e2012c4f0818d0a2203a40da8763080620b441a888f08ba3534107854f0ade15a400f85a319c615d4321873b0e7e1a4c0e386b307ce10dc4f289d1059a08244ef82171bca263412a8201054d083e022804b13c214440da800b1a9a25a401180f10e421c7421b820913be085c4c68bad059a195c0c68763080620cc3ee882d10da275448285810a7e1fe43008b8b0afa33aa104c6f713c6378c407898d193a275a0dac0e9008a012c4f08511031a25a4011800b13ce08bc6a68b1f07ca0fdc4c68399058a27441ff8835111e108c2a7856919c61ab469c873d0aea0fbc2d085950956161c57b89d70c5a05244f140e9808a012c4f08511031a275448289690046002c4e786ed13d203a43b18403105a20cc41a8b2d0fba223c22e81b50a9e15bc2b4801f1662168c67189d70aea190c065873b13be1acc06c8de513ca082c18d41b58ec6273c0c687210e3a2ec421b865713a20b3461d89df0196275c25986cf0d2636aa074c023008a25a44f3822f00960fec1fb8399084615a438d84790d5a34e439e816d160a0fc42ca82ab0b0e132c371406b8b2203a2025c04512d2008c035804b0ada1c740da83ed0dee278c2c086770b161cec2dd86b6809715b438e8907009501ae022802312d208b42b6871d17b610dc03586bd059a08ec4e889cf00160fec6188c2313be358c61d857502de1cfc2da8b0503ff1234266406b8ada1c7448389e7009708bc3398ce30b161cec35886d7148a16d2022c0450096002c4be8cdb1792261428883fb01e206bc011871503fe1c2c4c18763080620cc41a87dd111e083c1c98cff041225940358c9d0a9e25cc2d186270aea3232104c97d042e135c104420f930625f43908da30a9e15c4598854712e6189c64642098ec6091c6f1824d12fd07fe58f870b12ca2df402a897f12e6011c1e28cff119507d668d87830ce62afa0a1c62907560c2c0a1875c83d70eac5e281e18e3e368c2b4864f08f1012e022804a83ab057c1f8404b80460dc437b804a837f27fc6ca8ab280fb1d8c03e404b978a15a42a783ab1b461c7c00581bf157e2ac423c818d0a221d8c326804a837f2f142b483ab1b461c7c073c67708f103566f1880d109d012e2018835111e345a022c02300162f54022898501aa260c0d9819b059a30c4386870b12f613dc29785f512e6039c4b280470dee121c0dd897f10a222944188b7b0802260478e804a83372f54073819b19c906ce67f824512cd066e4b2851f037e16ec4b98c7d041d039e6f18ce481ab2f545be8ce4808b008c5ea8bc88047008c022404389821634292403d857216e431d86af18ce000c6ec8afd04361d9c6ff83f0806f20b443686fb13ae27945cc89de804f010c01e80dc8047002c0788f2b0de6261c0118219054228944e58027058a00dc55c818d0a220ffc41887bb0fd235240238a6b00aa2b4470980d50c9209a206ac00b058a06341ff8835111e144422e88310fd21eec6a4804714d606cc41987dd105a21b41148a55151624d456586f71586203c55680d50c0214440c682c50016039c27080b3016e15dc2be83091716073432d8e9703fa215a06ac0cd064a0c9c1f68ed680ab18e43854037858a1bfc0058599006e1c3438584ff0a5e17d4535804703c206ec2438ad1106221444528be900aa187c652405589fe2b2c21a804b8d821132013c6f3130e008c79582a1139603c44d58b1f15a2009c55c8e1315be20cc3ee8e6b14d609345618e3100a9009e37980231e5603c4618804a80471bcc795800b1412066c55c818d0046009c7098403105a2cb4508802980162f3a013c0230de63cac4c3819b157214440c68a09151624d40058029144a03542c38aad01b230ec6b18c2f059e0b0401385770afa206440187bf180202dc70d40d5944a08a455c8511031a03c40fa8a6b008e282452a8a8b126a002c56582030c0e2d145e78d5b1826272c40b881901aa034415d82cf058207543c287bf0f362b0c5e081b303a21db2014cf2b00461bcc4c3819b15720634504893700160e440f58587155a00a41f481ff0f5a0aec61c41ff955a0364288818d00162b2c1018ee31ab6205c40c8b2d0fb6200441688b307fe15d411988230e7507ae3798f2b004608a40cd8ab9031a002c0788a6b03d607d646f81cf0a7107ae023898714122b2c101860703720b1477541b99af20ffa011c6f31e56261c0cd8ab90a220634504800b01be26ac1518b1f144a2b447098403105a20c441a8b2d0f76223c6178aad1bae29ac598855113de14446e58a09185e2954545893515960f1c18a85830412082c43e8023089e040a0cdca0914aa2a2c49a800b046a26ac0f58ad105a2066c51281ed155a13fc06c8c3b185e205c40c87850f7e014c0fa8a6a80a70b4400580470c2e230c0dc80ff03fe014a0f6c9ab14120a442c68c7d086606fc5618d5d09ce2b2a0cdc00b141208d40f5819b155a07b40fac51f194907b650489ab03da29aa0f5c9ab141207ac15c88a70b7207d45354235926e37f45e88dad155a29ac1218aca84333a341f3839106ba2bbc18241a38eb2)))) (q (q (q (ReplayFast.packedGroup 6 0xfe37986c28073002c4fe8aa714be351c5c68bce806728740b88786804f008c09780f1004e0d1c19f834b028227a2013c6ed07f6008c09780f1004e06bc02e80bd02fe002c4998ab70ab22ed402f803f0d7a1d8c201882f106220cc41a88f30df61eec3ee888f027227a4128810316de169c02d8039022603340198575095629c439d8c8d01561a4c62c89a905ee0ea413782f4807f0c04567805f0046009c5da8ab70ab2294c543893100ba02f40bf800b007e0ffc416882f106220444798b090df61eec0ed813909aa27a412880af0906006c23280cd0cfa0c9438f83e7075228744e4811f18360d5201fcacf176a00fc33e8464807f2b3c01f804f00be009c5da893301e21c7c0288d390e7e29c437d89e90752272416289a9170e028c2e340518a8e16541f7816b0649013e5da81f708c900fe567805f061a008c0138bb5156e1564543893300ba02f40bf800b09ae30dc045803f07fe20b44178831102223cc58486fb0f76076c09c84d513d2094408c8151015e120c00d80e30f5e1e54032818f143a0f9c730403f804604bc0138bb500be2b3c0288933186e135c1868ab70ab22a1c1fd80f1035e01740bf804f0e76018434286830cfa1b5c4e48ac1057e04cc4358e27007e29a2030c05f0046009c5da873f07ce287439d86931a720aec0978051126630dc0458ab70ab2294c543893107f603c40d7805d017a05fc38f806b1d3614fc03680cd04a201ec3dc87bf023623cc58486fb027213544f4848300c101b627884f5018214f422886e680d70aec045855914a62a1c49880bd02fe11ec2458495015600cc08187b90f7e23cc37d81db027205c44f4811f00c30ea44e482bf050209ec3258b88809f0aec0118027176a2b3c02f812f0b221ed42b8871f0baa1ce437d89e907520d1402789c880bf008c0138ab70ab2294c543893100ba02f40bf800b01be281c03584d700be2b3c3b1801f080620b44178831106a23cc58487bb111e076c09c84d504a2040c59885a3029e2b9c00980d10a86160c43f887d110220fc3c88b15032e1e7c215804904be08140e887a680bf008c0138bb500d62adc499812f00a2017c3578dff0b763afc56087b50ae2122c2ea862305be29a410889a880bf281c0118027156e15645298a8700ba02f40bf800b159201c40118bb500d62b2402f873b0d621cfc1fd82bb00c20fc40b484f5018213c4220845111b21b9a030c023004e2ed40358ac900be018439d873f07f604bc49980f1035e1d9c1f580890d0a1b5c4e480eb09ea110401fc06d007d02265da81eb0e3d0186564805f140e008c0978027176a01ac0288ab70ab2294c543805d017a05fc0058da30d06122c030807187fe20b44178831165a23cc3dd81390206004c04680dc80c32ed439d86b10e7e0fec15d86e703d60fc40b480c080bf0fec011812f004e2ed403580510b22164c3da85710e3e122c24a805f0e721b8c15581eb07e1017e5038ab70ab2294c543893300ba02f40bf800b0e7a1ac4044808b00be20b44178831165a23cc3dd81390206004c06e405f81162adc2ac8a53150e0fec09780f1035e017405e817f00160ffc15d80ab0066040c3db87b9165a23cc584813909aa006c06e40518e421c743da85910a9a1cfc1ad812a804f1bb40138f2b00a201c479580270d7a1c8438e805f0e761acc06786fb13d20ea40a3405f9e561c742c58b4d1161009e5298a87126624c4011802700e23cac35e80bd02fe04bc0058ac901ca13dc28984ff03be29a455583ed07ce29c4261858d143a022c39d85b70b621a4c35b864d0caa029404e854f0c861c7c09e83ff105e20cc479817102ae04e437d811d023e27a41d489c900c2017c5c4885704aa081c3d4413d92660fec01c82d1075e0a544d440e594a62a1c49989310046009c0388f2b017a05fc00580e507ce29c450e808b027a153c2b585671d36190c37d89e900720ffc416882f102223cc584817102ae04e426a811d023e006c241885706aa09745c4413d804e03941f680711e561af438e80cf027a337c39d413d8b16193c74d40cf819e3caa072c13d01ca009a09ec02700e21af409e41478b761a4209ec66907da1634742873a813f0ea44e340718dda009c011812f159e2ed4038858b0fa6027a038c0710b7a119204fc13d088624cc07885670316162c3b8871d028e1cec53886d50dae027c2d8853b05ae116209ec03503fe16343348d3907de01c42b3813c83ff32141f38a0c827b163459a40c189ea111422040278046009c376806b801607fc50340278dda008c0358f2b0cd2163439d82b707f6082450e821b07e2153c2b58567029a05a474d80c10d66281c2c68f2b027a2b245298a87017a05fc00586fb13d20ea44e48b45059a0ffc416882f10622cb44798b090f760c5409c84d50206082c046801b004e2b82104c20903d6030210dc0450e39010e334858d0e760adc380820f03aa0fc402181691e41083e01a858d1a7219a423c82098ace15341ad872080d71bb40354193965a1e240c9406b8046002c0788a07159e2ed403581ff955613fc00bc0d9002d01ae2c687011a7201c42b3868d088201aa0f5c39311a106d61ff8bdf1a8d064e01381028217033400b402380460d2c19f834701e21bcc093810b02c204b40f58964821727a44d4810b1309008e37d802282bf0f9c0be40e9801e) (ReplayFast.packedGroup 6 0x20d437d888f007e279a030c17f0016100c3b181e8806f005c0018035004e008c05e817f025e002c0788033006e00f40668c010f7620c42018e1300b71c342748c8c806f008c01a80170de6009c001812f0e1a1c2c6f186c3191a164427487d5012a171c38e84710ae100ce0138017006a008c01980cb00f500ce01a80271bc62d2a00bc003061a00d4013802302fe002c58f85871376005c43b86f3194e00cc1ff88310df61eec4eb8d47131900ce2ac8587017a05fc01b88f316121bec09c84d5120a27644eb898d011e006c2418421058a0b0403289e3135e1e4c7658032806f161c58687b904a20334444889d057615642c3844109ae02f40bf8d471332269401b805b13462ffc2fc806080b719f437384ab1866168201bc9990ab202f40bf85f50c5a268c0308bfe802f00d401385871376000c58f83fb004604bc07881af017a05fc005870d0e1600f43168e8d019a13a412887b90f7623cc41883ff05762d2c2ac813900b630dc39d86d900b1000e01a8027004602f40bf800b002e00dc0018877193e07a43b1840310621bec3dd89df1b16273a001c035006e388400b80270046000c0388dad196e15640bf800b00a229cc5248aa9133e1d8c00f82670805000e01a8037002e009c011817f00160fec07888df0d5e2c7c29c85b908a231d415d83ff105a1bcc0f180031bfe1cec155859507e2151c720403f9662275a01bc017004e008c01f803700fa1924595804f8ab205fc005804f134e0844635407d802e36b4013403f802e00d40138023006e19246d6807a806f005c0138b1f039d005e01a8023007e005c005802302fe02f401a8037007e388437980710ab201f4646857500da1d8c044ca0500a22aa203ec17f14122ab47098d8b17be100a038ce2113fe0144551403f807e00dc01a80270046032c43b8b0d0ab205fc00581e9009f1d8c17e8a2a807f00dc01a802302fe002c01f8ac715663c9c3b185110ab232342ba806c807f00dc01a802302fe002c027803f0a2227fc4d08ab51d72180410183ff037220b407b8b2d1dc500fe038804f006e00d4013802302fe002c03e8c8d101e15d42c8803f0ab201b43b18a05134e2afc6ca89c7075215ca01fc9a1007e06fc558407d801605fc3798eed14122ae456882d11c26146a038c04f006e00d4011817f001626ec0388c8d0aea164403d855900da1d8c5028a67134e011c3038203042206e40fa82c5013e1c7a03dca611342017455a407180161bcc7768ef31572335c568404f806e00d4013802302fe002c6eb89bb0e16378c37986c3191a15d45a5855900da1d8c502804f14cd01b65bc8402809f378c05e817f001601f45288a83157e2ffc432819310d500fe4e083a90e3e368c7544037809e00dc01f405f80aa14e201fc0350046005e3508e210016005c33c4037804e01540138b1f006a013c710802301e214e43848b83006e00fc0288db500da27d2027c027006a008c2c3805f009e2df458786fb131a278410889e2809f017c0138587006a008c005804f16fa36d40368a6513ea298c4cb8d95137101b603689a5157a0844559406d82fe002c37b8a011346270c023860704060b140dc404f80be00d401385871376008c7938ef3009e01b43798d6d135501b605e8a4b14ee2ae44ff8ab11342158421081dd10d61352027c02700be161c22080351df638ac013862d006a161c4dd8023017a05fc00586f3009e26ac16187c1008e181c10187b703722ccc15d8c8115d90186701813310d5017e58f8026809f002c2c8810b09e900d601381e7006a3bbc01a8bad00be013c01a80270046147c2488b0d00ba07a202fc03500de009a027c035175a009c453804f006a31fc013862d163e008c2488ef30d7a05fc0058d47008e1edc3de87bb16661f6441883ff058a1bcc56582cb1aa9013e01a8027186219e201ac035004e008c05e817f00161c34385852f009e36b464f861f007e335402f899714c60b441ff8be3106207e42f687e90e7616a409f858b01221c7202fc023004e013c6d68c9f0e16187c66a87f100bb05fc0058060809f00d4013870b0bea1c342978c31004604bc078804f00ba1bcc361832107de017c035c0ed0079017e6f1827d19aa2cac37b80bd02fe002c1fd8e45157a0ffc5f1843517d620b202ec04f004e00d46188023017a05fc09780f115520c8402e803d133e0c7c1688be280bb378c48b404f804e00d46188023025e03c458f8043807a16b4190403d864a0c9c1f68225038219b201bc0270c5a1bfc01180bd02fe002c0fd8a5f154a351c02384210f720f5458484d50a9e158439386c2806b00f47778027007a308c01a804f0046110463e86a102fe002c01b86fb175a0ffc4f38123059a26ba01ec027004600f42dd8e87008500f601a804f004e008c0bf83fb00720174297851f0e0600f400589fd15522a9c4cf82d107fe20b4596802880bb0fec013804f006a00e4011817f0016017402f805113ea263c502806185a206d202fc9fd1552297c553899f02a6080c1688047037101761fd8027009e00d401c80231bc6010e48b803d80a2239a01cc58d0a4e31f414886690e76110415b8cdf08a61c7c2db839303a900d6027802700460fec01e8043006a229c35e85990072014413989f5008e084c69c86f719b2062c50040518016005a01cc0390341013e01380230e16)) (q (ReplayFast.packedGroup 6 0xc1be89cd053a32fa005c6ed01be002449d800306ca002c0788ad7002e00fc5ea89ad157600645698cd714da007c01a8042803f037c0048abb031a26b456982d100161d8c203882d165a335c53680f1141600cc00f40199c022f146e3871e802f002406f800315b20dfc077400980060d9406f80f100120d1c1a580a1002e00641b58381143a057c0934019804228741b683690032049a010c3e700cd004e2ba8d3880131bb400986fb0011004e010801300060d9438f86570e42368c013800b143a283c71a836906d60834291867b036625944be898312fe25dc66d876305a218342a384070e821cea004c0210026000c1b280090e3e1c846d180270016008c4c68969015a0df42b889e1135e151c643820d0e760fa44f38cdf19ae175c69f870a80470084009800306ca002438f86570e42153c6d1802700160fec0be83e907ce012401c805319b615c471084770a8e152439d83630d26072c13a820d051a337c62586270bde02cc02c802301121d8c02882d11d6a101c255882f10622c243dd84d50462040a028c98f00a2267a011c02112d6008c4bd405980e225f2029c71f0e42368c453851f053500e632480390b0e15c4027c547191901260018365002600240be80210e3e1c846d1802707f603c4024804f0ae214e42a387090e76173c36a85e70c81013e07883fb00060d940098027001200840be804907ce035c0b9819b0526144c028891680930f9c1f4871f0e42368c26b8039035e15c423b85470a920d8c07481cb0ece09d4106828f0516132402c4039841e3a1c01c40218026000c1b281e10e4100260018009130a0dac1bc837d143a27a44e4829d08c90026001800906ee272418880128013009c4d4801300060d9400589e917b6008455b8acf031a0b443b18407105a2cb40048aab185e281c0248a1d06d227240a180fa80930f9c06940098026000c1b2871517b62adc0108acf0ec6009c4f480f1001228741b480b1139100264f4800908c9009e37d8013004e000c0788049009e014c50e836b0e160a640f240538262000c1b280f100b609e41068523111a089c4f389e313c2275c029896880b70d9438f87211b462c7c6f1870d0d2214e432685a8809f000c1b2871f1b46013c50e8a0f1c6a0dac106867b1b5a0a644bb85911919013e6eb800306ca1c7c027827f13c2275c4b4837d135e083429189e713c6014e3b180f4809f20346d68de30129012601381310026000c1b287210ad21c7c6d18e8f0026000c1b2802717b626ec02487210ad22f6c1fb89e1038e275c4d789e7031a12cc16687631b55012637b80d4804f009c0b1800280530364197402793d208a400183650bb5004e0098029004e004e001836501e2004c6778307143a086406440138de62b540098ad1126a2954545800306ca002c50485af13560b440248aad09fe03646178d63102e206459685750f0a1f6c3df882d009e29ac0298ab91c262daa029c51f19e22b0c5658d9b1b9d013e02380530201012656889ab05a2282400581ed157206342888e1319ae146c5358acb0a52189c467843d019a18bc03a403385a2146a014c003020a01ca013c00306f601a400140138dee1bcc009402381b232f4600401395aa2df4561400381be000c00983470696009c4d640138dda000c06f8c450006037c0198abb00462b4c00989ad193a29b41688511031a1d8c0058403106a223c22e88310fd21eec4178b0911e620b456b8a5712762a3c49c80f10de62b640148d49008200d45578043131202f42ac81db0be209445718be302aa02bc37b81f917e220ec3e187870ed604941308699054d010e1d581aa806b203c65f402981be000c0198abb00462b4c00989ad193a29b40c6800b0ec6100c4168b2d15ae03c45058029003f30bc5668aaf0a522542009c0df000600cc55d818d00462b4c3b1800b080620bc59d8ad7045200d456c8013131200fc62240138a2206343b1800b080620d4447845d10621eec4178b0911e620b406f800314ae2a3c05e855903b604e45b781031426007c51584d50a86004c0248ae10f1e1e5441c819700ca10ac32e82570d321f5a01fc3ab117900d606f800315762b4c2ab8e91185a1c2a019c00301be311400180df00462b4c56b8033135a1bcc56c8bd5131201746118a6c8067000c06f802782522b5a011c0df00062b5c00180df183d005e1a5833f0275000e0138003068e005c38586f71335005e01380030046005c078812f01420584021812c802f009c00180f102c20d1c0118c311342005c4d38763006619244cb84b30302266c3854033804e03c40018161068e008c050812d002e30c4097803d0de6016c093401782c2323a001c0030df63bbc011817f006a00cc00180f1002e009c0058e21042e21dc4ef89e513ce263403c8ebb0ec618042ba83ff03a61cec41684dd006f1a4c44d4003806a005c01380f100061c346fa870a8007009c0018017006a008c09780f10642085c1f7806a806700d40788027002e017c3864017804600d40138003002e327c6d6864900f61564005817f017a26ec385804f14ce265c3b182d100da2f8c2ba85ed0e75005e0138023002e00dc0198061007e14a42ac8511017a05fc03e88350df6279c3b188da80fb05fc005807c807f1564288817f001600fc03ec3ff0df63aea030c5590a2205fc6eb8061007f) (ReplayFast.packedGroup 6 0x27e7178c8280f301b419b88e5126600bc04a8471010200c40078c7d115a220c2dd80190d6e01e404f8d19179d027e0368203066e025449784710102003c40b88190f0a1efc0278c1705760b24439856507420f8a03cc3d70e7900be04a892f08de2394499802f00f224ac30f808e80f72394386893280f301b449d88e51266020403f8077006200ac007802d0d36080c03c88f7112a02844568597122a1d443198535125213bc63d8921113e15ec4758b91035a01ea03cc93b11ca24cc036807f006200b419b809f125218cc48a8e2f1242028c0368e2f00f101ee2a0838d126d00be04a892f010211c435c846f00da00c4017800f005a17cc00c807b122a02844508e2f124213cc472893300da38bc490807f006200b4051c5271e0d028649d88e5126601fc018802b001e00b444a88ad0b2e21140d3892080f7020404a84710d7200c401785f3003224ec49788e5126601b4015807b1252027c19b82e311ed027e036820318f6229440d808100fe01dc3728541071a1bc449b407b80da020404a84710d7200c401785f30032080c49d892f0d36027c47289330056003c216845908b612f427b85290a6a178445689211142228c400807a813f00c401785f50c0217cc495409b80e2220a03ac6070c2201d204bc435186a0d2204ac8e512662df4047409191ca1c2c499408f923a24a2044c6f700e9021e37989368107159c2b5882a80fb011c42a407b80da036404340798746248203ac92b0b7624a2039c00f1ca501c637b892880db3a34485406b80061ec200fc187003d01a61688a90803300647374067871601140cf8191061e01b2022c411082a0bcc187402384b60a1200cc60f0032008c51c892b0dfe00045668a990006256c79383931a122bbc0224019804628e42fe8ac90032280c50f83b31532000c4ad8bf5156601a4565870b0e1a01ac29a8a650dee2af431685d30d162b1c0338e470ec6087c4c0406b8bfa2b240118a390006256c5fa8ab30032280c50f83b30e1a1c7438f84f70a6a153c1b283a9075629944e28981030e0ce45638b7d00d5008e011839f00d22b2a037c70d0e1614d4320406d85c2103a00cc60f0032008e041830480332a643868019156614cc4ad8003004628e200cca990032008e1cf8f2680333c9c51c800312b61bfc0008acd06ca1c343858ef7075214d44c089c514ca01ac3168de3158e008c3b1818307620c8c0e4801880d71bdc55e40698de62a62033cacb0756019c774895a80cf28e40018a988013058400440498aba1d5c0244065882a103c0d2830e80b3038454d805900c32df454b405980b629744ce86f913ba01945508c9f153201643868bf50a5a2a545498067153e07bc59e820300c227ec08681091acd019e1cf8415021a0c1a02cc6f913ba017c17982e10f6206540a6807f05d226f415d899d0df227740328aa100b629741ed841113f60c3c0b48a171c32080c0ec86111236291c53784f70a6614b454a8a93049215ec21a8631063a01643d088a51146036c35387ef0fbe08e46208b1680cb1c2c032806105e60b8436d87b107c21cf2032c195034a2bcc3d84061882a017e1cf85c480bb1884357822280b718e4323405999ea1cda02bcb2f0659014e335828909061732028c57d023613945a7815a809f181c0b2404b94621ddc65140498cca0e1438c40438086175c18280450386004404086f7109e07cc1a64045860e0c1409a835d06c626cc1f58b1308ee071459085d10e4a024a021c305038a220a01fc5bf110500e67178a92806b061c1be840880670004550800312c500a60168114804f0ecc5e74023858a02fa00ccb7b1815002e25088b90d51002601180090032002c01380030d7a01bc1d48dad1b461c7c390867b1a46159c027401f8aba2cc200bc65f152d002e001800b0012005c4ce8dad003e2a4c54c897902fe26f41be80f11bc62a5c10b870d0e1603845e884f70bea0b3452e843506420ec41ff882d10da2ccc6cb85df03f21a4c193873b019a15d4272401f8016000c4bc89bd06fa002400f899c8043378c135401f800600840704017800626740058017001200cc00f803902fe000c1fd80f113f639345498035012e277405d80290a12387c6118a5c805303640144039800626f41be80218006375c52e8de318622a5c54a87630041007e005801e806b28745078c3a8067009c0044029805203f458587b70aea2d6a013c00301c1005e00b88b4803f000c4bc400b80060024005801f00de2672005c00b0047000c4ce402195be35c4126400b80062a7c01080091c96000c1fd800b163e18d40f88e8905f608544414021800626f40018019003e0e0c010800313f5008600180190012007c4ce89dd0042008c0a2818d00060fec31a870909ee009c54d87631c9a2e1406c8a931bae297425983391b56153c349871d0cae36e2013c1f7045e026a011c3b1076628741cc8bb11b461c7c2b4842f1a45008600189dd025e0fec59c8a950e3a2ec40258c23008a287454d8a931c9a30ec0b786f9152e352c073858b0ee216d458284cc803f052c4ce4019800600244ce801780060b7454f400b8dea2772004ca9d00070fec06f800306ca00240058347185622f44d6400b8012037c00589ed00060de44c48377139a0d9c02b400b81be0024001800b144e0db410e8ad88017002406f800b1312))) (q (q (ReplayFast.packedGroup 6 0x13403a8a9d1b662a7c385802101a22a6a010c04d00ea2a746d98a9f0042019450b8075153a354c4bc836b0e1a13dc385899d05a22a7c03487191c961574319809b020a29744a9803d02fe011c1ac406991c6238441b888f00d101d66548bcc809b3be4038826b0b9e1c2a015c6ff03e6019450b807512a634ec026897900560166518839b00b100ae3ac82d1020a061c015407580ca285c19b846314620db41d981a3105a2cb404c4069953a019450b836d0eb2354c385870d12f201a40828953001206744ce406989ee2a7400f8a5d113218fc4a98069133901c63748a9c80cb0e3c6a8403180621b8a030ca9b0e3e1c846d18673021101160168a9d05e200b454e804513ba1ba474c8a9e80bf080c023807d009e324c0eb82bd058e03ba02ccd351105011601684fc807302ec05f8038805b0184007c9dd0e1618b454b805f0e1618e452e863b133a277405786bd001e103c20a83b100b2254c01689fb19360092016c3d9060e01ec064402584060cdc5a1807c801f003c50b870b0c5a2a5c31d899d0bea02bc0408aa10d7a0aec174802f137a0764016841100ea0ec44fd8059004a254a016c2bb00e206540ae8953064a00944fd400f8e1618e452e863b133a27740578389060a003c0228307039a02cc016802f032a0322016c16f0712103c03283d1005a254c4fd80d9066e383c602807c80c31be403040818e161af4579809d010201641d884130db61cf204ec6390196254c04e8d730e19027603c863b133a18e452e862d152e02744de804703b217d405389fb066e2f046c687e4814f3084386409d8c5a2a5c31c8a5d0c76267403c80cf05d201fc20a8e09081e254c4fd83d700ae0f7c71780a7013a2a4c639827701ce0432067c39b0df2277201cc03914b9032e38580d1153e032c36a86830ce61cec0678d2281a318b472540cb8e3e1c7406580d51a461ab469c873d01a2102c371410d8d0e19d4691410b875625e2084c0d51a4504160728a9c82072c5407a40a5814a215a031c0a500c503f6052844681f702943b540f7814a1e1a07ac0a50efd03be0528c2881db029458c40eb83820252012c3c904060cdc487400d804a0544006408f811e01d2052c029014903a605f870c81cf1b5475f40a5814a29ea072c0c10e1901460ba805081c70d1c0a440e18c16061206fc763030501f6303807c80d30d1c03440dd8ec60932004c0f10011036e2cc859481b306a448f40d78332247a06ac567123d034e263891e81a316ac48f40cf8b16247a065c56b123d0306299891e817f149c48f40bb8a5e247a050c0a10645029637b8a6e80ff01fc20781a500ad01961c4806481332f3c69d40938662068a048c3470376360a004c2290011023e0478195005d023e03a840f07b20202033c325064603340fc81011aee1eda007c00f00cd011600780448113003c4c94065801e0192040c00f1d8d01fe0078a7480f7003c0c84077801e0b9a03ac00f07b501ce00782d880e3003c052406d801e29c2035c00f0ecd015e0078a5a8063003c16d402f801e1f42016c00f061d00a60078b26802f005c54d40118022003e007802f005100ae1d9851a8053003c03588a100ee020403f87b1017600a4421803100562fec43c402b8176003c42586fb0dfa022421a802b0fee2df404c402b80da080c472800f0e0a0004426833100ae22b4286807509660b443b1802b10e6061c2ac8dab16621a4c6f488868057003c3828057115a1d8c4728001109a01b4186808100fe00ac01680c7103e043c50e83f102de0ecc39e8693093100c60078077010201fc3d8806b114201c448e884f05ca02ec048870d017618b40408077060e118c0868764805302ec01485350c8e00c4319843080e3003c03b808100fe1ec403986fd073e024a035c077010201fc3d8800f05ca003c425806b10f202ec047880f1086011c038860700da080c02b8b7d0fee01dc040807f0f62000c38288ad066e118c2b282f9059208f43f687bf182e21cc1ce841502de0a5c5fc406b801e01ac42180bb1c76023a018c057017600a403b803100561c4422b8639099d01ae0078077010201fc03587b080af02ec040807f00ee003c03d85270a5e14cc43c87b11086228402b806b909601ac04c40bb91ca24ca037c5d700dd00662e080188163115400c405d80ba006201ec5d7007902be64f8018815b131400c40ab8c920062051c221003102862f68018813f175c320409b8c3e006204ac5d70449021e35780188107175c59040798c420062038cb7b003100a6040807f00ee1ec403880290d12021a035c09f00d900a601488ff00af003c017c88311ca24cc6f180708053003c0178705010201fc03b806b001e23940178095126601fc03b802b005a23dc03c805717ea045c0148d210361015e04a802f00f2015c00788e512662e8c04d4057805e11c403f8077005600b402b871d0ade020c0d8811080af0254497800f005e1c144838019010211c435b88e50002213403689371a32015c177407991ca11c42378933010214b4299891d125216ec35b800f0e0a23940008e93109900be4728933005e01e447b807b0a5a2394499802d00562254237807f0b2a003c441873f0de624dc5818da31b4e10343bc407991ca24cc017809508e211bc0408079122a247449485bb0a3e203c35b8e9280f3023c03680791242) (ReplayFast.packedGroup 6 0x80419380ed019a031405c80510205003604180f1061202cc00884d5026e04e40db801b083a0474006801701da1a8c05a402780160b141018331049208dc01381cd07f100c64368b3309be138c2ba80cd0e761a4c2f281f904060c9c500402f8dee00965be801e803b00fc1764003802a012c0188b7d0006007a00cc69501ca0054021804a802b2df400c873d07c200bc00a40198e162df436d8015802a1bdc0164015949a01344ac8015163e268c00c800500161c3420780af0e16015427b839d0bea298c4bf8047003a280419b82031bce2a9402280bf017a00dc60b401d881e0e7428e80af092e1ac4075866c80331bec0164015802a2c7c4d1401580ae0134114801d010e01e400a86e11d7e006200ec3dd14020ec44ac8337179e205c3c28203149a007400280c30dea2b0c02a870b0e1a298c2fa84f7007a011c02f8318803b0f7450083b112b20cdc5e788190f7e205c3c2820300ae022c4938a4d00161c3402a870b09ee298c2fa8e2f008e0094027805f154a03fc6498101003a0af40748045016e2c540bc80f4809b01fc57f8005073e010200ac05d015a0cea009c4770029002e003800b0026094a021c007000600c2004c6ff00020022020ce491585008654b8021146d00fe37b800680270224009403d84ca004a01dc279141d00e613c8690806f1ef418c878500bd003e386870b0e7a1cfc19286d509d205ac007871c8063254c1a880a8805700b454d4023958a000451b40218006256200ac6ad002a34e200fc0071759005639e816d01b5004e0148eb71385003e2a380da80171bcc00340099a62301a003c03f000e0bc454e4007800e2a5c00789bd005a28c458f899d03b20b140048bfb0e1602bc02a8a930bea297400589fb0662080c00a400b9dea1bfc003802d14620004550800900aa29740578bfb15261c3400789bd163e26741628a9712363ca477b8a1712f2283c00582b503920252005c0af086a1c2c2fa870d018213dc0ec86bd064e0c8c0668107076201b402883090116004c43a88710ffe1f6c6cb85df0402002c32e802280270c9c06684e10026020a00ac237189a365a004c00f137a001c0168a31163e26741628a9703b21af44a983470012007c52e804708be1fb43df86f1153e00844fd81e7133a254c1a386ff00022a8400a8061075625e401e817f019a35fa00ac347031a383c6bf80b3019a005401e40218dfe001c0168a310002003c4de8aa1163e26744a98009152e0d1c00f8a5d008e117c3f28b33165a17ec6ac401f80aa001a004c0af000f392c54f800714620e7c0078009010a0c12004c0071462392c54f839f16a5001e010895305e200045508a9d0012267454b8a9b0c1a003c4de81d9003e285c1b482cd0cc6246c523802b006229746bd87e70fe6001c142828900a6173412a8425006e038c0c4817f02ee018a01bca97001e26f454d82f1153a007c50b8001154200844a98009133a291c48d802b00620ec41d9873d13f61c2c04f80a0806302ec386402b868e18340ec8369059a198c3b1818d15220ab4416882f10660384020803b10221fcc00387dd050a014c2e681bd04b2096c12a876908521a4c41d873d01f603dc1d8812106ad008654b82f1003e2a740008aa11536003c4de870d09ee030444c876314ba037425988c7118a20dc4478e4b153e0084390871f1b46153c348859f0c9a3452010c00f137a285c1b48aa1059a042c3b18187080a2dfc6e5401f803e00045508a9d1536003c4de82cd16a626740108953068e00ac4bc821913f600c41bf8a9f0e4203cc0be85690ec606341d883eb02f6101c0708bc30e76297405580da8063003c54d802b12f208644fd89bd00620ec41154031868e0b34523803101262b7c0798a9e806318340ec8663105a20bc4188b2d0fe61fa414488d7047e023407e402b868e18344de82cd148e04bc1be817f02ce0ec41f3806b07fe27ec045882d10622cb43f488d701f9008654e80011542003c4de82cd103e010c38680b112f2059c0608a5d06fa0ec43b1818701ba35c4202401f8726171200bc11d023e0292007c00f0cae005c6d98a9e802f01c400b800f0cae01ea00bc00f0cae019450b8a9b004236cc54f801703e634ec2318a3106da00c41d389791bc626741688601005627ec385870d061218cc27b8a5d003e0ec419280cd020e254c1a380f8803f0b4454f86ff006e254c082818713e2007a01bc17f008e0242015c36d07660cc40154031801e195c6d98a9f16e2005a015cc270345008654d800f0cae36cc54f875900b2005a007c2ff009a01d454e8021005628c41cd800f153600c45508db300ee2a7c3ab80d701b201cc02b840e80631d1438f8a9e805701d454e8001004201345508db3153e1d6454d8b1f133a1d6c385870d020a02bc02a85f509ee02fc4a9803914ba2a4c1a389fb008e10d46a98979007a05fc0668067020201b41f787b701a600dc018402180ea2a740268021005628c46d9870b0e1a2a7c27b807d133a0d1c4a981051132354c52e897909d612cc0348a9a80fb2a7c0008aa1153a2c7c0b0863f153605640828a5d12f212cc275402180ea0084550800100f90086010807d946200ae1cd8d508043013403a8a9d1b662a7c01089fb00fa2a6c01582dd133900ae03a8a9d0056392a03ec04d00ea2a7403dcdb3153e01a65be8e4a8043)) (q (ReplayFast.packedGroup 4 0xe1fd887b1582000455f80030ec60394010400387f600840068a01001621ec5608001157e0b34001837d01ca2fec5528009000e1c3429a8a6301be0ec41d9824b143900260c38001157e0b34561855d0092238c4708837111e00d4004833114c61fec4d1400d87f6008443d8ac100022afc00180e5001a061c41a888f000e1c342ac8a2b0a6a298a006c87b1582002c0008abf059a000c1be80e5030e10141d8884f068621ec5608323001a028a001c3fb001e0c1c0018040801f003c01040059b46001438f40038756000a007c0c700050036000806e8013140459840078052007a002c64f0071000e43485dc8003000c025802d0de61af4001804b00561bdc5be86bd0006012c561800712fe00044ac802b000a2eb2003c3a51cc607d438f4005825e00043858edd0d85000e00186ff006600060148b1f00b6001400080af17f6039400186bd0056001c5628a6313462a943038203012d001e35e80070003000c37f804b004600045dc40078dee00aa002c695000e000c004804b0dee2804047839f1c9d000e00a804b003201540018025055e001458f800b0e1a2df427b852d015e1c2c00985f5005e298c4938a4d13462a9421a8e4f00621f343f2884910ca31040138a011dee3ca4007897f143a0ec40c3803b0ab210d400681f903fa) (ReplayFast.packedGroup 0 0x29003a000448889e2800318740208003146e0e7c00080050015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h58 h66 h73 h92 h106 h113 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z4044,Z924,Z924⟩,Z1628,Z2654⟩,⟨⟨(R u71 Z328 71),Z3754,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1092,Z4123,Z1092,Z1092⟩,(R u37 Z1909 37),Z2792⟩,⟨⟨Z571,Z3901,Z571,Z571⟩,(R Z1309 u25 25),Z2228,(R u58 Z3063 58)⟩,⟨⟨Z771,Z3975,Z771,Z771⟩,Z1516,Z2394,Z3331⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨Z958,Z4061,Z958,Z958⟩,Z1726,Z2678⟩,⟨⟨(R u71 Z366 71),Z3789,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z4139 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨Z612,Z3924,Z612,Z612⟩,(R (R Z1388 u89 89) u92 92),Z2248,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z799,Z3992,Z799,Z799⟩,Z1540,Z2457,Z3388⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,⟨Z997,Z4078,Z997,Z997⟩,(R Z1814 u97 97),Z2696⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1187,Z4155,Z1187,Z1187⟩,Z2054,Z2867⟩,⟨⟨Z691,Z3941,Z691,Z691⟩,Z1407,(R u37 Z2285 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z840 65),Z4010,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,(R u121 (R u113 Z2525 113) 121),Z3439⟩⟩,⟨⟨⟨Z267,Z3690,Z267,Z267⟩,⟨Z1038,Z4107,Z1038,Z1038⟩,(R u37 Z1874 37),Z2765⟩,⟨⟨Z515,Z3878,Z515,Z515⟩,Z1217,(R (R Z2193 u41 41) u59 59),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z740 71),Z3958,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1497 u125 125),Z2348,Z3283⟩,⟨⟨Z891,Z4027,Z891,Z891⟩,Z1589,(R (R Z2616 u49 49) u59 59),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z4048,Z932,Z932⟩,Z1632,Z2658⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3759,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1102,Z4127,Z1102,Z1102⟩,(R u101 Z1932 101),Z2796⟩,⟨⟨Z579,Z3905,Z579,Z579⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2232,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z775,Z3979,Z775,Z775⟩,Z1527,Z2409,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,Z4065,Z970,Z970⟩,Z1734,Z2682⟩,⟨⟨(R u71 Z370 71),Z3794,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z4143,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨Z635,Z3928,Z635,Z635⟩,(R (R Z1393 u89 89) u123 123),Z2257,Z3211⟩,⟨⟨Z804,Z3996,Z804,Z804⟩,Z1544,Z2462,Z3397⟩⟩,⟨⟨⟨Z164,Z3652,Z164,Z164⟩,⟨(R Z1018 u92 92),Z4087,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1831,(R u37 Z2716 37)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u106 106),Z3842,(R (R (R Z488 u66 66) u73 73) u106 106),(R (R (R Z488 u66 66) u73 73) u106 106)⟩,⟨Z1195,Z4159,Z1195,Z1195⟩,Z2058,Z2880⟩,⟨⟨Z703,Z3945,Z703,Z703⟩,Z1412,(R u101 Z2311 101),Z3268⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4014,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1566,Z2541,Z3446⟩⟩,⟨⟨⟨Z293,Z3710,Z293,Z293⟩,⟨(R Z1049 u5 5),Z4111,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u37 Z1885 37),Z2771⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,Z1223,Z2203,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z748 71),Z3962,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1502,Z2365,Z3317⟩,⟨⟨Z897,Z4031,Z897,Z897⟩,Z1594,(R u113 Z2624 113),Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3572,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z943,Z4053,Z943,Z943⟩,(R (R Z1655 u92 92) u128 128),Z2663⟩,⟨⟨(R u7 Z338 7),Z3763,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1123,Z4131,Z1123,Z1123⟩,(R u101 Z1937 101),Z2802⟩,⟨⟨Z594,Z3910,Z594,Z594⟩,Z1349,Z2236,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z787,Z3983,Z787,Z787⟩,Z1532,Z2420,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z4070 u106 106),Z982,Z982⟩,(R (R (R Z1763 u66 66) u97 97) u106 106),Z2686⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3810,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,⟨(R u71 Z1171 71),Z4147,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2026,Z2841⟩,⟨⟨Z662,Z3933,Z662,Z662⟩,Z1399,Z2267,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z808,Z4000,Z808,Z808⟩,Z1553,(R Z2482 u128 128),Z3425⟩⟩,⟨⟨⟨Z187,Z3660,Z187,Z187⟩,⟨(R Z1022 u92 92),Z4095,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1849,(R u101 Z2736 101)⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,⟨Z1200,Z4163,Z1200,Z1200⟩,Z2135,Z2884⟩,⟨⟨(R u7 Z716 7),Z3950,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1455,Z2330,Z3272⟩,⟨⟨Z868,Z4018,Z868,Z868⟩,Z1580,(R u113 Z2574 113),Z3454⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3721,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1064,(R Z4115 u106 106),Z1064,Z1064⟩,(R u101 Z1892 101),Z2780⟩,⟨⟨Z546,Z3886,Z546,Z546⟩,Z1227,(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z759,Z3966,Z759,Z759⟩,Z1506,(R Z2377 u106 106),Z3321⟩,⟨⟨Z905,Z4035,Z905,Z905⟩,Z1600,(R u113 Z2636 113),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z948,Z4057,Z948,Z948⟩,(R u37 (R u1 Z1672 1) 37),Z2667⟩,⟨⟨(R u7 Z344 7),Z3778,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1127,(R Z4135 u106 106),Z1127,Z1127⟩,Z1958,Z2810⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,(R (R Z1365 u25 25) u59 59),Z2241,(R Z3182 u61 61)⟩,⟨⟨Z794,Z3988,Z794,Z794⟩,Z1536,Z2435,Z3382⟩⟩,⟨⟨⟨Z154,Z3620,Z154,Z154⟩,⟨Z993,Z4074,Z993,Z993⟩,Z1788,Z2690⟩,⟨⟨Z447,Z3824,Z447,Z447⟩,⟨Z1177,Z4151,Z1177,Z1177⟩,Z2031,Z2856⟩,⟨⟨Z678,Z3937,Z678,Z678⟩,Z1403,(R Z2271 u106 106),Z3257⟩,⟨⟨(R u1 Z814 1),Z4005,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1557,(R Z2487 u128 128),Z3433⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3666,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1028,Z4103,Z1028,Z1028⟩,Z1867,Z2754⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,⟨Z1210,Z4167,Z1210,Z1210⟩,Z2177,Z2891⟩,⟨⟨(R u7 Z723 7),Z3954,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1473 u25 25) u61 61),Z2342,Z3279⟩,⟨⟨Z877,Z4023,Z877,Z877⟩,Z1584,Z2601,Z3477⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3733,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z4119,Z1076,Z1076⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2786⟩,⟨⟨Z567,Z3897,Z567,Z567⟩,Z1231,Z2224,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z765,(R Z3971 u106 106),Z765,Z765⟩,Z1512,Z2385,Z3326⟩,⟨⟨Z917,Z4040,Z917,Z917⟩,Z1604,Z2650,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4045,Z926,Z926⟩,Z1629,Z2655⟩,⟨⟨(R u71 Z330 71),Z3756,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1097,Z4124,Z1097,Z1097⟩,(R u37 Z1912 37),Z2793⟩,⟨⟨Z572,Z3902,Z572,Z572⟩,(R (R Z1335 u89 89) u92 92),Z2229,(R u58 Z3064 58)⟩,⟨⟨Z772,Z3976,Z772,Z772⟩,Z1517,Z2404,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4062,Z964,Z964⟩,Z1727,Z2679⟩,⟨⟨(R u71 Z367 71),Z3791,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z4140,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 (R u71 Z1988 71) 101),Z2819⟩,⟨⟨(R Z621 u5 5),Z3925,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2249,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z800,Z3993,Z800,Z800⟩,Z1541,Z2458,Z3390⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,⟨Z1000,Z4079,Z1000,Z1000⟩,(R Z1817 u97 97),Z2700⟩,⟨⟨Z456,Z3830,Z456,Z456⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,Z2055,Z2868⟩,⟨⟨Z696,Z3942,Z696,Z696⟩,Z1408,(R u37 Z2291 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z843 65),Z4011,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,(R u121 (R u113 Z2529 113) 121),Z3441⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3696,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,(R u37 Z1875 37),Z2766⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,Z1219,(R (R Z2194 u41 41) u59 59),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z742 71),Z3959,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1498 u89 89) u125 125),Z2349,Z3284⟩,⟨⟨Z892,Z4028,Z892,Z892⟩,Z1590,(R (R Z2618 u49 49) u59 59),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z4049,Z935,Z935⟩,Z1634,Z2659⟩,⟨⟨Z334,Z3760,Z334,Z334⟩,⟨Z1106,Z4128,Z1106,Z1106⟩,(R u101 Z1933 101),Z2797⟩,⟨⟨Z581,Z3906,Z581,Z581⟩,(R (R Z1339 u89 89) u122 122),Z2233,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z776,Z3980,Z776,Z776⟩,Z1529,Z2411,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4067,Z976,Z976⟩,Z1735,Z2683⟩,⟨⟨Z386,Z3801,Z386,Z386⟩,⟨(R u71 Z1163 71),Z4144,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2011,Z2830⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3930,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1395,Z2258,Z3219⟩,⟨⟨Z805,Z3997,Z805,Z805⟩,Z1545,Z2463,Z3401⟩⟩,⟨⟨⟨Z184,Z3654,Z184,Z184⟩,⟨Z1019,Z4089,Z1019,Z1019⟩,Z1842,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u106 106),Z3854,(R (R (R Z491 u66 66) u73 73) u106 106),(R (R (R Z491 u66 66) u73 73) u106 106)⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,Z2059,Z2881⟩,⟨⟨Z704,Z3946,Z704,Z704⟩,Z1413,(R u101 Z2317 101),Z3269⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4015,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1568,Z2560,Z3449⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3715,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1054,Z4112,Z1054,Z1054⟩,(R u37 (R Z1888 u5 5) 37),Z2772⟩,⟨⟨(R Z540 u73 73),Z3883,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1224,Z2205,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z749 71),Z3963,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1503,Z2369,Z3318⟩,⟨⟨Z899,Z4032,Z899,Z899⟩,Z1595,Z2626,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z944,Z4054,Z944,Z944⟩,(R (R Z1657 u92 92) u128 128),Z2664⟩,⟨⟨(R u7 Z339 7),Z3764,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,(R Z4132 u106 106),Z1124,Z1124⟩,(R u101 Z1939 101),Z2806⟩,⟨⟨(R Z595 u92 92),Z3915,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1358,Z2238,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z788,Z3984,Z788,Z788⟩,Z1533,Z2427,Z3372⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z989,Z4071,Z989,Z989⟩,Z1765,Z2687⟩,⟨⟨Z440,Z3820,Z440,Z440⟩,⟨(R u71 Z1172 71),Z4148,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2028,Z2843⟩,⟨⟨Z673,Z3934,Z673,Z673⟩,Z1400,Z2268,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z809,Z4001,Z809,Z809⟩,Z1554,(R Z2484 u128 128),Z3427⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3661,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1023,Z4097,Z1023,Z1023⟩,Z1850,(R u113 (R u101 Z2738 101) 113)⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨Z1202,Z4164,Z1202,Z1202⟩,(R u58 Z2136 58),Z2885⟩,⟨⟨(R u7 Z719 7),(R Z3951 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1461,Z2333,Z3273⟩,⟨⟨Z871,Z4019,Z871,Z871⟩,Z1581,Z2580,Z3455⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3722,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1067,Z4116,Z1067,Z1067⟩,(R u101 Z1895 101),Z2781⟩,⟨⟨Z547,Z3887,Z547,Z547⟩,Z1228,(R (R Z2220 u105 105) u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z761,Z3968,Z761,Z761⟩,Z1507,(R Z2380 u106 106),Z3322⟩,⟨⟨Z908,Z4036,Z908,Z908⟩,Z1601,(R Z2645 u123 123),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,Z4058,Z950,Z950⟩,Z1712,Z2668⟩,⟨⟨Z360,Z3784,Z360,Z360⟩,⟨Z1128,(R Z4136 u106 106),Z1128,Z1128⟩,(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨Z602,(R Z3921 u106 106),Z602,Z602⟩,(R Z1366 u59 59),Z2242,Z3204⟩,⟨⟨Z795,Z3989,Z795,Z795⟩,Z1537,Z2440,Z3384⟩⟩,⟨⟨⟨Z155,Z3632,Z155,Z155⟩,⟨Z994,Z4075,Z994,Z994⟩,Z1791,Z2691⟩,⟨⟨Z452,Z3826,Z452,Z452⟩,⟨Z1182,Z4152,Z1182,Z1182⟩,Z2034,Z2858⟩,⟨⟨Z679,Z3938,Z679,Z679⟩,Z1404,(R Z2273 u106 106),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z817 1),Z4007,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1558,(R u121 (R u113 Z2516 113) 121),Z3434⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,⟨Z1032,Z4104,Z1032,Z1032⟩,Z1868,Z2757⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,Z1212,Z2179,Z2892⟩,⟨⟨Z728,Z3955,Z728,Z728⟩,Z1476,Z2344,Z3280⟩,⟨⟨Z879,Z4024,Z879,Z879⟩,Z1585,Z2604,Z3479⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3742,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z4120,Z1079,Z1079⟩,Z1905,Z2788⟩,⟨⟨Z568,Z3898,Z568,Z568⟩,Z1232,Z2225,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z768,Z3972,Z768,Z768⟩,Z1513,Z2388,Z3327⟩,⟨⟨Z919,(R Z4041 u106 106),Z919,Z919⟩,Z1606,Z2651,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z4046,Z928,Z928⟩,Z1630,Z2656⟩,⟨⟨(R u71 Z331 71),Z3757,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1098,Z4125,Z1098,Z1098⟩,(R u37 Z1913 37),Z2794⟩,⟨⟨Z574,Z3903,Z574,Z574⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2230,(R u58 Z3066 58)⟩,⟨⟨Z773,Z3977,Z773,Z773⟩,Z1520,Z2406,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3599,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4063,Z966,Z966⟩,Z1728,Z2680⟩,⟨⟨(R u71 Z368 71),Z3792,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z4141,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨(R Z625 u5 5),Z3926,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2254,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z801,Z3994,Z801,Z801⟩,Z1542,Z2460,Z3393⟩⟩,⟨⟨⟨Z160,Z3647,Z160,Z160⟩,⟨Z1003,Z4082,Z1003,Z1003⟩,Z1818,(R u37 Z2703 37)⟩,⟨⟨Z458,Z3831,Z458,Z458⟩,⟨Z1193,Z4157,Z1193,Z1193⟩,Z2056,Z2869⟩,⟨⟨Z700,Z3943,Z700,Z700⟩,Z1410,(R (R Z2299 u41 41) u61 61),Z3266⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4012,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1564,(R u121 (R u113 Z2532 113) 121),Z3443⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3707,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1044 u5 5),Z4109,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 Z1876 37),Z2768⟩,⟨⟨Z525,Z3880,Z525,Z525⟩,Z1220,(R Z2195 u59 59),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z745 71),Z3960,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1500,Z2350,Z3288⟩,⟨⟨Z894,Z4029,Z894,Z894⟩,Z1591,(R Z2619 u59 59),Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3566,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z938,Z4050,Z938,Z938⟩,Z1635,Z2660⟩,⟨⟨(R u7 Z335 7),Z3761,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,Z4129,Z1109,Z1109⟩,(R u101 Z1934 101),Z2798⟩,⟨⟨Z585,Z3908,Z585,Z585⟩,Z1341,Z2234,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z777,Z3981,Z777,Z777⟩,Z1530,Z2414,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4068,Z977,Z977⟩,Z1750,Z2684⟩,⟨⟨(R u1 Z392 1),Z3803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z4145,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2022,Z2834⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3931,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1396,Z2259,Z3231⟩,⟨⟨Z806,Z3998,Z806,Z806⟩,Z1546,Z2468,Z3422⟩⟩,⟨⟨⟨Z185,Z3656,Z185,Z185⟩,⟨(R Z1020 u92 92),Z4091,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1843,(R u101 Z2729 101)⟩,⟨⟨Z493,Z3858,Z493,Z493⟩,⟨Z1197,Z4161,Z1197,Z1197⟩,Z2060,Z2882⟩,⟨⟨Z705,Z3948,Z705,Z705⟩,Z1414,(R (R Z2325 u105 105) u125 125),Z3270⟩,⟨⟨Z864,Z4016,Z864,Z864⟩,Z1569,(R Z2564 u49 49),Z3451⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3716,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1056,Z4113,Z1056,Z1056⟩,(R u101 Z1889 101),Z2773⟩,⟨⟨(R Z541 u73 73),Z3884,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1225,(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z751 71),Z3964,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1504,Z2371,Z3319⟩,⟨⟨Z901,Z4033,Z901,Z901⟩,Z1597,Z2627,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z4055,Z945,Z945⟩,(R (R Z1658 u92 92) u128 128),Z2665⟩,⟨⟨(R u7 Z340 7),Z3775,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,(R Z4133 u106 106),Z1125,Z1125⟩,(R u101 Z1940 101),Z2807⟩,⟨⟨(R Z596 u92 92),Z3916,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1363 u25 25) u59 59),Z2239,Z3158⟩,⟨⟨Z790,Z3985,Z790,Z790⟩,Z1534,Z2430,Z3373⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z991,Z4072,Z991,Z991⟩,Z1773,Z2688⟩,⟨⟨Z443,Z3821,Z443,Z443⟩,⟨(R u71 Z1174 71),Z4149,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2029,Z2850⟩,⟨⟨Z674,Z3935,Z674,Z674⟩,Z1401,Z2269,(R Z3236 u59 59)⟩,⟨⟨Z810,Z4002,Z810,Z810⟩,Z1555,(R Z2485 u128 128),Z3430⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3663,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1025,Z4099,Z1025,Z1025⟩,Z1852,(R u101 Z2742 101)⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨Z1205,Z4165,Z1205,Z1205⟩,(R Z2139 u41 41),Z2886⟩,⟨⟨(R u7 Z720 7),Z3952,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1469 u25 25) u61 61),Z2340,Z3274⟩,⟨⟨Z875,Z4020,Z875,Z875⟩,Z1582,(R Z2593 u122 122),Z3458⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3724,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1072 u69 69),Z4117,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1896 101),Z2783⟩,⟨⟨Z548,Z3895,Z548,Z548⟩,Z1229,(R (R Z2222 u105 105) u123 123),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z762,Z3969,Z762,Z762⟩,Z1508,Z2382,Z3323⟩,⟨⟨(R Z913 u66 66),Z4038,(R Z913 u66 66),(R Z913 u66 66)⟩,Z1602,Z2647,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z952,Z4059,Z952,Z952⟩,Z1723,Z2673⟩,⟨⟨(R u71 Z362 71),Z3786,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z4137 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨Z605,(R Z3922 u106 106),Z605,Z605⟩,(R (R Z1367 u25 25) u59 59),Z2243,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z797,(R Z3990 u106 106),Z797,Z797⟩,Z1538,Z2442,Z3385⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨Z995,Z4076,Z995,Z995⟩,Z1799,Z2692⟩,⟨⟨Z453,Z3827,Z453,Z453⟩,⟨Z1183,Z4153,Z1183,Z1183⟩,Z2048,Z2859⟩,⟨⟨Z685,Z3939,Z685,Z685⟩,Z1405,(R Z2275 u106 106),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z823 1),(R Z4008 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1559,(R u121 (R u113 Z2519 113) 121),Z3436⟩⟩,⟨⟨⟨Z261,Z3670,Z261,Z261⟩,⟨Z1034,(R Z4105 u106 106),Z1034,Z1034⟩,Z1869,Z2760⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,Z1213,Z2188,Z2897⟩,⟨⟨(R u71 Z736 71),Z3956,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1495 u89 89) u125 125),Z2345,Z3281⟩,⟨⟨Z880,(R Z4025 u106 106),Z880,Z880⟩,Z1586,Z2613,Z3481⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3752,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1085,Z4121,Z1085,Z1085⟩,(R u37 Z1906 37),Z2790⟩,⟨⟨Z569,Z3899,Z569,Z569⟩,Z1234,Z2226,(R u58 Z2972 58)⟩,⟨⟨Z769,Z3973,Z769,Z769⟩,Z1514,Z2389,Z3328⟩,⟨⟨Z921,Z4042,Z921,Z921⟩,Z1609,Z2652,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,Z4047,Z930,Z930⟩,Z1631,Z2657⟩,⟨⟨(R u71 Z332 71),Z3758,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1099,Z4126,Z1099,Z1099⟩,(R u37 Z1915 37),Z2795⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2231,(R Z3077 u59 59)⟩,⟨⟨Z774,Z3978,Z774,Z774⟩,Z1525,Z2408,Z3338⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4064,Z969,Z969⟩,Z1730,Z2681⟩,⟨⟨(R u71 Z369 71),Z3793,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1151,Z4142,Z1151,Z1151⟩,(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨Z628,Z3927,Z628,Z628⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2255,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z803,Z3995,Z803,Z803⟩,Z1543,Z2461,Z3395⟩⟩,⟨⟨⟨Z161,Z3651,Z161,Z161⟩,⟨(R Z1017 u92 92),(R Z4085 u106 106),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1830,(R u37 Z2710 37)⟩,⟨⟨Z478,Z3832,Z478,Z478⟩,⟨Z1194,Z4158,Z1194,Z1194⟩,Z2057,Z2875⟩,⟨⟨Z701,Z3944,Z701,Z701⟩,Z1411,(R u101 Z2304 101),Z3267⟩,⟨⟨(R u65 Z849 65),Z4013,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1565,(R u113 (R Z2537 u97 97) 113),Z3445⟩⟩,⟨⟨⟨Z287,Z3708,Z287,Z287⟩,⟨(R Z1046 u5 5),Z4110,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1883 37),Z2769⟩,⟨⟨Z526,Z3881,Z526,Z526⟩,Z1222,Z2201,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z746 71),Z3961,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1501,Z2358,Z3290⟩,⟨⟨Z895,Z4030,Z895,Z895⟩,Z1592,(R u113 Z2621 113),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z4051,Z940,Z940⟩,(R (R Z1654 u92 92) u128 128),Z2662⟩,⟨⟨(R u7 Z337 7),Z3762,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z4130,Z1112,Z1112⟩,(R u101 Z1936 101),Z2799⟩,⟨⟨(R Z593 u92 92),Z3909,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1347,Z2235,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z778,Z3982,Z778,Z778⟩,Z1531,Z2418,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4069,Z981,Z981⟩,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2685⟩,⟨⟨(R u1 Z398 1),Z3808,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z4146,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2025,Z2837⟩,⟨⟨Z652,Z3932,Z652,Z652⟩,Z1397,Z2266,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z807,Z3999,Z807,Z807⟩,Z1547,Z2474,Z3424⟩⟩,⟨⟨⟨Z186,Z3658,Z186,Z186⟩,⟨(R Z1021 u92 92),Z4093,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1844,(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨Z494,Z3859,Z494,Z494⟩,⟨Z1199,Z4162,Z1199,Z1199⟩,Z2061,Z2883⟩,⟨⟨(R u7 Z710 7),Z3949,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2329,Z3271⟩,⟨⟨Z865,Z4017,Z865,Z865⟩,Z1579,(R u113 Z2568 113),Z3452⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3719,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R Z4114 u106 106),Z1058,Z1058⟩,(R u101 Z1891 101),Z2774⟩,⟨⟨(R Z545 u73 73),Z3885,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1226,(R Z2218 u105 105),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z758,Z3965,Z758,Z758⟩,Z1505,Z2375,Z3320⟩,⟨⟨Z903,Z4034,Z903,Z903⟩,Z1598,(R u113 Z2632 113),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3577,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z947,(R Z4056 u106 106),Z947,Z947⟩,(R u37 (R u1 Z1666 1) 37),Z2666⟩,⟨⟨(R u7 Z341 7),Z3776,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1126,(R Z4134 u106 106),Z1126,Z1126⟩,(R u101 Z1941 101),Z2808⟩,⟨⟨(R Z597 u92 92),Z3918,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1364 u25 25) u59 59),Z2240,(R u58 Z3175 58)⟩,⟨⟨Z791,Z3987,Z791,Z791⟩,Z1535,Z2432,Z3375⟩⟩,⟨⟨⟨Z153,Z3619,Z153,Z153⟩,⟨Z992,Z4073,Z992,Z992⟩,Z1787,Z2689⟩,⟨⟨Z444,Z3823,Z444,Z444⟩,⟨(R u71 Z1175 71),Z4150,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2030,Z2855⟩,⟨⟨Z675,Z3936,Z675,Z675⟩,Z1402,(R Z2270 u106 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z811,Z4003,Z811,Z811⟩,Z1556,(R Z2486 u128 128),Z3432⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3665,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1027,Z4101,Z1027,Z1027⟩,Z1866,Z2753⟩,⟨⟨Z500,Z3864,Z500,Z500⟩,⟨Z1209,Z4166,Z1209,Z1209⟩,Z2170,Z2888⟩,⟨⟨(R u7 Z722 7),Z3953,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1470 u25 25) u61 61),Z2341,Z3278⟩,⟨⟨Z876,Z4022,Z876,Z876⟩,Z1583,Z2594,Z3463⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3725,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),Z4118,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1901 101),Z2784⟩,⟨⟨Z555,Z3896,Z555,Z555⟩,Z1230,Z2223,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z764,Z3970,Z764,Z764⟩,Z1511,Z2383,Z3324⟩,⟨⟨(R Z915 u66 66),Z4039,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1603,Z2648,Z3527⟩⟩⟩,⟨⟨⟨⟨Z61,Z3591,Z61,Z61⟩,⟨Z954,Z4060,Z954,Z954⟩,Z1724,Z2675⟩,⟨⟨(R u71 Z365 71),Z3787,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z4138 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨Z609,Z3923,Z609,Z609⟩,Z1384,Z2245,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z798,Z3991,Z798,Z798⟩,Z1539,Z2456,Z3386⟩⟩,⟨⟨⟨Z157,Z3635,Z157,Z157⟩,⟨Z996,Z4077,Z996,Z996⟩,(R Z1813 u97 97),Z2693⟩,⟨⟨Z454,Z3828,Z454,Z454⟩,⟨Z1184,Z4154,Z1184,Z1184⟩,Z2053,Z2862⟩,⟨⟨Z690,Z3940,Z690,Z690⟩,Z1406,Z2276,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4009,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1560,(R u121 (R u113 Z2523 113) 121),Z3437⟩⟩,⟨⟨⟨Z264,Z3689,Z264,Z264⟩,⟨Z1036,Z4106,Z1036,Z1036⟩,Z1870,Z2764⟩,⟨⟨Z514,Z3875,Z514,Z514⟩,Z1215,(R (R Z2191 u41 41) u59 59),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z739 71),Z3957,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1496 u89 89) u125 125),Z2347,Z3282⟩,⟨⟨Z882,Z4026,Z882,Z882⟩,Z1588,(R (R Z2615 u49 49) u59 59),Z3485⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3753,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1087,Z4122,Z1087,Z1087⟩,(R u37 Z1907 37),Z2791⟩,⟨⟨Z570,Z3900,Z570,Z570⟩,Z1288,Z2227,Z3052⟩,⟨⟨Z770,Z3974,Z770,Z770⟩,Z1515,Z2392,Z3330⟩,⟨⟨Z922,Z4043,Z922,Z922⟩,Z1627,Z2653,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
