import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2483111 : Store4 := (node (node (node (node (node (lf 286725) (lf 140200686117039) (lf 140203773485231) (lf 286725)) (node (lf 7748434236364146507923) (lf 14832738445) (lf 1040449) (lf 7748434236364146507923)) (node (lf 123705863954585) (lf 123709622395033) (lf 3309935) (lf 123705863954585)) (node (lf 90673421238059478307651620) (lf 1603336999258325028) (lf 109963242962996) (lf 90673421238059478307651620))) (node (node (lf 13221568645) (lf 680003) (lf 1085497268139327664) (lf 13221568645)) (node (lf 117110136316053) (lf 123709085524113) (lf 3211535) (lf 117110136316053)) (node (lf 15235080355) (lf 123709890928845) (lf 12080021511) (lf 15235080355)) (node (lf 12953460911) (lf 9076870068535266164902) (lf 1695798) (lf 12953460911))) (node (node (lf 10268778629) (lf 125908377247941) (lf 1126035161941164210) (lf 10268778629)) (node (lf 720660063086346376) (lf 14698569875) (lf 3547567) (lf 720660063086346376)) (node (lf 99517413499013) (lf 140202833862815) (lf 16912539772) (lf 99517413499013)) (node (lf 12148170915) (lf 16846266603) (lf 125357211287616) (lf 12148170915))) (node (node (lf 927837191354318982) (lf 8560262138234951729288) (lf 139105000063196) (lf 927837191354318982)) (node (lf 121506840682645) (lf 1540282755446358086) (lf 3490135) (lf 121506840682645)) (node (lf 15637717129) (lf 1013431976446263456) (lf 125354526933016) (lf 15637717129)) (node (lf 450585) (lf 139104396091597) (lf 138551887888456) (lf 450585)))) (node (node (node (lf 1335429) (lf 864796144299262110) (lf 1974385) (lf 1335429)) (node (lf 46731190542357) (lf 909391) (lf 925793) (lf 46731190542357)) (node (lf 106113677893777) (lf 16846135515) (lf 3391859) (lf 106113677893777)) (node (lf 792728653582860428) (lf 1062977070778040484) (lf 123157382692916) (lf 792728653582860428))) (node (node (lf 13221666949) (lf 1859779) (lf 679987) (lf 13221666949)) (node (lf 7822230220957683957892) (lf 8855378520966094717072) (lf 3359011) (lf 7822230220957683957892)) (node (lf 55528357404707) (lf 139103322218653) (lf 12886007872) (lf 55528357404707)) (node (lf 16174686381) (lf 15638257893) (lf 15301640246) (lf 16174686381))) (node (node (lf 13490135177) (lf 8412670172895966150788) (lf 139654554501334) (lf 13490135177)) (node (lf 972865490711117960) (lf 1531274456545771540) (lf 3195211) (lf 972865490711117960)) (node (lf 56628540137507) (lf 1843297) (lf 98966247473176) (lf 56628540137507)) (node (lf 11363464594523139899412) (lf 1941613) (lf 1597519) (lf 11363464594523139899412))) (node (node (lf 11879456905) (lf 1794253) (lf 2089087) (lf 11879456905)) (node (lf 10805829787) (lf 8191327264458147414166) (lf 3391845) (lf 10805829787)) (node (lf 127554490237064) (lf 6778806307) (lf 139648178307096) (lf 127554490237064)) (node (lf 1531963) (lf 130307497500845) (lf 138552827412566) (lf 1531963)))) (node (node (node (lf 1335443) (lf 532529) (lf 132507192107185) (lf 1335443)) (node (lf 99516071190675) (lf 1958095) (lf 3227907) (lf 99516071190675)) (node (lf 123708011454617) (lf 51133398294557) (lf 3187075) (lf 123708011454617)) (node (lf 11879702699) (lf 1612349146651181126) (lf 138550545711156) (lf 11879702699))) (node (node (lf 319495) (lf 55530236715013) (lf 2023635) (lf 319495)) (node (lf 118207768879251) (lf 5704933395) (lf 3227943) (lf 118207768879251)) (node (lf 15369281699) (lf 9298167940976811278492) (lf 1695879) (lf 15369281699)) (node (lf 16174686353) (lf 16175145189) (lf 17046683702) (lf 16174686353))) (node (node (lf 86321394720901) (lf 8486466157489704943750) (lf 16980599019) (lf 86321394720901)) (node (lf 837756402579759250) (lf 121510599237781) (lf 3342673) (lf 837756402579759250)) (node (lf 15503515811) (lf 123710025212065) (lf 10201096216) (lf 15503515811)) (node (lf 99517749035156) (lf 139104396091627) (lf 15033983072) (lf 99517749035156))) (node (node (lf 14027202705) (lf 1925339) (lf 1148555360443678910) (lf 14027202705)) (node (lf 10671579287) (lf 9076798001593970114710) (lf 3539301) (lf 10671579287)) (node (lf 58827831877675) (lf 15369789603) (lf 98967589650476) (lf 58827831877675)) (node (lf 1126004372998078618) (lf 1957999) (lf 1126004372998078618) (lf 1126004372998078618)))) (node (node (node (lf 872488965) (lf 106115624206496) (lf 1085498367919587536) (lf 872488965)) (node (lf 86321931657349) (lf 101553901350691461298487312) (lf 3547567) (lf 86321931657349)) (node (lf 87650737709102135901454371) (lf 139103322218715) (lf 10200743943) (lf 87650737709102135901454371)) (node (lf 11745452199) (lf 9076870068535266394310) (lf 548918) (lf 11745452199))) (node (node (lf 1368199) (lf 125907840344261) (lf 2056371) (lf 1368199)) (node (lf 1253401) (lf 14698586323) (lf 3506485) (lf 1253401)) (node (lf 15369347237) (lf 69825498701855) (lf 15301927012) (lf 15369347237)) (node (lf 3959873587) (lf 7315742763) (lf 13893107776) (lf 3959873587))) (node (node (lf 9961593105864873607174) (lf 1477224663142137864) (lf 17114816731) (lf 9961593105864873607174)) (node (lf 15944730714125) (lf 990910679573217428) (lf 3490133) (lf 15944730714125)) (node (lf 11879637129) (lf 123709890896033) (lf 13892780056) (lf 11879637129)) (node (lf 3691307031) (lf 139104127639725) (lf 16912449603) (lf 3691307031))) (node (node (lf 10403094675) (lf 15906513101) (lf 1040509) (lf 10403094675)) (node (lf 14966841503) (lf 123709622509721) (lf 3506535) (lf 14966841503)) (node (lf 1417261) (lf 8634112179769926238370) (lf 102266661453876) (lf 1417261)) (node (lf 68723570745373) (lf 140203907735783) (lf 68723570745373) (lf 68723570745373))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200686117023) (lf 140203773452463) (lf 9518817198302440767492)) (node (lf 1220629) (lf 15906480269) (lf 1024113) (lf 1220629)) (node (lf 123708011454623) (lf 8255168603) (lf 3342703) (lf 123708011454623)) (node (lf 90673421238059478307651596) (lf 1603340847750348836) (lf 12080242740) (lf 90673421238059478307651596))) (node (node (lf 10000375941) (lf 1614019) (lf 1007715) (lf 10000375941)) (node (lf 99516339626117) (lf 132505178546321) (lf 3244303) (lf 99516339626117)) (node (lf 15235113123) (lf 139103322218709) (lf 12080701492) (lf 15235113123)) (node (lf 16174686383) (lf 9076870067985174806694) (lf 14227767350) (lf 16174686383))) (node (node (lf 13490004101) (lf 125908377182341) (lf 17114783975) (lf 13490004101)) (node (lf 972865490711134356) (lf 1744981) (lf 3408201) (lf 972865490711134356)) (node (lf 125906229436549) (lf 140202699612375) (lf 17046757502) (lf 125906229436549)) (node (lf 12148170899) (lf 15906726059) (lf 131954281152576) (lf 12148170899))) (node (node (lf 3288473609) (lf 8560262142083443769480) (lf 16980590828) (lf 3288473609)) (node (lf 720662262378037388) (lf 1540278906820018198) (lf 3318163) (lf 720662262378037388)) (node (lf 15637815433) (lf 1013430876934635680) (lf 126454038577176) (lf 15637815433)) (node (lf 532533) (lf 139104396091565) (lf 14228774996) (lf 532533)))) (node (node (node (lf 1597573) (lf 1144019321196232862) (lf 7584211025) (lf 1597573)) (node (lf 29139004465157) (lf 1712335) (lf 925761) (lf 29139004465157)) (node (lf 123708011454621) (lf 14832853147) (lf 3506547) (lf 123708011454621)) (node (lf 4228243495) (lf 1044961022799544484) (lf 125356405981236) (lf 4228243495))) (node (node (lf 13221798021) (lf 1613893) (lf 1666398938913718322) (lf 13221798021)) (node (lf 1237015) (lf 1728595) (lf 3391779) (lf 1237015)) (node (lf 55528894341157) (lf 139103053717709) (lf 1597575) (lf 55528894341157)) (node (lf 132504104607917) (lf 132506789404873) (lf 15435874358) (lf 132504104607917))) (node (node (lf 7379382255801213173892) (lf 56630687899719) (lf 8255266875) (lf 7379382255801213173892)) (node (lf 32437673631771) (lf 1531270608053633044) (lf 3244363) (lf 32437673631771)) (node (lf 56628540203047) (lf 6510338129) (lf 10200989720) (lf 56628540203047)) (node (lf 99517816152213) (lf 59930565189677) (lf 1695939) (lf 99517816152213))) (node (node (lf 14026940553) (lf 1925325) (lf 140204310388927) (lf 14026940553)) (node (lf 10805829783) (lf 9076798002144061571222) (lf 3424613) (lf 10805829783)) (node (lf 127555161342088) (lf 6913024035) (lf 98966515908636) (lf 127555161342088)) (node (lf 94905178124558541550665770) (lf 8855504637150434525356) (lf 131956697071716) (lf 94905178124558541550665770)))) (node (node (node (lf 1597587) (lf 12953567408) (lf 132507057856721) (lf 1597587)) (node (lf 117108257235091) (lf 1712209) (lf 3252619) (lf 117108257235091)) (node (lf 123708011454609) (lf 53332555767837) (lf 3219847) (lf 123708011454609)) (node (lf 11879702695) (lf 1612349146651181094) (lf 139650057355316) (lf 11879702695))) (node (node (lf 581639) (lf 55531042086981) (lf 2023603) (lf 581639)) (node (lf 118208171548823) (lf 6107619411) (lf 3309863) (lf 118208171548823)) (node (lf 99517413499043) (lf 9298154428528259072156) (lf 14228185172) (lf 99517413499043)) (node (lf 132504104607889) (lf 15638241481) (lf 138550948364346) (lf 132504104607889))) (node (node (lf 918828891648401540) (lf 1646665) (lf 16980599003) (lf 918828891648401540)) (node (lf 981871590655615122) (lf 119311307415701) (lf 3375445) (lf 981871590655615122)) (node (lf 15503581351) (lf 123710025179345) (lf 13087473688) (lf 15503581351)) (node (lf 99517749035156) (lf 132507057873069) (lf 15302418532) (lf 99517749035156))) (node (node (lf 7674638256168252833928) (lf 1053962173398220994) (lf 1148555360443547838) (lf 7674638256168252833928)) (node (lf 12819095707) (lf 123709622509781) (lf 3359079) (lf 12819095707)) (node (lf 129204361715875) (lf 15772475619) (lf 11543167020) (lf 129204361715875)) (node (lf 1126002723126591642) (lf 110621361578709332567638062) (lf 1126002723126591642) (lf 1126002723126591642)))) (node (node (node (lf 2483200005) (lf 12953452704) (lf 1085498367919587504) (lf 2483200005)) (node (lf 99516339658901) (lf 132506252353741) (lf 3178761) (lf 99516339658901)) (node (lf 11208532131) (lf 123709890977949) (lf 10201653272) (lf 11208532131)) (node (lf 12819226791) (lf 9076870068535266394278) (lf 1597494) (lf 12819226791))) (node (node (lf 1630343) (lf 125908377215173) (lf 1859795) (lf 1630343)) (node (lf 88520954929301) (lf 14295916691) (lf 3522869) (lf 88520954929301)) (node (lf 12148056197) (lf 140202833862875) (lf 15436144742) (lf 12148056197)) (node (lf 3959840803) (lf 7449960547) (lf 116561118134336) (lf 3959840803))) (node (node (lf 1302673) (lf 119310502109321) (lf 17114816699) (lf 1302673)) (node (lf 85837127663780156267462668) (lf 972894631594852500) (lf 3539285) (lf 85837127663780156267462668)) (node (lf 15637733513) (lf 1013431976714764496) (lf 116558433779736) (lf 15637733513)) (node (lf 4362526773) (lf 139104396091621) (lf 16913031292) (lf 4362526773))) (node (node (lf 14161191059) (lf 14832738501) (lf 8523849841) (lf 14161191059)) (node (lf 53328528777241) (lf 123709622493385) (lf 3162479) (lf 53328528777241)) (node (lf 59927477723173) (lf 1876069) (lf 105565196386356) (lf 59927477723173)) (node (lf 106115691405487) (lf 132507192058031) (lf 106115691405487) (lf 106115691405487))))) (node (node (node (node (lf 1106053) (lf 140200551866543) (lf 8855513644349823500462) (lf 1106053)) (node (lf 29139004465171) (lf 663631) (lf 1024097) (lf 29139004465171)) (node (lf 106113677893785) (lf 14967087323) (lf 3482023) (lf 106113677893785)) (node (lf 90673421238057828838834188) (lf 130307766132901) (lf 13893009460) (lf 90673421238057828838834188))) (node (node (lf 11074117765) (lf 1630403) (lf 1007699) (lf 11074117765)) (node (lf 117110136283269) (lf 132506252353681) (lf 3293455) (lf 117110136283269)) (node (lf 8338730055520019054755) (lf 123709890928797) (lf 442375) (lf 8338730055520019054755)) (node (lf 132504104607919) (lf 132506789404901) (lf 14362001462) (lf 132504104607919))) (node (node (lf 10268844169) (lf 7822338331541218279556) (lf 17114783959) (lf 10268844169)) (node (lf 972861642219094152) (lf 46734814781461) (lf 3457353) (lf 972861642219094152)) (node (lf 1368103) (lf 140202699612319) (lf 85772107743256) (lf 1368103)) (node (lf 837768498751226002) (lf 15772442795) (lf 138551351017536) (lf 837768498751226002))) (node (node (lf 5435957257) (lf 8560262142083443753096) (lf 16980590812) (lf 5435957257)) (node (lf 990879889489035404) (lf 1540282755446259734) (lf 3514795) (lf 990879889489035404)) (node (lf 96768164659336) (lf 6913040483) (lf 131951596797976) (lf 96768164659336)) (node (lf 434201) (lf 139104127590605) (lf 15302516836) (lf 434201)))) (node (node (node (lf 1204359) (lf 1581121) (lf 132507192107241) (lf 1204359)) (node (lf 46731190509573) (lf 1695943) (lf 794689) (lf 46731190509573)) (node (lf 106113677861009) (lf 9224371956933029675162) (lf 3252619) (lf 106113677861009)) (node (lf 7449468967) (lf 1062975421309026468) (lf 126455917625396) (lf 7449468967))) (node (node (lf 7231862348606289805445) (lf 55530505183301) (lf 2056439) (lf 7231862348606289805445)) (node (lf 47832446984211) (lf 5839167571) (lf 3522851) (lf 47832446984211)) (node (lf 55528357404677) (lf 139103053652125) (lf 13422878792) (lf 55528357404677)) (node (lf 12953460881) (lf 16175145191) (lf 16107044918) (lf 12953460881))) (node (node (lf 24740957921293) (lf 7896134315035445444742) (lf 8255135803) (lf 24740957921293)) (node (lf 32437539397651) (lf 1531274456545656852) (lf 3342667) (lf 32437539397651)) (node (lf 10846928735012479320070) (lf 123710025212121) (lf 102264782405656) (lf 10846928735012479320070)) (node (lf 12148162724) (lf 59930162339885) (lf 14228676692) (lf 12148162724))) (node (node (lf 11879587985) (lf 1794243) (lf 140203773386943) (lf 11879587985)) (node (lf 12819112095) (lf 9076770979996205891734) (lf 3457381) (lf 12819112095)) (node (lf 127555161325704) (lf 15504023779) (lf 10469425180) (lf 127555161325704)) (node (lf 94905178115550791936065562) (lf 9298240007368015970476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)))) (node (node (node (lf 1597603) (lf 12953567392) (lf 132507057856689) (lf 1597603)) (node (lf 99516339626131) (lf 53331750395977) (lf 3326211) (lf 99516339626131)) (node (lf 8264866511433774596240) (lf 51132995575837) (lf 3416479) (lf 8264866511433774596240)) (node (lf 12819243183) (lf 1612345298024710182) (lf 12482723894) (lf 12819243183))) (node (node (lf 1122439) (lf 55531042021381) (lf 2056419) (lf 1122439)) (node (lf 711652314142883974) (lf 5839151123) (lf 3326247) (lf 711652314142883974)) (node (lf 125906229436579) (lf 69825498701915) (lf 14362402902) (lf 125906229436579)) (node (lf 3691421747) (lf 16175145161) (lf 13087801408) (lf 3691421747))) (node (node (lf 918828892453732493) (lf 1477224663142154308) (lf 16980598971) (lf 918828892453732493)) (node (lf 981886983952621714) (lf 121510330671253) (lf 3391829) (lf 981886983952621714)) (node (lf 1035923583015338118) (lf 123709890961617) (lf 109961363914776) (lf 1035923583015338118)) (node (lf 12148048020) (lf 139104127639781) (lf 15436636262) (lf 12148048020))) (node (node (lf 1204243) (lf 100344827939109294114897932) (lf 1148555359906676926) (lf 1204243)) (node (lf 12819095703) (lf 119311441764505) (lf 3408231) (lf 12819095703)) (node (lf 1053937981860438178) (lf 15504007331) (lf 13087637548) (lf 1053937981860438178)) (node (lf 33539064438813) (lf 132507192090855) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 10000343173) (lf 565315) (lf 1085498367919390896) (lf 10000343173)) (node (lf 99516071190661) (lf 132505178579089) (lf 3293449) (lf 99516071190661)) (node (lf 11476967587) (lf 139103053766869) (lf 10470088732) (lf 11476967587)) (node (lf 16040452263) (lf 8781695141208057757862) (lf 13422362678) (lf 16040452263))) (node (node (lf 9739988966106397196292) (lf 117111478853765) (lf 1859763) (lf 9739988966106397196292)) (node (lf 88520954912905) (lf 14698602707) (lf 3359035) (lf 88520954912905)) (node (lf 15369412773) (lf 140202833862871) (lf 16107233392) (lf 15369412773)) (node (lf 3959840787) (lf 16040960235) (lf 117660629778496) (lf 3959840787))) (node (node (lf 1433745) (lf 8560262142083443769540) (lf 16846250171) (lf 1433745)) (node (lf 85837127663781805736230924) (lf 990909030104334484) (lf 3359063) (lf 85837127663781805736230924)) (node (lf 11879620745) (lf 1013431976714764448) (lf 117657945423896) (lf 11879620745)) (node (lf 450613) (lf 132507057823949) (lf 17047249022) (lf 450613))) (node (node (lf 10403111059) (lf 15906480325) (lf 1040497) (lf 10403111059)) (node (lf 106113677910173) (lf 123709622493337) (lf 3211631) (lf 106113677910173)) (node (lf 59926403915789) (lf 1603340847750594628) (lf 12080144436) (lf 59926403915789)) (node (lf 106115691405471) (lf 140203907735727) (lf 106115691405471) (lf 106115691405471))))) (node (node (node (node (lf 1204357) (lf 140200551866527) (lf 9372022478413690945710) (lf 1204357)) (node (lf 46731190509587) (lf 778319) (lf 1024065) (lf 46731190509587)) (node (lf 123705863938201) (lf 14832853203) (lf 3359091) (lf 123705863938201)) (node (lf 90673421238059478307602444) (lf 1062977070778040516) (lf 116560312827956) (lf 90673421238059478307602444))) (node (node (lf 11074183301) (lf 1728707) (lf 811091) (lf 11074183301)) (node (lf 7822122132367603810436) (lf 8855446076609906966728) (lf 3522845) (lf 7822122132367603810436)) (node (lf 1351717) (lf 139103322218701) (lf 1105974) (lf 1351717)) (node (lf 12953460909) (lf 128108608659657) (lf 15033172022) (lf 12953460909))) (node (node (lf 13490069641) (lf 8412634141899923931268) (lf 16577781975) (lf 13490069641)) (node (lf 972865490711134344) (lf 1531274456545771588) (lf 3490121) (lf 972865490711134344)) (node (lf 56628003266595) (lf 8265145767599913156766) (lf 94568200896536) (lf 56628003266595)) (node (lf 1482805) (lf 9224444023324234498218) (lf 13423370312) (lf 1482805))) (node (node (lf 10805715081) (lf 12175328519692063703106) (lf 16980476124) (lf 10805715081)) (node (lf 6375596055) (lf 9076798002144061571270) (lf 3375461) (lf 6375596055)) (node (lf 127555161342116) (lf 7181475939) (lf 138548666662936) (lf 127555161342116)) (node (lf 532505) (lf 139104127590573) (lf 16107823216) (lf 532505)))) (node (node (node (lf 1335431) (lf 532541) (lf 132507192107217) (lf 1335431)) (node (lf 46732801187861) (lf 1827023) (lf 3195139) (lf 46732801187861)) (node (lf 123705863905425) (lf 1810525) (lf 3449251) (lf 123705863905425)) (node (lf 7449600047) (lf 1892455) (lf 131953475846196) (lf 7449600047))) (node (node (lf 73735) (lf 55531042054213) (lf 2023651) (lf 73735)) (node (lf 87421443301523) (lf 6107603027) (lf 3211559) (lf 87421443301523)) (node (lf 12148056227) (lf 8265136760400524181660) (lf 1105999) (lf 12148056227)) (node (lf 16174817457) (lf 132506789388489) (lf 16912449590) (lf 16174817457))) (node (node (lf 42334217805837) (lf 8486430125394151096454) (lf 17114833147) (lf 42334217805837)) (node (lf 50031738724379) (lf 121510599237843) (lf 3440973) (lf 50031738724379)) (node (lf 11745419427) (lf 123710025212113) (lf 105563317338136) (lf 11745419427)) (node (lf 12148162708) (lf 132507057873125) (lf 14362894422) (lf 12148162708))) (node (node (lf 14027071633) (lf 1925315) (lf 1148555360443678942) (lf 14027071633)) (node (lf 14966595743) (lf 9076798002144061472918) (lf 3506533) (lf 14966595743)) (node (lf 32438613270563) (lf 15772459235) (lf 13087506460) (lf 32438613270563)) (node (lf 1126004372998078634) (lf 9298226494919463764140) (lf 1126004372998078634) (lf 1126004372998078634)))) (node (node (node (lf 873787397950718084) (lf 106115624206496) (lf 132507057660081) (lf 873787397950718084)) (node (lf 117110136283283) (lf 53331750363153) (lf 3514795) (lf 117110136283283)) (node (lf 2886000675) (lf 123709890978005) (lf 3383707) (lf 2886000675)) (node (lf 16040468655) (lf 131407143526567) (lf 12885426230) (lf 16040468655))) (node (node (lf 1237127) (lf 117111747322053) (lf 2056403) (lf 1237127)) (node (lf 963857191810515078) (lf 14430150867) (lf 3522861) (lf 963857191810515078)) (node (lf 12148121765) (lf 53332690034719) (lf 15033491552) (lf 12148121765)) (node (lf 3959857203) (lf 7449976939) (lf 109964048269376) (lf 3959857203))) (node (node (lf 918828892453707908) (lf 1477220814650114056) (lf 17114816747) (lf 918828892453707908)) (node (lf 1286173) (lf 990910679573217476) (lf 3473749) (lf 1286173)) (node (lf 11208532105) (lf 123709890961569) (lf 10201194520) (lf 11208532105)) (node (lf 4228309031) (lf 130307900350637) (lf 16107724912) (lf 4228309031))) (node (node (lf 10134659219) (lf 14832771277) (lf 1148553160883421374) (lf 10134659219)) (node (lf 14966579351) (lf 123709622509769) (lf 3457383) (lf 14966579351)) (node (lf 1053944579064422562) (lf 15772442787) (lf 12080037940) (lf 1053944579064422562)) (node (lf 33538661785629) (lf 140203907735787) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 11074084997) (lf 581699) (lf 1085498367650955440) (lf 11074084997)) (node (lf 117108257235077) (lf 132506252353737) (lf 3326217) (lf 117108257235077)) (node (lf 11476983971) (lf 139103053766813) (lf 11543830572) (lf 11476983971)) (node (lf 16040583343) (lf 9076843046387410583718) (lf 647222) (lf 16040583343))) (node (node (lf 9731907717) (lf 125907571875973) (lf 1728691) (lf 9731907717)) (node (lf 119307280490633) (lf 14430134419) (lf 3350935) (lf 119307280490633)) (node (lf 15369281669) (lf 123710025162911) (lf 16912449543) (lf 15369281669)) (node (lf 12550840499) (lf 15906726115) (lf 123158187999296) (lf 12550840499))) (node (node (lf 1433759) (lf 8560226109437932765320) (lf 8389501021) (lf 1433759)) (node (lf 121506572230805) (lf 1761367) (lf 3473751) (lf 121506572230805)) (node (lf 15637815461) (lf 1013431976714698912) (lf 123155503644696) (lf 15637815461)) (node (lf 532535) (lf 132507057823917) (lf 13893173320) (lf 532535))) (node (node (lf 12013756563) (lf 15906611405) (lf 1040481) (lf 12013756563)) (node (lf 106113677910169) (lf 119311307448473) (lf 3244399) (lf 106113677910169)) (node (lf 90671650296583557193433100) (lf 1603340847750594596) (lf 13087703092) (lf 90671650296583557193433100)) (node (lf 140200686117051) (lf 140203773485287) (lf 140200686117051) (lf 140200686117051))))))
set_option maxRecDepth 524288 in
private def p2483111 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x148a2bac257070215be27484c28aa7135c2fe83808a770f941ea852b8b0a14aa299c3bd052112962d080150016004c2884197832e0a4219cc36507290cd619a833909410dae0b7836b094914c600984e48a5f1614233846507a20f84229852b802a004c005850a8a470054009800b0a19147600a80130a2509f600a851c81e30e2c1c4827d048901f6078807d016d0bae17482eb088e037a28fc3670a0d0e86219863a873b0e7421783a08a3b004c28440178a7a005a28bc5370a2d14562a085148a27146c28945118a4e1442286c5290a19142e291850a8a1314cc2e645058a6a142227dc53b0a0913de28e84fa89cb14e427b44e38a861392270c51f09c512fe29684e084e714c4139428d8a5e12fa112c03b044909461468250849b0a3412640df851a037a267c531099d09ce2958272802b0054139400b801609ca009c01304e5005e2eb80168a2f174400b45158bb6005a289c553002d14462cd80168a1b16d400b450b8afe005a284c5cf002d14162ea801689f715bc00b44f78ba6005a272c5dd002d138e2ba801689c3171c00b44cf8b96005a25fc5c9002d09b61368016844b089400b4227844e005a111c223002d08a61148016800712fc00144b5897e12d224fc4bf093d01662718058893b138c24e44b18a1a12c2264c5130991123e289848e8983144427d41198982046225bc4c1096d12a628a84a88947145425144c789ca1382262c4e5098d12b628284f68957141426244a58a2e1292215c50b085512a6284842a84eb133c13a4119895a0462252c4a90231128e255811880b3129402c449589460162001c4950005101e01b8622880b1a2431243f380161992154c2290c250a661da867e851f0124306414d8062053201ec28907e500be017803c850b0a1414c40ef851e03ba099c1c1026509161118244809700d4025428b85160aa2153c28b054d02de01b80b6816b00dc05a4291852210120aac03902a9091e111824686f308a41bc4347851e0d1a128c22504a10936112824c849f0a4420340df844a093a05ec035017901e606f80788b1710bc1c6448f891e000a25ec517097901b6036858a8a0f145c283468f88ba07ba31cc309060a11ca0d5c1ab04350bbe22385f08417017402d820a85d30ba421882ee8c4b18e4347424984460922199c0d706650b1621382c5070105de312847902ed1a3e20f842104fe0ef4139468d83ba16b212ec27b04ee0972342c0490191188e10a821b01ea188a307c037006a183a31cc223044a0972318c1ad0c4518be0d6821a8c4b079431c86850c4a044434681ad0c6218bc32782148d1b044410d4477808a01ca23ac477085a11d2345c1af04351a26148828b083d1a1e15682e28d0b12143154683875e0e1a32fc0430cbd1a060d782188cff06c4023816a8cfb110c1fc83988cf710b433cc3e108c113360d38212817b019c00e80bd0095099e26682668cef10fc0e9467583a210fc16d466d845e19b2339c24b0729164e0bb85928ce30d941c845ef827a07320ccc44f0332150c2ee84390bde16c62b481e10b6119be21c81cc8cdb0d941be466b862619aa30dc22f0c3519ae11782cc8333113c0cc85928cd30ea41c44199889e05de0ee85b0823f066408f81768ccf08fc1c546658cb204fc0b48389071609f401082448cc70ea40b344dd8a2e137203cc0790616034a330c10d035a086232fc13f02d103be077806d00c1197612082d68cb70db411d83a70715196609f82430715195e1fb83d1083119561fa83730731194e0d180608c7f027c16d41a58366069403043bb86ca0dfa1dbc3b707760df2032c25700ca095231ec19b02d513262648266840f06fc0e64205840a081c030462983f618a22dfc1e30c7d041e08281070c7a16fa328c6390a91193e100820300c1046e0b5811b02d912e625c81c88c9b0db41c343e787ce0e22099c1330399192e1ed83888c93077c2a5464784fa09ec2304645889e1182321c1df0b51190615d82da89e713cc1ca463f83be15da31ec1df0b4d18ee21681f08c7307742a54637834e04dc0b6463584760e2a319c365070118c60ee85268c5f07742d0462d83ba1652315c1dd0b4d18a60fe806089db13b428284d68c4f15ec312c1dd0b2d162e0ca80ed00c1129e2c581dd0b51126624c84a68c47068403044e98a2a13a2310c12f039907e60fc81f50b65187e1f184628c3b0ae416c461388760dc430982da8c370ab41654619838602440e74617834e04dc0b2461587ce118a2e6c5cd002d184e04980168a1f0aec04044eb8a1e13aa308c13d03a9183e1808111018d18361d9813d02d1182e0d7841e8c1310cc0e744a180b2099c25085130991181e21981d08c0b113c2314603856e0bb2300c1c3012e073a22ac455088117c61b683a90735177e1e484628977126425d4555856e0b9a25cc497097113662f8852d0bbe0ff42ce81e103be15542db81af09b2080c03085ff821a086a283c5070855136610c80ff021a018224bc49709b113ce27384938a2e13ca248c003092612422fec50509d90af615e82f08bf70f6c23145818b0217e60ee859c89ab145426a45f780b6017410444cb8006099c248850d099517c6237859d0a5a171c0ee81e10b0217c42aa45f583be16722f9c137039909be13780168be310cc2f7c1cd039e024404e812f002d17b629381df0a51) (ReplayFast.packedGroup 6 0x1932314c47108ca18e4309c6b508c60ef413980130dc916162e6804700e5117622e8612870f0e1c1c444b5896a119a11bc58505ae08dc3144613878607ca2e4c36f0d5d131e11d83b30c6a131c2e4450387c2184a25ac3e101450f1605280970a2500ce019803107290de625a850282470f1409183788dcb002c00a859a8d9f1b3c07843e787520f9a351c13f0d4518c61b686e4847b0bfc11e442d821a10b22e1c3230c610e8e22183a287cf0db41f343e9813a024428a43d787d20f5c295442f8026002c2e143c7885e0f1a378c1e30aed1bbe09d84f68ddb0ab416444e1826e04bc09d84e089a3079c2a5449f838613821c9c12f0276144a0c5c18b07250cb624f84d0863f0cb42328463063e0f44365469d813a050c0ea46978c42186434b86c109c5131e04f82a88953092c1b284a9098e13d434e46eb838602440e846e98c32145a363c36f0d8d1b9e0ee857a8dcb0ea41c546e38c421ab609d851488470284356842305761b52370c6ad08451a9600686a48dab074409e86d48db71b6c2d146df83be16ba36dc1df0b751b0e31086190a121b6c360450d8c421864170850c8857125c21541ef827e07ba352c091057e02c4062804905d507be098851081a707bc0f980f301a502ce05982e884fb0f4413e463388661a92318c31d0c6111560df845484bf08bc319402b84be00ac16d46ad8092010401a80a103a204bc09e86c304bd108e05080c503a21ab401b812f0846088c16d4261809208ec1d982608dbb13f401e44af825e04ec28b448f891e12bc0a646db825e04ec28444ed86ca08bc27683808db30f8429540d581aa03cc07146d78122027428646d583a204ec12f46d3812e02942cd425783c6165a017c25700ca00ba368c32b0d951b3e014838a8d97002c00a86ca8c7f090c31f46cd821a03fc03043e782720f9a365c0130a251b2606180c90166011403044198016004c00a84e480e31064038841a87470ffc1b983a28d8f0f541c64631865618c2362c2bf0881193e0058013002a1412318c0130016005428b462984e6004c00a82228b87005425f45b98b860f442dc45d1860a11ba03fc07f0619133e2678630838b133c0e240fd899e03f22e6c4cf0ba1002e267800a8027133c0094015899e0052036c4cf00d9081626782048b43133c3274407899e101a0d2c4cf03490396267862880c3133c03040d581c6039418580d48b0b0b5c01482d88ab30b5c16c86470b99133e2d0855903ba16143108619099e0b8609d86c083e3092c170411d823a07c2361c2bb044d1b0604e81d48d7f04f42ed46bd826e075235dc2f50aa913ce1b2824b09e619b22acc55903c2168235cc3b1027a1a2235bc59103ba16ba2c6c58d03ba16aa35ac46304fe1192359c31d0656129213cc41f04f2106a348c22f0d21074e09a81d28b8f07042e3450180b21402358c1bf039d1abe1e783888d1f12142d7465f87861a3a309c3d1094917ae0e081ce885b011406043a1885a0e8219ac45906690e8621983a0866b09c42f54287850e0cd22e5c0090c250fce11085ca86d7197c1f941bb83760daa021c3b3008508e61ee8238812b026c04a42518076094206fc03b01bd12b6117842d08c611941e4830f09da19b2165c365055a092c1178395095a0b2a356c09d02760742075c0eb016d1aae1e5803c87b30f6423141fb80b6011405b80c6823b07ec0f9811d02e90e861d081f303f605d2311c24b09ba124c31182e28d5310bc1c4465f8766197a353c3d508c5093601d824c80d301a402581688d4b10fc173403f835a00fc0b641e583ca07842bb46a38012007431d802902da0e2c0c9836d02a91a86044866a8d3f0dd40a8839a852f0d943394259852e096234ec1d907291a6e0148244894706e41b2814902de04a41ca84a309e9131e17184c7085519de26384ee881708bc1b2866d09ce15bc249840b0721177615d8677084704bc09d822684bf0b6c16c827b048d08fe2118425072a1774171401f82ce007c0b54043808608fc12f4699827e05b234bc12f0276138a310c1c10c411a5610083fd08e11a4e024816c80d3059c0348168857b09b42828225006e111415e41c5802a004c0058273038a166a348c2cb084e0df20a2c14502c903ae06480eb01890cb6196867881fb042407e4689835e059a07ec0fd00c117ae18286390bd611ba341c3f9088611bc07c84708cff02f40e8456f86fa15bc12a4665828a049c0b3465386da0dc40aa464b89aa0b1a256c4ad09ad18ee00e802702d1189605086748c270dc41c5838907ca0912124c27b04910e1e30983868c47109c1c8423d847a18fa309c02b04891836229831d08c917ae10082908bcf0df4276c4ed058d179622984648bc707042f745dd898e13e22eac1d10cea070c0e085d48bb70ec432545d785fe0b6a2eac2430445174e0cd819d08e117460d886528b9f04dc10340b581d602d22e6c029048d172e15982b50995172611d838b08760b6a200c40108e10d9e1b3837c8b8f070c288421d84420874163427d8bc609f2051c45308a2156400580a28b6b0f6c23045318b6a14c22dcc52307c2170a2dac3db07ca179c00a800b0026005a298c5eb0bca0f8400a800b0a61147622884530a55028e2ac845108a6147204ac0950146144a2cdc2270452110211cc2390d0509f6005827c8aff03340f645238b72)) (q (ReplayFast.packedGroup 6 0x86a066c0cd019e0a322edc213042a040c267455b8b460784361855a8bab02f410d436b8206044c030427d87c209f2147c0df027a0e74147836b01e1098e14f82628b9b07bc2fd4541876a15022d5c533083d157e18c83270a610d2608981030691132e1d2855e89930c8418b84a4851b0a3426543f3851a0fca250c28d0941125614684c884cf0a341334059851a01621bdc28d092907be2e6837b0b56114c228801303de14aa1bdc37b095e11fc0cc45cd827a16aa0f7c1dd03dd16ae0cc8453086a19bc2d5853b071211f41d8858e8b87077425245ab886a07740cc85db08fa16b2298c4810a450dee0cc845308a20dec23e85308b4f07842b345a18c0a084c10a81af034203bc27184748b3f0a8408983608b0704f437543f9827a0fe2037c35d00de0d6a257c32708cd0a3625785a10b06188430c82e10519155e191835b053e0f6c2078559086211ba2a0c29f084112be2ab81e10b3d123e19e846e846f08dc1b1c32308c90d2603081a5075a107a17dc30102220d8a018c031091d016e02d854081cb0434072423785f608da08ac34902290cc61a48330865f0d2419742a786920a9a1a3c349068d0d861b084ae86bf0d7c257435d86ba12ba1adc35b095d0d8e1b184ae821f043c2574113822612ba080c101095d040e08184ae86370c6c2574319863212ba18bc317095d0d5e1ab84ae8223044425742f385e612ba17cc2f9095d0bde17b84ae86030c04257435386a612ba1acc359095d0d561aa84ae854b0a9425742a1854212ba14fc29f095d0d461a884ae869f0d3c257433f867e12ba1a0c341095d0cee19d84ae867b0cf4257429b853612ba190c321095d0c9e19384ae864b0c942574329865212ba1a6c34d095d0bf617e84ae86470c8c257410b821612ba17dc2fb095d08de21b845108a608da28bc1390a2d16860ee859e855308ec17f82a88b370ed4349458d825e05441cf86888b130ecc3334145808205122c2c1af098d0dc61b882288ac7037c22042d385a6074207fc0ff0349157e139846e895f18ac2c48621095e157c3158589013a1ba22afc5a703c2157a257c62b0b12073c0ea81c3095d08de2e18236874f0e7c0d783d1074e106a130c2ff04c107f605081fc8a87092c34386770cd9005e30c801681cb06b423b4005800a039209ac005026909860028260898f00142634067800a019a2a0c0050b0914f600285dc8a7300143664537800a1b2229ac0050da5133e00284ce81fb001407e4533800a1732296c0050ba914a6002859a844700141114229800a08a2136c00504d909be002826e844f001411342eb800a0baa036c00500d9081600282048a4f00142d041a5800a0692077c00501dd0aa600282a880c30014030451b8d1a163a27dc151072d11761fe820108e90e3e1c784fa832f0e3c0cb4123871e048a075c0eb08b9145e324845c89c70e3c29944498c6a1172177c2ef08b9111e32a845c88871a7c22e43e787ce1172205c63108b9100e2f8845c866b0e3c19a43ff8d0611721fdc67d08b90fe632d845c87eb198c22e415382a611720a8c15108b90eb61fd845c8757100c22e43a987fe11721d3c3f508b90dd61ba845c874b110c22e43a3888e11721cfc3ad08b90e761d4845c87370e9c22e439987561172148c38f052105561c78154872f0e7422e4373873611721b6c39f08b90aae1cc845c84e70fe422e4251872e1172127c37308b9037e1b6845c80770e3c1284039871e093a01ac38f01bd003e1d2845c801b0e3c2244005800a1504241853d090a14dc24385290a4e078428d81110d15001601a845108ca17b428b853d006a00ec01c800f000a003423e84e307461174139853706461424293860505560f241ea853903c2146c307840b0a59145e01a84ad88a20af61e8846284e700d40078005001a122423f853d09c600de1e88604806b003c002800d057a00dc28b848d091214a401a853c806f0c641938272806b003c0068005057a14d42848039006a158c139831906120c1428b847f09c600dc2a183db0a7206bc0b5840d075a0ed4237845d095a14b22a1c00f001a001415e83190a85158e007800d000a0af413f83270a87145c23f860509c514d618e8562857b10fc2a1847d0a7a119422982bd08cd10fe227846485e306bc1d88420857b0f8413942ab8a6a003c002800d09c60cf415e4037807600dc15582ad0b1a14d215ec5350076003c0028037001a138c0cc8445057a0bc4237843f0c25163622282f08ac70cac13940e5898e08540d680e489f7067c127445d89f61632103c0410d3107f615b82f505b104760ea81cd087a1b3a03cc1bf0d62081c0fe807908ba047227dc5ab03c2158c30c862105c213ea326c44508e1025e04b81d08c930db433442ed827e00fa15fc2bf01620bb2263c21b0426043407240bb8386025c36a40b5817601dc05a440188ae1002130c4c70766098432c81310449186e0f286508a031404323854e85af09cc00a800b0026088c11382d68aa7154c30d464783c2165a31cc2a3083d035618e86d080a3014406a459588f21712134c26904e20faa216c007004602dc216450183ce1922075c3ad0cf9031607580c4826b050c09a8226851304f41d8816c843f0a24280803c836f087c11082e280cf01b4033816a836b06d40db85948817092c205420981da082231ac64707ca) (q (ReplayFast.packedGroup 6 0xf5c1c6417982f209a2007c179001d094628b838c84870f641c6423d87ce0e32116c17907410886266838c842317cc1c6420f8b9e0e32105c6170719015e0bc805683e705e41f641e982f20fba0e9c17907d5069e0d3838c80ab05e402a405382f2014a0bac17902e9072e1e9838c836f0f8c1c6414182820e320d4c1a9071904de09b838c835711142474191827a14b200bc5ad03c2159434680170b1d06260cf8290802f0b84310801682e70d841ae827705150386070838c829f0ddc0a78173024905360c4838c826b0cfc30c85e300be090c1114077818e01dc0644123822203f60d5838c81db10ec11e82a8812b0c6419d806680f3156c2c3405f814219d409a82da80a307040e940318062014402f4031836e119418281b702fe083c01881910ad2132c105405f836e1192028c051037e06dc35a84630d960f6403c865e80a306dc35a86cb08c60efc1de817f032215a41a3814d0c42144c0db86b50d96118c1de817f032215a4238805f0a4e01440e581e880a303f404a8050806306dc2318465060a0c1c18582110aca048c2a680ed0ad211bc2068030824706fc22a812303e508460bf8409066a127a107c17f036e118c1ed820b891215920f4c4650d6a0cba076c1b7063e07a4234817f035e086c07682128397188430083c5072607520dbc44f0ad2064623f817e831b0a54116417f814615a40c380cf819e176a051c0a308fa1592051c0a3096a1192051c32702fe028c15e4071889e06340db817f07a20fdc32b841b00e20d3c0c8806108ea080c0c341b78c8a0f841e886cb067606dc1058186836f0f841e886cb06760a9420784750a4e061e0c3854a831b06340db83d10c8906de0c681b70cf619142a586cb0826077c19d820b0a9d06de227818d036e11bc2068644836f063419d86cb07c219120c6c03702fd061e0ef854e8303116c30f417f86320c9c365416b82860e6c333414d889e0d9a099c1330719051e1ef838c80b30a7c02c4139860a0d8208bc29f05f503be00a800b00260892073c375045103860f78614816b04e41c6407b83be15ea033c29f06b501661138360807f0f4436c403d865619e2018c6050c42016421f827f01ce00c41d2803d03aa073c09d843d0386089413783fb07d500c601886210b42149c100815500cd00f601e81cd027600c421f80e1089e181413f86210c5214d42948527040201ec089806702aa110419782510ba100f6018844f016a10fc07080e700b210cc0e5803d007e18ec00e85270ba605b40778472807b072c0e18433007a10fc302827f0c42113c13680a7044a09bc19182d10c060fac0b5869502aa1a22073c621027a17bc308843d03861a8c032c2230715016601886bd099a18dc05e80470a4d00f6018853904020684109403389ee15b2018c2150436080c267402f870615e200cc4dd0566141c18181f08003092c1b2802f000204b42ee82110aea139c278801903be124c25b814d052e0e4424584b1031a120410784ff02fe061c1dc803c805f092c1b2803104220e0427384f109de077c0f38493096e1314143802f052e0e4424581170936051c240820f03021304355403184960d9409480330062137c25581df03ce0a1a019c24b091a0d9427a84f909d213141be825500ca122c1e681e7050a0cb401740318252092c1b28297072206340188065098613a41db848b0902077c01e8379029900c614b83650252077c1258391031a00cc0a68031096608840db80e700b10b161798554831f0f2c1e684948063092c1c8818d0066053401884b3056a016417180e781ce07c20c5c18f03150a1e0a6802f093a12ca10fc36500660ce41c8818d050e00f410f84fd066e125210ec3cd07961354117821d05890b1e22285a481b70abc18882c6819b08bc16684db09ae12642fe825f0cda04b409483cd02fa033406d449f88fe15a21a3c46f08e2080c1a343ad83aa073c0e184e0800b131c1d68004871b15cc2ac857303c2151c30c84e103aa073404e849e80bf017c100864d0a8a11d2007c0df07160e3400783ec893f070424f455983ba15c222ec1ef0ac50e5610a821302060692105c45d06d60d7a0a6c391072a06340a640ed841603b2229c31d08a60ae42ac42a386d6086202dc2a300b517261ab821884c70ed413145b186760c641af426380920c04131450f8126143a116c22d079a15ba2c4c11105fa03222b5c0490602031a2a2c305068d089e087810100c1082615d8226840b11bc2398205033e0822284c10f05420d8227bc4f703c2151227bc1dd0ad6186431084f70dde1b02213c1af051110061808684875b068429c413f827e16221c4c0df07110e0e2a4857b0b0a163a1b4c50d0a9d0d26088821885df0e74089834902060a7c03083ad02a60e5c177824c86cf070c3624315827a17220c9c19302a9099e34b85b084cb0ed414f826480370f341e58400800708bc1be869107060d9c21383690036021c163800306220c5413342c589aa13a416382cd055e0ac404682c5080304a41464169827a0024020820702d2068c0aa43ff864611821e3c1ef0d4d0cfe2f186190d3a14220cac33b099505ae26583ff068d0456081833f06c103b607681148237046c0aa816a832306540c883c7080110161da81af080917c61ae827706c117b619384608bbb04b41188380819f080c29384cf0226) (ReplayFast.packedGroup 6 0x2e00583c1073e00040078013082e0d641528355053e086c03c8095030e02bc13780410192009c0b640af81ce030c05780b100c209340a9839681cf024405e4013873e000420f81af00a5003e1cf8181040a08041a780f90b55002e1cf827f001e0a740ca827d0016004c073400f801e000413f81e903520e7c0a3816702a60544105836b0435082e04a80bd0902153c36b81d482ef0c5c10584c8828f000409b861b00e202f2007c001001e04f405e81af05de086a007c27f079e051c150839f02ce05440a9816d01be09f4000841f02ee0d3c1ac82a506aa0a7c10c806101ea03cc15482ab0866003c010804b01e2143c11142a981de093418382ea84fb0a740ca818104f90a861cf827f035e14cc0bb81e703020a741024177812a05da105c1df0a4505de00080bd09020da2025c41f02da0a9402540bd8b7e05da029c4810b2900ce1da86b903d20eb405e820a804b0754019802500a50a760c0843502ea05c413ec0ef0555098613081b103020664102827d060a119213ec261036206040cc820103b606940e7806104fa0e9c00580ef0026039c1cf82aa8537183423183d1038909f61f0829d083900fe297832b063a147401f846284e704ac047866b03ee12e2131c1050435098623f800084b30e6431c4255862e1872124c2a100e506261028189040508ee0f3806081af035c19740e381ae0cc2054c0d70151015e06b805680ab035c02a40d181ae0342019c0e3006508a61948032844b0c6c0194099813200ca084c1090065041608280328137026c019400d88d2003201cc469007108162378260840711cc130420188e209820ffc47504c1079e1a0826083cb0ea413041e3868a09820edc20304c1073e1008260837f0d0c13041bd875609820dbc1ff04c106ce1fe8260836309cc13041ab88da09820c0c3a504c105d622c826082e3115c130416f888a0982066c1f501990226189808880cf07bc0334059860201620b4c3b102d102ee15d80ba82d7037c0b5414d835e15020a0c3010a1104b61d8831481f703ec2e240e98b8a16f42e085b7055a08bc12580e904aa130c22f864a81f7000400b40ed81da08ea06ec33b04c1022604480fb01b9018e0318258823f0cf4130410f85c2043c0ea812f0c321392087c2e10122188427240eb83c216a2069c37b094212440b881bd0afd033e15c82fd062e0b62011c0a105fa14b200ec141075a0074011820b034e047c0a6406787fe0f941ea8066814f0c8432e40a382de05c4146400180020c642f2409583ce191a001c4d509d2000a03cc44309f60e8c126401b825a006a000c00104c201e425685310abe0f842334079895a01e404a846308ce12bc21c83290646002c00981af0436073c08880a6812b01e40008261006e0a6c0d78421083a0e7c1c7834903ca028a03cc00104c201c405181e10a0501c6088868a80cf0c8c17e82d68003033c00040378b8614aa000c001059200dc033806d858e148a033c00106321912000c001006e113c1f08071057a148c19d855700ce0d6c1ae806f0b7616dc149806d01a501c61f083db000200dc22781e303be01c4252833b0632114c26c835b06ba01bc0698079052601b2038c037012a0054005801304920894131406d821e0812000c037089e1024036833d06760d342da807107c206dc2dc80150016004c32782490452089418082fd085e09f400080ea80e301b41a6864480db113c0368293053e0d540d982fd09b2034c36d810f00e211ba087c44f0b6a132c235864503560f24125831101d30d94117856e8003000420c40d388ea01c6207864480db00dc227806d08e611d421883fd01a601c4030810f06ae089c074867b061a0922087c03706be16c4166407180da11d4069803700e20d7c2d88329064e002c252824903b606c423b852b00ae0b4a038c06d08ea034c1fe822703ce01c2069c3fd006e0af42cb835f044e0784038406d806e01b406982bd06be043c0d940d380da017401b81e702fe043c1af85b106520c9c2fb8013002a113c25281db0a5606fc0c0817501a501b6227806d06c61b6a036c037055201b418c82cd864e0b1e0ef84a480db113c26582a903ce05fc18084d90b6a0d7c102806d08d610740d581b70002190a154c44f099600dc2cb82a90b820af41af820500da1114235841d0b7a0f240f0817f060216dc2a181d909e50af618c83270a450aa601b844f0b6a0b3415e4001845e00020d9c07103c20aa20d5c44f03560c9423a82c70b7a149c08982a503660d7c20e83d1063d0c9619d8341089e06ac196864f07c20a6c192432d87a219141e88341069e0c96299841c858f113c23781df058d0c7e18c83270c9d05de2bd81770b890c4632185c084af077412b430386061bc42cb430383be1b9a10ec30303ba12042bd4003843a000a0cac19504c10c0e2408596820f041c01941fb808a01dc0fd4267834e086a130c2670b2508ee11d826101260aec2eb42ff864a00ca085c10b0065017e11d82ff0142190402f409d813a010406442fb8896147a16dc049084d0b4e0db846308720842165c2d3071509de1b282cb0cca09da143c19b0431092600a828680530b540148248859b0f94164c3270c890af618c852285670ac404382c8855313442cb42878026002c0f38512850b02841e2424388a2090a13bc22f0aa506060c0838c84d3)))) (q (q (ReplayFast.packedGroup 6 0x3cc04c80db0172083405f801700da160401e85210afa00bc2bb8003007e161a001c1b903ea0d94189822f0006018c27a84c3009e0f341e580cd010e023400d828d0146097c0a4811909e100f60cc85df01e6005c2c281b5013202fc06d806d01ce160407c81dd0b46166429281f702560d941bf84e709e212f426e8493097612dc0e4808b010a00f40b785a5049600640c680a3030a03d402684250896087c0f8403d81e6066401e8585053503e6095831304e610a427640db817e036c0694059817e066423184650c4209fc17080590c0209bc0e940f7821a07ea06dc0f301b301240d783b501d6084a069c489002d01b6082821500da098a044c3650d4208bc26d84d7093217f412f837d02fa05ec04440cb89260a5c26e84bd06ca092c0c681b9003207640eb82e305ca109415a834b03d615bc11880a280c70abc06d844d0855013e117831306ca19b42f384e709e213bc2758425055e0ac425e84b7092e19ac046804f014607b40f580f501b2032c0c581290306018c069404f809e0a5413a40f5830a03640f640f38a0203cc28680f481630d942f38235046606e41dd84e709de0bec2838497089a0acc058828c81eb189c079c48d017d03ae31e811a80b31ad4231805908c9035e08881fb06aa0d3406b40e9899e079c10140d7822603941af842d0502015a011c16f004502fe06b80bf01d2040c267821281d3035c10a80be81cf18b42bc40d7817e03260398028818f133c23b842d0506015a062c1b3003d030e0c0817103ca080205fc0c30002005c24580be818702fc2438080817f140405ec50d0c4d02ee083809b080102de0bf856681670e6412c8279004101f60d7839f00f902c60a481ba815f00a410140998132129a052c1db005206942ff409981d6043c2b04091820a085410d81db0349020e0d5835e80fb06c420f8279054a0082039c1130c5d01b60d6802880b305e406b40538002012e23e8016808b04441b04033822201140148219035e133c0d0816302ba079c0ff84e305221aa40b88202804306040d88029053a0082012c2f903ce02ca011c11f0405003606f8181071207cc0f2817105560034126402183620802004c0090c76064c103401585aa1a6a006c11f02de0812005c11f02de0b12003c27f0002001c20683bd0822103c005803302ce05b40ce800d03d2004c2808177044e005404d80bf02720cca00ac007000209fc1de800b00660752006c16d02ce000400a8501001a0dac0488333060a0d84329838b00420e2c12d80f0802b05b42cd86eb0082008c025401386d603f2007c0450051001e003800b80fa186a003c00104fe001c019800f0016166c009812303d20ec401182070b06012a009c00104fe001c009805303fe0c14036400b800209fc0038033001e002c0d481a3082a07a40b4858306e20e2c0118223048a005418280588027004c000827f000e00cc007800b004a06a40d184150a66105c0f480f902d2160c02c836105fa012e1b880f0804b000413f80070016012c1d8802503d2066c09981548097002c007800104fe001c019859b006a004c20f816702da0a4c1a782a506aa066c020806102aa03d4090801501860ba418b80830db603c407481df0bea169413b85a8806704f40f48136804b004c007800704fe000420983b103d204dc0b2805300da0c141848361040a02fc3034013801e001c13f800106a2041c0888013044e10541da83b103d204dc0bb8053066607fc184819b040a0594219867e801f001c005827f000214040d7800f06d60d6420f83b1006607a40cd8220801f007c0d78001043203f40f483b1027a1ae4025819b00120552006c317099207843654007801609fc00082710782072c1df8007004a186c28081af0122015c199800f06ae0d542e482f305a20b3c20f85eb04de070c0e8844102c2003403980288123042c10d400f804a14040d7861b079e003c00383c3077e072c13f82ff0176015c13781c1025e012c092814f0826056c151836b00e60d8407c8060804b0f3c13f8007001e091c138800100fa0094083835700560cca012c27f04e20f3c007802500fa01c4003824707820004048834d05fa014c199820501361822048c02b0666026c064816103a900ae050853d00561892040c6df0b8901f603883028053076c0e78060804b01c41e781cb060609fc003800f04e200040098029069e0a941aa808104de024405d86a501860ccc03e80248103070409781d108460ccc04d40298026001c1e183bf078209c413f8001083e14cc014834d05fa014c19981ff040a03d4079843308620204060809b017902060ac815d017e0494040826e80530d8407b80c3018e039c0ac815d04de04940e08302801f0ed400f85010026003a00fc3b5053e182a007c301009210040148264800f007c1da800704e2002c13f8001006a02942808041015e003c1a682fd05f2014c19981ff0132030407a80b6801f003c28040af8a0201040038351020e0d5c199809f018a18cc3708302814b007c20a83c104e209fc000821b06a2042c08883330c36029409d81d10866081423c809d8ace01e60f085ae803f00240058079035e107c00f8359050e055203cc27104fe0004280804100f20d5c1aa834d05fa014c20f81ff066614cc04c80f5018101e604a8001030e003c009c10106b216aa007c09d0179) (ReplayFast.packedGroup 6 0x47c0b7835d0be20024199402f8026008e00d8111008e03b4000c0050602003c0248401000201ca00fc01f0076005c010c01b0602011c08b829f00ba097402283050665007e00d8301002e045c14f80228027007c2418005002e008401d801b029a001c009401f8c36007c23d8016803f006c00f4023822a001c017401f800a02fc048801f033a00e2009c01b053e004c02380c5029a010c1b5805900ae0d7c02d823a8043006c17b811f02de167c0148021004610dc0b882e701de00fc00b402f834a150200dc01b005e03e406940478096011c05d86b7008e012c00e8301022e0a7c11284048097011c017809b010d011e30d803d801e013401e8075087a01a201fc435010900260ba80dd028202ba002c009060600fc02580530009003606780550bd9001603380e10302033c00280b1016a0034053836b00ee01ec0ed8029099e011c031809900d6071418c80dd013e09b4160807f01b5011e05b8057008e092203dc181019e080c06180dd038901de06781b701d2085a031c0630111014e01f8053009501ce03b80a880e30c6403d4067819e08a423240618c3218841f4806080970024181803f009601f400b84830d6d012e10e803f0c3601c4025403f80ce00fc28080b5016201340348005017218640a8822301be02b2033c03f0605018635681d4807f002400c403d80ea021c31081c3011a088a00cc47f0c3600f4069400d830206f40064009816a01d43108087009a070c04682230149001607d800500320c0a002c00901f6038c00282fd022203fc033400581c600fc004818104c202cc06780fb0162006407680b500e60014036824d014e0db402b82ab054e067407281e5005201840e281e3040500fe07180fb05ea0adc049800905be00fc0c082610166033c07680b5000a01b405382a700ae0394014802101860712071c00908fe03f2059c0e3001100360a980b28013002412b800c801300242d781dd00190026004801d007a03ea07fc0dd062e0d7207ec0cf06c503ee07d804d0c3503ee30d80a5016a02c403986210c02088a027c04f002d002600681c708f21ada000c009000100ce019800081f30b6c00040f586e20002033c067000103ce178800081db03b400040f18596000202fc05f0001039e0c8800081c708f400040e181c2000206fc16b0001036e22e800081ab0f1c00040cf83de0002066c5cd0001032e0b48000817f04b400040b9851e000205bc13f000102d61ce80008167100c00040b181be0002056c11d0001029e2248000814b102c00040a38512000204fc2ed000102661c38000812f03c400040958d8e0002049c63f0001024635c80008087010c000408d8d460002045c6bf000102262e58000810f184400040858472000203dc53b000101e62c5800080eb17bc00040738cb20002035c3d5000101a61c5800080cb0e1400040638262000202ec3af000101661ee800080ab0f94000405186de0002027c3b10001013609e8000801f0ecc000400d809a00342c880190acd0036006804d0032003a01fc00101420b0c30c813500a2075417a81430a09006600080a101be0e7432c813d0b0617ac032400f80020fe400080df073a196409e806902a20a1428981c303a1003602685490aee01ec0078479090a000417e80df073a1964076807d001a04c400c820904aa1624053852b02ae00fa007c04f090a0444000839d016a069c0b6800f0431013e00080b504a2069c13483f502a2006423f80ce809b013403c400d8002037c006404d812a120c026400d87160904006404d80020e7400b80b901be186c0f08659027a16342e380970a21004e1ca8013033e007a020c071002d00b603986210222186417084070ad612fa001c43303c200c2000c00308fa00b400b8041009a000403c404d8006010424080fb00e202da020c47f000500b623c8002804305bc0ba81bf0405007624180168033024c04f850a8007000c24280be800700b400180210139000e00180f3048600640f08211041e00742e34019803200c42198210807f060412781e506e500b6010861a80570c140c44021800603cc00cc267044204340144003803202fc069802b01e6000c0c0858d03620e7c0d780b3083609e420f81e900420a740358447049e05b4126813b06ce09ba015c019005e02fa00cc00301e6098406980be8007006400180bf003712142d781e1090a159a00cc0f30032026405f800301a6066423183d1003600ac0cc846307a2119431081af042600a40e7815505320784359859d0112156a015c19908ca0c3c23183c90d6a154428c80310a9603543658621086605bc2ad830b039a15741168127055a02c42a6401b835e086c10981090051006630d8003817e034c0798099007e006c06d803506ca02fc20480910b0a06bc0fc804d090a14fc2ec85af0b66000c0dc855b014217ac01585e904960634251802d0796006427385dd07e612a4226828d00ea02b43718515028a08fa00cc3cb04960d9424980190ce619c40c7814b0db900b6050853d013212142d78365009e139c1dd837d024e08ac37582dd0a2a010401681650502055402e8054809f176429f80ca805702fc0b782f503fa1aec0df802b04f6038a026c4850bc100fe00d80f3007a0164036403d814a084c07f8214803702fc00d802f805e12142c8402f83ba1a3a00dc0bf0912)) (q (ReplayFast.packedGroup 4 0x1c051800700021754043400b88fa002a001c0070b4e01d400180068017002423c800b0b5a03342d7400b88f2005c06685a6801300140038619009a000400b804f019603d403480970446028407381c101e1001e0028019001e186c00d8007081204440008033002200540db81db0052073c26780eb0d6e099c03680cf001a002407b80d708c201ac06384e300ca00dc1a9800a802b001401980070812044400080350cc2086426781a103ce00940ff817307e2065c27182fd00a209ac0b8828b04060d7c187809902be01e434d80c1015601b42fc81dd0b4a168c311808f09a61bb2008c019003600742c8400b840a05942188155061a00440684009800a003406780350016047c0b782f90a6e01bc0c482bf0012005404a401b8032186c0078483000f044402780170d0206bc01482a501e6107c0038082801f11f400c80410c350006129800f003e00b40004009804e02a2000c01f0036003c08880090002019a00fc03d001e122400f4021800a09c4015401f8a360364002401d819e11940388462803708dc004400f8c3600240078031002710cc03a400f83c2003c03a8087011a171a004c00900360184009401b8046004e04e8009802600bc00d800500be002401d80210039006e009802f08f6001402f801e8013006c0888301008e) (q (ReplayFast.packedGroup 2 0x3d404540058012120c003804d0016005c027800301ea01a431082228007000c06580048017186400140018006000405e400980020202003c5bf0002189a001c5010003002c006800109120022000c00b000e000400185af019e033423280d50d6a12940098020801b03242ed4003800600062418017035e) (ReplayFast.packedGroup 0 0xa001c00080030916005a001c00b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483111 : (runProg 5 (evenMask 217) (s2483111,get4 s2483111 0) p2483111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  intro h28 h60 h64 h84 h91 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u58 := (R u64 (R u60 (R u28 Z3065 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483111 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1588,Z2847,(R u1 Z6 1)⟩,⟨Z436,(R u101 Z1940 101),(R u64 (R u60 Z3271 60) 64),Z436⟩,⟨Z791,Z2267,Z3824,Z791⟩,⟨Z1098,(R (R Z2565 u52 52) u58 58),Z4022,Z1098⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1677 1) 37),(R Z2911 u128 128),(R u65 Z65 65)⟩,⟨Z482,Z2055,Z3384,Z482⟩,⟨(R u65 Z853 65),Z2366,Z3903,(R u65 Z853 65)⟩,⟨(R u84 Z1213 84),Z2645,(R Z4040 u91 91),(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1755,(R (R u121 Z2945 121) u122 122),(R u84 Z181 84)⟩,⟨(R Z593 u92 92),(R u121 Z2109 121),Z3620,(R Z593 u92 92)⟩,⟨Z907,Z2418,Z3936,Z907⟩,⟨(R u121 Z1270 121),(R u101 Z2734 101),Z4073,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1868,(R (R Z3205 u122 122) u128 128),(R u71 (R Z333 u69 69) 71)⟩,⟨Z691,(R (R Z2191 u44 44) u59 59),Z3722,Z691⟩,⟨(R u84 Z1012 84),(R Z2486 u128 128),Z3954,(R u84 Z1012 84)⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2793,Z4112,(R u60 (R u28 Z1404 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1600 u91 91),Z2859,(R u65 Z22 65)⟩,⟨Z453,(R u37 (R u7 Z1974 7) 37),(R u64 (R u60 Z3281 60) 64),Z453⟩,⟨Z798,(R u101 Z2310 101),Z3835,Z798⟩,⟨(R Z1123 u94 94),(R Z2589 u122 122),Z4027,(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),(R u65 Z70 65)⟩,⟨Z491,Z2060,Z3477,Z491⟩,⟨Z871,Z2371,Z3910,Z871⟩,⟨(R u84 Z1221 84),(R u84 Z2677 84),(R Z4044 u91 91),(R u84 Z1221 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1763,(R (R Z3050 u91 91) u124 124),(R u84 Z187 84)⟩,⟨(R Z598 u92 92),(R (R Z2140 u44 44) u58 58),Z3663,(R Z598 u92 92)⟩,⟨Z932,Z2435,Z3942,Z932⟩,⟨(R Z1313 u58 58),Z2753,Z4083,(R Z1313 u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1891 101),Z3211,(R u71 Z366 71)⟩,⟨(R u71 Z733 71),Z2218,Z3776,(R u71 Z733 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u57 Z2497 57),Z3959,(R (R u84 Z1020 84) u92 92)⟩,⟨Z1447,Z2798,Z4145,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u28 Z1624 28) 64),Z2889,(R u65 Z31 65)⟩,⟨Z469,(R u101 (R u71 Z2000 71) 101),Z3321,Z469⟩,⟨Z803,Z2336,Z3866,Z803⟩,⟨(R u71 Z1158 71),(R (R Z2615 u52 52) u59 59),Z4032,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1728,(R u121 Z2937 121),(R u7 (R u1 Z100 1) 7)⟩,⟨Z523,(R u57 Z2074 57),Z3501,Z523⟩,⟨(R u84 Z894 84),Z2379,Z3920,(R u84 Z894 84)⟩,⟨(R u84 Z1227 84),(R u84 Z2686 84),(R Z4049 u91 91),(R u84 Z1227 84)⟩⟩,⟨⟨Z284,Z1817,(R u121 Z3136 121),Z284⟩,⟨(R Z646 u69 69),Z2156,Z3696,(R Z646 u69 69)⟩,⟨(R u84 Z947 84),Z2465,Z3946,(R u84 Z947 84)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2781,Z4090,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1901 101),(R Z3259 u128 128),(R u71 Z370 71)⟩,⟨(R u71 Z742 71),Z2222,Z3783,(R u71 Z742 71)⟩,⟨Z1032,(R u121 Z2523 121),Z3999,Z1032⟩,⟨(R Z1496 u94 94),Z2806,(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1657 u92 92) u128 128),(R Z2906 u128 128),(R u1 Z36 1)⟩,⟨Z477,Z2035,Z3339,Z477⟩,⟨Z833,Z2358,Z3895,Z833⟩,⟨(R u71 Z1167 71),Z2641,(R Z4036 u91 91),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1750,(R u121 Z2941 121),(R u71 (R u65 Z126 65) 71)⟩,⟨Z546,(R u121 Z2096 121),Z3569,Z546⟩,⟨(R u84 Z903 84),Z2392,Z3928,(R u84 Z903 84)⟩,⟨(R u57 Z1248 57),(R u37 Z2710 37),Z4069,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1844 u44 44) u52 52),(R u121 Z3143 121),(R u7 (R Z317 u5 5) 7)⟩,⟨Z657,(R Z2166 u122 122),Z3713,Z657⟩,⟨(R u84 Z1002 84),Z2476,Z3950,(R u84 Z1002 84)⟩,⟨(R u28 Z1349 28),Z2788,Z4099,(R u28 Z1349 28)⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1934 101),(R u64 (R u60 Z3265 60) 64),(R u65 Z418 65)⟩,⟨(R u71 Z751 71),Z2256,Z3791,(R u71 Z751 71)⟩,⟨Z1076,Z2537,Z4018,Z1076⟩,⟨Z1520,Z2837,Z1520,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1589,Z2850,(R (R u1 Z18 1) u5 5)⟩,⟨Z440,(R u101 Z1941 101),(R u64 (R u60 Z3275 60) 64),Z440⟩,⟨Z794,(R u37 Z2290 37),Z3825,Z794⟩,⟨Z1100,(R (R Z2567 u52 52) u58 58),Z4023,Z1100⟩⟩,⟨⟨(R u65 Z66 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),(R u65 Z66 65)⟩,⟨Z483,Z2056,Z3385,Z483⟩,⟨(R u65 Z856 65),Z2367,Z3904,(R u65 Z856 65)⟩,⟨(R u84 Z1215 84),Z2646,(R Z4041 u91 91),(R u84 Z1215 84)⟩⟩,⟨⟨(R u84 Z183 84),Z1758,(R u121 Z3036 121),(R u84 Z183 84)⟩,⟨(R Z595 u92 92),Z2117,Z3653,(R Z595 u92 92)⟩,⟨Z910,Z2420,Z3938,Z910⟩,⟨(R u121 Z1271 121),(R u101 Z2736 101),Z4075,(R u121 Z1271 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1869,(R (R (R Z3206 u94 94) u122 122) u128 128),(R u7 Z340 7)⟩,⟨(R Z699 u94 94),(R (R Z2194 u44 44) u59 59),Z3756,(R Z699 u94 94)⟩,⟨(R u84 Z1015 84),(R Z2487 u128 128),Z3955,(R u84 Z1015 84)⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2794,Z4115,(R u60 (R u28 Z1407 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1605 u91 91),(R u64 Z2867 64),(R u65 Z23 65)⟩,⟨Z457,(R u101 (R u71 Z1988 71) 101),(R u64 (R u60 Z3282 60) 64),Z457⟩,⟨Z800,(R u101 Z2311 101),Z3840,Z800⟩,⟨(R u7 Z1146 7),(R Z2591 u122 122),Z4028,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z71 65),Z1712,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z71 65)⟩,⟨Z493,Z2064,Z3479,Z493⟩,⟨Z882,Z2372,Z3914,Z882⟩,⟨Z1223,Z2679,(R Z4045 u91 91),Z1223⟩⟩,⟨⟨Z189,Z1773,(R u57 Z3123 57),Z189⟩,⟨Z602,(R (R Z2141 u44 44) u58 58),Z3665,Z602⟩,⟨Z935,(R u64 Z2443 64),(R Z3943 u91 91),Z935⟩,⟨Z1322,Z2760,Z4084,Z1322⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1892 101),Z3255,(R u71 Z367 71)⟩,⟨(R u71 Z736 71),Z2219,Z3778,(R u71 Z736 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u57 Z2503 57),Z3962,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1469,Z2802,Z4154,Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2897,(R u65 Z32 65)⟩,⟨Z470,Z2011,Z3322,Z470⟩,⟨Z804,Z2342,Z3868,Z804⟩,⟨(R u71 Z1161 71),(R (R Z2616 u52 52) u59 59),Z4033,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1729,(R u121 Z2938 121),(R u7 (R u1 Z101 1) 7)⟩,⟨Z526,(R u57 Z2076 57),Z3505,Z526⟩,⟨Z895,Z2380,Z3922,Z895⟩,⟨Z1228,(R u84 Z2689 84),Z4063,Z1228⟩⟩,⟨⟨(R Z296 u69 69),Z1818,(R u121 Z3137 121),(R Z296 u69 69)⟩,⟨(R Z647 u69 69),Z2158,Z3707,(R Z647 u69 69)⟩,⟨(R u84 Z950 84),Z2466,Z3947,(R u84 Z950 84)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2783,Z4092,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨Z386,(R u101 (R Z1904 u69 69) 101),(R Z3260 u128 128),Z386⟩,⟨(R u71 Z745 71),Z2250,Z3784,(R u71 Z745 71)⟩,⟨Z1062,(R u121 Z2525 121),(R Z4000 u91 91),Z1062⟩,⟨(R Z1498 u94 94),Z2830,(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2907 u128 128),(R u1 Z43 1)⟩,⟨Z478,Z2051,Z3351,Z478⟩,⟨(R u65 Z840 65),Z2359,Z3896,(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),Z2642,(R Z4037 u91 91),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1752,(R u121 Z2942 121),(R u71 (R u65 Z127 65) 71)⟩,⟨Z573,(R u121 Z2100 121),Z3570,Z573⟩,⟨(R u84 Z904 84),Z2411,Z3930,(R u84 Z904 84)⟩,⟨(R u57 Z1253 57),(R u37 Z2712 37),Z4070,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1859,(R u121 Z3144 121),(R u71 Z320 71)⟩,⟨Z677,(R Z2167 u122 122),Z3715,Z677⟩,⟨(R u84 Z1006 84),(R Z2482 u128 128),Z3951,(R u84 Z1006 84)⟩,⟨(R u28 Z1395 28),Z2790,Z4100,(R u28 Z1395 28)⟩⟩,⟨⟨(R u65 Z422 65),(R u101 Z1936 101),(R u64 Z3266 64),(R u65 Z422 65)⟩,⟨Z771,Z2260,Z3818,Z771⟩,⟨Z1094,Z2541,Z4019,Z1094⟩,⟨Z1581,Z2839,Z1581,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1594,Z2855,(R u65 Z19 65)⟩,⟨Z446,(R u37 (R u7 Z1962 7) 37),(R u64 (R u60 Z3276 60) 64),Z446⟩,⟨Z796,(R u101 Z2304 101),Z3830,Z796⟩,⟨Z1101,Z2580,Z4024,Z1101⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),(R u65 Z67 65)⟩,⟨Z486,Z2057,Z3388,Z486⟩,⟨Z859,Z2368,(R Z3905 u91 91),Z859⟩,⟨Z1217,Z2674,(R Z4042 u91 91),Z1217⟩⟩,⟨⟨(R u84 Z184 84),Z1760,(R u121 Z3037 121),(R u84 Z184 84)⟩,⟨(R Z596 u92 92),Z2126,Z3656,(R Z596 u92 92)⟩,⟨Z917,Z2424,Z3939,Z917⟩,⟨(R Z1282 u91 91),(R u101 Z2745 101),Z4077,(R Z1282 u91 91)⟩⟩,⟨⟨(R u7 Z341 7),Z1870,(R (R (R Z3207 u94 94) u122 122) u128 128),(R u7 Z341 7)⟩,⟨(R Z704 u94 94),(R (R Z2195 u44 44) u59 59),Z3763,(R Z704 u94 94)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u57 Z2490 57),Z3956,(R (R u84 Z1017 84) u92 92)⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2796,Z4121,(R u60 (R u28 Z1410 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1606,Z2886,(R u65 Z25 65)⟩,⟨Z458,(R u101 (R u71 Z1997 71) 101),(R u64 (R u60 Z3283 60) 64),Z458⟩,⟨Z801,Z2325,Z3854,Z801⟩,⟨(R u7 Z1148 7),(R Z2592 u122 122),Z4029,(R u7 Z1148 7)⟩⟩,⟨⟨Z87,Z1724,(R u121 Z2935 121),Z87⟩,⟨Z509,(R u57 Z2067 57),Z3486,Z509⟩,⟨Z883,Z2375,Z3916,Z883⟩,⟨(R u84 Z1225 84),(R u84 Z2680 84),(R Z4046 u91 91),(R u84 Z1225 84)⟩⟩,⟨⟨Z261,Z1813,(R u57 Z3124 57),Z261⟩,⟨Z605,(R (R Z2143 u44 44) u58 58),Z3670,Z605⟩,⟨(R Z938 u20 20),Z2462,Z3944,(R Z938 u20 20)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z2772,Z4086,(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1898 101),Z3257,(R u71 Z368 71)⟩,⟨(R u71 Z739 71),Z2220,Z3780,(R u71 Z739 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 Z2516 121),(R Z3963 u91 91),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1472,Z2803,Z1472,Z1472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2898,(R u65 Z33 65)⟩,⟨Z472,Z2022,Z3327,Z472⟩,⟨Z806,Z2347,Z3875,Z806⟩,⟨(R u71 Z1163 71),(R (R Z2618 u52 52) u59 59),(R Z4034 u91 91),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1732,(R u121 Z2939 121),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z540 u91 91),(R u57 Z2080 57),Z3506,(R Z540 u91 91)⟩,⟨Z899,Z2385,Z3924,Z899⟩,⟨(R u57 Z1239 57),(R u84 Z2692 84),Z4066,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1839 u44 44) u52 52),(R u121 Z3138 121),(R Z297 u69 69)⟩,⟨(R Z651 u69 69),Z2161,Z3708,(R Z651 u69 69)⟩,⟨(R Z969 u91 91),Z2472,Z3948,(R Z969 u91 91)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z2784,Z4094,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z387,Z1931,(R Z3261 u128 128),Z387⟩,⟨(R u71 Z748 71),Z2253,Z3786,(R u71 Z748 71)⟩,⟨(R Z1072 u69 69),(R u121 Z2529 121),Z4004,(R Z1072 u69 69)⟩,⟨Z1508,Z2833,Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1666 1) 37),(R Z2909 u128 128),(R u65 Z63 65)⟩,⟨Z480,Z2053,Z3357,Z480⟩,⟨(R u65 Z843 65),Z2361,Z3898,(R u65 Z843 65)⟩,⟨(R u71 Z1174 71),Z2643,(R Z4038 u91 91),(R u71 Z1174 71)⟩⟩,⟨⟨(R Z162 u20 20),Z1753,(R u121 Z2943 121),(R Z162 u20 20)⟩,⟨Z583,(R u121 Z2102 121),Z3589,Z583⟩,⟨(R u84 Z905 84),Z2414,Z3932,(R u84 Z905 84)⟩,⟨(R u57 Z1254 57),(R u101 Z2729 101),Z4071,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1865,(R u121 Z3149 121),(R u71 Z321 71)⟩,⟨Z678,(R Z2168 u122 122),Z3716,Z678⟩,⟨(R u84 Z1008 84),(R Z2484 u128 128),Z3952,(R u84 Z1008 84)⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2791,Z4102,(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1937 101),(R u64 (R u60 Z3269 60) 64),(R u65 Z424 65)⟩,⟨Z787,Z2262,Z3820,Z787⟩,⟨Z1095,(R (R Z2562 u52 52) u58 58),Z4020,Z1095⟩,⟨Z1582,Z2841,Z1582,Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1595,Z2858,(R u65 Z21 65)⟩,⟨Z447,(R u37 (R u7 Z1973 7) 37),(R u64 (R u60 Z3277 60) 64),Z447⟩,⟨Z797,(R u101 Z2307 101),Z3833,Z797⟩,⟨Z1102,(R Z2588 u122 122),Z4025,Z1102⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),(R u65 Z69 65)⟩,⟨Z488,Z2058,Z3458,Z488⟩,⟨Z864,Z2369,(R Z3906 u91 91),Z864⟩,⟨(R u84 Z1219 84),Z2676,(R Z4043 u91 91),(R u84 Z1219 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1761,(R u121 Z3039 121),(R u84 Z186 84)⟩,⟨(R Z597 u92 92),(R (R Z2138 u44 44) u58 58),Z3658,(R Z597 u92 92)⟩,⟨Z930,Z2430,Z3941,Z930⟩,⟨Z1288,Z2748,Z4080,Z1288⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),(R u71 Z365 71)⟩,⟨(R u7 Z723 7),Z2217,Z3775,(R u7 Z723 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u57 Z2493 57),Z3958,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2797,Z4125,(R u60 (R u28 Z1413 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u28 Z1619 28) 64),Z2888,(R u65 Z26 65)⟩,⟨Z459,(R u101 (R u71 Z1999 71) 101),Z3319,Z459⟩,⟨Z802,Z2329,Z3861,Z802⟩,⟨(R u7 Z1149 7),Z2594,Z4030,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1726,(R u121 Z2936 121),(R u7 (R u1 Z89 1) 7)⟩,⟨Z520,(R u57 Z2070 57),Z3500,Z520⟩,⟨(R u84 Z892 84),Z2377,Z3919,(R u84 Z892 84)⟩,⟨(R u84 Z1226 84),Z2685,(R Z4048 u91 91),(R u84 Z1226 84)⟩⟩,⟨⟨Z267,Z1814,(R u121 Z3132 121),Z267⟩,⟨Z609,Z2144,Z3674,Z609⟩,⟨(R u84 Z944 84),Z2463,Z3945,(R u84 Z944 84)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z2780,Z4088,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1899 101),(R Z3258 u128 128),(R u71 Z369 71)⟩,⟨(R u71 Z740 71),Z2221,Z3782,(R u71 Z740 71)⟩,⟨Z1028,(R u121 Z2519 121),Z3967,Z1028⟩,⟨(R Z1495 u94 94),Z2804,(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1656 u94 94) u128 128),Z2901,(R (R u65 Z34 65) u69 69)⟩,⟨Z476,Z2029,Z3337,Z476⟩,⟨(R u1 Z823 1),Z2356,Z3881,(R u1 Z823 1)⟩,⟨(R u71 Z1165 71),Z2633,(R Z4035 u91 91),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1749,(R u121 Z2940 121),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z545 u91 91),(R u121 Z2093 121),Z3534,(R Z545 u91 91)⟩,⟨(R u84 Z901 84),Z2386,Z3926,(R u84 Z901 84)⟩,⟨(R u57 Z1242 57),(R u37 Z2703 37),Z4067,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1842 u44 44) u52 52),(R u121 Z3142 121),(R Z298 u69 69)⟩,⟨Z652,(R Z2164 u122 122),Z3712,Z652⟩,⟨(R u84 Z999 84),Z2474,Z3949,(R u84 Z999 84)⟩,⟨(R u28 Z1346 28),Z2786,Z4096,(R u28 Z1346 28)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1933 101),(R Z3262 u128 128),(R u65 Z415 65)⟩,⟨(R u71 Z749 71),Z2254,Z3789,(R u71 Z749 71)⟩,⟨(R Z1075 u69 69),(R u121 Z2532 121),(R Z4017 u91 91),(R Z1075 u69 69)⟩,⟨Z1517,Z2834,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1672 1) 37),(R Z2910 u128 128),(R u65 Z64 65)⟩,⟨Z481,Z2054,Z3359,Z481⟩,⟨(R u65 Z849 65),Z2365,Z3902,(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),Z2644,(R Z4039 u91 91),(R u71 Z1175 71)⟩⟩,⟨⟨(R u84 Z179 84),Z1754,(R u121 Z2944 121),(R u84 Z179 84)⟩,⟨Z587,(R u121 Z2106 121),Z3613,Z587⟩,⟨(R u84 Z906 84),Z2415,Z3935,(R u84 Z906 84)⟩,⟨(R u121 Z1268 121),(R u101 Z2732 101),Z4072,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1867,(R u64 Z3172 64),(R u71 Z330 71)⟩,⟨Z685,Z2170,Z3721,Z685⟩,⟨(R u84 Z1009 84),(R Z2485 u128 128),Z3953,(R u84 Z1009 84)⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2792,Z4104,(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨(R u65 Z430 65),(R u101 Z1939 101),(R u64 (R u60 Z3270 60) 64),(R u65 Z430 65)⟩,⟨Z790,Z2264,Z3821,Z790⟩,⟨Z1097,(R (R Z2563 u52 52) u58 58),Z4021,Z1097⟩,⟨Z1583,Z2843,Z1583,Z1583⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2483111 ok2483111)
