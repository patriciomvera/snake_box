import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2462514 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 15705260236) (lf 2023639) (lf 17314365458)) (node (lf 120409073885339) (lf 1810525) (lf 3211535) (lf 120409073885339)) (node (lf 102816082665643) (lf 108203214782563847118798886) (lf 3318163) (lf 102816082665643)) (node (lf 4094009373) (lf 69826438324327) (lf 4094009373) (lf 4094009373))) (node (node (lf 42334217805837) (lf 1712209) (lf 2072701) (lf 42334217805837)) (node (lf 12819112095) (lf 123709890928845) (lf 3440925) (lf 12819112095)) (node (lf 3154468903) (lf 128108608659657) (lf 3441009) (lf 3154468903)) (node (lf 8523341883) (lf 132507192107241) (lf 8523341883) (lf 8523341883))) (node (node (lf 5435957261) (lf 119861130461395) (lf 9445872510601273245884) (lf 5435957261)) (node (lf 6509830161) (lf 1843297) (lf 3522861) (lf 6509830161)) (node (lf 3288702993) (lf 68727060930667) (lf 3383707) (lf 3288702993)) (node (lf 175925887369248) (lf 811091) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 14295474325) (lf 1108003719927611542) (lf 141304359002337) (lf 14295474325)) (node (lf 6912598055) (lf 128658297356515) (lf 3162439) (lf 6912598055)) (node (lf 135252682260630) (lf 130307900350637) (lf 1867876) (lf 135252682260630)) (node (lf 56630687899719) (lf 7852564565) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1220749) (lf 5436448781) (lf 8389615707) (lf 1220749)) (node (lf 1286173) (lf 68725718605853) (lf 3326223) (lf 1286173)) (node (lf 1417261) (lf 9076843046387410583718) (lf 3391845) (lf 1417261)) (node (lf 12685107373) (lf 140203907735787) (lf 12685107373) (lf 12685107373))) (node (node (lf 95118293082253) (lf 123709085556937) (lf 14020088513050138345532) (lf 95118293082253)) (node (lf 14966579355) (lf 123709890863261) (lf 3227943) (lf 14966579355)) (node (lf 7449600047) (lf 1925227) (lf 3391859) (lf 7449600047)) (node (lf 12819325103) (lf 9445818464106941382832) (lf 12819325103) (lf 12819325103))) (node (node (lf 10805715081) (lf 102762974726246480931749908) (lf 14093884496544365527102) (lf 10805715081)) (node (lf 2617548835) (lf 1013431976714698912) (lf 3277119) (lf 2617548835)) (node (lf 925745) (lf 68727060930661) (lf 123156845821996) (lf 925745)) (node (lf 1459212463857270853) (lf 2056437) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 5838659603) (lf 794711) (lf 3162371) (lf 5838659603)) (node (lf 15436464295) (lf 107598678058756990325784612) (lf 3195211) (lf 15436464295)) (node (lf 94905178124558541550600218) (lf 139104396091597) (lf 2064508) (lf 94905178124558541550600218)) (node (lf 15436677319) (lf 16443547861) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 882795696851353736) (lf 15906513101) (lf 16980599019) (lf 882795696851353736)) (node (lf 8117288054694580748428) (lf 68725987057693) (lf 3424531) (lf 8117288054694580748428)) (node (lf 103915728511147) (lf 7047274597) (lf 3359079) (lf 103915728511147)) (node (lf 12684992669) (lf 1080995317913796782) (lf 12684992669) (lf 12684992669))) (node (node (lf 385041) (lf 123709085524113) (lf 139105067180221) (lf 385041)) (node (lf 2214846493) (lf 69825498701911) (lf 3424553) (lf 2214846493)) (node (lf 11745452199) (lf 16040960235) (lf 3219847) (lf 11745452199)) (node (lf 17114325167) (lf 958563) (lf 17114325167) (lf 17114325167))) (node (node (lf 7674638256168252833928) (lf 1098995421161226388) (lf 140203773386943) (lf 7674638256168252833928)) (node (lf 6778298403) (lf 1153045214430625952) (lf 3408193) (lf 6778298403)) (node (lf 131953275027600) (lf 68726792429645) (lf 1523770) (lf 131953275027600)) (node (lf 13758963909) (lf 2023635) (lf 13758963909) (lf 13758963909))) (node (node (lf 14362591383) (lf 794697) (lf 3326211) (lf 14362591383)) (node (lf 1333122667527847944) (lf 9003074085041039229124) (lf 3178833) (lf 1333122667527847944)) (node (lf 1126004372998013082) (lf 130307497500845) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1044949476249747652) (lf 8523800679) (lf 1044949476249747652) (lf 1044949476249747652)))) (node (node (node (lf 13490069641) (lf 15906611405) (lf 17114816731) (lf 13490069641)) (node (lf 2080595991) (lf 123709890978005) (lf 3424537) (lf 2080595991)) (node (lf 8707709976289488486540) (lf 7584161893) (lf 3211631) (lf 8707709976289488486540)) (node (lf 1135011022429847708) (lf 13577312605488510992432) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 1433759) (lf 5839151123) (lf 9445872513900345131196) (lf 1433759)) (node (lf 2214830097) (lf 140202833862871) (lf 3309867) (lf 2214830097)) (node (lf 1450033) (lf 16040943787) (lf 3441021) (lf 1450033)) (node (lf 1441185969645944864) (lf 974899) (lf 1441185969645944864) (lf 1441185969645944864))) (node (node (lf 1946329107) (lf 122609976533143) (lf 9445881521099197104318) (lf 1946329107)) (node (lf 15369347237) (lf 6778806307) (lf 3522881) (lf 15369347237)) (node (lf 1564839) (lf 132507057873125) (lf 1753174) (lf 1564839)) (node (lf 125908377247941) (lf 1126035163149254866) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 32437673631771) (lf 16846135515) (lf 3178765) (lf 32437673631771)) (node (lf 32438613270563) (lf 9003074083391570215076) (lf 3391829) (lf 32438613270563)) (node (lf 8389107771) (lf 1957999) (lf 8389107771) (lf 8389107771)) (node (lf 1044949476249731208) (lf 17114783959) (lf 1044949476249731208) (lf 1044949476249731208))))) (node (node (node (node (lf 1220745) (lf 1679437) (lf 2056315) (lf 1220745)) (node (lf 102265185861787) (lf 68725987057755) (lf 3244303) (lf 102265185861787)) (node (lf 129205167038635) (lf 108202919607636519910162470) (lf 3342687) (lf 129205167038635)) (node (lf 8389107757) (lf 69826438291503) (lf 8389107757) (lf 8389107757))) (node (node (lf 1207006483456327693) (lf 44535388905489) (lf 14020088513050675347548) (lf 1207006483456327693)) (node (lf 14966595743) (lf 139103322218709) (lf 3522845) (lf 14966595743)) (node (lf 4228243499) (lf 132506789404873) (lf 3457393) (lf 4228243499)) (node (lf 8523341871) (lf 9445818464107210014928) (lf 8523341871) (lf 8523341871))) (node (node (lf 82209907429036952849055752) (lf 1744981) (lf 2089087) (lf 82209907429036952849055752)) (node (lf 123705863954589) (lf 141302345490653) (lf 3457327) (lf 123705863954589)) (node (lf 7583703085) (lf 62129722712109) (lf 3539327) (lf 7583703085)) (node (lf 1613893) (lf 811059) (lf 1613893) (lf 1613893))) (node (node (lf 1745045) (lf 1108007568553853078) (lf 141304358904033) (lf 1745045)) (node (lf 56628003266595) (lf 107598678076773038304280644) (lf 3227975) (lf 56628003266595)) (node (lf 1531963) (lf 139104127639725) (lf 131956831289446) (lf 1531963)) (node (lf 179226167279687) (lf 16980549861) (lf 179226167279687) (lf 179226167279687)))) (node (node (node (lf 1351821) (lf 7315497029) (lf 8389615675) (lf 1351821)) (node (lf 15944730714125) (lf 68725987057749) (lf 3490065) (lf 15944730714125)) (node (lf 90673421238059478307651620) (lf 9076870067985174806694) (lf 3424613) (lf 90673421238059478307651620)) (node (lf 12685107357) (lf 140203907735783) (lf 12685107357) (lf 12685107357))) (node (node (lf 112710479126669) (lf 132506252353741) (lf 114852565098911132447113276) (lf 112710479126669)) (node (lf 14966579351) (lf 139103322218653) (lf 3309863) (lf 14966579351)) (node (lf 91277957943850287122169894) (lf 7315742763) (lf 3252619) (lf 91277957943850287122169894)) (node (lf 12819325087) (lf 9445818463007429755056) (lf 12819325087) (lf 12819325087))) (node (node (lf 11879587985) (lf 1098999269653364932) (lf 14093884494345342271550) (lf 11879587985)) (node (lf 87650737709102135901454371) (lf 1153045214564941984) (lf 3326271) (lf 87650737709102135901454371)) (node (lf 7583703057) (lf 62129722662957) (lf 131952938975276) (lf 7583703057)) (node (lf 1459221259950293061) (lf 2007267) (lf 1459221259950293061) (lf 1459221259950293061))) (node (node (lf 5838725143) (lf 712777) (lf 3195139) (lf 5838725143)) (node (lf 3288653833) (lf 107598678076773038304034852) (lf 3244363) (lf 3288653833)) (node (lf 1126004373065261226) (lf 132507057627309) (lf 2080894) (lf 1126004373065261226)) (node (lf 15436792007) (lf 2007269) (lf 15436792007) (lf 15436792007)))) (node (node (node (lf 1122313) (lf 14832738501) (lf 16980599003) (lf 1122313)) (node (lf 8117414157133615939724) (lf 68725718556749) (lf 3490067) (lf 8117414157133615939724)) (node (lf 103915728511117) (lf 7584161895) (lf 3408231) (lf 103915728511117)) (node (lf 16980091053) (lf 1144046262788374702) (lf 16980091053) (lf 16980091053))) (node (node (lf 148437157003280) (lf 132506252353681) (lf 141304224653533) (lf 148437157003280)) (node (lf 270367) (lf 12913153249393756520478) (lf 3457321) (lf 270367)) (node (lf 16040452267) (lf 15906726115) (lf 3375485) (lf 16040452267)) (node (lf 17114325151) (lf 958515) (lf 17114325151) (lf 17114325151))) (node (node (lf 1812127763) (lf 9003002017000365523092) (lf 9445881521099734106334) (lf 1812127763)) (node (lf 6778363941) (lf 1859683) (lf 3440961) (lf 6778363941)) (node (lf 3959840803) (lf 68726792429613) (lf 1638472) (lf 3959840803)) (node (lf 125908377215173) (lf 2056419) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 270345) (lf 1794139) (lf 3350935) (lf 270345)) (node (lf 1333122667527831560) (lf 9003074085041039229092) (lf 3211601) (lf 1333122667527831560)) (node (lf 1548349) (lf 139104127393965) (lf 1548349) (lf 1548349)) (node (lf 936859236700815496) (lf 8523800663) (lf 936859236700815496) (lf 936859236700815496)))) (node (node (node (lf 13422952585) (lf 14832738445) (lf 17114816699) (lf 13422952585)) (node (lf 4228112411) (lf 139103322218715) (lf 3522841) (lf 4228112411)) (node (lf 8707709974640019669132) (lf 7047258185) (lf 3285391) (lf 8707709974640019669132)) (node (lf 1564735) (lf 13577312605488510795824) (lf 1564735) (lf 1564735))) (node (node (lf 11678236816) (lf 14430150867) (lf 9445872513900345000124) (lf 11678236816)) (node (lf 6509830173) (lf 140202833862815) (lf 3326251) (lf 6509830173)) (node (lf 401455) (lf 9224444023324234498218) (lf 3473789) (lf 401455)) (node (lf 175926021685296) (lf 1007715) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 5704425491) (lf 1108007568553951430) (lf 9445881518900173848766) (lf 5704425491)) (node (lf 1876133) (lf 15504023779) (lf 3547567) (lf 1876133)) (node (lf 1564823) (lf 139104396091627) (lf 1835104) (lf 1564823)) (node (lf 15369609413) (lf 2007157) (lf 15369609413) (lf 15369609413))) (node (node (lf 32437539397651) (lf 14698569883) (lf 3195149) (lf 32437539397651)) (node (lf 58827831877675) (lf 9003074085041038983332) (lf 3424597) (lf 58827831877675)) (node (lf 33539064438813) (lf 69826572574827) (lf 33539064438813) (lf 33539064438813)) (node (lf 181426532859980) (lf 2089207) (lf 181426532859980) (lf 181426532859980))))) (node (node (node (node (lf 1351817) (lf 5436448837) (lf 8523849851) (lf 1351817)) (node (lf 119857371906203) (lf 68725718605909) (lf 3260687) (lf 119857371906203)) (node (lf 128654538801323) (lf 108203214755541699262988326) (lf 3514795) (lf 128654538801323)) (node (lf 8389107741) (lf 13503521126143666995246) (lf 8389107741) (lf 8389107741))) (node (node (lf 1207006484530069517) (lf 62128917192777) (lf 14020088513050675347516) (lf 1207006484530069517)) (node (lf 10671579287) (lf 123709890928797) (lf 3359011) (lf 10671579287)) (node (lf 7449468971) (lf 132506789388489) (lf 3482023) (lf 7449468971)) (node (lf 8523341855) (lf 8892402629997261095088) (lf 8523341855) (lf 8523341855))) (node (node (lf 10805715085) (lf 6241820741) (lf 14093884496544902529086) (lf 10805715085)) (node (lf 123705863938193) (lf 141302345375905) (lf 3359035) (lf 123705863938193)) (node (lf 7583703085) (lf 68726792478821) (lf 1277980) (lf 7583703085)) (node (lf 55531042054213) (lf 111830139851395718072385586) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1237015) (lf 5839167561) (lf 141304224686305) (lf 1237015)) (node (lf 1324114368627269666) (lf 107598678076773038304280612) (lf 3342663) (lf 1324114368627269666)) (node (lf 94905178124558541550665770) (lf 132507057823949) (lf 1884262) (lf 94905178124558541550665770)) (node (lf 127008023060679) (lf 16980549845) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1613973) (lf 5167947789) (lf 8523833403) (lf 1613973)) (node (lf 85837127663781805736280084) (lf 53332555767837) (lf 3358995) (lf 85837127663781805736280084)) (node (lf 90673421238059478307651596) (lf 1908841) (lf 3457381) (lf 90673421238059478307651596)) (node (lf 16980091067) (lf 140203907735727) (lf 16980091067) (lf 16980091067))) (node (node (lf 11611119757) (lf 132505178579089) (lf 14020088509751603462204) (lf 11611119757)) (node (lf 1318945) (lf 139103053652125) (lf 3326247) (lf 1318945)) (node (lf 12819243183) (lf 7449960491) (lf 3449251) (lf 12819243183)) (node (lf 17114325179) (lf 974965) (lf 17114325179) (lf 17114325179))) (node (node (lf 14027071633) (lf 990909030104334484) (lf 115457101795695841518534718) (lf 14027071633)) (node (lf 1351717) (lf 9445746397716005126304) (lf 3350935) (lf 1351717)) (node (lf 132503030849709) (lf 68727060930637) (lf 1409068) (lf 132503030849709)) (node (lf 117111747322053) (lf 2007251) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1252047977422446610) (lf 794709) (lf 3227907) (lf 1252047977422446610)) (node (lf 3288637449) (lf 130307497681093) (lf 3293515) (lf 3288637449)) (node (lf 1126004373065261210) (lf 139104127590605) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1646665) (lf 2007253) (lf 1646665) (lf 1646665)))) (node (node (node (lf 139273) (lf 15906480325) (lf 16980598971) (lf 139273)) (node (lf 8117414155484147122316) (lf 68725718556701) (lf 3277079) (lf 8117414155484147122316)) (node (lf 8707709976289488486564) (lf 7047274569) (lf 3539303) (lf 8707709976289488486564)) (node (lf 16980091037) (lf 1144045712696983726) (lf 16980091037) (lf 16980091037))) (node (node (lf 1302673) (lf 5704933395) (lf 141304224653501) (lf 1302673)) (node (lf 6509830175) (lf 123710025195735) (lf 3522857) (lf 6509830175)) (node (lf 16040452263) (lf 16846266603) (lf 3391869) (lf 16040452263)) (node (lf 4228358177) (lf 1007735) (lf 4228358177) (lf 4228358177))) (node (node (lf 82814444134824463330082835) (lf 1098999269653250196) (lf 9445881521099734106302) (lf 82814444134824463330082835)) (node (lf 1417381) (lf 6913040483) (lf 3473729) (lf 1417381)) (node (lf 3959840787) (lf 59930162339885) (lf 117661971955796) (lf 3959840787)) (node (lf 14295834821) (lf 2056403) (lf 14295834821) (lf 14295834821))) (node (node (lf 1261025489326342152) (lf 6376087579) (lf 3482023) (lf 1261025489326342152)) (node (lf 1400875) (lf 8707908163813707907236) (lf 3244369) (lf 1400875)) (node (lf 4094124077) (lf 8855504637150434525356) (lf 4094124077) (lf 4094124077)) (node (lf 1044945627757707400) (lf 7986798679) (lf 1044945627757707400) (lf 1044945627757707400)))) (node (node (node (lf 1155085) (lf 15906480269) (lf 16846250171) (lf 1155085)) (node (lf 4228112407) (lf 123709890977949) (lf 3375389) (lf 4228112407)) (node (lf 8707709976289488437388) (lf 7584161865) (lf 3375473) (lf 8707709976289488437388)) (node (lf 4228341807) (lf 13577312605488242360368) (lf 4228341807) (lf 4228341807))) (node (node (lf 1187857) (lf 14698586323) (lf 9445872513899808129212) (lf 1187857)) (node (lf 270353) (lf 140202699612375) (lf 3391789) (lf 270353)) (node (lf 7583703087) (lf 1941613) (lf 3539325) (lf 7583703087)) (node (lf 175926021685280) (lf 1007699) (lf 175926021685280) (lf 175926021685280))) (node (node (lf 5704491029) (lf 999917328870719638) (lf 9408965512754617893054) (lf 5704491029)) (node (lf 1368103) (lf 15772459235) (lf 3178821) (lf 1368103)) (node (lf 1368215) (lf 132507057873069) (lf 126459138850916) (lf 1368215)) (node (lf 15369674949) (lf 8389566565) (lf 15369674949) (lf 15369674949))) (node (node (lf 50031738724379) (lf 16846119067) (lf 3326221) (lf 50031738724379)) (node (lf 10994520702001000833058) (lf 1892455) (lf 3211615) (lf 10994520702001000833058)) (node (lf 68723570860077) (lf 69826572574823) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794253) (lf 16577781975) (lf 1794253) (lf 1794253))))) (node (node (node (node (lf 1613961) (lf 7315529805) (lf 8389615723) (lf 1613961)) (node (lf 119859250970779) (lf 51133398294557) (lf 3293455) (lf 119859250970779)) (node (lf 128655344124075) (lf 9076870068535266394310) (lf 3375461) (lf 128655344124075)) (node (lf 68723570745373) (lf 132507192090855) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 10537279629) (lf 12396644407632368042000) (lf 14020088513050675216444) (lf 10537279629)) (node (lf 12819095707) (lf 139103322218701) (lf 3211559) (lf 12819095707)) (node (lf 7449468967) (lf 131957033582820) (lf 3539313) (lf 7449468967)) (node (lf 11732696719070832476190) (lf 9445818464107209818288) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 11879456909) (lf 6241820693) (lf 14093884496544902398014) (lf 11879456909)) (node (lf 88521290514576) (lf 1153045214564942032) (lf 3391803) (lf 88521290514576)) (node (lf 401425) (lf 68726792478765) (lf 117659287601196) (lf 401425)) (node (lf 55531042086981) (lf 2023669) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 2080563219) (lf 712789) (lf 141304291786976) (lf 2080563219)) (node (lf 15503581351) (lf 107598382910851810972958756) (lf 3162443) (lf 15503581351)) (node (lf 94905178124558541550665754) (lf 132507057823917) (lf 1966192) (lf 94905178124558541550665754)) (node (lf 14362935495) (lf 2072821) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 1613989) (lf 14832771277) (lf 17114833147) (lf 1613989)) (node (lf 85837127663781805736230924) (lf 68725987057741) (lf 3391763) (lf 85837127663781805736230924)) (node (lf 90673421238059478307602444) (lf 62129454243941) (lf 3539301) (lf 90673421238059478307602444)) (node (lf 103916399599773) (lf 140203773485287) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 112711552966797) (lf 132506252353737) (lf 141304224768237) (lf 112711552966797)) (node (lf 2214846493) (lf 1826911) (lf 3408169) (lf 2214846493)) (node (lf 16040468655) (lf 109412288176133265261609002) (lf 3187075) (lf 16040468655)) (node (lf 140200551866543) (lf 1007733) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 14027202705) (lf 1098999269653364884) (lf 140204578824415) (lf 14027202705)) (node (lf 3020202019) (lf 1153045214564843680) (lf 3375425) (lf 3020202019)) (node (lf 132503030833297) (lf 68727060930605) (lf 139649520484396) (lf 132503030833297)) (node (lf 125907840344261) (lf 2056439) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 14429708439) (lf 696393) (lf 3252619) (lf 14429708439)) (node (lf 1333122667527847972) (lf 130307497681061) (lf 3342667) (lf 1333122667527847972)) (node (lf 1126003273486385306) (lf 139104127590573) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 128106595147913) (lf 2023543) (lf 128106595147913) (lf 128106595147913)))) (node (node (node (lf 598025) (lf 13758931085) (lf 17114816747) (lf 598025)) (node (lf 8117414157133615890572) (lf 68725718491165) (lf 3408153) (lf 8117414157133615890572)) (node (lf 8707655931444491223180) (lf 62129454227529) (lf 3359083) (lf 8707655931444491223180)) (node (lf 139100905906333) (lf 1974385) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1433745) (lf 6107619411) (lf 9445872513900345131228) (lf 1433745)) (node (lf 270365) (lf 140202833862875) (lf 3195179) (lf 270365)) (node (lf 16040583343) (lf 15906726059) (lf 3416479) (lf 16040583343)) (node (lf 4228259873) (lf 974947) (lf 4228259873) (lf 4228259873))) (node (node (lf 1220629) (lf 1761367) (lf 9445881521099733975230) (lf 1220629)) (node (lf 15369347237) (lf 7181475939) (lf 3506497) (lf 15369347237)) (node (lf 134153036398740) (lf 68726792233005) (lf 1736788) (lf 134153036398740)) (node (lf 15369576645) (lf 1859795) (lf 15369576645) (lf 15369576645))) (node (node (lf 1269787) (lf 14967087323) (lf 3547567) (lf 1269787)) (node (lf 32438747504683) (lf 9003056068993060733092) (lf 3342673) (lf 32438747504683)) (node (lf 4094124061) (lf 9298240007368015970476) (lf 4094124061) (lf 4094124061)) (node (lf 1044949476249747592) (lf 17114783975) (lf 1044949476249747592) (lf 1044949476249747592)))) (node (node (node (lf 24740957921293) (lf 8707854109071898083468) (lf 16846119099) (lf 24740957921293)) (node (lf 10805829783) (lf 139103053766813) (lf 3391773) (lf 10805829783)) (node (lf 4228259887) (lf 132506789404901) (lf 3408241) (lf 4228259887)) (node (lf 4228341791) (lf 13577312604388730732592) (lf 4228341791) (lf 4228341791))) (node (node (lf 3288473613) (lf 14698602707) (lf 9335178535360133824700) (lf 3288473613)) (node (lf 794657) (lf 140202699579551) (lf 3457325) (lf 794657)) (node (lf 401453) (lf 62129722712165) (lf 3359103) (lf 401453)) (node (lf 175926021586976) (lf 1007667) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 1286293) (lf 1108007568553951382) (lf 141304359002353) (lf 1286293)) (node (lf 6912532515) (lf 15772475619) (lf 3227973) (lf 6912532515)) (node (lf 12819161239) (lf 139104127639781) (lf 131956697071716) (lf 12819161239)) (node (lf 1630279) (lf 8389566549) (lf 1630279) (lf 1630279))) (node (node (lf 102815008792731) (lf 9224371956933029675162) (lf 3162383) (lf 102815008792731)) (node (lf 10994736874783114616866) (lf 108203214782563847118798918) (lf 3277151) (lf 10994736874783114616866)) (node (lf 68723570860061) (lf 69826572574767) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925339) (lf 2023655) (lf 1925339) (lf 1925339))))))
set_option maxRecDepth 524288 in
private def p2462514 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa3421a82f305b61862146c55703ee03340a48175051a18662b285790ad61184177c26d0ab50a361f3815705b6003417b41f7829205d430b860f09a612c41f385370aa607dc19085650af20a342f68545032a0bbc21f461787f60ffc2b586158af215920fbc3e703ee10d40ca8545051a159416d856c851b017405b81490c1e134c25884d1093e05d4189857901e603bc2b5801501c2037c230828c83ef052430784d3096214dc2a983e705de10fc1e9841103ed0bbe0a4860f09a612c426884bd093e05d41f3833d085e0db41af810b040203e407b861307b20b6c177856502ae0c4c2bc805700be03cc2b58545002a118405b828d8ab60a340bd4613847e184613385588c1f05d428b81c1034202fc306c56b0c1711842ad460987ce064c06b836f02ae10fc1e98607801a0be2302c1a10bd1180e03d846a890f0374032816080cf01ec03384868bcb068c0d284708baf0fcc22345c781a60b922d5c33107210bd62d5839883af075c17a45c3881a15022bcc40d034214fe0dd853f0a8115b606d82f285630fcc158454187e20df42224537802e0c74079453187fa0c3418e830703ca154a297c05f02ad14b601680968283050400f810e8a5710ec21e841108260dcc1004529810e024a292c3d704b5148e09f8175091e06ec03b84d1012612f400e810e891f04fc0ba81bb02ce123c2684517827e1792282c145073d140606980f289db0f241ea824e84bf04f41a085a484bb107c13f41e984ba097c1fe81e889c70fa416e83d889c30fa42b644db839a08a4150821e899b06b420d816a89970fa417c44c7831e170a000c4cd0001130e26684ca8977133425d44ad899a12b223ec4cd08f907ee28081fa8067140401944a98a5612a2260c52b09c512d629885c688d714c4235447b8a6211ea23fc52f08fd129629784e08927136c25a449189b61302245c52d09150f1629b83c4890714dc241448f8a6e131a243c505090d010e282804282571494095448d8a4a148a197c541065d032e2a080ca80ab150402a43c58a520f12197c517065d07ee27681fa8257130c09540cb894a032a02ac48d00a9122e2488054890f124c02a4483891e0152021c48b008500ce243803288ff11fc0194471890600ca000c471000105ee0bd857889f7063c27d41c587c207122c3c3eb0b0d168e1f485d6890b12140194519856607ec2d184fc88d711ac00044c58a821312050c04b014113a611782c6829b053c0a6803a870b07ec1c284e90a621462300c2b908b917fe20e810302d50f461c48454841f083c10c83a684c7107419b816a84bb09741e882628bfb1014213451b87fa079413141cb839607ea242c51b090916f61b583a68aeb0e241ae83a688b70fe415c85bd08ad11660f2825a87530ea41d58219066208021e5c1b10ae90bee22d83cf08b10bd617d83cb05e917ee112839e8bf30c9417845f785b60b741ca45f5880a111a234c52f08d2000226fc52b09bd13be27781fa8b970ecc2e545f38312055a2f8c10502e1001600281568b5b0fb40ab425587d6055a126c24d079a0952286c0df060912ce2d6850c89370f741a48424893314b424c447788ee126a240c481006511d623a84b28bdf00cc278852f08fd17b6207856a8af715ec07944b18a5a12c22f5c0d702ad085e10b82f88af715ec25845e982ee17a2275c4eb03f517a605b81bc862f142425741c5838a0c5c17545e7805e025a2f2c1750375178e017811c8bc3029404345df83ae0bda184c2db07fa079419083088bbb15fc0dd45db85ca0eec21245af87ba16ba2ecc0bf0b3e1092264c033034e121428d84c883b3076412545d785b6074c19082f68bab077417b41f788260bc40e78200800f07c400381f68ba70ad411f825a8ba30d6416e82f084b309640f944e786b60da4100412f809604bc01d41cb8396139c29784dc8b9f1014212439386620e4c09b813302d5112e21e843b06b60da42db444988960ed422445cd881a059227dc3c90052170a220c52d09f510f621e83c90881172e1df84268b87170c01d807f035605b22e1c1010b8517260e982f08b8f13a40fd45c5831205b22e1c1a902d5170623085bf85720fe422b45bd87aa097a2ddc23b049d0ac615884468b730f9c2b445b78826080224fc537093d16d616382d10146031a2d9c215042610da2d8c40f086d09860f283fd04c116be2028353084912fe08784bf084916b6292853a825b0fa40e982f6814304b4050803a894711dc25144bf8a76149425f45ab8a3e142629b85088b530fe412f44bd8a6e12f225bc531096d160e2c1849e8b4f08bc168450b8a5a142a2c7c35f0b1d169601981fb0902168e29884e88b430a94127459f8afe07022cec5350a3d16362cd851c8a7f163429f459b8a8214fa2ccc41507b1165e0ee82f88b2b0df41cc4593816e07022c8c23b04bd163e1b682008b1b1504267458b852a109a2c4c06102ad12262728473806611cc244458786ce035c1794119820e04622c0c0bf0b0116162bf81bc8b0714dc2684581837a109c2bfc4d10a6b14dc29a457d84660b32041c08304fd14462a085108af714b42694579811a01ec03c846f800200cc2358531090111b6000846f08d915de292850c89b311dc26c4575836600ea27cc53709f115ce00081fb08da14ac2754571881610922b7c0c5018600ea2b6c1d30495) (ReplayFast.packedGroup 6 0x39c0d4816084e709cc2b5466586c2132a06cc1dd01b2132a331c54d06d60d7410046618b1e0bca32fc1d504a1197615082008cb718b41004659871e080232bc35f05f119562ac83f50ac9092e0ee824a8ca70e2c2594651875604bc1d145758aea0802327c41b07b10afe1e5845708aa0afc1c6803a8c9b08ec27045c786c615321c3c2df083a0e1a12ec23f04b914ae1db83ad06960c642e343638a560a9c14d820108220d8a184c5650ab2154c1848560829703040a581c08c1305141a78608869b0d341d7409580be00b404a464b829206ea2c4c3ed0b1119260c285808c8f022404244f189e20392322c00303e5165618685948c87033424446038306180a320c3eb01ae17ca292c5250615187e06a861e82bf057c185463f8afe173a31ec2e3048a108a17ac1830c2a15fc2d742e585ea0b922b1c41d06620f6418581e5048103be07785e48abf15842b383490ad10ac620282b08abb158c2ae83130abd158e18883190ac515ee2b5855b08c6159a17ac37d05e912fe15585ed0875125606b861e883f0f741a980d3097d020620f808102d901b6242849500d90c5e258857a838b0c5c0e24501863614021c3c10306ba0e1c19d463b883a0cdc0b8425d8102097209ec14b0279180e1ee86028c570f5c11b459387ba164a16cc3df05b113761ee84dc89670fe4315412786ca049a146c3e3051910b60e9825086c70d8c21c4429896610aa08bc55704761562083c107022d0ebe21683af085118e61a785ce8c6f0fc40d18383088918d620a818d02d918ce0c185ae85cb0b5418782e48b870f7c2e14631831a06842a8462f814a01c2316c2b70832115a311c23b07ca0a8c11b443d88320fe421e4217843a085a30fc3ed0c451376203834508490a26144861e88d311a426e81c889e312a423844a5894a13c2315c2b908c6114a2e4c3e90b9118a620383470849168603085a08b1b1634222462780b611aa312c2850b49188e0c8858880af015c03a46218a6a12ba30fc409084d18760a380c103810d060d181a50b49097e1a0861c827b04f412f85a50c3b101c212461b83aa093230cc37f06f6169230bc0bf0292070230ac183037515062a083bb05fd184e11d823681fb07dc07e424b8476092a0f0c1e105fd183e20884388b7b08ec1ec457b89a606e2007c00f049914de0a48536891315ec0e0446f816a06f211cc1310209038618082ff01c212240f141f9845e07e211bc24b001a093a035c237047215ca034c06b00d211ba116c14f045a16f21e8c41d08c606b41fd83d08b3f167c2164047808e14a2304c5cf0b3a0e62301c59306a615dc29d84248b270d4c2e345818292164a057c079015e0232145c3df051616022fcc0210b4917ae09f85d88baf00a404b43c582aa08d41e245c3881605fc2c545a78712105c229452f81b6055a296c0bf0381148e09d81a30375145e25b8480867f0cfc0b244bb87d617aa247c147017a070216cc293069a108a0fbc2d903ed121e06a815685e70b6c19082f288cf035c0c8852e887b08fc1ec40c981e603240784431802a0394078442f890e03c21e1c0fb0047008c08643c187d6035c297433f82aa11b2169c5ef044d0af606a852e850f02fc0de422184560b320fbc0d105c9073e0d0851682a7054c236417b8166067c0de4151827606740dd41418342170a000c0010ad103be25480e480830dec19f83988003155c000804101de159a093c1cf0bf103be137855304da019e2d3855a808300041f385510aae049c1e98411082617b410080ef02e6064c0ca84310a9a15140a481a10af217a42b284d109aa12f4284848d04de154c033856107c20c641a580d3073e043c02082ea81df155c2a88001024e104420982010bda100c1f3843d0a560cf41b6854d0ac20f840698319028606840ba86090a2e134426984bd0a1212c408582e501de03e407b83c301ca148c24784a70c061512093c3e7087610dc0b98193032a0cf42a68545029202dc02e81c109a2134c26a849f097a1424258848d02a215841f0831901a60e640a0810f02160b940778127004203e407d82d501ca05ec2538287096905460a4843b02e602dc0e084d5091a185c21b833d06da0d7c10081510aca0c4c2bc83990ad60de422982bd0c2105460a4861705b6184c1ec4067839e0c8417840018aae00042b3846505dd010600e81c30442087a000c5510aae05240fb856107c20c64000854d02ea183c1a580d309a2134c26a84d7097a1424258848d021e042c17280ef073e082402080f901ee0f0c1e082d501ca129c255847b08d600cc011805900cd00060fb8561063205241cb83e70aa2155c0c9852d0a8a05dc05b86170382133c269859b096209bc2a9800107a60f54201840f0822104c2f6842f08ce08040d082290c2a0544169830b06f2111422483f3055e096c2ac42d383ca0b242ac82af0bad054606e80e701de041c06681150236011c0a8427387e61562000c14902ee02dc0e084d5091a134428484cf098a042418c83e1087e0cf41b1837307320804139826d0ab611842b581a1081a0dec1bf861307b20b4c17282e301a2071c27784bb000203fc0aa81648c1306841be85c30b1b16341cc452d8326017c29641f7829215442ab86090a9a05d40fb826f0aa60c8430c443584de154a146c41106be10fa0fbc55703ee03340a4817507ce)) (q (ReplayFast.packedGroup 6 0xc2a039c04105de00cc1f383970886090c20a818d0c22001600281ab035200ec0398545055615bc21f8085067a0e4c0ac80950aa6029c0548560814f034c07e409587fe08c40f282c90ba60c2c0c783d7040209840e8801904b101ce0d4841507fe0224137855303ca174c0538073087210fc15382c30402146c16f833902bd01ce19b820106e60412020c00305de05240198421048615940208551028215e42a1817709b215140df82ab015a0002020c56500060bbc01983e7082a06343088257008206ac0d4803b012a01cc2a282ab087e02a62c782b504b901ce0c6841506260df41f38073087e0a9c14d820101b607140068156812b00f4019818d058205242b082e50a9a02542a28367055615bc2eb409586260df40a480b704de06fc26784d5057e12340f184a502010106019818d02920f9c04a863500ee0102042c5450a9a0d9c2eb400383421544001819b05de00cc3088005831a0ffc1f3800505b6036c1038157047e163c3034005831a105431a83e70ac202142a282ab010210fc19e82630402065c10882150a9a034c07e855303ca07cc02f8004810b0ffc044826f0aa607942e9808500de02a428d4003834215440cd82ef00660f9c0c6863500ee0104019819b0006052404ac18d082a1004074806f0c6a0f9c2b2856105ca15342ff80d505c2055c103805f0ce5000e0cd8033031a18d403b82ef07ce000c020c033082a05242b2837d062601042a280b700e6017421f8281054e0a6c2c182010bfe1532039c149067a0dbc1cc854d0a4e060426c8580808310541558081034a0a34100400384de07ac1cb83270aca00cc0a483e70ac2154c172854d0cde003400181f480670e5c0208569076a0ee41d681490cfa15140198551034205e407781bb0a9a133c26884c50a6a059c213807705020252019c39700820ed42b4867d0a8a05241db83ad02c600cc077854d065e0d9c2b0855f0632035401685f30792131c01e826f0aa6006400881c305c6143c28584d90a7214840df8423073202cc142866a80670e5c02083b50ad219f40a483f1075a00cc1978073069e060c2ec4033872e01042b483f10ac2157c1368032831f0b7c0ff85628193063c06442d987ba176a15fc3f105d50ab61fd82be84971194225424187d2092a0cbc1970ce9081e1f38598838f0fec3274095832202520e2c3e305cd06d61ff8564834b0f8c156410187320e74103822681e301bc01d40c9810205ac08081030ade032410040ef830605142ee858a808301042b440c98552179a020c56704820104202867d02920f7c17782c10a8a0fac03980c909a214d42c580e588ce1532064c615037605e419740738aca0b6c1f584050cfa15140a483df033606840d181a50aa20cbc0c581830b160d3c040853d0a761364246848f0382179423984a909ee01cc18680c904060804131856c81930c74113839b06f214c430840738a7a124c078807301920392020c149080a0f7c17782c10ac2157c18c8033038e0712019c319080a19f42a2856502920f7c0cd81a1034606940778551030606d41b383ff0a9a00cc16c8423050a19e402042d3830605e40c2832e84830b4c2b4856706fa10141ef83130cfa1824120832e86670f7c24786250bf90cbe2a6855106ce1902120c17904810b4e2b482d30acd0b5e1ef829306a2108a169c2fd0aba15841a482d506fa10141ef81490732147c28485350c7908d619982e083ef10442db40f18a7a124c03980f0838b16340df837f016602f40e2866b050a108a0e3c14906321354246839f07be134428481f709a612c4202858d06fe0714211828505b20dec17782c104de13bc25a84ad09e610c411341c58632052429e853909b2124c28581bf03ee02cc05e807309e203c207ec1c50a6d00ce18c83df0a7a14e407e84770a1603740fb816101ca019425384ab0c4e00cc00a807481fb0c641ef853d0a7214ec24984410a16123407881f7073e005416984810526071c313846b046a0922077c349029210141ef84250a7a13640e0848f0a72142c24981a3063207dc03980ef01e101060d181a5090212dc0d081490682186402082d70a3a147c197850901f910be05e848f002a134c24c84b1085e01d233fc22707350b4e00a801705a519b605b866c8c070b5430142e586260b92304c1830c1119f60c285810cf715fc2c3453f829214fa31cc4e70402183e15384368897112c153829b0402139c30745f788ca0f9c201840d0aa2063422584390536139a2c5c1830c71161e1ef81850b150f86142842685cb0f84069834b05c90d9e02f8544822b035c1b38587074a045408085f68cf300f426383c90ce119de07a810a855b0ab433b4583830207042c1808c853f04fc280425d853e097233bc36d087d19b614a866c8ceb0ab41b9843e8caf036c2d1454181b616b21d8c1d100210bae1be85110b361502173c2dd0cad05be17383b105d5029e0b580a702dd161605d82910b09029e05380848ce708fc042467182f2060c2a8854d0cdf03542f9466d87be16160c285850bf919ae20282d90c3119a618a85528c2b04fc30a459387d614ba120c1490af102e613d82408163148c05881bd0172070228bc2d50622164a0f8c1d3064a07c2216c3e9085904c616a856081d305840b5813101d111c628b80fe8173051c2f240b1816202e4238466787fe) (ReplayFast.packedGroup 6 0x841948518803b155c000856700060f9c318800d84960bba001c003008600cc0e983e90ad20b4c006855b0486007414384cf0b360ac408b806304a100760218003006615a4169800d0ab606842a8818f0a9a04fc29684d109aa14d4246801d0ace0c940808545052201441d740338ac201042a6856907ba00342ad8003006616140774033808215340198002808315a4006855b080a01ca006c569001a0b4c0218003080a014c02085670a7e019632b856480a706842a88569001a0b4c0218003006605dc2a68545016e04fc0e084d109aa14d4246801d0ace0106117832503e2014c020806c80a7193432b81ea803b0d3c1d7828109c20f5c06d85a3025a16542b2400d8ac200342a6800300f2057c2b48003001a1534019801d0aa205e402983dd0086090c2028605099e1344262859b0a6a02142fe828909ba0a5c03284eb070a04940b4816500f6054a03cc0430ad210140018243001a1534019801d0aa206442a28605099e166c042837902f20f7426885350b9e0cf42fe828100a6159c11783ed00f20e94088811309b618ac11b83d5047a0cec10040658ad20f740bc860509a214d42fe829709ba0a240fd84b909d6137c28484cf0b3613140018243080a010c0f682d506220192042c443088a11241f783f107e609cc1578565022e116203cc56907ba05e430284d10a6a17f414b84dd051207ec25c84eb09be1424267859b098a014c2b380030486101402181ed061a0c8c03c856480cb18dc032405382921774042401d8006003400e854c806706842a8801d87da018c337400d8ad200cc2b481830b5e14f426c8003080a06842a88183027e107c0e0801d015a02dc2a28061054a062c04b40038aae0bbc2b480030aae0034336854507d6039400682d3008600042b3832507be185426885350b9e014619e80db03ad00360008567080a010c22181a10aa208bc16983250202151405b85870a7a13640e08139027e15340c481148007155c17785570ad21844001804304ae155c0008567045e1584003856507e219b416a82c10002159c1ef8405008607b40198311001a15440bc8051099e13442888535078a0b5c2fe84dd050a13ac260846d03c61432028c17906220b542478523037605ec028853309ba0252028c04303da11cc27281e30a0605e41f88405098a14442cd80e1060a17d41c080df0566014c13a8168801b014404540038086095c2ab80010ace08bc2b0819b0342068c2a880070aca0b541f8815d080a010c0f68311001a02a405b858700ba0a54299853d0a22136423b84a3091e0704058808d0982000c0f1807501d60c12003c1e50646001a028c54d0a8a0f2411784fb098e03140a7801900a1025620282d70665022e2a2854d03220d9c2434085880a126a03cc63705aa01960e482e901a203fc19f40438aa6010c07e4057802e015a021c0430282188c098405782ea04fc18b8500808702140cb85510262050402b854d034a08ec12b856902f206842a98017080a02dc2f484cf09a2134c26b84c50b3614d424c8095075a0ecc2fa844502ce1734157807900fa0494196827103d20acc03284fd09fe01d425a84850116088c0a3804280af04c40a0823b010a0fa42a980570a8a09c42d0855a80af15a40cb8551039e134c24c84d10a6a133c2cd81090262050411d81790342154c00b8085011202dc0cc8095075a17d415781e901b6019402b8254812b08ec04283e9012a15a20d2c4950a89065e098855301fa02140a0840104760904036841d09c5063e031864082ef062c06d85888263154c13785568203017c0c58592810b154c04280fd84e2156a042c0850aa206842b08569006615342a9817907ba10d42ab83ed01fa06f426885350bfa0a043098130810b15842b480850066050412b83dd0aa609bc2ab8117020205dc1f681bd09a214d404ac5fd050208da042c19b0282095c2a980170ac20c6c2b4815d032e15941378557022e0fb404280950ace02642a68387031d02660698098832f15a412b84050aa600342a681890bfe09bc2ab811707da063e036823682ef15340c4818502bf151406a8588812b005c0db81010c6618842804085810a02542a280cd031616220aec183030a02a62a6854506ce02a20a0c553026309ac2ac411b830a0d9c33841018a9a03f605b80ef8c3e1512054c0c9079219ba053c36505e1026609f8488812b0f741a485370c42173a042c3dd069218fc2c0407387ba060c1a985ea80db0a6432e4053827e051c238404185ba0d642e44033827e0bd2006c3110c0500261328552800b0c34192813105fd000e04c805300d90006177800300820fc42b2844304e60fcc0a480330842090c002800905560004056856f037e039c2688509001a1534295826f061100360ca83e7057900260208443006609cc1f88565000600142a883b907de0f9c21082430a8a17a40bb826f099e13442a984c50a1207942e685d301ea01cc2b0852b0a9a064c1b180d502ae00340048085023610cc0004085858a1912039c3e701b61982002c3e7072e090c20a818d0009010600182ef029200cc210824300820ffc0398551081a1844042854505560004056856f037e039c267859b088e11141578379086a079429240858006010403986110aa210341ff85e904de133c2a9859b03ca111c22282af06f2146c12d83d702ba))) (q (q (ReplayFast.packedGroup 6 0xeac19282e0800b102c14a83df00ba02dc00f81fd04260ea40f9832503be158400285150a2613642518535037202bc046842b027601f41a28078805708fc15c8082805300a40cc80d5020d00a609c8119027e1532012c3690c1d008e1768234803b19ec0de400985de00040048461012a1512004c0090ad215140c5855103221534133801f08160a2c2ad83df0002156415c861509a214d42128427069e0a042b3857b09d210d2004c5690a8a007c000824305de00a412b802b0aa2102c01184630aa2102c1ef83fb001206cc0d883cb0ade007411982b708a200942688535084a109c19e8281008e0e9a012c1bb0c2a04e402a85750a99008e2a283df003e159c0a481bb09a214d4212849b069e153402f8032801318b42a8840b07be0e5c01183d3082e0804012822b089e01540dd84d10a6a109419e80770a9a0d4c2b08127001100ae1fd841b099a06b404e816d0c5e02e40b080e9038e0b7c11c40298ab215141ef801f00020b04014857b08c605240dd84d109aa14d4246802b0aa2102c212834f0abe0f042a6402b8a8a058c20d81ad010200aa014c559057215141fd807f005e15440d883cb081615bc00e8567029206ec2688535084a109c19e834f0abe0a042a680d7059a00a4027811c803b15bc2be803f053a080420b801c805f15142ac82b900fe154420583fb0b7e01b417d862d082e0e5c0a4820103760aa42688535084a010419e834f0abe01bc2f0854d01b600bc2f1812f012501fe0d6807e813b017c0644007837a06ec059800681030d3c197855e80ff106c0b6816b010201fc22b82fb07ee0ce40998201072200fc01d401d88a60e2410082a90441001e00e80070279023605b805d0119007e00f8030811709b4045409b82e615142ad818108c2171a04ac3e7032a12fa00fc267003e066c000826d0ad217b4045c5590b82156a042c461097d01b620b84190ace15642a2806d040101e610082030b49007e000801f0ad501de23182bb089e01ce0a683a680db118c15c802584560aa4012401f85de007c308405b80e2058202ac139027e0e9c016c36b0a99009617d82cd071a15ba00fc01f0aa2067c0ce8179005a105c20c819b0572080401284030cfa1514154814904060f3c1ea83df04de096c2a9822903ca0b242b280ad062607042688535000e109c12f8247085e1692020c2b907aa16a2012c2b9058200040bc8417083208042b3857b04060bec1c6845b01e200f423f8479007e151405b805d0b860a5429e84d909460704047813f004900fe2b782a90af900b60168031800215aa016c01f0aa2067c0ce819b0aa205e4000802d0a8a170c29e84d904ce0bbc160858100a900b61778551081605e401680310c21008e160857b0ace115c22a862d0576008a018c191058202241ef84210002095c2df805508c60524018855f06ce12ea018c4250b3a00aa016c40b02f20f7c00086110a9a0b0421082570b7e01e402a846306f20d3c0a284250a7a14ec26c848d07360e6424785ef06260c6418e85650ac2154c113838f07d6036c179820306ed00ae044825700f20de41cc83190ac2036c1b3825480470e341c4856f00760804154802b0a5100660b581030102017c06a8201005a131c137855300320ec200fc26d0336007c0c181850081007e00f80bf016e066c020801f036e02fc05e80b3016e0004133804302c61324091812907be066c2ad856b00aa0d3c01f80070c52007425a84ef09e611f401184bd0a3e0e6418e8030807f14ec246853d0922043401f839907360c741048227004611f427b403f80aa156a018c031025219fa00fc05b052a017400f83df007e0704039859f09a20d4c1a384f90a6a001c2c383bd049209bc0e5405b803e0f7c01f81c109a214d4003862900e601b41a78425077e100c1de81c109a212f426981630336000403a816d02d601dc07a810b019e13bc2b9847d0986016c2458023013a00c40d340798ab615641fc860080eb062c2a2406d84ce01b2039c3df05260d5c2cf406d84da066c00080430ab615ac02ac57b00a316fc2ac4043883615aa01fc13f003f066c028803f09a2007c08f81c0807f0174029401f82c6014414a805d0336000402984d10382007c29e84a3011a023c04d803f0991007e000819b00a201740b1826d04ce014c26881c1092e0a541ef85870b960ebc20183bb077a101c0a381490992007c04d809d0312023403a816b093a128407680eb01ea0154220804304160922029c295093e14d4046858700ee100c2e2854c80a3066c13680408087001c2e580cb0ae50106054855a806712ec2b0401f8a9e15242a585470836118c2df400787be001a00ec2930699001e20483e080070d941ac82008003001c2ad800300020f94121804304d2045c006c0630cbd001e021800300020a8c031861a8003155c000856700060f9c0038545032a0032003c55705de155c02e80b70112000c1f3801d0002159c0218443045e17dc1258173031a064c2a8854d008200cc1338559000e15940288281054e0a6c100813f065206e426784d10b36127c226808d011e02bc1c1807d003e17e2028c465058e0b442da82b5006e012c27383a7086e10441ca403382e608bc23280b70066134409f81b88083110c1f88273000e1592019c49f0582017415782c705020a9c14d8267015e0234047820100fa) (ReplayFast.packedGroup 6 0x49c054859080df01bc077414d815e01b20a5c0e70281045602180e7028d01b60a2806d0285044e08980728113022408a40c78112031a048c0910a8904460888544817f02fc2a24095812a1512049c0930a89009e0138544828f11742b5414588a615aa0a1c4570ad5050622a856a827b0bec2b540b1816215aa03fc07f0ad504ee0d7856a827306c42b54133836615aa098c38d0ad504be1c4856a80ab01542b5412d88a215aa03cc0790ad504ae20c856a8253105c2b5412787f215aa090c3fb0ad503fe1e680fe823f06042c040f187ea047a075c2dd01e102be057856a81d3123c23a81490c2e0c6429b802e816b0c3407483d700a6018c216866880130fa40044029828a06ec0ce8029029603ac2d28343016903060ca8544816b070405a861d02a203042d2847b0785039e0d6856a813b02742b540bd87d2039c0e983250ba2080400483d7017902a6054856a8117060c00b808b053d040e11e80bb049d025e04b854481e3047406c40e38aa60c6c2b040cf87da08f420980e4800f028400340bd87d202840ec409f87da038a046c0a10401011e1cb80010af500c601880bd011a027c02340bd86d20236067840f011a080405780bd009a0fec07840cf881e0d6c09083890aae099c046840f019e090c081404787ce011a030c0610a89026e04d8544824b050c1a7831d0bf5048e0bf85708243182c076407780a601da053c0a700e5008e0c18022823f0c540f0410981aa16b207ac10901e903f608480fc80e701cc2a640d981b2153208ec3610a99046e0848374820b0424082411986e2153208ac1090331044e1ae854c81ab03542a6411183221532067c3f9019d01b609b806c821f08b42a6407781b601dc2ef410d80a60392025c04b0a99006600c854c820f064c2a64103800a1552020c34f008216741d74101882a063406540c1816a030424040ff87ae036c2cb400d87da003207ec05305ee0be4027837681eb01c431780390be10296052827e81bf037c13f40cb87ca032a078c3cb08ad03be05983a281db0f940478436805f12342bb816f005e0e7a03ec17d0ae101ee03d807d0ae503ae0cf846e81d3036c1f485d481cf08f405d84e081cb06d41ec40e38c5600aa070c0db07c607dc1e9836d03b60be206fc27b04fa0f6206bc0bb0401034605380a101850136062804d0185033e05484528197023c21d40c9859e156a062c2cb0ab5030e163855a817f030c2ad40bd8536156a05dc2990ab502e6119855a816708bc2ad40b18576156a057c2b70ab502a615c855a814f08ac2ad40a18542156a04fc2a70ab50276231855a81370a942ad4095818a156a049c2ab0ab5023e151855a811b11942ad402f840a072401782268117008c257402b80561592043c2fd0b550216333856481070bf432a408181ce159203fc38f0ac901e61fb856480ef0c842b2406f86461592036c2fd0721017e185856480bb0c1c2b2405587161592029c2db0ac9014617e81ea809f0c7c2b2404b81ae0b7433240338afe00ca023c45f0b6101061a78504804714d428480d3004500fe1ee851706a610a201bc355021e08340b74033869e061c1d7402f89be13d2015c3fd0b7900a605d8181038100960aa848280470d4c16c402187da093a00fc09f00e1007611e80868033018c2f9400983ba029a003c3ed046d0016000856b000e108400280090b7209b404d4009800e00040028173084216e404282ee800f001c1e4800502e616e40c2818302f215142a68551035a0062003c56902360016000856b0c2200141f3856905de0ae400280070aca002421a4007800a0f6c00e8567000e0fac1f3855f0ac2007c16a830f05c609141d7853d09b2192a003c01f0a1e142c26c8539000d007617780050792118c2df82b9079a056c2d44009879a0f1c22c400580120014177805d003e02dc0de84d1003a159c29a84610ad20a542e183af0aa20d3c0d68052803b118c177400585de0004004801d0bda0fec002826f04ce022c2a985590796079411882b90ba60b1c22982a70cb100160008009000a00742f6839707f6017405b801f0aca09bc133808b0aa615640d881ad079608c415c8551007a114c163837907220cc41408329087205240dc84d109aa127c057808d011e01ec03e81930a9a00842d2857301ee038c095401d816e007c2b4801d0806102c2a88267035a0142002c567000a002404480010bda1844012802307f60ae42e085a7036618e414d802a800b159c002861080470fec1e881ad0cb500161fd800901120ae42d3800507720ed41db802307aa106c20c820104de08ac16782c70b52096c2a9821b043201bc0f28651018e07bc01e80370096083c1bc8028804700141db83b507720fec15c85a7001216fc2598653055a06c40d68379007a08cc13782cf058e154c0508049008a008c014c5510aca15a414a83df00ba02dc00f81fd0432084c1d481f3061a077c01481b9099e13442628511093e14d40b28167060602bc215832b00fa048403c4029811200a2002c3fb0572169c2b48009011200bc1ea841b08321544100822b04de0b3c16385a904b6154c10c806f03ca1944063856503de00f4025820f06f20012017c3fb0572169c2b480090b7e12cc32982ad035a0de42b2803d0466154413782cf058e154c0508049000a008e100843d005e0e8401181f8805f)) (q (ReplayFast.packedGroup 5 0xfa40278055001202ac02e802b00ca079a00cc00307d204ac05780bb047a037a00ac54100050016001805307d2010c0154003800200142ab8003001b09c42a9800504d2045c006401384a60074048400f8142035a005c06102a1000e0058003016e053c2b082430026060400780130ad2011408085510bda03b409082430ac20e5c00c80150662021c0368039026a04dc054805a802b051400a855880330e5c2f680ed0202154404783ed0486158404f8559002a0cc408d85b3022100561a58319030204fc0698121016e052c0a0819b026606e402b803b09a200f425e8509021600dc0b780f901ee03ec234807b00d601a402c8024802715a42f6860d020e032a007c57b06960c6409f80d30132070400a8017005e1352001c00b030a053c2b08019016e15ec01180d3027e159c026812100060c4416a851700a2022c283850f0aa6144426c8493016606e4079819b002607cc0e680ab02820de400f4003829e002c2b080190af6159c011842107da015401f808900c602540ab806f0006003a011c00b029e15ec2b38023026604e401d80b9005a04bc09680d101ae030a016c139026600ec05c8073015e011a011c57b0ace01342ac8121004604bc1358553005a03440a1812b040100b6057808d0059007e04185590242159c2bd80f10602154c06e80b302c201c400f80b10191008e0a0813d025604a40588663014e080200cc18507ba0fb418c83490c921344284853500460b6409180cd00321542022c0310acd00b603380b30146031c057804500e604bc10081d5005a087a026c0a901de08ec068807d040204ac05d80a5018a0134063407d825204bc0a240738226043c1004047813a04f40958129026601cc01682008017024c2b480c10016011c00285570136018403e80958ac2038c045855280fb019c05f809509da00ec098814a80170304002855707da018404d81830ac20d4c09f80d300fa154403a8043001602b405f8095038200ec268813b097a19dc0b5407d83060d4c1ee80d300fa14f429d84d901d2159a060c0050211024e2f6860d01260f9c060843a821304242ab403f808600fa088c0630499002e0058156812f05c401a86468017002c04b410980c2044408441518136186a0a5c121027205020a2c0a9024e0512001c219008e0544100833506620004001803f8242052a001c0310ad2054433181830002000c2b083dd043208041988335008e0cf41408551081610ac29e84d9007e04fc03c8141033606e400280b70136155a0a8c00104f209dc04e83310432080405d814f800a155a04ec09d02420512086c3eb021902ae09581290401029605580a481df) (q (ReplayFast.packedGroup 4 0x47c1408032800b00240a78063001a012c0078004801b00a40a74009801a053a003c001024e08ec0038201015600f2001c00303fe0532002c02304a60f5c11e805700ba00b410040038006155c21a802500a9000e0028047000600ac01780cf0401000e026804f000500162b480010012007403180590ace154c0228149002e004400a8013000a02dc3214011836a011c06a8271006d00160098047036a006400e802302ae0224021800501ce03940278029002201fc31d81150162191a008c20101ea08740428011020a025c00d401380a6007c0148047036a018404d802107aa007401185bb03ce004c020802700a201fc02f808102b200ec0588146802700a401180110036012401a8012806f006401c80370252013c01e403980520804016803880a7008c030807500a5000e086800280bb03ac001405b817a000a02cc0b50005015e06c80028097012c001405580ee000a029c52f0005014607e8002809f03fc001404d81c2000a023c0530005011616980028083085c001403f8b1e000a01ec4e3000500e62658002806f0474001402f86be000a016c119000500ae1b6800280530774001402587d6000a011c3e90005007e06d8002802b089409280410a4e0a44147828309b21244014855100ea005200ec06500050026001807900a6) (ReplayFast.packedGroup 1 0x14f001200140008569009a183401880ed007e0484001400580c600240128103000e00142ac826b0aa6016c005861b0ace)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462514 : (runProg 5 (evenMask 217) (s2462514,get4 s2462514 0) p2462514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h60 h64 h66 h90 h91 h92
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462514 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 (R u91 Z3041 91) 121),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨Z635,Z2329,Z3384,Z635⟩,⟨Z1051,Z2616,Z3756,Z1051⟩,⟨(R u32 Z1514 32),Z2817,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z267,Z2011,Z3158,Z267⟩,⟨(R u71 Z739 71),Z2366,Z3454,(R u71 Z739 71)⟩,⟨(R u7 Z1141 7),Z2676,Z3828,(R u7 Z1141 7)⟩,⟨(R u32 Z1557 32),Z2886,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2112 u73 73) u97 97),Z3210,(R u7 Z338 7)⟩,⟨(R u32 Z778 32),Z2435,Z3534,(R u32 Z778 32)⟩,⟨(R u20 Z1194 20),Z2755,Z3881,(R u20 Z1194 20)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u57 Z2926 57),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R Z2220 u108 108),Z3293,(R u90 Z485 90)⟩,⟨(R u20 Z924 20),(R (R Z2537 u81 81) u97 97),Z3642,(R u20 Z924 20)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2786,(R (R Z4155 u60 60) u124 124),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z1773,(R u57 Z2954 57),Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u37 Z1909 37),(R u57 Z3111 57),(R u66 (R u65 Z66 65) 66)⟩,⟨Z652,Z2339,Z3390,Z652⟩,⟨Z1076,Z2644,Z3776,Z1076⟩,⟨(R u90 Z1531 90),Z2834,(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩,⟨⟨Z287,Z2048,(R Z3182 u64 64),Z287⟩,⟨(R u71 Z746 71),Z2370,Z3501,(R u71 Z746 71)⟩,⟨(R u7 Z1149 7),Z2700,Z3835,(R u7 Z1149 7)⟩,⟨(R u91 Z1590 91),Z2910,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u71 Z365 71),Z2142,(R Z3235 u64 64),(R u71 Z365 71)⟩,⟨(R u1 Z814 1),(R Z2483 u108 108),Z3610,(R u1 Z814 1)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2764,Z4010,(R u32 (R u20 Z1200 20) 32)⟩,⟨(R (R Z1734 u2 2) u33 33),(R u121 Z2931 121),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩⟩,⟨⟨(R u12 Z497 12),(R u44 (R u12 Z2230 12) 44),Z3317,(R u12 Z497 12)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2565,Z3663,(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1471,Z2793,(R (R Z4165 u60 60) u124 124),Z1471⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2980 121),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u101 Z1934 101),(R u121 Z3136 121),(R u66 Z87 66)⟩,⟨Z700,Z2345,Z3405,Z700⟩,⟨Z1104,(R u20 Z2651 20),Z3784,Z1104⟩,⟨(R u90 Z1543 90),(R Z2855 u103 103),(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u7 Z305 7),Z2055,Z3193,(R u7 Z305 7)⟩,⟨(R u32 Z761 32),Z2388,Z3510,(R u32 Z761 32)⟩,⟨(R u71 Z1167 71),(R u101 Z2729 101),Z3868,(R u71 Z1167 71)⟩,⟨(R u91 Z1597 91),(R u57 Z2916 57),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z386,(R Z2167 u108 108),Z3257,Z386⟩,⟨(R u20 Z868 20),(R Z2487 u108 108),Z3615,(R u20 Z868 20)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2770,(R (R Z4062 u60 60) u124 124),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u66 Z1751 66),(R u121 Z2937 121),(R u66 Z1751 66),(R u66 Z1751 66)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R u44 (R u12 Z2241 12) 44),Z3327,(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R (R u20 Z995 20) u28 28),Z2588,Z3689,(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1499 u89 89),Z2798,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z1865 u108 108),(R u57 Z3010 57),(R Z1865 u108 108),(R Z1865 u108 108)⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),(R u101 Z1939 101),(R u121 Z3143 121),(R u66 Z180 66)⟩,⟨(R u7 Z716 7),Z2356,Z3434,(R u7 Z716 7)⟩,⟨Z1126,(R u20 Z2660 20),Z3820,Z1126⟩,⟨(R Z1550 u96 96),(R Z2881 u64 64),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2080 57),Z3206,(R u71 Z330 71)⟩,⟨(R u32 Z772 32),Z2414,Z3524,(R u32 Z772 32)⟩,⟨Z1182,(R u101 Z2742 101),Z3876,Z1182⟩,⟨(R u32 (R Z1627 u28 28) 32),(R u57 Z2922 57),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨(R u12 Z441 12),Z2214,Z3261,(R u12 Z441 12)⟩,⟨(R u66 Z909 66),(R u57 Z2497 57),Z3619,(R u66 Z909 66)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2780,(R (R Z4144 u60 60) u124 124),(R u92 (R u91 Z1372 91) 92)⟩,⟨Z1755,(R u121 (R Z2945 u89 89) 121),Z1755,Z1755⟩⟩,⟨⟨Z602,(R u101 Z2310 101),Z3372,Z602⟩,⟨Z1028,Z2592,Z3708,Z1028⟩,⟨(R u32 Z1504 32),Z2806,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z1870 u108 108),(R u121 Z3037 121),(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1905,Z3105,(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z646 u69 69) u73 73),Z2332,Z3385,(R (R Z646 u69 69) u73 73)⟩,⟨Z1058,Z2617,Z3757,Z1058⟩,⟨(R u32 Z1515 32),Z2824,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z2024,(R Z3179 u64 64),(R (R Z269 u2 2) u5 5)⟩,⟨(R u71 Z740 71),Z2367,Z3458,(R u71 Z740 71)⟩,⟨(R u7 Z1143 7),Z2679,Z3829,(R u7 Z1143 7)⟩,⟨(R u32 Z1562 32),Z2906,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z360,Z2117,Z3211,Z360⟩,⟨Z788,Z2464,Z3540,Z788⟩,⟨(R u20 Z1195 20),Z2757,Z3886,(R u20 Z1195 20)⟩,⟨Z1712,(R u57 Z2927 57),Z1712,Z1712⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),(R Z2221 u108 108),Z3298,(R u90 (R u66 Z486 66) 90)⟩,⟨Z930,Z2562,Z3645,Z930⟩,⟨Z1447,Z2788,Z4158,Z1447⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2977 121),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u37 Z1911 37),(R u57 Z3112 57),(R u66 (R u65 Z67 65) 66)⟩,⟨Z657,Z2341,Z3397,Z657⟩,⟨Z1098,Z2646,Z3778,Z1098⟩,⟨(R u90 Z1532 90),Z2837,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z288,Z2051,Z3183,Z288⟩,⟨(R u71 Z749 71),Z2371,Z3505,(R u71 Z749 71)⟩,⟨Z1151,(R u37 Z2710 37),Z3854,Z1151⟩,⟨(R u91 Z1591 91),Z2911,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u71 Z368 71),(R Z2164 u108 108),(R Z3236 u64 64),(R u71 Z368 71)⟩,⟨Z833,(R Z2484 u108 108),Z3612,Z833⟩,⟨(R u32 Z1202 32),Z2766,Z4013,(R u32 Z1202 32)⟩,⟨(R (R Z1735 u2 2) u33 33),(R u121 Z2932 121),(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩⟩,⟨⟨(R u12 Z500 12),(R u44 (R u12 Z2232 12) 44),Z3319,(R u12 Z500 12)⟩,⟨(R u20 Z976 20),Z2567,Z3665,(R u20 Z976 20)⟩,⟨(R Z1495 u89 89),Z2795,(R (R Z4166 u60 60) u124 124),(R Z1495 u89 89)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 (R u90 Z2981 90) 121),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1936 101),(R u121 Z3137 121),Z141⟩,⟨Z702,Z2346,Z3408,Z702⟩,⟨Z1116,(R u20 Z2654 20),Z3786,Z1116⟩,⟨(R u90 Z1544 90),(R Z2856 u103 103),(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2057,Z3198,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u32 (R u12 Z764 12) 32),(R Z2404 u39 39),Z3512,(R u32 (R u12 Z764 12) 32)⟩,⟨(R u71 Z1171 71),(R u101 Z2732 101),Z3873,(R u71 Z1171 71)⟩,⟨(R u91 Z1598 91),(R u57 Z2918 57),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R u1 Z398 1),Z2168,Z3258,(R u1 Z398 1)⟩,⟨(R u20 Z877 20),Z2488,Z3616,(R u20 Z877 20)⟩,⟨(R u57 Z1253 57),Z2771,(R (R Z4111 u60 60) u124 124),(R u57 Z1253 57)⟩,⟨Z1752,(R u121 Z2939 121),Z1752,Z1752⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z2276,Z3328,(R u44 (R u12 Z564 12) 44)⟩,⟨(R (R u20 Z996 20) u28 28),Z2589,Z3690,(R (R u20 Z996 20) u28 28)⟩,⟨Z1500,Z2799,Z1500,Z1500⟩,⟨(R Z1866 u108 108),(R u57 Z3011 57),(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u101 Z1940 101),(R u121 Z3144 121),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z719 7),Z2358,Z3439,(R u7 Z719 7)⟩,⟨Z1127,(R u20 Z2663 20),Z3823,Z1127⟩,⟨Z1553,(R Z2883 u64 64),Z1553,Z1553⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z2093 121),Z3207,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u32 Z774 32),Z2418,Z3525,(R u32 Z774 32)⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2748,Z3877,(R u32 (R u20 Z1187 20) 32)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2923 57),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R Z2217 u108 108),Z3262,(R u12 Z444 12)⟩,⟨(R u90 (R u66 Z910 66) 90),(R u121 Z2516 121),Z3620,(R u90 (R u66 Z910 66) 90)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2781,(R (R Z4150 u60 60) u124 124),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u66 Z1757 66),Z2946,(R u66 Z1757 66),(R u66 Z1757 66)⟩⟩,⟨⟨Z605,(R u101 Z2320 101),Z3373,Z605⟩,⟨Z1032,Z2593,Z3710,Z1032⟩,⟨Z1508,Z2808,Z1508,Z1508⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 (R u91 Z3038 91) 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u37 Z1906 37),(R u57 Z3106 57),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z647 u69 69) u73 73),Z2335,Z3386,(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2618,Z3763,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u32 Z1516 32),(R Z2829 u39 39),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z2028,(R Z3180 u64 64),(R (R Z270 u2 2) u5 5)⟩,⟨(R u71 Z742 71),Z2368,Z3477,(R u71 Z742 71)⟩,⟨(R u7 Z1145 7),Z2685,Z3830,(R u7 Z1145 7)⟩,⟨(R u32 Z1563 32),Z2908,(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨(R u71 Z362 71),(R u44 Z2128 44),(R Z3233 u64 64),(R u71 Z362 71)⟩,⟨Z799,Z2481,Z3589,Z799⟩,⟨(R u32 Z1197 32),Z2758,(R (R Z3977 u60 60) u124 124),(R u32 Z1197 32)⟩,⟨Z1726,(R u57 Z2929 57),Z1726,Z1726⟩⟩,⟨⟨Z493,(R u44 Z2225 44),Z3304,Z493⟩,⟨(R (R Z943 u3 3) u27 27),Z2563,Z3651,(R (R Z943 u3 3) u27 27)⟩,⟨Z1469,Z2791,(R (R Z4159 u60 60) u124 124),Z1469⟩,⟨Z1799,(R u121 Z2978 121),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u37 Z1912 37),(R u57 Z3118 57),(R u66 (R u65 Z70 65) 66)⟩,⟨Z675,Z2342,Z3401,Z675⟩,⟨Z1100,Z2647,Z3780,Z1100⟩,⟨(R u90 Z1533 90),Z2841,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u66 Z290 66),Z2053,(R Z3184 u64 64),(R u66 Z290 66)⟩,⟨Z758,Z2375,Z3506,Z758⟩,⟨(R u71 Z1163 71),(R u37 Z2716 37),Z3861,(R u71 Z1163 71)⟩,⟨(R u91 Z1592 91),(R u57 Z2914 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u71 Z369 71),(R Z2165 u108 108),Z3237,(R u71 Z369 71)⟩,⟨Z864,Z2485,Z3613,Z864⟩,⟨Z1212,Z2767,(R (R Z4014 u60 60) u124 124),Z1212⟩,⟨Z1749,(R u121 Z2933 121),Z1749,Z1749⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R u44 (R u12 Z2236 12) 44),Z3321,(R (R Z519 u3 3) u27 27)⟩,⟨(R u20 Z982 20),Z2573,Z3668,(R u20 Z982 20)⟩,⟨(R Z1496 u89 89),Z2796,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z1818,(R u121 (R u90 Z2982 90) 121),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R u101 Z1937 101),(R u121 Z3138 121),(R u20 (R u12 Z158 12) 20)⟩,⟨Z703,Z2348,Z3427,Z703⟩,⟨Z1124,(R u20 Z2657 20),Z3792,Z1124⟩,⟨(R u90 Z1545 90),(R Z2858 u103 103),(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z2074 57),Z3199,(R u71 Z320 71)⟩,⟨(R u32 Z768 32),Z2409,Z3515,(R u32 Z768 32)⟩,⟨(R u71 Z1174 71),(R u101 Z2734 101),Z3874,(R u71 Z1174 71)⟩,⟨(R u32 Z1609 32),(R u57 Z2919 57),(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨Z410,(R Z2169 u108 108),Z3259,Z410⟩,⟨(R u90 (R u66 Z907 66) 90),(R u57 Z2490 57),Z3617,(R u90 (R u66 Z907 66) 90)⟩,⟨(R u57 Z1254 57),Z2772,Z4132,(R u57 Z1254 57)⟩,⟨(R u66 Z1753 66),(R u121 Z2940 121),(R u66 Z1753 66),(R u66 Z1753 66)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R u37 Z2291 37),Z3335,(R (R u12 Z567 12) u28 28)⟩,⟨Z1023,Z2590,Z3691,Z1023⟩,⟨(R u32 Z1502 32),Z2802,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z1868 u108 108),(R u57 Z3013 57),(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩⟩,⟨⟨⟨Z247,(R u101 Z1941 101),(R u121 Z3149 121),Z247⟩,⟨(R u7 Z722 7),Z2359,Z3451,(R u7 Z722 7)⟩,⟨Z1128,(R u20 Z2666 20),Z3826,Z1128⟩,⟨(R u32 Z1555 32),(R Z2884 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩⟩,⟨⟨Z334,(R u121 Z2096 121),Z3208,Z334⟩,⟨(R u32 (R u12 Z775 12) 32),Z2420,Z3528,(R u32 (R u12 Z775 12) 32)⟩,⟨(R u32 Z1191 32),Z2753,Z3879,(R u32 Z1191 32)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 Z2924 57),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z2218 u108 108),Z3263,(R u12 Z453 12)⟩,⟨Z917,(R u121 Z2519 121),Z3632,Z917⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2783,Z4153,(R u92 (R u91 Z1375 91) 92)⟩,⟨(R u66 Z1758 66),(R u57 Z2951 57),(R u66 Z1758 66),(R u66 Z1758 66)⟩⟩,⟨⟨Z609,(R u101 Z2322 101),Z3380,Z609⟩,⟨(R Z1044 u5 5),Z2594,Z3752,(R Z1044 u5 5)⟩,⟨Z1509,Z2811,Z1509,Z1509⟩,⟨(R u101 Z1891 101),(R u121 Z3039 121),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u37 Z1908 37),(R u57 Z3110 57),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z651 u69 69) u73 73),Z2336,Z3388,(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2641,Z3775,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1520,Z2833,Z1520,Z1520⟩⟩,⟨⟨(R u66 Z284 66),(R Z2033 u39 39),(R Z3181 u64 64),(R u66 Z284 66)⟩,⟨(R u71 Z745 71),Z2369,Z3500,(R u71 Z745 71)⟩,⟨(R u7 Z1148 7),(R (R Z2695 u84 84) u124 124),Z3832,(R u7 Z1148 7)⟩,⟨(R Z1579 u27 27),Z2909,(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨(R u71 Z363 71),(R u44 Z2130 44),(R Z3234 u64 64),(R u71 Z363 71)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2482 u108 108),Z3591,(R (R Z805 u76 76) u96 96)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2762,Z4009,(R u32 (R u20 Z1199 20) 32)⟩,⟨Z1729,(R u121 Z2930 121),Z1729,Z1729⟩⟩,⟨⟨(R u12 Z494 12),(R u44 (R u12 Z2227 12) 44),(R (R Z3315 u96 96) u124 124),(R u12 Z494 12)⟩,⟨(R u91 Z961 91),Z2564,Z3661,(R u91 Z961 91)⟩,⟨Z1470,Z2792,(R (R Z4162 u60 60) u124 124),Z1470⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 (R u90 Z2979 90) 121),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u101 Z1933 101),(R u121 Z3132 121),(R u66 (R u65 Z71 65) 66)⟩,⟨Z678,Z2343,Z3403,Z678⟩,⟨Z1102,Z2648,Z3783,Z1102⟩,⟨Z1534,Z2843,Z1534,Z1534⟩⟩,⟨⟨Z293,Z2054,Z3186,Z293⟩,⟨(R u12 Z759 12),Z2382,Z3509,(R u12 Z759 12)⟩,⟨(R u71 Z1165 71),Z2722,Z3866,(R u71 Z1165 71)⟩,⟨Z1594,(R u57 Z2915 57),Z1594,Z1594⟩⟩,⟨⟨(R u71 Z370 71),(R Z2166 u108 108),Z3251,(R u71 Z370 71)⟩,⟨(R u20 Z865 20),(R Z2486 u108 108),Z3614,(R u20 Z865 20)⟩,⟨Z1224,Z2768,Z4016,Z1224⟩,⟨Z1750,(R u121 Z2935 121),Z1750,Z1750⟩⟩,⟨⟨(R u91 Z538 91),(R u44 (R u12 Z2238 12) 44),Z3322,(R u91 Z538 91)⟩,⟨(R (R u20 Z992 20) u28 28),Z2574,Z3670,(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1498 u89 89),Z2797,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z1854,Z2999,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u101 Z1938 101),(R u121 Z3142 121),(R u20 (R u12 Z161 12) 20)⟩,⟨Z704,Z2349,Z3433,Z704⟩,⟨Z1125,Z2659,Z3801,Z1125⟩,⟨Z1546,Z2859,Z1546,Z1546⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2076 57),Z3205,(R u71 Z321 71)⟩,⟨(R u32 (R u12 Z770 12) 32),Z2411,Z3519,(R u32 (R u12 Z770 12) 32)⟩,⟨(R u71 Z1175 71),(R u101 Z2736 101),Z3875,(R u71 Z1175 71)⟩,⟨(R u32 Z1614 32),(R u57 Z2920 57),(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨Z440,Z2170,Z3260,Z440⟩,⟨(R u90 Z908 90),(R u57 Z2493 57),Z3618,(R u90 Z908 90)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z2773,(R (R Z4137 u60 60) u124 124),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R u66 Z1754 66),(R u121 Z2942 121),(R u66 Z1754 66),(R u66 Z1754 66)⟩⟩,⟨⟨Z599,(R u101 Z2304 101),Z3339,Z599⟩,⟨Z1025,Z2591,Z3696,Z1025⟩,⟨(R u32 Z1503 32),Z2803,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z1869 u108 108),(R u121 Z3036 121),(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩⟩,⟨⟨⟨Z261,Z1957,(R u121 Z3150 121),Z261⟩,⟨(R u71 Z736 71),Z2365,Z3452,(R u71 Z736 71)⟩,⟨(R u7 Z1137 7),Z2674,Z3827,(R u7 Z1137 7)⟩,⟨(R u32 Z1556 32),(R Z2885 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z2102 121),Z3209,(R u7 Z337 7)⟩,⟨(R u32 (R u12 Z777 12) 32),Z2427,Z3531,(R u32 (R u12 Z777 12) 32)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2754,Z3880,(R u32 (R u20 Z1193 20) 32)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2925 57),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R Z2219 u108 108),Z3292,(R u90 (R u66 Z483 66) 90)⟩,⟨(R u20 Z921 20),(R u121 Z2525 121),Z3635,(R u20 Z921 20)⟩,⟨(R u91 Z1384 91),Z2784,Z4154,(R u91 Z1384 91)⟩,⟨Z1765,(R u57 Z2952 57),Z1765,Z1765⟩⟩,⟨⟨Z628,Z2325,Z3382,Z628⟩,⟨(R Z1046 u5 5),Z2615,Z3754,(R Z1046 u5 5)⟩,⟨Z1510,Z2815,Z1510,Z1510⟩,⟨(R u101 Z1901 101),(R u121 (R u91 Z3040 91) 121),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2462514 ok2462514)
