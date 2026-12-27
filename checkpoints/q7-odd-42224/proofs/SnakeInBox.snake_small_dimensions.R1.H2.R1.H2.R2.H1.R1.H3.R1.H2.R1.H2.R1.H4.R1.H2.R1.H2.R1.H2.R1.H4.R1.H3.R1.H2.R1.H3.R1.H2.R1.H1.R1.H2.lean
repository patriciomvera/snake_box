import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2462676 : Store4 := (node (node (node (node (node (lf 286739) (lf 17114325179) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 47830433718291) (lf 1925339) (lf 139104127639781) (lf 3285391)) (node (lf 87650737709102135901454371) (lf 990909030104334484) (lf 8121131109) (lf 524328)) (node (lf 16040452267) (lf 139103053766813) (lf 3162371) (lf 14227767375))) (node (node (lf 9740205143287027277830) (lf 11953868503918762827842) (lf 66527500755017) (lf 3408201)) (node (lf 10404368998033204142098) (lf 15906480269) (lf 1957999) (lf 3187075)) (node (lf 15503581351) (lf 48934106603545) (lf 8255266875) (lf 11543371820)) (node (lf 3959840803) (lf 123710025195735) (lf 3178761) (lf 125358553464916))) (node (node (lf 647199) (lf 98531217785703672605851654) (lf 132506789388489) (lf 3391829)) (node (lf 2080595991) (lf 123709085556881) (lf 9372022478413690945710) (lf 16912449543)) (node (lf 58827831894059) (lf 119311441764553) (lf 139105000063196) (lf 138550948364346)) (node (lf 105016045559979) (lf 1013430876934635680) (lf 3375385) (lf 138553498501216))) (node (node (lf 14027071633) (lf 119310502125765) (lf 9224444023324234498218) (lf 3375461)) (node (lf 18144022470681) (lf 119861130461395) (lf 1007735) (lf 17046683672)) (node (lf 8707655931444491223180) (lf 14698569883) (lf 8523849849) (lf 15033172035)) (node (lf 68723570745373) (lf 107598678076773038304280644) (lf 3309863) (lf 139654889193596)))) (node (node (node (lf 1613965) (lf 4362592317) (lf 1071984270166999238) (lf 3473729)) (node (lf 14362591383) (lf 6241755205) (lf 132507057823949) (lf 3457393)) (node (lf 55528357404707) (lf 103367511432038939215151174) (lf 7852564565) (lf 14227767336)) (node (lf 1450033) (lf 139103322218701) (lf 3227907) (lf 15301640271))) (node (node (lf 24740957921293) (lf 125907840344261) (lf 62129454227529) (lf 3539273)) (node (lf 119859250970779) (lf 778319) (lf 110621361578709332567638062) (lf 3416479)) (node (lf 57727112224777) (lf 48934106505241) (lf 16980599003) (lf 123156845821996)) (node (lf 12684927125) (lf 140202699612375) (lf 3195149) (lf 138552693194836))) (node (node (lf 1433745) (lf 126457663258823) (lf 7449976939) (lf 3539285)) (node (lf 6375858207) (lf 132505178546321) (lf 132507192107241) (lf 11543085080)) (node (lf 128654538801323) (lf 123159866687688) (lf 139104060407996) (lf 647232)) (node (lf 1126003273486385306) (lf 6778806307) (lf 3490073) (lf 15301804132))) (node (node (lf 1812111379) (lf 128107668906121) (lf 59930565189677) (lf 3506533)) (node (lf 35736342732825) (lf 102762974726248130400632900) (lf 1007715) (lf 10469507100)) (node (lf 3288719403) (lf 68725718605909) (lf 8523817025) (lf 16912449603)) (node (lf 103916399599773) (lf 107598678076771388835266596) (lf 3424553) (lf 103916399599773)))) (node (node (node (lf 73735) (lf 565315) (lf 1908841) (lf 3178821)) (node (lf 10330573011789929414664) (lf 14027432133) (lf 132507057627309) (lf 3252619)) (node (lf 15369347237) (lf 103367511432038939215052822) (lf 8523800679) (lf 15435874344)) (node (lf 26941055115281) (lf 139103053717661) (lf 3326211) (lf 983119))) (node (node (lf 10537279629) (lf 15369576645) (lf 57731139051561) (lf 3260747)) (node (lf 85837127663781805736280076) (lf 1827023) (lf 140203907735787) (lf 3359103)) (node (lf 10920940888539839889416) (lf 53332287332377) (lf 17114816699) (lf 138550008840236)) (node (lf 12752044182) (lf 1843297) (lf 3244303) (lf 131955757547606))) (node (node (lf 1140957193) (lf 40136939708425) (lf 109412288176133265261609002) (lf 3490135)) (node (lf 14966595743) (lf 5839167571) (lf 1085498367919390896) (lf 14227767320)) (node (lf 59926403964941) (lf 104576584825608357357961242) (lf 140204578824383) (lf 15033172032)) (node (lf 35738222026781) (lf 15504023779) (lf 3375389) (lf 15436021862))) (node (node (lf 15944596496403) (lf 8560262142083443769480) (lf 68726792429645) (lf 3457383)) (node (lf 53330676293657) (lf 102762974726248130400518164) (lf 811059) (lf 117658213859356)) (node (lf 4228243495) (lf 68725718556749) (lf 8389599329) (lf 117661166649416)) (node (lf 16980091053) (lf 1062977070778040484) (lf 3375405) (lf 16980091053)))) (node (node (node (lf 1122313) (lf 1613893) (lf 57731273498665) (lf 3211591)) (node (lf 32437673631771) (lf 15906480325) (lf 139104127393965) (lf 3449251)) (node (lf 56628003282983) (lf 999917328870719638) (lf 2056315) (lf 17046683688)) (node (lf 62126769446953) (lf 1826911) (lf 3482023) (lf 17046683727))) (node (node (lf 11611119757) (lf 15369674949) (lf 66527500509225) (lf 3211601)) (node (lf 8117288054694580748428) (lf 101553901350691461298487312) (lf 140203773485287) (lf 13422362631)) (node (lf 32438747504683) (lf 53332287234073) (lf 114852565098911132447113276) (lf 117660227125306)) (node (lf 94905178124558541550665770) (lf 1013431976714764496) (lf 3391763) (lf 125359358771296))) (node (node (lf 11879456909) (lf 99135754527523827993837576) (lf 15906726059) (lf 3211615)) (node (lf 12819095703) (lf 5839151123) (lf 1007733) (lf 15435874328)) (node (lf 90673421238059478307651620) (lf 14832853147) (lf 140204511707326) (lf 983104)) (node (lf 68723570860061) (lf 1876069) (lf 3359011) (lf 138554572243056))) (node (node (lf 1286293) (lf 876623) (lf 110016824881924623630434348) (lf 3391851)) (node (lf 123156108132508) (lf 990910679573217476) (lf 2056403) (lf 131951865233436)) (node (lf 12819243183) (lf 123709890978005) (lf 8121098337) (lf 131954818023496)) (node (lf 35738356244527) (lf 1892455) (lf 3457327) (lf 35738356244527))))) (node (node (node (node (lf 1161964990027153414) (lf 17114325167) (lf 108203214782563297027211302) (lf 3375425)) (node (lf 47830836387863) (lf 128657491869900) (lf 130307900350637) (lf 3309935)) (node (lf 1351717) (lf 990910679573102740) (lf 8121131093) (lf 13422362664)) (node (lf 12819226791) (lf 123709890928845) (lf 3187075) (lf 14228774996))) (node (node (lf 9740205152083120300038) (lf 11953940561512800755778) (lf 66527500754985) (lf 3424585)) (node (lf 120409073885339) (lf 8707854109071898083468) (lf 62129856897071) (lf 3219847)) (node (lf 15436464295) (lf 66526963769431) (lf 8255135803) (lf 13892943916)) (node (lf 3959840787) (lf 140202833862875) (lf 3211529) (lf 126458065109076))) (node (node (lf 647215) (lf 98531217821735768159698950) (lf 128108541542600) (lf 3424597)) (node (lf 4228112411) (lf 132505178579089) (lf 1974385) (lf 17046683655)) (node (lf 102816082665643) (lf 123709622509769) (lf 139105000063164) (lf 139650460008506)) (node (lf 105016045559963) (lf 1859683) (lf 3408153) (lf 139653010145376))) (node (node (lf 14027202705) (lf 119311039013063) (lf 1941613) (lf 3391845)) (node (lf 35736342749213) (lf 1744981) (lf 974947) (lf 10469310492)) (node (lf 8707709976289488486540) (lf 16846119067) (lf 8523849793) (lf 15301640259)) (node (lf 12685107373) (lf 107598678076773038304280612) (lf 3326247) (lf 12685107373)))) (node (node (node (lf 1613973) (lf 4362592305) (lf 1071984270166999206) (lf 3506497)) (node (lf 13745439023113) (lf 7315497029) (lf 132507057823917) (lf 3482023)) (node (lf 55528357437477) (lf 103366625961301253300994070) (lf 8523817079) (lf 14362001448)) (node (lf 35737416622125) (lf 123709890863261) (lf 3252619) (lf 15302516836))) (node (node (lf 42334217805837) (lf 13758963909) (lf 62129454227497) (lf 3162443)) (node (lf 1286173) (lf 909391) (lf 110621361578709332299202606) (lf 3441021)) (node (lf 57727649128457) (lf 66526426882073) (lf 16980598971) (lf 125355869110316)) (node (lf 12617810068) (lf 140202699579551) (lf 3244301) (lf 139652204838996))) (node (node (lf 1433759) (lf 126458200178887) (lf 7315742763) (lf 3359063)) (node (lf 10805829787) (lf 132506252353681) (lf 132507192107217) (lf 524312)) (node (lf 128655344124075) (lf 123159866671304) (lf 2089087) (lf 1695808)) (node (lf 1126004372998013082) (lf 7181492323) (lf 3522841) (lf 138553766936676))) (node (node (lf 1812127763) (lf 8560262142083443769540) (lf 68726792478765) (lf 3539301)) (node (lf 53328528777241) (lf 102762089264516544363790356) (lf 1007699) (lf 109961632350236)) (node (lf 3288719399) (lf 51133398294557) (lf 8523751489) (lf 17046683715)) (node (lf 139100906021037) (lf 107598678076773038304034852) (lf 3457321) (lf 139100906021037)))) (node (node (node (lf 188423) (lf 581699) (lf 62129454243941) (lf 3227973)) (node (lf 10330573015638421454856) (lf 14832771277) (lf 139104127590605) (lf 3375481)) (node (lf 1876133) (lf 999917878962176198) (lf 8523800663) (lf 16107044904)) (node (lf 62125695672361) (lf 139103053652125) (lf 3350935) (lf 1695864))) (node (node (lf 11611021453) (lf 125908377247941) (lf 66528037642313) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 1958095) (lf 140203907735783) (lf 3383707)) (node (lf 10920940892388331929608) (lf 66526426865737) (lf 16846250171) (lf 139649520484396)) (node (lf 34638576115739) (lf 123710025212121) (lf 3260687) (lf 14362280022))) (node (node (lf 3288473609) (lf 57729259986953) (lf 16040960235) (lf 3539287)) (node (lf 10671579287) (lf 6107603027) (lf 1085498367650955440) (lf 14362001432)) (node (lf 26941055082509) (lf 14967087323) (lf 140204578693311) (lf 15301640256)) (node (lf 68723839311931) (lf 15772459235) (lf 3391773) (lf 138553901154406))) (node (node (lf 46730922074131) (lf 8560262142083443753096) (lf 68726792429613) (lf 3506535)) (node (lf 123705863954589) (lf 121510599237843) (lf 679987) (lf 123155772080156)) (node (lf 7449468967) (lf 51132995575837) (lf 8389599297) (lf 123158724870216)) (node (lf 16980091037) (lf 1044961022799544484) (lf 3391789) (lf 16980091037)))) (node (node (node (lf 22541666230281) (lf 55530505183301) (lf 66528037642343) (lf 3227975)) (node (lf 32437539397651) (lf 13758931085) (lf 8855504637150434525356) (lf 3473785)) (node (lf 56628003266595) (lf 1777753) (lf 8389615707) (lf 102266124582956)) (node (lf 132503030849709) (lf 52232909938719) (lf 3514795) (lf 17047347326))) (node (node (lf 112711552966797) (lf 1630279) (lf 132506789404901) (lf 3244369)) (node (lf 8117414157133615939724) (lf 123709085556937) (lf 140203773485231) (lf 15301640199)) (node (lf 32438613270563) (lf 66526963769369) (lf 139105067180221) (lf 123157785346106)) (node (lf 94905178124558541550665754) (lf 1013431976714764448) (lf 3211543) (lf 126458870415456))) (node (node (lf 10805715081) (lf 99135754527527676485877768) (lf 16040943843) (lf 3277151)) (node (lf 14966579351) (lf 14430150867) (lf 958563) (lf 16107044888)) (node (lf 90673421238059478307651596) (lf 14967070931) (lf 140204511576254) (lf 16912449600)) (node (lf 35738221912093) (lf 59930430971973) (lf 3457315) (lf 139654083887216))) (node (node (lf 14295474325) (lf 12175328519692063703106) (lf 132507057873125) (lf 3506539)) (node (lf 123156108116112) (lf 8117540287063797563540) (lf 1859795) (lf 10469965852)) (node (lf 16040468655) (lf 139103322218715) (lf 8121098305) (lf 13422755912)) (node (lf 35738356244511) (lf 108203214782563847118798918) (lf 3359035) (lf 35738356244511))))) (node (node (node (node (lf 1613961) (lf 17114325151) (lf 131407277777063) (lf 3408193)) (node (lf 10256777031044682629126) (lf 1679437) (lf 139104127639725) (lf 3342703)) (node (lf 24741763391523) (lf 1761367) (lf 8389566565) (lf 647208)) (node (lf 16040452263) (lf 139103322218709) (lf 3195139) (lf 14362001487))) (node (node (lf 13422952585) (lf 11953940565911115702338) (lf 57731273269289) (lf 3457353)) (node (lf 102265185861787) (lf 663631) (lf 69826438324271) (lf 3375485)) (node (lf 26940786663433) (lf 53332287348761) (lf 17114833147) (lf 116559775957036)) (node (lf 1548453) (lf 140202833862871) (lf 3227913) (lf 131955623329876))) (node (node (lf 9961593105864873607174) (lf 127008023060679) (lf 131957033582792) (lf 3473749)) (node (lf 4228112407) (lf 132506252353737) (lf 62129856946257) (lf 10469212184)) (node (lf 129205167038635) (lf 123709622493385) (lf 139104999932092) (lf 548928)) (node (lf 1126004373065261226) (lf 6913040483) (lf 3424537) (lf 126459138850916))) (node (node (lf 7674638256168252833928) (lf 128107668906183) (lf 62129722712165) (lf 3424613)) (node (lf 35736342749209) (lf 51132995625029) (lf 974931) (lf 94568469331996)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 8523817073) (lf 16107044931)) (node (lf 12685107357) (lf 107598382910851810972958756) (lf 3375401) (lf 12685107357)))) (node (node (node (lf 1613989) (lf 4362592289) (lf 1071984270166769830) (lf 3522881)) (node (lf 18143619768329) (lf 5167947789) (lf 139104396091597) (lf 3359091)) (node (lf 1417381) (lf 103367511432038939215151126) (lf 8121147495) (lf 15033172008)) (node (lf 35737416622121) (lf 139103322218653) (lf 3260675) (lf 16107044943))) (node (node (lf 1207006483456327693) (lf 125908377215173) (lf 66527500738633) (lf 3195211)) (node (lf 85835946946058649289785356) (lf 1712335) (lf 110621361574202983892762670) (lf 3506557)) (node (lf 10920688686960707141640) (lf 53332287332425) (lf 17114816747) (lf 131952938975276)) (node (lf 1564839) (lf 8265145767599913156766) (lf 3162383) (lf 123159664394326))) (node (node (lf 113261375897744) (lf 1646665) (lf 7449960547) (lf 3408215)) (node (lf 10805829783) (lf 8855378520966094717072) (lf 1085498367919587536) (lf 13422362648)) (node (lf 1417261) (lf 1794139) (lf 115457101795695841518534718) (lf 14227767360)) (node (lf 1548349) (lf 6913024035) (lf 3244315) (lf 139653278580836))) (node (node (lf 82814444134824463330082835) (lf 7969930299079227113608) (lf 62129722662989) (lf 3359079)) (node (lf 35736342732817) (lf 102762974726248130400632852) (lf 1007667) (lf 13892812828)) (node (lf 7449485359) (lf 68725718605853) (lf 8523620417) (lf 13422420040)) (node (lf 139100906021021) (lf 130307497681093) (lf 3506473) (lf 139100906021021)))) (node (node (node (lf 319495) (lf 680003) (lf 66527500755045) (lf 3293509)) (node (lf 10330573015638421438472) (lf 15906513101) (lf 139104127590573) (lf 3408249)) (node (lf 1368103) (lf 999917878962176150) (lf 7986798679) (lf 983080)) (node (lf 62126769446957) (lf 8265136760400524181660) (lf 3416479) (lf 16912449615))) (node (node (lf 95118293082253) (lf 14295867589) (lf 66528037642281) (lf 3342667)) (node (lf 103914386186381) (lf 1712209) (lf 132507192058031) (lf 196615)) (node (lf 10920940892388331913224) (lf 48933972287513) (lf 16846119099) (lf 12482773050)) (node (lf 67624193450011) (lf 123710025212113) (lf 3293455) (lf 138552827412566))) (node (node (lf 5435957257) (lf 57729259970569) (lf 15906726115) (lf 3359067)) (node (lf 12819095707) (lf 5704933395) (lf 1085497268139327664) (lf 15033171992)) (node (lf 59926672416805) (lf 14832853203) (lf 140203773386943) (lf 15435874368)) (node (lf 33539064438813) (lf 15772475619) (lf 3440925) (lf 139653412798566))) (node (node (lf 46731190509587) (lf 647245) (lf 59930162339885) (lf 3539303)) (node (lf 123705863938193) (lf 119311307530437) (lf 111830139851395718072385586) (lf 125354795368476)) (node (lf 91277957943850287122169894) (lf 68725718556701) (lf 8389533761) (lf 125357748158536)) (node (lf 1135011022429847708) (lf 1062975421309026468) (lf 3440941) (lf 1135011022429847708)))) (node (node (node (lf 40133852274697) (lf 55531042054213) (lf 62129454243913) (lf 3342663)) (node (lf 50031738724379) (lf 15906611405) (lf 9298240007368015970476) (lf 3506553)) (node (lf 10846892702916925472774) (lf 48934106603593) (lf 8389615675) (lf 11543248940)) (node (lf 132503030833297) (lf 105784551419033653416149022) (lf 3547567) (lf 117661971955796))) (node (node (lf 253969) (lf 56630687899719) (lf 128108608659657) (lf 3342673)) (node (lf 8117414157133615890572) (lf 132505178579145) (lf 140203773452463) (lf 16107044871)) (node (lf 58827831877675) (lf 66526426767385) (lf 139105067049149) (lf 131953878499386)) (node (lf 94905178124558541550600218) (lf 1013431976714698912) (lf 3227927) (lf 131956428636256))) (node (node (lf 11879456905) (lf 99135754527527676485861384) (lf 16040943787) (lf 3318163)) (node (lf 14966841503) (lf 14698586323) (lf 958547) (lf 983064)) (node (lf 90673421238059478307602444) (lf 16846151899) (lf 140203706269886) (lf 17046683712)) (node (lf 68723839311917) (lf 64328745918501) (lf 3211559) (lf 16912449656))) (node (node (lf 1745045) (lf 1794253) (lf 139104396091627) (lf 3539307)) (node (lf 2617548835) (lf 990910679573217428) (lf 16779067602) (lf 138548935098396)) (node (lf 11745452199) (lf 123709890977949) (lf 8120967233) (lf 138551887888456)) (node (lf 69823350956091) (lf 108203214782563847118798886) (lf 3506491) (lf 69823350956091))))) (node (node (node (node (lf 1220749) (lf 1144019321196232862) (lf 127008828350631) (lf 3440961)) (node (lf 14429708439) (lf 5436448837) (lf 139104396091621) (lf 3441009)) (node (lf 55528088969251) (lf 52232641372183) (lf 8389566549) (lf 1695784)) (node (lf 16040583343) (lf 123709890928797) (lf 3219847) (lf 15033172047))) (node (node (lf 1155085) (lf 117111747322053) (lf 66528037642341) (lf 3490121)) (node (lf 119857371906203) (lf 647239) (lf 69826438291503) (lf 3391869)) (node (lf 57727649128487) (lf 66526426882121) (lf 16980599019) (lf 117659287601196)) (node (lf 1548437) (lf 140202833862815) (lf 3178765) (lf 14228062292))) (node (node (lf 1302673) (lf 117661570236615) (lf 1925227) (lf 3490133)) (node (lf 6375596055) (lf 123709085524113) (lf 111225344864161882050265136) (lf 327704)) (node (lf 102266259734699) (lf 119311374647496) (lf 1139548160517701820) (lf 13422362688)) (node (lf 1126004373065261210) (lf 7181475939) (lf 3473689) (lf 131956697071716))) (node (node (lf 1543675923) (lf 128106595147913) (lf 68726792478821) (lf 3457381)) (node (lf 18143888220177) (lf 46734814781461) (lf 974899) (lf 102265050841116)) (node (lf 1433647) (lf 1810525) (lf 8523817057) (lf 983107)) (node (lf 16980091067) (lf 107598678058756990325784612) (lf 3408169) (lf 16980091067)))) (node (node (node (lf 882795696851353736) (lf 11806208975238779502624) (lf 1071983720075411622) (lf 3547567)) (node (lf 10330573015638421454868) (lf 7315496973) (lf 139104396091565) (lf 3391859)) (node (lf 15369347237) (lf 103367511405016791359471638) (lf 8121147479) (lf 15301640232)) (node (lf 35737416605737) (lf 139103053717709) (lf 3285391) (lf 16107823216))) (node (node (lf 1207006484530069517) (lf 14295834821) (lf 66527500738601) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 1695943) (lf 132507192090855) (lf 3539325)) (node (lf 10920940892388331929636) (lf 66526963769429) (lf 17114816731) (lf 11543707692)) (node (lf 1564823) (lf 9371950412022486253726) (lf 3211535) (lf 126458199326806))) (node (node (lf 1187857) (lf 57729259987013) (lf 7449960491) (lf 3473751)) (node (lf 12819112095) (lf 1728595) (lf 1085498367919587504) (lf 647192)) (node (lf 26941055131661) (lf 6376104027) (lf 140204578824415) (lf 14362001472)) (node (lf 35738222026797) (lf 7181459491) (lf 3277083) (lf 131956831289446))) (node (node (lf 1220629) (lf 8560226109437932765320) (lf 62129722662957) (lf 3408231)) (node (lf 35736342700049) (lf 102762974708232082422267924) (lf 811091) (lf 116558702215196)) (node (lf 3154468903) (lf 53332555767837) (lf 8389599345) (lf 116561655005256)) (node (lf 12684992669) (lf 1062977070778040516) (lf 3522857) (lf 12684992669)))) (node (node (node (lf 581639) (lf 811075) (lf 57731273498697) (lf 3342661)) (node (lf 1269787) (lf 14832738501) (lf 130307497500845) (lf 3424633)) (node (lf 56627600613411) (lf 999917878962077846) (lf 13872496543863466164312) (lf 16912449576)) (node (lf 35737416572945) (lf 9298154428528259072156) (lf 3449251) (lf 16913129596))) (node (node (lf 112710479126669) (lf 15369609413) (lf 62129453998121) (lf 3178833)) (node (lf 6936696433977169445004) (lf 101553310987325458780586000) (lf 140203907735727) (lf 524295)) (node (lf 1400875) (lf 66526426865689) (lf 2072701) (lf 116560715481146)) (node (lf 94902964506261946789871642) (lf 123710025179345) (lf 3326223) (lf 139652339056726))) (node (node (lf 10805715085) (lf 99135754527527676485877828) (lf 16846266603) (lf 3490139)) (node (lf 14966579355) (lf 6107619411) (lf 974965) (lf 15301640216)) (node (lf 59926672416781) (lf 16846135515) (lf 140204511707358) (lf 16107044928)) (node (lf 68723570860077) (lf 128658297356515) (lf 3522845) (lf 16107110512))) (node (node (lf 46731190542357) (lf 745551) (lf 68726792233005) (lf 3359083)) (node (lf 88521290514576) (lf 121510330785989) (lf 2056419) (lf 126454307012636)) (node (lf 11879702695) (lf 68725718491165) (lf 8389402689) (lf 126457259802696)) (node (lf 1564735) (lf 1062977070777794724) (lf 3522861) (lf 1564735)))) (node (node (node (lf 40134926082057) (lf 55531042086981) (lf 62129454243881) (lf 3375433)) (node (lf 10404224882845128286226) (lf 14832738445) (lf 9298226494919463764140) (lf 3539321)) (node (lf 10847144907794593103878) (lf 66526426882133) (lf 8523833403) (lf 109962706092076)) (node (lf 97318457409680) (lf 105785658228184424395685918) (lf 3383707) (lf 123159530176596))) (node (node (lf 647185) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3375445)) (node (lf 4228128799) (lf 132506252353741) (lf 8855513644349823500462) (lf 983047)) (node (lf 32438747488291) (lf 123709622509781) (lf 139104127525053) (lf 12483231802)) (node (lf 94905178115550791936065562) (lf 1013431976446263456) (lf 3277079) (lf 15033368672))) (node (node (lf 11879587985) (lf 114912455614661) (lf 15772442795) (lf 3514795)) (node (lf 1318945) (lf 14698602707) (lf 958515) (lf 16912449560)) (node (lf 103915728511147) (lf 14967070875) (lf 1148555359906676926) (lf 13422362691)) (node (lf 68723839311901) (lf 59930162274341) (lf 3227943) (lf 17046683768))) (node (node (lf 1237015) (lf 1925325) (lf 132507057873069) (lf 3309933)) (node (lf 3422871587) (lf 972894631594852500) (lf 8389599349) (lf 139648446742556)) (node (lf 12819226795) (lf 139103053766869) (lf 7584096321) (lf 139651399532616)) (node (lf 12819325103) (lf 108202919607636519910162470) (lf 3522875) (lf 12819325103))))))
set_option maxRecDepth 524288 in
private def p2462676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ec1f8459989ee06941f887190a060ccc37080e900ee007c04a857b0b921f6c2cd843b0d3a161c3ea45958a4a1f7c3cd886105ca1f3424988b28b1701dc34b42e58a4a0b9421687de85cb14943ef85250e320ccc10e82e5020616240d2821d0a1214943cd88610a4e1d74370801f00ee22ac37f87e70a91162628488af0b2a1a5428b84e309ca0f9c42582ee85cb149438c8333043a14243cd88610b120b943ae86e1003e22ac45642e58a4a1e6c43082850ed61b0c3cc851903e614ec0f886ff0b320b9439945898a4a01bc0d581f30dc201dc37f42e58a121a4c34a859f0b2a1a3432086630b120bbc175810909ca13bc27982d305aa199c17245898cc6190428488af07ce01d427783c70792000c174858906d6162c317c62f04f522de24688b2916b15ec3ed466788d21fba2ccc5090a4a22d445b86670b32145c32284e505dd22de0f887330216145c27183e6916b1494459c79b111a1f0c458c57d0eb922be28486410cc622822e3c5eb0d16171a456c3350f3622342a487c306ce03c444c80951033206432048ab88c6123424c87db0e660654085813507d622a642385e6914f0f141f048a5843a10a41f548a3878a11bc1f148a187ce13bc1774899865a226244fc57f0fb5227610e883e91330874175469781d6174a318c21905d518b619a85d3803e02522cbc50d0fa9163e01d80bc8b0f1434199822b8842145a003c22b000e0a8a17dc27b0b1e18c20b2c03b02c906fe0be814a82e31a740a8c65f0b9103fe21785170d3616642f586970b2e181c34a85950cc6174c349859f0bf603a43b586c30f32073444c8135041e04bc00f801b0ae615f40b8877f0fc21f0c0f381f10e861ccc0fd80450b5e16c42c3858b0b0a18b42ef889d08ea11a417d827b0a46027405880af02a201c40df80ff000522761f1885f0792047a17dc36703e21ccc3cd876b0f32118c23a84690a8209ec27c886106d61eac0d38345044e0bea44cc18f0e6607c42b987e08fe313dc1e987f10a81225e11883f2912714e427483e2911b15242a185270fe1192e359864a90fb034402f804c904f08cc17c426184c2140437a811304c2140437a85030dde08e413085030dde140437a84ff0dfa1bb443e83f509f6209c445c07d060121f613085010dea13fc43e86fc91070f44116843d07e521e611c83f284c321e413086eb08721b8a138c3a50aad0986446887911061bcc138834308221bb4445889704c6098412583d51126225437c84270dea12041f7488b91061bcc37687f1111621e444c86f5085e1b8a44cc5250a8221f6243887c84e321e444c887911061bcc20886ed058a09c437485730ad21bf437f889b0fe20ee41e083a7074618ac141848d0999226e258889484e3104426984d511361bdc20a86f5090e2232002c26b000a09c244dc4b31115226637c84350dc5225e43c88970dee108c371489790f210441ea88930811225623e84cc912712bc25c86f90aca1bfa448c3a105be0c4a447c3a30aad221623d83d307dd21ee27b855890f321e444248518a4a214243cc87b0a1e1bc428686f70a161bfc43c83a50df212cc2ab8525111b1bf42b986e890f721ec445c6ff0ad21ba243dc51710f61bc419586c4911315ec37c488788fa21fa43dc87b110b1bcc441c57d0dd12206164804c90ff1234141487b874a21ec43ec8790df121ee18d86ed0dd215cc37e85250aae156c25b84b10fe20eec1dc80cf0596013243cc57b0dd118ae02f817b0099160e2c1862b04f50b9627a82e507c1217e28083c507c5113606a80a481f715242a2847d091a217a07cc0f9008e03ea224c449089a0f8243bc2d10619015612c805504ad21d635586438d32190a439c2cf062921c6316827a90df078c0e3486d839e1d02435c3a50ab521a627c831490cf0e4416d82fc90cb14ac29887e090c713ec17e48618a4e217e294828290bb15f42bd87bc90b70f441f748598d52174a42bc3b90782034407b485585320a5c2a048538a4a1502428c4b30ab1213e2cc869a909b0f1420a83e69097199c3458644909305e4067804c8baf16742eb47eb8fd6198a423c6a90cc50bc6197883d05e1211624785429087150c2a485270ff1210618f883f85a20bba178c36f065e0bc22f9c6a90be520f641b8516907712542a1483985de20de3f986948ccb1a6433248238902208a06bc0d7014d20d6022827b0b5e20ce351862c85eb13ec17a83f290630e1c17e482f8a4a150a416c23906011ac635986b09057117c1eb48298d321a5a413c7f907a6209611c83f49047124c141482185ba13f240fc32b0ee120760ee874690370b6c18948198d52170a40bc68d09e9168602280230b5a1a842d045b780f606aa2c9c0450b2616da40ac37d07791fd63fa82ec8c8f166c32348138296058a353c6a90d4d204616583bc901f0b7c406c0a506c9202e1eb84fc8cdb1acc33648098d2e1a643034807815e026c04c8805800601142c286a30b5d200e05980af005e026c2d5880180061ffe2c585888ffb1a2c33347fb85be0c62306c59d0c191fe61bf838f05051fde102804c8feb18143f9c6a90c811fc61bd838905051fbe001827b0b121a4431747ed870a15023f5c6a90d291fa607a80f300990bae17584dd05e11f9e1c0839305050c8e191833b0da51f9611682f88f8b1f8c3e2841b0f8d1f8e21384150f9d) (ReplayFast.packedGroup 6 0x121c39549138df2121c37a46998d321c72488c19303321c72487c10707c5243600d80ef0129242e00f8130921307cc374460183e207cc3724495892a1f1a2c1c6350b06164430881a10c02088a483c1a10b090a26176828905dd0d3e169809d06d60d3c1a84905842a0844177434f85a60d3c17649038342041c1e482e70ffd240647e83eb043e183a383c707050523fe20884d491fb11941e383e2914f08a445340fb8f2603ea289c5130f6523ee1f1812f0786045420548f983e6151247bc15d02b200b409e85830b4d23d608a88f380fe06c2478c74b0505228e19a88a28023004c0088090913301dc1b78899065923be12c83e711db211c31048998b861fcc44c48eb82160f8a474c07f0121239e22984be91cb03c407486f291c7192c2e048b9866201dc1b782ec846308c41fb48af8226225a452c58d0c360902451c431043a162a450c48f0a9121f600f8437026921c603c81aa879b04ec1e68100903f0644014815c8d671c8c43f872c8d530b5417646a3826a17bc31446998e961a62350c43111c51a662a285490a4e14a424c8282817702a405d4691848a102427d83128d1f042c28488a28d171a2c37281cf0dcd1a2e0e881db0e351a2608581348d0312e4204467d8f7210bc386467b89f20bf233cc2cb078119de16584d48ce312e41ea846086470c8c3d6832b0da9197e32f881f0d99197e193833d0da519761e984fc8caf080429881c48cab0f1c3ff460187921ffa2ccc4f905fd0abe281859884970abc1254247855e091a124c2af0491090e153824284830a9c120423f854e08fa121c213048509061098240847f084c11f45918c0216422f1c6010bc509ee32e827a808b197402246158cba1852001c6810005177e34885de8b7b1a442de461b8d22186a307c6a310e1161635185848b531a8c2d445ad8d4216b22f7c60f0bdd17de30785f68c471a6431144f58d5213d22dcc6a90b7101b6354806c8b6b197c2da46518cbe1942313c65f0c4d05d634581748b631a2c2d846338d161a22312c68b0ce117e634586248bb71acc2ed43518d660d42080c6b3020113d634784f488a319ec22845db8cee11422ecc67d08a116e633c845086a319541a845b58cae0d4213dc63304f505d62fc81748203176408045b18bb60402036c5b900d901162da80448b5b16b4022458d8b620112001c58d000516462c88002900f07544034861915e22e22c5c50911410bc628182f08797085c1e5432d865a162a320c5090c81166618f85988b4300442d042e789ba0b9a42fc5091149213620a885e8b0f140c2c348418a062102419c501109912ae15584aa823f005408f411d802a0472254c2ab0951088e1088222895b0aac256422584220892110c2110441008e0088022804300440104243802e090a120c017048108fe00b823e856f0a9415b42b9854a0ae21cfc2a9073d021600980848c570acc31542cd856221f2156c2ad059912fe15984be875f0ac41d743ad85620eb2260c2b3098106060c088608cb3091420445b38b6601121cec39d04f620cc32c45858b0a000a471c21d04b1238621784350f8d237e34d87fd07d517fe30785fe8bf71acc2fd484980be212246ec4390a2d236e1d28817858a0d0c1dc47ff8d66205a0cdc19d033601322e6c0a100061ffc2e648d9863e0cdc36948d786ae0d4c2ad48d589621562469c293053a1342468c48b07ed233e2998459038923362168516826f1acc09b85fb0371232e25c85589193091418b45b38d0216ca463c4b310f61fe2197c32f066e1b52462c35706b2071a461c49109a1230621f88bf8966134a1cbc0ab072d22f6258847f09a121a61d2834310d2156a173c4ef05ce0f9a45dc2d105d922e626984d5053a114c14145978a16165a45bc07f061909ae14b829304d51dde3bb843908421c423bbc70308461dda3fbc2030fed22ce3258692915f0acc15684d2915b139417648ab85a20c3a453c44107dd2236259855690eb0f443fc486188ba05222c0c6a10b02000a427c4ef0611184e34886128b4b1a442d248438402156241bc83705d11fe625984088c6b18d413d47e783c606aa34bc14903951a3609181b08ccf0e1c1a283028cc715cc3ae464185a20c7410e82ef10960f821e5c3cb079a1fba2e5c4eb05d9172610e877e8b8b087445345af89e60bb229dc5070a7221d41764339847a1002172c3390d2d06a634c85c481ff14943cd852705761eac3fc886109f213dc07f81a90f9903fe292879b0a4e0aec3d587f910c213e407f823505f103fe29282bb0f560b943e1879b10c214ec3ed848d111a1f7c28086e10eba07c439981f30dfe0c6c19f87b70a1e1c6408580fe8b3b1a7c04a853d8b3a172a29dc5250eba15ec3ef42e58a4a17243ef42338b5e0112003c2bd000e0c020d4c4930466210c18081a907e90aee29287df0a4a1d74172877f0f362184294864103e614ec29e81f10dfe15f43e182bb0eba15f43e188b50e661c643ae85030f36198c220843f0f9a1f54085850d0ccd17ae42785ea8ccf1b8419b80fe8cc7133426a817b033e011c02f881107820d0c1d746418a4a1d743cd88610af622dc3ed45e98afa1f0a2e4c5251161167e09d87ee8b3715ec3ae45998a1e0b4428b883705d9165634c85e885370a6c1fa42e58a4a1e6c43082e50f9a124c3ef859503e61d742cc86fe87e3)) (q (ReplayFast.packedGroup 6 0x10e42178774940b124c4294a0389622722500c54513a20dfc4e449ff896609c24fec2c513e918ae26a862b099927ee48b88490ab927e6259843b10ea133411d82b504b527de1c4837b139127d6259843f09991fe621f87f893e714c427e49238eae11f44914435887210d43bc49f1891a0af426649ef8fee156c2ac83ab13db12dc02649eb8306048a4f4c79f071a1bba4f3c4b30815231e296892891030e3c478440d918e12cc0d6840c85ef13ec17b83f485630ac4440428385620a0a424c2b110911fde15887f683370ac40cd47f185621fc2026c2b100991fa615887e893cb0e0424289c693c702dc05e83590151278615888c50505277e1bf838f139109ae48e843f048a206c13583531391135e27184d708de237e21588ea8f2f0cd43bd4495892a1cc424587d88b7b16f4042461d8b2218723c9c23d0611029e05580a68e97046409942b18f261d2c46f82b10f2d2636086898c91bf1e4c2b9874a8f370ccc10e88df0a2d0ac63cd852505611e6e2b4879a93bb0e342a249db8e2623843eb49d98fe6211c4d049d78c720ada4eac7eb1065274e29289d18a860a742a244eb843a1a2423984eb0bcd1aa603986a8939f0e3415d854482c70b3c176403b8076058a14ac4d3052a133a4e6c249063122fe41485168a6b10ec45f43df843a0ccc4d040a38a6a028c0e343db88fa150a045c2d1117621dc174808b07be0f6c09a45bf8b6616fc04249cb891211ec49449bd8a020f144cb88ea92cf16544b3468988621a224b5c49108fe24a2299c53308b2072a2c1c07712d51196108858287bb0f7423249038a12240a4b5c50712d526e628389b888db142423649a3842226f24d0c50913452016009880487370aa41cd434f8a460d3a4cfc4df1341160627d800a89d7141c27544c58422160216bc21505ad107620e84c4926b1e6449a49338f1a24ca4aac50512a90f360d083cc8b8b105c2e243f187a20fc2453c489114d246618f89188d672454359491d887e267a42dc48710b52456242891c90ff120443f4495892a2452338c52d0ce11a061ea86808e471c8c14149c98f260a0a4e3c79b050518c61b3863107dd25ae1ba896a938b17bc09749c3831620d24e0c4850a85099618c8265062926fe24085428297052c0b0495192a20ba219cc417078a0ce24dec21b0fdd210e298884293770b8427e49b98a721aac321866512a525e62ad89790aad171628485c4936f15642ab80dd075925064a0830e936b14ac0f381c693670b2426a48b7873222da159c3c508260f8a158c2b30562155a4d8c1e70e7e07f43ac49af81a602224d6c40b04ca103a0a0c62f028216324d5c3a30a5e156a4d4c3751175269e2bb857f0fb126963f988470b151bb6376828290471e4c41148878f26221a496c52f12590a6e150829a93470bbc27783e09343139c27889a10a2d24ee1e3893a8c2304bc2f585168b031604308822093431fac1f1416d82da05ac1fe485b8876216a2a3c393091a151a4cfc4af07aa19624cec4af07aa102a440c8c11336220243ac43b10e9266e259855701ba15622eec5850bba04724ccc84d132f1fac28b44eb8d4e1fcc17484eb0a71265630686529327119c08387ee906301ec4184991843225624c7c0730b0926360f785b691db0f84476825693171fcc1744989845e0c0a4a8c95104b921ee259887b081d261e2d685a70059261616d800a93070b44184498184ae0fec336861e92ff0b6c17c495d87ce00644ae497d87aa13f24bdc66d07f505ee26a84cd02f613024bcc45312dd25de11e83fa92eb14a41bf854492e7149c2a1497185a20bb418487f30c9925be0c384be92db0f8442582e890fb19ac2f7887c92d703a41768819011d0b9634f853d05c9238e18688e3011d25a616d84fc8ca3194433949678c0e083a2e3c431003e04d42e3809292cb066443e49638af61cf24b0c0ff1249060e0c1895f830a1562320c17d0291131610e8509078a0cd428a823d0c8220fc31f86450cda17e41fd84c504ad257610c826c92b70adc26340c3815e02cc061802f0b5208ca4a4c2c504e5002e17c800b05f916662cc82970cf5230e234894885af0b5c16c87ee873718bc1cd858c900b020c04088048587067416188c291ab14cc10088d492b313ec17f4957897615624aac47311d5234608788d092a70f8427782e88c5b01dc074862c907f0c8441f49518bf2191245dc3211175253e04c80e1015d2536015883492970b141a18245000925261e388ea806b00d405e44f583420f2427a494783460b5427a494582e605b40974943878e0f824a0c4ef080124fe258852d0aad24f608981aa927718bc1e488009273007c111493785a60ba249ac6c30ed620d2499c6bd0eca20d2498c33d0edd24be10a821105d1243e1e4890e920b18c41fa4763821a06aa008c011120a20d235dc7890ec61aec41a492d85be13f200ec01d012924ae077858c920306843ff40fd826a03f409948fd805a056a236c8fd120211b4307446588da11941ef86350b220b5403982ee92531e5c1414927821a21c20b2c10d02c91e0e3c18282924b121c2a0478b90fe1e2a0c8c1910269248e478848d0ead248615f83bc923f006c0738094923b123c24c878e90ff121c249878f8f1e0a0a3c5c7c70f1621fa24ac48f0929246e0d8811507f924662878876922f0b141de49158e5a) (q (ReplayFast.packedGroup 6 0xbe42a582c514d625cc0e681e703e21cfc3978511073a004419087b3000a1f44260836707120dec4e48513088e083c30186050d6221642a680af0166253c253809d00522532008c6dd05f2158c3d3856b0fae28bc2b681fd12e6079c39f81f10e5e0e741628511039a29ac03b80e901561f243c8854b094a1ecc00287d109820d9c1c4837b1392111c289820f0c06181430386b110b21fcc0d4854d0166253c1a784a7005200ac00844c187720f0442b83a10092017c44384d10a82149c260439d839a0b14074839d0c0a083c289c18f0e2914462a585110a2600143e8439d8fe621641d880770f221d9c1cc83b906ce0e241bd88bb129e02bc05989c9013a00ac223839c8adb1e9c51787c905f2152c18d856d0f7e0d0c3d9851303fa12962b587d70ac629ac4b981cd03ce07c40f9873f0e5e1bec38a86dd00ee03a416887910d7e1d9c17c824d031e083c30186050c0e1fcc27a81a905de0a241a78143121a02044028465042e04e423484a50b7107f60fe8a730e7d09ae13587d08fcf01f43f34231822608c23f6c079127916fe2bb87be800b091421f800487d716fc04281390b76241c0dc42f994ca158c4b3856307d61dec36e81cd136207c40f9872f0df603a42b587d714fe121c38a818f041e181c0d4862d0f4e0e1419f82f90fd929fe36e877b0ac626c40f3873f03e21cbc0f986fb01d21f2438a8a47803e2a3a1f5ca650ac6259c539873f03fa158c1f5877b0dba1ecc19481cd03e207cc39786fb01d215ac3eb84870e2a007c0c7820f0c0e06a431680950f4e01bc1c28a470fd929ce532856303ce259e4b98a7287d729942b1854b0a260fac3bd86dd0e2a1f241c28a7f0e7e07f45398973039a007c45081f30e5e1bec074896694ff158c295854b0a260fac1c281e70a890fae38a87c90ef61afc3b385630dba1e9c517856b14621f5c4b98a7f039a07c439f83eb0e5d2a3e0e78966951b020c04948a183e222824b3c18f12ce1a22545c47708d618d2544c07903ca24f2543ca630fcd292e0ef8a63149518de2d6863705712a1624483ee950706240c784d5091e1cba17cc4f904720be23b1c1f10ec529a60f88844802f005c00a840094cb15b43df45e38bc61a1251cc47107c1158e2b187dc937b10442208a3907f52696060806b0b7d23261a188c893430d0c124493b85d60a3405943dd80ee10ac19a821d0c5a26942e181070fe6211c17789a105a60f722dac2d30b69022e190808a8f3710b43cd426b868209aa0f4c50d1275022e284808a814707a4051479b8a021e6a49dc4191379085e10b893a88931404224431f8a060c7a4e5c51514d1229600b88a48673145419c498f8a4a1512197c3b1065d12561ec849492d7123c4b5458f890e272a0a2c0870099050e0748077011d028e05181c5028605143f489c90716163a47ac8f5012521be0be89af10dd228e22a83d6913b0394532431d863a22722f6c5270a520a0a2f2c48d05050fae0fe851f043a10c400f833514620ec40c7810b0d1217942f385ed0b2a1fcc42386270c0e228c1f5825d041e240c4c7847501de18e415c4a15942a1c7a53cc54514f2150a540c3890932152253fc52b03ce150c2a289d114fb11f453dc37b050529e62428a7786f61bb2495c0e5125526962158335043a25944d285e694eb007c0994a738ad61f5a538c887139229be1c4854092e703ec1c4837b1392221c4b94a6d86e6087c1744a6b8a32147c39f81e701f6150c1bd888694d30b4418e879294cf0f1420c88ea863f0b4418f82ec94cb03bc1194a6380f21bea2dfc0130b7d298642c85c294bf007c21c8134825b0234096445f88be19022e5c4d90b9529760c7868894b712644784a5987260e04478416389fa0d9c0b14a578b0a168c011432f86760cbc36848838226220a52ac47d138d294e2468a50889310b42244a5188fa0a0a527c219108e0f961f284db07d51c6e39881d30e35293623e87829497074c0ee873f0e5e1f9e08687e694930dfc5024a4789f220b230ec61d04811dde3bb87d1084a1dea4eac587043a2752522c21d106528be51787a6948709642fcc5f90d352276284889c94830f4c230488186fe220251fc36105c128f6006830294770f1420c895494730f143e44a3785b2019c1874a358ada159c3ac4a3389fe14043e54a318ada15a43df4a2f8a121f22516c9d10f7a11f41c0828283d714ac0f549e38726271a188c013002e0c4205bc9e301aa02da0bec1b1038a05f409140ed8ad21f0a071c0e301da1632452c2a711490bce1bf838f05e625f41414a2b90b6121c00683f09453013c02641ff824207fc0d8497d8a4e25f2433c07b10cd144e28987de944f1d3c2be87ac944b15cc2be87c0944715cc2bd87d89443120c1fa48c18592230250fc36911ed232e29688ca822308e408883f48b3f04f42cf4a1d8e5e124423f89c89437122423d89c8943314bc1d4855683d707ac2a14a178e522856242828285ff08bc17f4063899a018c267487590ea121c42d824704be27d2509c6d30a2a1b624f2c54513a2150c37f89e50e6528464d589c8941f14942ab4931866e24c2506c5750fad282e25c89c8941312e41ea840e940f0e041c989c88f5f281c286850f0f5d281e3d985150fa128161c7828291d3118c1f048b9803e23a240cc38914090cb645c8819065923ce09088f28eeb) (ReplayFast.packedGroup 6 0x23e42a18453140d117607880770286298439c435f936a079c0e2835f13a21174141480783e220ea358c2ff057607dc38d807f0fae0bfc15d832105a20c1442884030ab61ebc37d83990d611c6e0d887d710a227aa358c0e900ee238a14ac1f3139d093e008871b0af6030c3ec850f0a060c8435884f70a5e14b41e78929052a1bf403b8807028617042e181510c961fcc34e88ab107e145c11d824f0efa229c3e587f9082a1f4a403c1f90a1e140c061832103ee01fc0d88717022a082c40381510d3a145c21784390f96229c3be480780ee143c28187690f2a0c84316891f0efa201445387cb085e041c30842958d62030c19081f7144a00ee296852f125214c427b87d90a1e140c18282e3057e035c1cc854f074e00ec03f8877037f192c3498517082213342c78717085e1f2a01dc1b10e2e04540df82950076229c39887cb031e042c21786108a8f15ac024855b0ab20e64259854711c51ac6061832103ee2894356c7d90a1e140c2b580490ab615641cc84b30fa61c5c21185170d26192c48c854780fe1a32008c0c303ee0bfc008833706621f7415d84598f6621ac3df401183ee116400885470d621ec22a3c2ff0576156425887b3144e26ac141848d0712214a201c1f30a8d004622c840303ee07e4403857b0021196e16982ec802307dc17f82bb10d6004407888e503e61ab2008c1f703f2201c17f8503057621ac42e857d0ab6156442889ef09621e1c38686ad07521eec027828303e61434211848d0de6145c42980770d3e0d9c29e85d70022050a32cc7130822108c4ed84350f9e0f4c25c86588a8f151c4c7855911ae196a356c86b0d5a1ef2403c2ff057621ac403857f0f7d21a6215810b025d201e17f82bb10d61efc3c887670d7e1f5c078885113de156c3e8804f00920ea4443854310a607cc0f883670df61cbc03b87150d1a01fc0a185c10b8621644038857820a045c1e6445981861ed422c87dd0af6030c3ee85030a5e14b449484f703ee1f6451283a506a2157437e84b30ada1f4c03f850d0286054434e85870a2e1df420a88a70f95116638d857d01861ed40fb84588e37030c3ee445990d61f02201c40308b215ec39f445988b2100a358c57b0f65116622c80c3079e07dc38d84c30186269c3e0445981860f3c0fb886b0f6a079c4e885430a8a071422c8a7a880707dc0618403079e1ac43ec873d0e37079c38d473986de02ba38dc1c50ab227442a2845d13c11ac606181f70e361ac439d857d0e7d1ac606183cf03ee1ac238dc3cf0f6a1ce40f3898f13a2150c4628a508d631564258855b07521ac42be87dd1392079c4e846b18f82079c356c55b0ab227441d4865b89620a0a201c3cf10d61ed43d8873903ce27442a18a7d131d0f3e29285310e81049609283fc819314b429787d70f661bec1a889c8817f032405f4253906a0f3c402423f88060ff4129823e817f02fc06288e28c871d9c35f879113920a1441a40c385fe030c2ecc5730fbd030e2b980c28b570e9c2a78563833613421a8c3a501af0afc1c585aa8187082c10685750aee035c39f81fb03f2074c2b1852d0a5e146428381f705fe1d9c35f879113921efc3eb82850e2a0d443d982d10642174437d807706ea22ec29d86490a7a175c48f80af0186164c04e8a8a8ba31f5c297852d13920afc28c84f7071616ac1cc83a70a9e190c1c580ab0e2a0a143eb87910d7e1d9c39f850705c604540df8295114e1f2401d872f08e6042c1cf87d1024227f403c87e9009a0a8402780b9008a025c34184ab0ba214e41b48835078e04f40ac85f70bb1174635786ad0bee16ce2a688f6807712440cd803a873f106451d810b138a19aa14ac38b057e0d1c1e087e902ee048414a84d10912110a1a8c7bf0a5e14b44e482850f221afc3b381fb03f2074c28c84f70a0e07dc17f8305074a157425b84b30fa215b403f8145009e16842d985930df6196c03b8375073e1ac419a877b114e1f2438d853908ce20d4169809d06a21744057471b8d5e1aac2eb86651476030a358c37500ee141c0a185830b860b4c42c86a70a722a2c0614643811206c22dcc2d110ee0c2c3d7823b10f516d60c4818f09a2124439745ab8aba0ef425b87e8807707bc01d45a18fd20e2c408456d874a13e443489cc8ac715cc2b1456b8ab615641d389ec8ac70bfc3ef81f70aee15d43df87d710d6156c2ac83a7096612dc044868c83c71f5c2ad855913560e9c25b84b10fd201344e4815b871602ee01b80ba81af0bfc2b985630ae60bfc3ef857303ee056c2b581e30ab6156406b8181039515ae0e3855b01af0d7c06b415b83ee02ac54381e50ad500b619082d10a0e1abc355853d0bee190c0ad8159021604140168371051a0ba2016c321005a16ac309880100e6020441f8939012115ae2ac81810389158e29887de8a9b146c1b485b487cf1bfc37986f90dee27fc378415580a605542d0439d873a085c1f3899307c1144638d84c183ba21b2253c52906f62492252c48908f60a0a1cec369126d05562e2815514890bfe2b48004846325ec3494005800a29920fec07d05fd06660cc8714800b0be42b18005068a0e1403e8988800b0be42b587d7000a11042b18487046100464d280ae800b15ac3eb8563000a1bec0f989731461001653287a70dba01dc07480ab0ac607f42b68a2f0ad61f5c3c886bf0ece)))) (q (q (ReplayFast.packedGroup 6 0xd9c275415b831e14742838011041e1814353853906e2056a0e3c3d3137505f6008851d0aee1efc165804f09860c140c786fb0d7e1d9c3c8850705fe0b8c142838b0cf20d1c01e87c908e6042c0ad80e502fa14e41b481c7027205642f885fb037206f40d181a10b99071e0728473031e147444e8593106a16a434283c7027a23f42f885f50bb6199451d84aa82fb042c23986bf0ece1e44357802d0bee04e44c3815c82b7063c28e85070022083c30285f30d4e287c29c403d8912110426640378df615dc3df89ab006e157406b8a02806f1bec0f2873f0a3a15dc3df89ab03de1cbc38a80c906420b44182818f0ece1e4428382e307320e9c01e87e9009a013c0ad84f70a5a2724142838b011200dc33c81b1068e069c08a88a701721f2404b847302160e7c3e887f9047605f4072812d0be61a9c0ac8539027a04e41b48642825b19342f3812d061505f60c78011041e181430585f30b65056e2ac84b30112061201ec0110aee1efc4d584c3060a063c17f80490ad614b44e4838b057e00f40ad83c101be083c4ca85aa82b726ac024856b0a5a272427b84b7060a0b8c1a3817d114e1f2201ec5770f7e01242b5816709860bfc01e85d080f301e437e87dd144a1c5c05d87b5066e288c2bd803b040a080c10087f70fd202dc0ad81b3836614bc46341b384061fa43fb80bb0f6a143c2818337002206fc28b869f036618340e3820e836706cc1be8810838f140c28783370a2e1a7c2f786930c961fdc02782d10ed21e541cc83a301460c24494808d047604cc07e81ad1412201408c87d2837f10e4211842f0efa1f4c3e589fd0966223c2c7415b831e249c398403b80761ab205dca25074a288c10482030fee1fa42d0881106fa06fc49440798ae601e205bc27d02b501e617186fb0aee15d43df87d701920c1403c80bb040a080c3fb87e906620b2c2a983a30aaa056c4e486fb137611542688a6300b202da05dc2e3060a01e43eb871500220bfc4d581e309ee14b44e4838b01ae0afc2a783a70b6a0d4439781c7041e180c32585ab0fd202ea2d5c7d7135614b44e480d707320c8418281670ba2020c43b85b902421eba0e3c715057e16d406b83a707320e2c4d582e3060a01e406f80ef07820d1c45387c902fa02ee05d804c82fb0b8c18283470ece1e440b3817d038e1f421a8c2bf092216aa0e3c321060a28ec1cf8661022a045c32588050b7105f609089ac819315d43eb85770f7e1bec3d983a50192080c19887f68193032443540798a62195c1008079038e26bc51f81b102fa27cc1ea864086631fa440885a106fa27240dfc52d0365028e1658399074615540df830c80f301e40514253922e0d1c1dd420990d626ac1a888c6819315cc2ba80c8836b0cdc19887be8367155c258828301870e2c49040bf8b7e1f72008c209002101460d48142805307cc2a140118052004417f87df0a1e140c19080c30fc207dc2e4868703ce07c43a187330af61f6c028836712c21f341058719085e042c28b86110d3e045429e81b100fe050a028c1f900520b44190850f00ee02fc074850305fe00443b587990d8622ec31f86490a7a175c0a18095080602cc0da809d0366014401582530ffd1a1e00882ff0fbe0bfc06180110fc20aec2a1854513a215f42bd87c30fb618f61bd8a548b93004417f87df0dfe0bfc06180110fc207cc4e785e888bf0b3c3fa440381d201dc057402985fe004401487de87bb07340e781d113c900a617f8011005217a212ac0770a7a100c04a402980220bfc3ef801105fe030c3f082950dfe01dc15d87b7066e00a412a853f03e21ccc1ee87190af61f6c243847d0f9a271c217810b0742162440b85c888b3140c21685170fd60f7a1eec48d116909562a289d106f6271c2bd847d0fb500a6281833700220bfc06187e1052a1bfc03b81f705760f743a181d101d207ec0fc87990a8615040f8836707120dec39989c7088e00a404a840304aa192445640298b82170c42c87f301660d3c015802912690956281833700ee004417f87b70f32006420186490d3e0bac28b821904aa15ec208877f0fb60d0c4a4440380ee03a429e85d7028602bc059805113490f760f3854513a2150c1bd88cf138d0d7e1c4849910a50ade24686ec849f0cdc1988458838b01dc1b782ae8023082400840c5838a071c49389af147e06c422f89f280230044062824e830b27ac0d840c5856e100c2bd850f05fe0aec19082d103ee0314472855b0ab20e6442e8851096e1a3403f88e30afa01dc379412386b613f2082c5590a8a235c1ee40c583ee0bfc287850305760c84168855b0732031443b820d0c96238c349807704c103160fb89ab0ab20f740f8855b06be0e9c287801300fe031404081b1030a0134027812310a21cb4389818f03ee1d943c6873d0e5a1c4c0fc82330b0a15640c281151356041409186111196238440c828287bb27441ee8542880707dc17f82b7057607cc4e7840310b90f762298282856f1ac40fb830505fe0aec2ad855906be1cfc0fc81fb0afe1efc1d38089030706640d8871505fe0aec0c181150ab221b437d84a10ab61afc3c889ab074e013402785930c7a21ec0f8872f056e27244658122856f0ec435f87670f220bfc15d82e3050a0e2440c85410f9228bc231886908560f742ca82b70d0e131a43dc9d10a86114c4e4486d83e6) (ReplayFast.packedGroup 6 0xb407487dd06ea01dc28387d7004e1ecc45d86490bae02cc190853d012a0044306820f00a6100c1688583010218fc3b387910d7e1ebc3e8803300a21cfc28e809d0a76055c147880307962402028c8d504022842019c7d10fae009c3d7802d01d21f741ba80770a0e1ecc45d86490bae02cc190853d012a0044306820f00a6100c1688583010218fc3b387910d7e0a14019873f0a3a027429d83cb02ae1ffc0d0880280671f5c01387af005a1f741ba80770a0e1ecc45d863f0c960b4419082010141009e01680ab074a24fc02884e709c2138c01984f90a6214bc01389c906360cd415f83bf07720c54189877b053e0a7404382450c5603dc133804f0092017c46984a1026d00ce02884e309c2139c1d2893f005a21ac13889ff13de00cc10182010942013c165831b066a0efc1dc877b1092016c02b81b3026f1cfc3e887dd06ea141c03b80e9002209f414e829710c209b4208823b026e083c30186050bf619b442c86a7037206ec1ff894f0a72112c04e816f0c8504de05584ea80a30e9449f87dd005a02ac19884f90a6214bc39f89c9057e009c18d8335077e0ee418a83130ef60a7404382450c5603dc3e88267009e017c46984a1026d009e1d2893f0a5e272415f85310e7e0c1401687dd06ea141c3b387910d7e01dc0748011004e12cc2ae87150fee16d40278050804f0e9449f852f139214c439f8305005a1f741ba85070ece1e4435f807701d202ac00884670fee154402782c303ea009c028c20f0c0a01443f985ae804f00b4233855104061f441d2893f0a5e272415f85310a3213e41ba8189004e234c1cf88db0ef5119e298873f0a5e14641d2893f060a0dd428387670f221afc03b80e9002215b42ae807f010e12dc2c18143009a13cc16985c10b86013c02885fb10b21a9c10781b9129e14e40b4844b0c850cc61d2893f0fba00b4435827113fe27bc10084a10fa2013c165873f00660c6c19a83bf07721dec424805b026e06ce4e4892d036613240c289488367135422083d6826f14741ba850700ee03a4008827d052e2184136844104761c543e489bd0cea19bc30685d70d4e083c4a784030a72063404e84670c8500ce4f782cb10d6080410189ff074a24fc3ee802d026e272416f803309e6160c03f81b3063100ce3ee873f0a3a013c18283750a0e1d9c3c886bf01d20044028820f0066118c29c86a50d5e052e2fd825502d206e2019c1890fba02ac01381f50066052a028c51d06ea141c03b80e90c0a12ac42c86a701660a3c29c402786ea01dc0748189066213540138265016601fc02885d48a9f0b7c1d2880c826f21ac100873f13de013c182802d0fba0dd428387670f221afc03b80e900220a1409b851389e6068417686490c1a175c12a820f0316200a09bc2850fba21ac100873f13de013c10183a5127e0c1401687670f221afc07480ab002204dc14e829f0956083c0c484eb866207d40a5c10d0295099618c8265049112ae28e83750a0e01dc00883e78c06181430385fb10b206a40dc894f02861fcc17686a905a616f40a043318312204c0b0c5130e5d04de3ee886b04021cfc28e89ef059627fc3e88203074a24fc182837500ee02ac00888db10221dec4248057073e0a8c198821903ea0bac086863f026e05821cfc46309121f2410e841713710cc63c8807701d20044151881304321cbc17586490c1a0954185c18b041d0bee041815484c311f43384209896211f444d84d1082206240f6c5171012083a0f1c48d14dd06ce4d08314830b0fb4451410583da022e1008104805b022c01686f30afa1bea096c57f0df100b6045812d005a07cc17f82bb11f2150c4e88381050611f442e417d850611f43de415b90fe1e2c23e87c6825b00b404581f305fe0aec47c854313a20e04141847d0f7e03262bf87d681170bfc016829501161bea061c6010dca274c53c408b85fe00b414a888905fe00b414a82610d2a211c3f9869f0bde1a4c32583370576056c37582c5025a1bc428786e301861bd406484b108fa24fc268854313fa15041cc81890c021bdc1b3808b03d10326064854510a61804085817c81870b140618441113505f6231848d109a1bb437b83a30966283a0adc2ff052a098434e86270d2a211c3f9869f0bde1a4c3258503066e0aec0ad82d10dc610e400f817d043a0ba41b3854514ba18020bec4c312261bd44fc80c30dee023449f415b89860ec415d86f107ce0e9449f80c30dea171423180c90a8104b61d288db127e03261c48a768187206425386ec81770f2c1fe844f0b610286298855b116e0612046c399139501e64e487f70a5a15aa01dc573141900de20f868e805b01e401686fd0fba07bc3988037144a288c3ee80bb0f6a143c168818f0a060cdc00882e3098600ec10187f703661fa4165838b018619e42a9855501460d1c0df803d0a2e1f2c34f810b0c1a17bc107808d026900de03c8717005b15cc50686fb03ca1cfc0f7872f0e2a03241908305031e004428e85770f7e1afc3b387910a0e0b8c01b82030fee1fa4027833105960e641d185530aaa05f41418447038e1f24239810b02b603940f1824d005a14e41b4837105f620d42e7813902b217c42fd81b9037a068c050402d864211cc085815b01ca0b440c786ab0d4e00b4332813b027228ec49588a50bbe047c09641e385c60d1c3bd83c1003e)) (q (ReplayFast.packedGroup 6 0x140c19b80e90022151442980a30aae114c0f8878f069a118c3fb804f04021cf43d8850f05a21e3435e87650a060cdc016807701d20044396849b07b21c4c0c7820f0c0a181c2f987f3035220a441f82890286025431685170106088c094861302820562051c50f0746245443f80a2825726ac465878e824b009c028803300a61ec42878503066e00b4074801110320d7c051c72d0e26276c0c781ec814301343fb84bd0ab1023602987b105fe0aec01680770f9e0234050854106ce0abc211871281430bfc15d89790a1e0b4417f82bb0a060cdc03b80e900220e641d188e30f1e24540ad8083088e114c39687e30ab20abc28b87f706d60dcc34f804f12661834185408d8f9e143c3c68503066e00b403b80e9002220641c4835f0f8e1f14429872d078a145c23181e90d261a7c34a866d0c1a14f4423820f028602540b682fa80a70bfc15d802d01d202ac1d2886b0aae08141008053097202343c7837b101d023617f82bb10d6080439e87f7074a004440c838906be0b043e383b90e5a0d0c3bc8a470e25014e17f82bb10d6080c1d28557060a140c19b802d0f9e12fc28684530a8615041b380530cb2145a029c78d01d2004434f860d04aa083c0c581f10e5900ce17f80510576078c01988510966080c100855707460a0c23e82610a8615041da84d102be051a019c02d0156014417f82bb0066078c0138503066e01dc074801105c61ebc125816f05960824141837b094e0e8c42983b91022155c264834700b609bc10c818509fa0b3c17786490fe6183429e8695041e025428b812b0e221054387403383c60e9449f828310d60804102803280a300b40138573066e01dc07480110fb2028c27b85190a5e14b41e7892900a21ed4168850f00a61f4c259808d05861cc405085530e2e063c10786050c0e1fcc0d4831f0c5a0d9c3be89fb11810286259850f0ae6140c19b80e9002215741cc8717031e083c30186070c9620a44c1851704761044206408d8fee15741cc83a711c623cc02640538ae61ed415f87690f2a1b0403b82e300a61f2c453877d068e161c2108693055e0d9c325808d0771014e28782d10a060cdc03b80e900220f1420a85170d261a7c34a866d0c1a14f427a8947041e050c04a858500a605b4041823280a315cc297852d12520cdc0748011074a0144259855d0e2e1fdc1618731031e083c30381a9028618b403f88c90ef901462b9852f0a5a24a41e78503066e1f4c286812500a2118c2c7829d0f96236c20a877d0a2e1fac2e240518ae61f4c18287690f2a1b04050836700a104961d287f70ada157425b8144814700b401385730fb2140c19b807701d200440b487b50a1e05bc16581bf0146230429a877d0f9610b441e831c814700b401385730fb205a43da816f00ee1f4c12581b30146052c15740a380ee0cdc2b987b50596004407485030a1e06fc09281c705a20d9c1b5837302d6155405184d3041e104445f860682d70b2c3da850f0a060cdc171855704a60ee4264805b068e09bc10c88410fe61a540b540a3809e143c3b487950d820e8c051892912d6020c22389c30e61071e231848909221f2c39881e90e2d049616585730f6a143c3ca86c10a060cdc03b80e9002219dc26884110942145c15786930d3e0dac1b9866d0c1a14f41078143012a02041e581250e2d06fe0c4820f0e2e181c0df88be836700b42b987d902d21ed428782d1066e01dc074854682df1fdc2b54169805a15cc3ca8503066e01dc07480ab00220c141d2886b04e227fc4f7893f040a0804250874102d224a42a7836702de1a7c34a860d0fe6083c03cc2ed09e6172c03c416f82de1f4a03cc0e9002201e20b7c50d0a0605ae28b814b88461c5a050c50d066e01dc074801102d60284274814b0b9505ae2868503066e01dc074801109e213cc176814b8c7e1924336860d04aa083c0b68189082219da050c33700ee03a4008814b0142083c30288590fe624ea0b4c5730fa61434281833700ee05a4231829d0912236c3e5877d078a105410e83e1109611620b4c2850ae61f4c286804f060a1da43ca86c1066e01dc074801100a20d9c0b4814b09d2148429185cb0c5e18fc324861b0cda183429e8255041e02540b5823e82d315cc3b487950d82140c19b807701d20044289414b809e140c19b807701d2004405083e7041d0286281833701d200440c486770822145c03cc69302961a7a028c2cb0fa60e94281833700ee236c408877d0492015c2c382a30d3e1a5410c853d0fe6050c177807f059e0c62013c02d00ee02ac17f87d7004e0aec02883a3111a0282028c02d01560bfc15d80510f66078c03b80e900220b8c4438a7100f2150425882cb06ce13440c4820f0c0a1fcc0e38137945e22ea050c05104961f443d982e306f6129c1d189ab10a6094c51787c90aae1fdc231848f0992132c02d872f07720d1c1378219107e19143fe8a670e2901460f18051074a21ac49f820514e200ce1bd854e804f1f5c3b387910d7e00b403b80e900221f742838375004e1ecc16883211176160c31f8649010617ec306853d0bae083c04a80b300a600cc28c85310a761cfc0ab828f100600bc0d085a7037205a42d64033802200b407487dd06ea01dc28387d7004e1ecc45d86490c1a083c0c4832105a200cc259855904021fdc39f82cb0a3a1344231853a8067) (q (ReplayFast.packedGroup 6 0xdec4e3405180460bfc3ef403786b60eba019c0fd02660464402402f80ee141c4d4402d8e3e126450a4023805e15ec17f802d004600bc51282bb0a0606d442e80370c0a181c2be88470352165401988510966266c10187f70e1a18b43b982b1087e0b240c4819b099a1ca423184870f7219f408588fa806f00b401181b5005e217417f8a25057601dc07480ab00220b8c10781890afa1d843c3803310a212cc10187f70aae0ac40278399006e1dcc51588530f72123c246817d043a10b43948a190b12062c3d6810905a2143c40288e28067140c01986070afa20a43dd850d0a2e108c3864033805a2894281807701d20044107857d0f0e1eec286803308c6123c24387290f7207a40c584150a2e1a7c34a853d0bae211c0a18095109a054c0aa80c1015900ce286878703120bfc0168a250576140c05580f900ee03a42a08367006608043fb873b00a21a543f9831f00f1014628685030b0e145c3b98411136500ce1b3850305c600cc46b87ad072a0abc14988fe806f15541a988d3072900ce2ac855b11ae12dc1d58395009a0a4c14f84d500ca104400c859d0a2d00be01187bf0afe0bfc0168023017e0aec3df836f0ece1e4435f81b500ee03a400882e30fae00bc428899b040608043fb873f009e00cc0c4819b041e1cbc30186050c0e17ec42c87f303521ce44a785cb05d6050c035821907d6216c09b403385621dec51587c911321c52017c7d705fe00b401180bf05761efc1b787670f221afc0da807701d20044171802f0f6600cc10786030c0a181c2fd88590fe606a439c80b31176172c175814300d60a3426f8a2f00fe121c38d8543040207c439f872f013a167c0dc403380461f5c05f8033091e0582019c2ff004602fc15d8036805f1f5c17f802d004602fc15d87bf06de1d9c3c886bf036a01dc0748011060a27bc0278033041e180c30286070bf621643f981a90e7202cc2e582eb0286025c060806b051a02142dd85a9005e0fac39f8201136900ce17f8023017e0aec3eb80510aae00cc26584c915061c52019c2ff005a008c05f82bb0ab6080439f8557094224fc0c480ab006627bc02787d10f7e0dbc3b387910d7e03e40da807701d20b8c2a1808d13920d3416f80a100fe050c22e892d0b86054404c83c310b21fcc05985cb05d60a340f8805281430c5418c82650696098c26a408d8312013c1b787670f221afc03b80e9050a0a4c14f8065003202542e1815110b21fcc39c80b3129e172c04e809b03e20f2c029c72f0316055c0a784511069014617f8023017e0aec3eb83a9110e00de2a181f102c100ce2a28853110e0b7c1d483650ab6070c22640278aee1f72011c0270af60bfc0138033057600dc011831b066a0c84127877b0f661fdc12282c7074a22441dc85570712282a011c03705fe00b40138033057601dc07480ab00220b8c029802307120dec4e482e112f9008e008802d01d2009c01982ff057600dc261854510a6008c2ab84b900a206641078607035207c424d871507a218b43bd843d115d0146013803310320232011c02d004e00cc42982ff0576004405580e900ee00dc02987b307f21d9c3c882e307320e8c1d38823014228bc3e4804f011a272422383d5090a0144397836b06e60654307820f0c32168c30186050c0e192c3f9884703520c7404a82410046135c4c1408d8f920b8c517802d004e00cc429846305fe0aec00880ab01d201dc01b80530f661e4435f828506be1cbc0ca820f0c0a181c3f98847035222ec0a1836b0102085c46f871480a70e942ab84b913ee0e942ab84b910d61fdc100820500a6203c4e4405390a6118c1d2881906be0b043e4872f077206541a1820f0ef61814214821d13b100de3b387910d7e0bfc016802700660aec261807701d200443e8803706360cd4190824f0ef61ecc10182010fee0b1c1d2873f009e155c1dc84a1097e114c1b384470a86066410786050c1221644a784030166026c04e81f10e5e00ac41a87ef0272046c0ba40378ece1e4435f802d004e00cc03b80e90022014c3d9808d04021fdc39f804f006e0d9c1c4837b1392111c0cc820f0c0618142fd88590fe6253c20180b31176172c175809b013a137c14687ef037204fc41a4037811a080c02987af0f661f4417f802700660aec261885308c600dc05188e70aad028e23187f7009e0b443b387910d7e0bfc15d83b1005a01dc074801105c60e641d188e3104627240418a2f0f92111c2428455082610743978051032a0dac1b9820f106a183c30484a30c7218cc4ad4037811a1fdc027820300a61ecc16887af0fa21d9c35f82ff005a009c01982bb098601dc074801105c609fc40c835f097e28bc3e4872f0aae10740ca8399041e238c30286070102211c0d48037056602540848a56811b014c3d982d10f5e0bfc016802700660aec03b80e90ab2156c1cc88e300fe020c04684bb0d19023617f82bb0ab2130c25f81670305014e17f802d004e00cc15d84c300ee03a400882e3074a21ac2ab8203097e0a04229845b10f615041b3819903e2083c0288605145e044c3f9890480a31cbc0ca820f08be13f2019c57b0aea1f72013c02d00ee0bfc01383370a06014415d803300a61ec4287808d024a028c1b3837b055e1e3c20884b90d02155c11d839912e1028e019802700a20234092812b00a61ec417f82bb005a) (ReplayFast.packedGroup 6 0x6fa147c7c10a4a29241bf84b1136e0d0416d81cf09fa20cc03e8990851b0024144c6d500221e7a142c1750aad09c6524800a84df156403187f684d3020404842678c9619b44a04265864e08aa131c503066e145a054c1e7015104162e5853881f3041407c426187f220aa095c12b01f104de1fc813681af035c07c425593ce03e2129c3f904c9093e13080f884971a4407c424987f2228a122c88301f109061fc8776847f0bcc07c4235945603e20ffc1ff01f1088e4be80f884130fe43d741ed87f2284a0f5c9f501f1078e4fe80f883a721d407c417b87f205ea0e7c91d01f1071e4ce80f883870fc407c41c190a203e20dfc8fb01f1048609080f8836b091407c41b3896a03e20d1c40501f1067625c80f8833312bc07c419587f2110a0c9c43d01f1062e21f80f8830b0fe425f4183881e03e20c0c40b01f105fe20480f882eb12cc07c416f880e03e20b6c3f907ad05ae1ea80f882d30f4407c416787f2092a0b2c3f90491058621d80f882bf11ec2664105896604120aac3690cb5043e08783d31441054e2f184ac829f140405a4099813206ea07cc75501f21e8c00886d881f31d543e880f90ae61f4a07cc7d101f205540a987bb0eaa0e14292854102c2053c23e815e829f053c1414161891a057e2bd87ce829f14940a740f982aa054c3dd815f070a149440c80230a82120407c828282bf1f4c3aa85730fa105563e887550ad21f520a9c7550afa1f420a7c2dd1015052e1868309010218720a1c8470d4e224a0a0c5710eb503ee216875880a703ec029852713bd04fe2968956826f1d3c38087590d961d543a98133865607a2096c47502ba0a341f2412b8966210a094c48514b504962128a7482371ba423e8a58806f034401b40f981f225bc4d541058a5e223a07cc3a3141d01b60d1806c81af19c446580c3838205fc0a340bf8676145a05ac33d119902b62b0875a815314ac2a24095832621a201ac7530e3a042c3804009817e01ec06180a9001213e4297852d060208d44e4400d91520f92004c0b5018602a43ac87dd0dba1c5405f807b0f92002418084fb05b62634397818f0aee1efc333877b048e007c34485e7108e28ec3e8803b096615640d6840e8013030c05487590fba02b4004816f0075002604a80ad0432030c05487dd0f9214143ac86dd0e2a02fc03d8047006a1cbc0c7810b08e600340f280090172028417e84fd068a0f0c3bd83e9003e19ac2f78688806b07bc01a40ad818602a40564095818602a43ee875901ae02542df40d7818602a43ee8759016615dc3df80f50fd21fdc4af81b0818702fc29288f8815302a405ac0bf00f620b454480bf00f613ec27c82db05ba1fb411c81130606030c33380f9016a1fdc01880d6818708e41f98349018609a4141829b001d03e627d823902260fcc05f807b0fda0b7427c8a890cce02d406b8031053605bc14188cb0889035e05c800f01ea009205ac0a1016a011c012800e81532634054871d016f15cc39840a981520254519807b01ae15cc3e587170dbe1ed421780b7031e143c19585170d3e1a542f7884714be1df4333821907ca20cc231846f0fa627f43ec40d794661d6c3a987010d9611cc217810b0e9e143c06b832b0a2e199c527869481af1d3c287810b085e11cc3a3801f067a07a42b787550eae12cc12385170d3e1a542f788470262255408a83c3081d0316288875b0e3a075c39a40c387ea114c4db40bf870e0e440568387072202a205bc10b0e2d02ce0668088815b02fc3ac40a9944a1d6c2b88750801b00342db40a38a5e0d92050c2dd0151025e287823d0842100204ac2db067e20c2046c213042a0c3a045c5730f51021616e828280f32704500406584722a12029c3db1401008e29289248023008c00882ff00a61d0c0e987e105760f72029c02305fe019437f80530f8600440ed873303be21943f08a69113d014e17f80230022019437f81df0fc2076c3998865039a014c0f5406585fe008c03285e905fe008c03c82950fc101e62b9806585fe1f7c011c01100f2021434582ff00ca0aec01181cd108a00444b181d111110216011857b05fe019400881cd139e0aec011857d010901e617f807900c9021647c8a2d0a8501960118011039a01942988511010a1d040e886fd0a5e14b4494857b0fb212440b2819b040a28941a880d6810b00440328531039a1444493808a80cb0044032808501161d040e886fc8117077c0e986e6810b00440328023039a021437e81db0e6215ec3ec8a25040221ac2ac84b310dd01960118011039a01942888085144a288c0b7804701ea067416580b7117a24a41d18814810b15cc011406580ca2894011406580220734493801105c6073410086570302157c1d280c48047021403282ff00460aec00881cd0e7e1a2c0e781d1108a030c09686f2810b0bfc0118079857600440e6808a80cb008c17f82bb002207342a2838113ba150c4e980650e7e073c50b857f00d72454359847d0e59019601182ff05760412028c2df07520c52011c7dd1496004617f802300ca1f8415d80510a060cdc00887190afa15ec3e187db052a01e437f81f101d201dc399818f041e181430387f3035220a4316877f010a1f3421785170a1e165c03587b6810b249424387f1088218c203cc1e30a8618f42a2406b887e252a032c57300a1014e2a28a81090a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4174859106d60dcc16642e78a121fcc42382e905d60b4c16a82e702120e921e7c7f3108e254a1e5c423085e08d43e643c185f615021ddc55905961fda118c42104ca08f411843b9896224fc1a58562876703d402643a78f4e022c1ea41c1870223e2045c7a70e9a05e40e08487011507063a681c10f5605e43d385730f52008c1ee87a70e9a022c1d3874d02f21e9c1d981c10f56150c2be83790f06030e1e984b108c2030c2ac43b383821eac29283cf0f510a461f7829109990ec61a2828482f31e9c1e58178853f04541e1818282f305e436841c185fe1d320bcc7090e9a1e843d387a902f20f5c26183a70e4a15f41d987ab01fe070414283b103ee0d140f981e707761bbc39b829f01d2291c3b741798f4e1d342be83a70e4a1c243a6818f0da21e9c3d0810b07ce1dbc20a83c50a1a14041eb82c507821eac0bc879d02ce0cac0f4851708c611cc1f487a910a60c141bc831d077105e6162834306620e1449f85730f520de418e8782827f05e409f43e98d3e1a542f7884712ba04d21f3c7a70a1a1e8428083a70e4a1d3438486d1003e02d42f58a5c87bb15f418e43db863a15021ebc3d50f4d027630a86828137026c04e83a487ab1e942bd874c853f05d40c5829f04de14bc2968782840f06cc0ba8206874f0e9c3d3431386620c4a1e8c1f1105d0e9e1d383cb0f5109c618d8270874f07c41d3854301fe152429385290f06159c18e43a7879e1ea40f8848f093212143d287830a5215141bc85790f4d0cbe28083a707c509c61978270879f1e9c1e5c5730e99098613084fc878315a43d343bf81fe201a1dec23712490eee2468a4c87631e942a1854513a211f41d843b9927e1e0a1dbc3310ab50ed618e8282876715a43a643b186f21e0a0ccc1990f550eb6089887887570b741b487e4874f0f0c27e419980221d720afc19902bd00fe2c08968800300fc0004033807e00ca1cec03f07390e9601f87ee874700fc31b43a1807e24aa10bc03f042d038e01f80e286c700fc4d142d7807e0b5a1b0c03f10090d7601f846485eb00fc236427b807e09ea172c03f0c1d0b3601f8634859300fc2c94233807e08ca022c03f00890aae01f858c85530afc1c142a788661c0a11bc1130bda13dc249823707e909e603b82e504c509de1b0836309f909d636480110e3909c6198838483870b341c2403f807e1e42091c35d024500fe01f87950ae61d220d2c2dd06d2002a07cc3690505033615f8323070901861c38061070900fe3c887490552070c0d2878d007e0bd417f879900870cc449f403f8e920aa40e1803f06620a9a020c27105e611f42a0403f855206943c682c9038603e41c3838500c20b140b28317019a00fc43380f6807f0aa40d2878d05920e14162876d01f214343a4827904ee09d40218041007e1e0419982ab0d760bfc4b042c98e920aa40e1833f05910bd615482e1863a0e82159c2db05f60cfc00542a985ea1e42153c5690f310a9617d838504af132c2ab41c38f2203e43c2851505520a9c0e182a505661a4c12b84db09ba0b82159c51505520a9c15942a586561b3a12bc0f90a2a145a0e1c0f908461c120d2c57b0e9103e6367870501f21db43c881a504f200fc021804104ea09dc12b874903e21c842bd82a50f1a042c0e186ba834b069412b42a5867a0a9c1528439003e063c351825a84af095c3c842f98afa0cfa12bc2f90f32149407c876d054e0a944e885430a8a118c1b383a50f020ccc28183a30f1210b410e825711da1884277898a87470be43cc85250a8608d4240878d0af20e8a1d2c2fb06fe15e4141847d0f190be63a480f90ad20be207cc74901f21e421d1c54513a20e861bc8282873f0cc42ab40bb85f61512000c00101750e76282839c858f14541634395802a17720a1c505028509c60f18270857b14543c942658a2a099201ec2bd00790bce0f182f2871b0bec4f4434987620d221c5c3b1075903b61df80ec87130ef40764387877603b21c2c3b901d90e0e1e080ec81e703cc076437d874203b21bdc37d01d90de61bd80ec86d30de4076433f867e03b21a1c34301d90d7e1db80ec85970b2c07642c5858a03b21a8c3b501d90d2e1d380ec868b0e8c0764331874a03b215fc2bf01d90c8e1c180ec863f0e2c076431d871203b2185c38701d903d607a80ec86130e340764305876603b217dc38501d9078e1a280ec81f30bd407685690af61e643c681e301f2294a17bc19911290bd62be874885e713e4293827085930b2436742ef88720cf400f825b0bf2145a155c2ab054e0a941e28417043a2602159c64b0cda0c2427782b285c30acc3288308859300443c042c7858222cc132422b867a08aa160c3270f250ace15382ab07f50a7e15e81ea81db1efc0768537053d0ac635387f303c20dd4082429f944a1d4214bc5e7108e28ea14ac16909f90a4e08982f481db03b43df428990a613242ab417d90fa217a076c751051201f43e080ed0ec61ca2076c0ed051205f43dc857b0f8214943de84870046292408982f70cb9070e24381c2851f140c41c851682fb05f436a428d9492214a0bec0ed051a1bcc0ed87c10a4a1c340c7801111ca1e7c2bd885d051e083c0fb81c10ab2156c2588a4910a6118c24681e902fa0ea4191428f8e1a042c21785010f82181430388470b2a297c3b9828f10a6118c53381750316) (ReplayFast.packedGroup 6 0x2ec3a187cd08c6123423e81cd0eba042c4e3834d05ba105c335832e882f063c30685f7041e207c209c15d02b207ec0fc8233005604f4172440d833210343f0840f81fe0ba405d440d8bb21d72205c7df0052102633187e0880f1b7c00887a887a310944bb43bf8d9a00443b743bb868a1c1a0d2c3c1034a294a1dcc493076f0c7442943b586f223c21cec42f043a0ccc1ce428985d201f410dc10d03550536041821b074504a6174869905c2149c144854280d704a403540b5829a02d217cc14d05f10dfe2b1806a8223044403540c5829a031201ac14d006901e603c806a869325ac035434191a201aa148c14d1221066e0cd806a851312140354271890601aa132c14d093d095e0a6849a807300e4035419f829a067a0a4c14d0291051e0a6814684ab125c03541f5829a07d2126c47f00d507c6248806a83df123c035410d821a01aa0c9c1ef00d506460b48192830f061c36d401b803606420c3c7a500221d5a0c2c187030907b6132806a825307c41e8854506f204a20f5c2c5088213520d7c4870781038e00882ed00ee242206bc2fb05b60102061c6dd0d9615f4028408d868a0a0a028c6dd00a20d2436d405586fa0e1a028c0210dc2008e17f86ca8043008c01082e108fa12c444d84cf00c60d4409f804d040a1572010c5250a8a1b74429848d08fa0a0c1a280510d960e1429280550ab61b340f180210da10146246847d05060d1429282568047008c028808588fa214a028c52500460a2401183450506123442940238dba008c02a86cc80470b840218411031611040f681670dba1b5c1e282fb0da2140c17084b108fa0b1426881890d8e14942a58023011a24fc035830502160fa2011c6d10a061b8402886cd058a008c208851711b209c402182e080a3140c19988dd0d8d008e37082c503d6140c292889b09aa008c46c8517082a1b5c170896080470cc41db834306fd008617f86e1035a06bc3fb86dd0d8e021401085730dbd008621182ff0dc21fdc02781f7080e140c17181cd0d6a07cc0f886c500d615f40c7857b0db60b2c01180550dae042c010851706362364028827100860ed2010c69f0c1a17bc107812f026a046401085a501c502162b986df0afa0bfc37085250af61b6c1a082850596095406b834502d61b34141848d03d5015606b83b90dbe1494365857d00461b5c02a821d0da20f0423e848d010a0c4a02ac3b90dbe1b2c2be80230dae149406b80c3091e11f4246806b050601541a2837903821b4c2ad80a905be113405140c387a2214c0358379063a015414180430da5008e292854b0046121c1df8379063a150c061828283a7122414840d781ae0ee436f40d7849a101c29282850d960eec32f81d30dae140421686c70a2e1a5442384090afa150c42983d1068a035c1da440988c6123c23e848d00d60a0c085835b065d0eee29283ba880f0d2436d83b90dbe1b2c28586e10a4a143428786d3077715f41a042c3858601aa1a0c331050907f61a081fc877315cc36541938226064c44b43498af61b2a19cc7e700d50cd6450806a821f043c03542e983e201aa16cc48b00d509ae1a0826b0b010af614e8282852f1b4c008879c84cb08dc41d425f85f625fc198881b04be0e1210ac431066a08743f98847042908fe00f8431066a08744a8825d0c421fcc423823e842b08fc174408d89620eec04640b7852e2972046c47f07710156193850d0a020d2428080b700aa192c04640b78a0219b4046c69304c90156084810b047a0c9c1e2850d085a0ce41fd8173011a01543108847089215ec2b484a90bc602da046c339085a0f14084810b047a14341fd8173002e0c9c05b82d90bc208540468045018e0af2202c5010691100e2f683c087ff14ac1f9c1e701750e5619f881a85b3143411e83fb02e6005c05b83950bc20b64022830f018e0b02173c47508d21fcc280842d043a24bc173426f82ea09ba1d9c0f307650fbe27d8113104906fe2f78847037d0fb629389be87d70b6c19f82fc8757078c1d5437f909203b21a4c415132e20ca17cc16907e60fd40b0849c85ab0e641634275859e0e6415e423f89de0b5451c839c844710e4485411d846e0a5205bc3fb080205cc08e40b5811226bc025869680d71c7439780b70e3a1cbc035852507d501ae13a8725016a0b7438e872f0af601ac1ff822310a61cca05ac71d04ea1c941bf872f016a0faa111c5690e5d02d638f84030e5e13f41e182f907da088c14a807d047e1cac1808501085a08643648349016a1a541e0884711d10fb6397857d062713f417d83c100fa09241f6830085f30be40b283ef067e0c4a17cc2f90e5d100e397850d0a1e1c9c16d82f985f2088a1fcc1e313110dfe13a87250e3a0dfc1fc872f0afa078a1fcc72f00fa08bc1fc830287ff1cbc1fcc57d05f50fc60f1800a87df15f4397437f8e3a02dc397422380160e3c1bf82230e45035e29f80d687d715a439940d381a60d9201fc33f007d0f9e13b836484ab09540ba818b048e060a0dec4f109d206ea0dbc1b709da06f21c5c35307150f8619f82db06250aee17f82ba87bf1fdc2ad43dd87120e1c162834687af0ebc1c443d583c60b141c1427d84fa0afc1c480dd075d0dce16284cc859b079c39a402981fe0b3423e8028859b0b3407f88f8859b0e044f14075866610b410e850907c20f7c4a184ef0792)) (q (ReplayFast.packedGroup 6 0x21c052402180a2000429483790a82118c0e081070a8a05e40108029000a142c1de834d006e0a441d382ff059a1d3c28f804107320f7406f82d10d6e01dc19b8501034a00d42178263051e267c349869f03de14f40d782848083014401b800106f20ef40108029074e0bfc00285290a8a0b343a7804107ba037c168851f0d6e07040838077066e0a44280854108c605e4285834d11c602040d28035085e1624131821f0d26085c4cf87fe80830084000852906f20ef4014800502f215042318051006e0a441d382ff06b600a428581a5006a10bc1318007800e1a5201bc00106f214a42a0846302f200841de82dd07e200a400280370ad21d4a01bc029000a15a401480050a02197c16e850b0a521d1c07d8035132e0cba003c847065d0006000800714a600dc17d854900be05e40f9819f009603da003c0010042294c01b82fb08060afc1c18389067e0ebc0258047033e0cd2000c001004200a4529803708060afc26a800505f6134401181a30a920f04295827f000e069402080df0092142c0d8807f034e0fac32f85690ea61d1c280801f11ba05c40494049819e081a020c02114a600dc17d800108060afc26a84d103460e0c1c4833f04fa0ebc06d81b0806f00840148007052200dc14182e1074e0bfc028854903e6041c0bc8007004200a4002833700ee01043a380fb043a00d42c4404182f20afc00080210316133426a81b300820d0c0cf804700be0f5a020c2bf03860aa201bc5270a8200840148007074e0bfc1488309020e0d9c0108029000a000413a8747066603ec35b87450a02142c0bc80370d2a145a01bc3330fe6211c03a4007846a00060008487046e150c0108029077a0b841e982fb06ce001428583a7034a140c2118023066e098c34a87f309fa0b3c0714001804205ec162800105f60f540f18041070a035c01b400182f2008401480050a1614dc2618291074e0bfc3a286b71246001c17085490a820b344848519034a00d402884150a020cdc131806b0d261a5423487f300920002003c02100520e9c17f86b70e8a0a4400284150a0205e428585370986111c2938543059a242428f8051066e001c13180010d261a543f9804884ff0bcc1e0417b804209fc141848d057e06540bd427f84fe11f420183a7004200a4148800505fe1d1c380828d02f10a4617f875284f70afc141400184c61a541e281e90002251c13d428d82162752142c21d043e0d7213ac2c503160bda127c3c708d20f8a024c077069d008602483b70041028e38080110e11021620a806a80931234010c04900421494141834506f201841ef406b8a1a14044cc4049804201241a285e500920c1442940498a4a012416583de809314942ad80210fee0124127813f07120ecc1008525050a0214010813f008e130c035885308c6248c09b82df014a028a127c24f00220142127c021049e0a341d3424f8a4a0a14010848d050614941d382dd062504fe1bc831d11e102160108525124a0ee41da40218a4a12c4010855680870efc3a340218a4a11f41e084b100860d2c148889b09a2104409f804d00ba02141828309020e0a5c12784610412059c1e9819504da08641d3827500420b44190801100ee0a3c3ac4297869612c423e829109a204fc1bf8843028d0a4623e835110a509d61718525073e09be14b874e84cf063c1488756800b00143ac407b80f6041a12fc871020d0696003871482a708f413340078e020b4c384857d011a09bc0a982d30e1215f4046800704de0bec1de870f0a0206943818569005203fc1e6831307820a9438582cf05a9069617981a4800f09bc2be82d30e120cfc385850f03c61c0c04682fb04be0ef438780070a02145c349864b02a60f1411885690052128407f831304ea155a0a9c569005203fc1e0828508fa054a12fc25f06761b1a12fc25f0e160cac363425f85a61c2418d85730e2e1b1c19e870304be0ada169c70100221b1a15dc7150ae61c0203ac2e700e90ade2b4802884df15ec3894007800e02362b98716800f109c389842d082a1044003408b876200a2003c7010e06023427c8527057614a40458707045e12341c78006811b1c0438182ff056e00a4162826f050a0bdc246808c856f1c540f6c57d0e01054e24683ba80ab0de402a411f8616041a014c7df0dc200a42cd87da812b11bc085869f0d2a17bc4238095128a230c4878153023d041e37481070dfe15a437d41078dd21bec2be86fb05a61bd42808107078a143437481ed0dde15cc2bd86fd0df20e342928853079a0adc3788345054a078c37582310942155a1e6c3e1067e097c0b242b790a611f415b42d385a61ba21e5c07d07d50b4e0f686fb0ae615f42bd85690dfa1be41c68960820f1ba416986f90df607b437785730dfa15f42b480ff07821bfc246847d020e0a12169c57b0df50a2e15f837e84f711d41d241ef8a4219520f6c6e900221b1208bc18d0e95041e1a286ec80031a5442387f30d2619b434d84f51206243c0d08117020e0b4c2c5828b079a000423c827b0cfd05e60f782e90a8607b41e581790576149c07f83350eb2159c17043cb83de0ba42a185270a52281419a4269821611cc0f08142833301c413440298fbe10240cc80290dfe03a43ae41af810201c404741998fbe22c43ef8409081a102c37f81990fbe1c643b586c301fe0fcc1e581af0782) (q (ReplayFast.packedGroup 6 0x2f605e875281c7078c03e8302817b038c3e44039807202f20bbc1f704f1050e00285610eb628d40004133835e0e92098c17504fd04260bf8261048d041600f814f0bd61a2206dc17504f103160e58047014d030603d8193043502361e2816707d1019e0f1811f1311003601a8001001a017617f875a806b07842b0800c804700441d3400d80460a74006812f04c1003603384a5057a023412681e10002118c16c800d026607842318573026d003600182c509a6062422a845703c200040c0827f022a05dc1828275009a01741398219001a10bc18e87ca801b09342318001006a1f2c085800c806b093422b81e10002118c1b3803505aa031201ac5730ea600d40a180da811b0af412681e1000212940018463031604dc04685730265027e10182788007000c0ec84a480cf0d4c1ab827e8007000c098800106ce118c0f0831f0581000e0f08003085a1dd43814003800204c414e832105020e5c126844703c228cc18a8105025e008c13087710a1e145c34a86a70d3a1a4c1b3876f03920abc23182c1000620740a140038c96087c130877105a21ae43af810904fe0e641868067074a000c28d854d0b9e14e406081d7013d0c8614e812f00460a0c1a9827e820b04143b74315800207840988a33062a0ccc1d3431583c2118c1b381f30a2e1a5418a821d074d0c562318367079e0e9a0f9c4e309ca0e9c10e81f2858328cc3be87cb0f5210b4199821d079e1a5428b84e309ca07ca0e4c50f05a220dc28b413183c20004519829d08c60da416c877503921df449483490f96115c229810b04c21ed4287832703d2145c16086930d3e1a5413f81150c9617bc4238399026223ac1f28251109d07260e4831500020a74132845308ae078413f80d50ae61d3a18ac0010392047c0f082d90eea28cc1b3850f063e09a434a8573062a145a18fc1e1063b15cc3a94315864e1d1a0e4c369053a072216cc2d90e010c4e000871685b3000416c8716862303541ca42d98ae60782130c0d504fd078614e81e11392115c229800505aa00043ee81e1143a1d640ee800514361f24282829d1392114c22b846306ce1cfc28e85390d5e183438a818f04f207dc10786dd061603a408f83a683c300140ecc35706a6008c13f41338dbe1f2c09987b4839309341414105815a1e5c36e40ad92620ccc366402388a60a741b3800105060d5c1ac835506d20a3c1d3830b004605d401b85730d9601dc05681cd03c2076416c873504c20722056c3a70d960cdc01b850d08c602b434a826308461c02056c7f30d4e0412011c023002202b2185c6dd00221d62045c12f01160a0a139c2c5031609ca097c22b042a0a0a06dc5e7025d034e06d80d286131d5c000875a85ef15bc3ac42f385b60cfc06a831485cf1d642b785610eae05d4170c18b06e5096611e832904b10616093818485ab035c13c42d3840e035c01442b389420e6413f4285850a0aca160c16b033a09fc0c180d5048d0ade1cc827c830b09fc0c2827c856701d447842b1873203544e5874e854b0a4447841f581ea0a3c1c441ef849a0dfa083c1e306be134408384d4832b12840ba83c503dd041e0ca8174815702ac0fa40f7815603da05cc0b9020d064e0c9810681e703cc08340f581ea041a14bc309020d0a4618f8106851f0dec08340398072041a018c031020d0a361c88106850b0e4c08340298abe00a213fc557005109f62ad802884f3156401442778aba00a213ac34b005106760ce802884d712ec0144203840600a2102c205005109061d48028847f12dc0144235896200a20bac175005108c62aa8028845714bc01442158a5a00a2103c5310051052e188814a8403142411f41fb8a0a08520f9c50912d90416283810482a714540a941ef8a2a08c20f2c5070561070e21c82788133074404c41c18a2a0f420d9c50914d9069e19e85d28347143c16041a18a1a08aa0afc16102bd0556283815482e3149c0b840a987a602a2040c3d90101021e3ba808680ab0cf402a417b8cf6166407c4171890229020b7c001030d056e1d98106813307ec04c412b831a07e41074127868a00a2071c5730af615f43e580010f8d02be04d80ae801b003409740a588220eb405284fb02d20f4c03e8241009608b418089df0fba15dc3ac40a58fae038c052410183ca041a07dc1f3020d038e20f819081af0804014404b8756078c1168441110a0a0c03284fb009503561988028816f042c1e4813b0342243c080812702b100263ac81dd08e600140148011003e1e9c05b8a5d0012179c08385f3103e00ec06a812b0e7d03563ac81dd08e6063c00280290d7e1d9c008801f0f4e297400485e70b2a041c2f981430c0e03a41b68413041d008601487d700422872067c7d7008e00a4165837f09aa06540ba40bd817a041a065c26b12d102a61388110814b1dec21b87d6810f1dec21887c88103056c2c787d880eb0e04083406b85ba14a427e405f80021df202ac33b126201ac02a83690506197c16d805f00520f84296816502d613f202fc05f0ac21df2035c65f12620c6c4c2405f9262197c19d82b280ab0cec32f831b12620b6c005c3230015012e191882680930da4020c323050500de203875a804314bc1d8400180020de429481c1015200841be82df06ca09dc01b80410196021c06a805503620d0c0b2816e808302a405240378632) (ReplayFast.packedGroup 6 0x9d4083832305520b0c07b4009803601440ef80d1017a15d436e80e90042042c0c787d701a600d420c83c51476059c00486610cd61dec336860d0bde078c162820f026a07dc00c826d044e04bc13c84a1011100d6068801b00a215d43eb81df00421b7429b8175039602ac03e80870356078c17080351479008600d80510dba03a435f80d1017a1f5c06987b300420f1406784a1046a010420c877b00ae07040c681970cea19cc29e862701f101060f182c50082033207cc01f065208f412c8093029a096a067c125019d015e3eb80d30f661b74074805703ee0814101820f009a180c165866d024a128411a823103821dec0f180cd819a03e41c241258406081402682cb034e049c0c440578fae034c3d986dd01d2033c2508235011219d429e85ef01661dec0f18041019a09f411582828083049c02080568167007c19488f50249022610487b30fae07041fe877b022a078c16281b1011202cc13a80ec819f09e413b822b042a09d450e828b0505008606887d7004205d4170807d026e0814101819b019e013209bc0d104f209dc10a810702f504a622784a881eb12840e540d980021f5a068c051074e004436e80bb8ae601ca046c019011a02ea016c77d01fe0ba42a1854506f200b205dc175031609cc0e382e10532099204ac23f0581014605e801b01a21d6c07f80010eae04a41338095074e0bec05d81cd059a01441e580bd08de042c3ac842f0a021d1435b874f026e143c19581050a2e1a4c34f86950c9617dc423881f02b223ac46183e5025a243c09c84ef0442052c309839a812b00043ab812908de099c08580ff0eb21d14028833702fa07a43a380950e9e035413081b5068609f40ce8317027e03640e44095866e042c21780770b12087c23781e902fa140428782af04c60dac34f86950d3614f44238633012a247c17a89d7098d034605e801b0d9603d41d38759085e140435b814f01a61d3c0c0850f06560d9c1bb836d0a2e1a7c34a853d108e065416283d501be06bc10b895500ae078c1c2405787aa0b1406880f7024e015c0d38235050608bc0f882a2832b02f43ac8501085e1b2c00d80f5074e053c069874f0656143c28b8695108e1a7c29e818106da1adc3a38195003e042c23988c303320f94487836281a7035417982db067e03340df828304560da406981c9870e018407b41bf842a08d41304181829e02f400d86cb01ea0e9c3ac842f0a021d3c287832b0a2e1a541348181032a078c16283d5070a034409380f700b6069c0ba822f02ce09b20d3c1ef05860a0a0cac01b017a1b2c07a83a7029e1d3c3ac81810e8e091c0d38107032609fc0c4822b042a09ea0c9c5010329062613f8277045608541028192820f09d4093819b020e09340c441a78e8e007c05e87590a0210bc195850f0a2e1a7c29e81a707320e141c382b501be0bbc1838092834f1d1c05e87590a0201f433d82fd10c60b3c1638175030606b413c419386fe06260f8828283030c8c1b48283042a08d413f823504ea0d440f7414f85ee1d5a07ac37500ee1d64217856f0eae0abc3a780d50e8a1adc0a78747058a0d0c1c2800d01e9053e06a83370a02007c0fd85c30c421a5404886a1034201fc11d8175063213e413040f58eb210bc19b856f0eae0abc3a785010e8a1adc07a8747058a03b406f810304c6143417341038d3e1a5429e87f3011e0bb403f887281eb08040fd82b50b8603b406f81a6807309ac04f401b834a02f401c81030036063c2b9807300220e9c08f80f5000201ec1f587b50a1e04141fc877c81eb006c05e8039020615cc0398011074e047c0a781e300f619ec07a8a22829f00441d3811f00f60fac079877d01fe03d607d80ba81e7063c2bd81050a1e1ec200dc01b052e1d6a00dc6cb017a040c21785010072042c23981810036047c0a782c507aa078c07980f5070a013406a823f05aa1d3c09b832b0316145c26981890325053e36581810036047c239842f0a02042c3a3805503d205d403d83eb0e9e091c287814f0d3e1a542f7884704460a7c475401b898611cc217850102160e9c19b81e902ea006c3a382c50316134c0c4819304c6143c3a7834301aa092a0c9c69f037e1a5200dc473066e07a421785010216007c10e879b07ca138c28781f30cd619a447783710bde189c121801b04ba186c31d82b882070a5c3ee8039010a0c2c36e83a7023e01ec0818087817a042c04380090ef5040e1ea81e301e603d433d804d047e027a042c03b0eb101ce02886de80730a7401c81d705c600440288573006d00e614b829d017a1d6c15e8193043600e4081806f8326097a01cc6cb066e00e43a382c500de03cc07a819b009a08fc1bf84d308c602140c5406f80721d1c162842f03921b2c19b874507060e241a1839904ea1d3c28782d104c61a4c34a864b0cda211c48c807f00de118c1bf82e7094208c41e2891a80df143c2178501010a243c0a54039885e072436583370e8a1adc10e89d50b1205d40378073007203cc07a804d05aa098c3cd869508e21fcc423839c85ab143c3a780d50583080c13b4039832600e20e4c6cb066e14041b3828f052200341418215046a09843a781c9043a1d1c162837f04ea081413b42bd83020a7210dc3a700f6086a14ec30b03ad0a5e07f81e1852e076607d854483af03041d341cb840e0b520c0c56f0ead)))) (q (q (ReplayFast.packedGroup 6 0x13e1898712808f03f42c886170041005600381650cbe0c440234013800e004c00a81530d710076073801c808f015405686d0807f01ec027403d80da0a8a01ac0730505003e18084fb05ba0414054808d0505001e0078007004b0c2c3d3400781f200f40038001004a003c0b7803f01d60e9c061802300ee159401a8367027e0abc0ce826104dd00d6003803d01a2003c07580f9000201342a08035008e048c1a3838500c20ab2003c03d01f200fc00780eb000e0b3c1d385030186014c1968042807f003c061802301f603ac01f81d8807b003c02d805d006e00f42b7818680bb003c2b8803680b7003c2b0803680af0434037405381461b1a028c0eb03c10136075808907b500f60ba80cf009a0b1401e80db0115013602680d102ea038c097404d81a205d4084404785be03d201fc0f3050900d6044802a80630844109875f00aa00a2007c00f01a200c404480a100d60a0a018c0eb01e2001a015c0a1050500a646e8439003e290a012c4350e2610d4153400f801e1d6c02e805714461f72007c02b00ae0214015807d00a215c4032802901a2014c02f81ab0156081c01a80d709fa03c4043800f033a14cc1698275014d003e14180b5054207fc0078149018a0092014c10100ca021c068807b023e02bc27c805f07d6091c01f80cb006203dc0ce8183024206b40268275005100fe043800f004a016c023803e815f021c180405180ae0344086805100a60444057821501e202da088c0870506023403c410180f604040274007852a001a054c0a9000d012e025800681030204003410f82e2001a052c0a5000d042e50d8006820f07ac00341058222001a07fc10f000d03e60c8800681ef0be400340f5823a001a079c3ed000d03c61f7800681d708dc00340e383a6001a06ec3ab000d036e0af800681b30a4c00340d182d2001a067c161000d00f601e8006819b125400340cb8536001a05fc823000d02f61a0800681730ef400340b78cba001a058c47b000d02be138800681431204003409f8882001a010c0210449026e2448006811b095400340898926001a043c239000d01e61fa800680eb0fdc003407387a6001a038c487000d01b6114800680cf08b400340658226001a02fc245000d015e003816902c205d4032812f02fe25a4122824680a708ac093836905ba0f9a028c5770af21d5a027c93d000d00d60038169040e25a2010c3d9000d004602f8778800f001c01085650021008601080070057158400240218042001c17f83088043001c2b38011800a001a004c0f50155001e003800903da1c54003c035001202f403a8011005615e42be810b067610bc28080ff0d6e1d143ab804f074e01040758051039a0b34003854106ce22042238235004214340f48405017e11d4349869f00a6215c2eb80710136131405881570209001e02783a70eae042c19d842f0a0203fc231892303d20b740ba827f04821d3c2878007017d01462a189751245013e3ab87450d6e042c19d842f0a0203fc0208077113207141b785890e8e1d3c10f8051039a0b34027824f00a605d40e7805704fe0904141405381d6143405f86930d3e215c2eb80ae80a31d5c07f85430a8a118c49181e906a604c2015c011006a0024015857d02f21d5a015c0090af2004603a803501fe002405e8759002203c41d3806d0fae00ac02882db09fa014c124854080a703fc16d87d700a6079c39f807913be08d413c81f7148e07f43bd405181fe0024028806381fe277c0398235040a09e2015c0ff0eb203c400883a700ce01e43eb805303ce1cfc0ed810b031e1afc3b380db03ee291c107877b0c0a181c03180cb0be606a423188870f6605740ac834d064a00ac09e813b026501e6174807880db01b43ac407580121b2c2be86dc80a31504443847d00a101ce07f89df071608d413f406d8afe0022033c0fb01fe07642a18075051a221c0c3406382ea062c04f8063033e133a02bc175031627c2028c16d1041008607f802102d609fc06e89690715013e28088470d2a145c273850d009e05d40bb404f83aa14043308669108e17ec32386950a2e138427281b9037606cc09d813d0135010648480ff0eae076408d8542807f0c0405080b8806b00d4004857d006a009c0044035801200b60a08758804308540ce827880370c8c1b489c8803301ec03340098012006438b80010e261c042bd871480330aec004c01b00a203440048021003202f417180730af6063c01680ff00020bec1ff83c10e7a118c1e586bd03b6063c085842f0a0203a43d880f30a1e0cac28b86930d3e1a5429e85f7108e06bc09683e5016e1312016c0bd021610bc28080730fb2034c3da850f0656041428b86110efa1a7c08a81e3058a17bc0468134803302f4010800900a2034400d840f0af61f6406987b5003208d40c980410059006600480d100a2103c010857b00321f62010c01b00a20024068803500e61f7406c84c301fe0f041ff873f05f61afc3b382e3017a00fc3d9804f08a6095c42a802101c61dea010c46f03b6063c08580e912ca291c01085e703f217cc40f815902760d82027c46f0856076c0c7810b01d2027c13c81f7040a083c523804d0c0a013c2f9884702b204b41f2813b027204f4262809b05ae0d84038806c806b103c3ee40218652171a004c0510ae6002200cc12501a2006c13c8277025e) (ReplayFast.packedGroup 5 0x743be87410d821da43da8421047a1c5c0c7801f0af600d429e85ff0bde00bc08b80fd01de039410683a1059200cc4008685012228dc034864f036e06f4312803d82520fea01ac007007e01ec00680050032005408f801d0efa0fac3da8421047a1c5c00f850d0c52194c33a869f04b2237410c84db09ba0c041fd81a309f20aca017c0070c1a14f42f7820f03ee02ca016c25904b60a1c010401d8ae6000a006c57d0007001c3ac80030836130c28686cb000a0034016801d074e0cdc281826300ee1a543f9856f0eb603ac026805b11e200d405081630a8100760068759000600bc00e4039821a019c06e81e301fe01f44ac8110805f001402680eb0006130c02e80a100b60a0a016c00d0eb2000c028801d8ade1d6a006c7590af2000e00387570eb2143436586b70e8a00140178003074e0cdc281802d0612003403b83750072010c0b284210b0e0abc349869f0d2a09bc336853d0fe6079406a801d05d60554176847708d60b3c27782e5063201fc048808f04a203841fd840102e608ca01cc007074e0dd43658077000a1d6428183370a1a0b1438084230a2e0abc13780d50686040c06f80ec801b001c3ab8005005a1d6400183a70a061b2c19b802f0a1a1c0421185170d26192c006804302ca0ac404a815b007200f41c483dd05960afc0a287fb050500f614782a4807308d410a827e801b00141628039001a026c05882830456049c13f8389047e056a01cc2c5013e041c2668235047e067c02c803911e20a4401e4039824e07d2016c00700060e9c3ab87590a1a1b2c002802d00ee15c43ad80710e02108c0e182f10e8e086404f806500e900b63ac80410281000e003802f0eae1d6428686cb000a00e43ad84ff005a012c0b280550e8e0c440d0874f0d2608f433680490e0200a410c80570006026c058828305ba222a02bc00700961d1c002816506221c043a7800980ca001c0028079078601f40e080090355012600380050d961d6401780390eb613fc3ab802d009601543a3816506221d3c11e850d023e1c04014821900f60c0418184fb059e13e406c82c700ca0e6403c84c904fd00b6002802f005a00e63ab80eb0172220411a80390396051c087402f800e1d5c3ac850d0d96001402b8701084601241d383370a0601dc131869f0d2a14f43f9805f06120dd401782eb05da09bc10c82cf01aa02f404f82531172010a024c0070eb21c0428686cb000a05e43ad84ff0ae2012c06980550e8e1d3c11e8029043203fc03e8049001d017e3ac857102f21d6a02ec0eb0781001602e82ff000a15943ab403f81f600fa02ec2ff0285016e00382810309014e3da80010f61)) (q (ReplayFast.packedGroup 4 0x2ea005c00d003a004418d80550656037400587b501d6013401583c08017001416d800b050604bc05b4011800e00740018019002a076c074800d05c61434002857b009e108c0c7802102ca0044188801f00a608f400984db09ba00bc31486530cea096412d81a3061e005c04b8287018e01fc08a811903620e8c10182051451004e003823d003e108c286803100520bbc28b82870d261a7c009853d0bde06bc023402180960374511808100b90056003800300320034171850d000a0a2401c8165002a0c4400e877d0f6a108411e8717003e0ce43a081d10af600cc01686030c0e16543118829022e096412d88dd050e136426d84df0042027401a4033800e000c006801901d2001401c8015051200743be816506221ed438b83390e8207442bd80cd003e1084086850d03ee082c01786290ca61a7c12c88dd0432137403c81a309ee0ada016c00700060064074801d05121c5c0068039000a059418883390e82074409580150af61df400f84210f6a1b04171850d041e065c01984d909b6137c01680830132024c0a885fc805b001c00f823d055601143098683006a187c0164035800e17ec336803d037100ce003801f047a14340d0802905de1a7c143853d151a0e8a00cc00700060034286800500f6047c0608019020200fc1f580150982) (q (ReplayFast.packedGroup 3 0x143ee80eb00020f0402d80be8007002c36e80070aea000a003c07d000e001400580110ef6003c0b283110f6614dc0d2801f000600340c780a50fae077400980e9005e18a433a8259043200540858008802b003c16e83690601004e007800b023e004c08580f1015d004e007811f05ba02ba008c003001e012c01d400f8022004c00780368027000c0088023018500460058003001e1f7406480eb0016001405c89df00e625a4031400f8aee000a006c00d0006002c36e802300fa004407f801b001d004600586dd0006021c011400d8016000c36e80230512009a005c00b0006008c00e80c3006d002e001800b001a) (ReplayFast.packedGroup 0 0x800b0049000600780030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462676 : (runProg 6 (evenMask 217) (s2462676,get4 s2462676 0) p2462676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h64 h66 h90 h91 h92 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462676 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u91 Z1592 91),Z2618,Z3613⟩,⟨Z497,(R u101 Z1901 101),Z2784,Z3823⟩,⟨Z833,(R Z2168 u122 122),(R u57 Z2948 57),(R (R Z3984 u84 84) u96 96)⟩,⟨(R u71 Z1171 71),Z2365,Z3317,Z4114⟩⟩,⟨⟨(R Z163 u2 2),(R Z1734 u2 2),Z2655,Z3653⟩,⟨(R Z621 u5 5),(R u101 Z1941 101),Z2806,Z3866⟩,⟨(R u91 Z961 91),Z2227,(R u57 Z3123 57),Z4006⟩,⟨(R u57 Z1253 57),Z2409,Z3351,Z4134⟩⟩,⟨⟨(R u7 Z315 7),Z1788,Z2685,Z3708⟩,⟨(R u7 Z716 7),Z2052,Z2858,Z3935⟩,⟨Z1038,Z2251,(R (R Z3205 u122 122) u128 128),Z4063⟩,⟨Z1475,(R Z2487 u128 128),Z3432,Z4151⟩⟩,⟨⟨(R u71 Z369 71),Z1846,Z2748,Z3775⟩,⟨Z759,(R (R Z2112 u73 73) u97 97),(R u57 Z2919 57),(R Z3959 u76 76)⟩,⟨Z1125,(R u101 Z2320 101),(R u64 Z3265 64),Z4089⟩,⟨Z1520,Z2562,Z3505,Z4167⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u64 Z1610 64),(R Z2641 u123 123),Z3617⟩,⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R u37 Z1910 37),Z2791,Z3829⟩,⟨Z871,Z2191,(R u57 Z2954 57),(R Z3990 u84 84)⟩,⟨Z1182,Z2369,Z3321,Z4120⟩⟩,⟨⟨Z261,Z1750,Z2659,Z3660⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 (R u7 Z1973 7) 37),Z2830,Z3875⟩,⟨Z986,Z2232,(R u121 Z3137 121),Z4010⟩,⟨(R u90 Z1331 90),Z2420,Z3373,Z4138⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1814 u67 67) u97 97),(R u37 Z2703 37),Z3715⟩,⟨(R u7 Z725 7),Z2056,Z2886,(R Z3941 u76 76)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2274 u76 76) u124 124),(R (R Z3210 u122 122) u128 128),(R Z4068 u96 96)⟩,⟨(R Z1498 u89 89),(R u57 Z2497 57),Z3437,(R Z4155 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z1864,Z2760,Z3782⟩,⟨Z770,Z2138,(R u57 Z2923 57),(R Z3965 u96 96)⟩,⟨(R u7 Z1132 7),Z2335,(R u64 Z3271 64),Z4099⟩,⟨Z1534,Z2566,Z3510,Z1534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u1 Z1666 1) 37),Z2647,Z3632⟩,⟨(R Z570 u28 28),(R u101 Z1932 101),Z2795,Z3854⟩,⟨(R u66 Z909 66),Z2195,(R u57 Z3010 57),(R Z3994 u84 84)⟩,⟨Z1194,Z2374,Z3327,(R Z4126 u124 124)⟩⟩,⟨⟨(R u66 Z284 66),(R u66 Z1754 66),Z2663,Z3666⟩,⟨Z676,(R u101 (R u71 Z1999 71) 101),Z2834,Z3880⟩,⟨(R Z994 u28 28),Z2236,(R u121 Z3144 121),Z4015⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2435,Z3385,Z4143⟩⟩,⟨⟨(R u7 Z335 7),Z1822,Z2722,Z3722⟩,⟨(R u71 Z740 71),(R u57 Z2067 57),(R Z2909 u128 128),(R Z3951 u76 76)⟩,⟨Z1086,Z2299,Z3252,(R Z4072 u96 96)⟩,⟨Z1503,(R u121 Z2516 121),Z3451,(R Z4159 u124 124)⟩⟩,⟨⟨Z441,Z1869,Z2770,Z3789⟩,⟨Z777,Z2143,(R u57 Z2927 57),Z3972⟩,⟨(R u7 Z1146 7),Z2346,(R u64 Z3276 64),Z4106⟩,⟨(R u90 Z1544 90),(R Z2589 u122 122),Z3527,(R u90 Z1544 90)⟩⟩⟩,⟨⟨⟨Z141,Z1712,Z2651,Z3644⟩,⟨Z602,(R u101 Z1937 101),Z2799,Z3861⟩,⟨Z924,(R Z2222 u123 123),Z3105,(R Z3998 u84 84)⟩,⟨Z1200,Z2382,Z3335,Z4130⟩⟩,⟨⟨(R u66 Z290 66),(R u66 Z1758 66),Z2667,Z3690⟩,⟨Z700,Z2035,Z2843,Z3915⟩,⟨Z1025,Z2241,Z3183,Z4057⟩,⟨Z1469,(R Z2482 u128 128),Z3403,Z4147⟩⟩,⟨⟨(R u71 Z363 71),Z1842,(R u101 Z2736 101),Z3752⟩,⟨(R u71 Z748 71),(R u57 Z2080 57),(R u57 Z2915 57),(R Z3955 u76 76)⟩,⟨Z1098,(R u101 Z2311 101),(R (R Z3259 u123 123) u128 128),(R (R Z4076 u96 96) u124 124)⟩,⟨Z1510,Z2541,Z3477,Z4163⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R u37 Z1880 37),Z2777,Z3803⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2164 u122 122),(R u121 Z2940 121),Z3976⟩,⟨(R u71 Z1163 71),Z2356,(R u64 Z3281 64),Z4110⟩,⟨Z1555,Z2594,Z3540,Z1555⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u91 Z1597 91),Z2620,Z3614⟩,⟨Z500,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2786,Z3824⟩,⟨Z864,(R Z2169 u122 122),(R u57 Z2949 57),(R Z3987 u84 84)⟩,⟨(R u71 Z1172 71),Z2366,Z3318,Z4115⟩⟩,⟨⟨(R Z164 u2 2),(R Z1735 u2 2),Z2656,Z3654⟩,⟨Z635,Z1957,Z2813,Z3868⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2229,(R u57 Z3124 57),Z4007⟩,⟨(R u57 Z1254 57),Z2411,Z3352,Z4135⟩⟩,⟨⟨(R u7 Z316 7),Z1791,(R (R Z2697 u84 84) u124 124),Z3710⟩,⟨(R u7 Z719 7),Z2053,Z2859,Z3937⟩,⟨Z1051,Z2254,(R (R Z3206 u122 122) u128 128),Z4064⟩,⟨Z1476,Z2488,Z3433,Z4152⟩⟩,⟨⟨(R u71 Z370 71),Z1849,Z2753,Z3776⟩,⟨Z761,Z2117,(R u57 Z2920 57),(R Z3960 u84 84)⟩,⟨Z1126,(R u101 Z2322 101),(R u64 Z3268 64),Z4091⟩,⟨(R u90 Z1531 90),Z2563,Z3506,(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u64 Z1615 64),(R Z2642 u123 123),Z3618⟩,⟨Z548,(R u37 Z1911 37),Z2792,Z3830⟩,⟨Z877,Z2192,(R u57 Z3000 57),(R Z3991 u84 84)⟩,⟨Z1184,Z2370,Z3322,Z4121⟩⟩,⟨⟨Z267,(R u66 Z1751 66),Z2660,Z3661⟩,⟨Z652,(R u37 (R u7 Z1974 7) 37),Z2831,Z3876⟩,⟨Z989,Z2233,(R u121 Z3138 121),Z4011⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2427,Z3375,Z4139⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1817 u67 67) u97 97),(R u37 Z2710 37),Z3716⟩,⟨(R u71 Z733 71),Z2057,Z2888,(R (R Z3945 u76 76) u96 96)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2275 u76 76) u124 124),Z3211,(R Z4069 u96 96)⟩,⟨(R Z1499 u89 89),(R u57 Z2499 57),Z3439,Z4156⟩⟩,⟨⟨(R u1 Z398 1),Z1865,Z2762,Z3783⟩,⟨Z771,Z2139,(R u57 Z2924 57),Z3968⟩,⟨(R u7 Z1135 7),Z2336,(R u64 Z3273 64),Z4101⟩,⟨Z1535,Z2567,Z3512,Z1535⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u1 Z1672 1) 37),Z2648,Z3635⟩,⟨(R Z571 u28 28),(R u101 Z1933 101),Z2796,Z3858⟩,⟨(R u90 (R u66 Z910 66) 90),(R Z2217 u123 123),(R u57 Z3011 57),(R Z3995 u84 84)⟩,⟨Z1195,Z2375,Z3328,(R Z4127 u124 124)⟩⟩,⟨⟨(R u66 Z285 66),Z1755,Z2664,Z3668⟩,⟨Z678,(R u101 (R u71 Z2000 71) 101),Z2837,Z3881⟩,⟨(R Z995 u28 28),Z2237,(R u121 Z3149 121),Z4016⟩,⟨Z1459,Z2462,Z3386,(R Z4144 u124 124)⟩⟩,⟨⟨(R u7 Z340 7),Z1828,(R u101 Z2729 101),Z3724⟩,⟨(R u71 Z742 71),(R u57 Z2070 57),(R Z2910 u128 128),(R Z3952 u76 76)⟩,⟨Z1088,(R u101 Z2304 101),Z3253,(R Z4073 u96 96)⟩,⟨Z1504,(R u121 Z2519 121),Z3452,Z4160⟩⟩,⟨⟨Z444,Z1870,Z2771,Z3791⟩,⟨Z788,Z2144,(R u57 Z2928 57),Z3973⟩,⟨(R u7 Z1148 7),Z2347,(R u64 Z3277 64),Z4107⟩,⟨(R u90 Z1545 90),(R Z2591 u122 122),Z3528,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨Z158,Z1724,Z2652,Z3645⟩,⟨Z605,(R u101 Z1938 101),Z2802,Z3862⟩,⟨Z930,Z2223,(R u57 Z3111 57),Z4001⟩,⟨Z1212,Z2395,Z3337,Z4131⟩⟩,⟨⟨Z293,Z1765,Z2674,Z3691⟩,⟨Z702,Z2048,Z2847,Z3927⟩,⟨Z1028,Z2242,Z3193,Z4058⟩,⟨Z1470,(R Z2484 u128 128),Z3424,Z4148⟩⟩,⟨⟨(R u71 Z365 71),Z1843,(R u101 Z2738 101),Z3754⟩,⟨(R u71 Z749 71),(R u121 Z2093 121),(R u57 Z2916 57),(R Z3956 u76 76)⟩,⟨Z1100,(R u101 Z2313 101),(R (R Z3260 u123 123) u128 128),(R Z4077 u96 96)⟩,⟨Z1514,Z2553,Z3483,Z4164⟩⟩,⟨⟨(R u90 Z485 90),(R u37 (R Z1888 u5 5) 37),Z2780,Z3808⟩,⟨(R (R Z810 u76 76) u96 96),Z2165,(R u121 Z2942 121),(R Z3977 u124 124)⟩,⟨(R u71 Z1165 71),Z2358,(R u64 Z3282 64),(R Z4111 u124 124)⟩,⟨Z1556,Z2615,Z3589,Z1556⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u91 Z1598 91),Z2627,Z3615⟩,⟨(R Z519 u27 27),Z1905,Z2788,Z3825⟩,⟨Z865,Z2170,(R u57 Z2951 57),(R Z3988 u84 84)⟩,⟨(R u71 Z1174 71),Z2367,Z3319,Z4116⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z1737 u2 2),Z2657,Z3656⟩,⟨(R (R Z646 u69 69) u73 73),(R u37 (R u7 Z1962 7) 37),Z2821,Z3873⟩,⟨Z976,Z2230,(R u121 Z3132 121),Z4008⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2414,Z3353,Z4136⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1799,(R (R Z2698 u84 84) u124 124),Z3712⟩,⟨(R u7 Z722 7),Z2054,Z2862,(R Z3939 u76 76)⟩,⟨Z1058,Z2260,(R (R Z3207 u122 122) u128 128),(R Z4065 u96 96)⟩,⟨(R Z1495 u89 89),(R u57 Z2490 57),Z3434,Z4153⟩⟩,⟨⟨Z386,Z1852,Z2754,Z3778⟩,⟨Z764,Z2122,(R u57 Z2921 57),Z3961⟩,⟨Z1128,Z2325,(R u64 Z3269 64),Z4095⟩,⟨(R u90 Z1532 90),Z2564,Z3508,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u64 Z1616 64),(R Z2645 u123 123),Z3619⟩,⟨Z551,(R u37 Z1912 37),Z2793,Z3833⟩,⟨(R u90 (R u66 Z907 66) 90),Z2193,(R u57 Z3001 57),(R Z3992 u84 84)⟩,⟨Z1187,Z2371,Z3323,Z4124⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1752,Z2661,Z3663⟩,⟨Z673,(R u101 (R u71 Z1988 71) 101),Z2832,Z3878⟩,⟨(R Z991 u28 28),Z2234,(R u121 Z3142 121),Z4013⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2430,Z3382,Z4140⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1818,(R u37 Z2712 37),Z3718⟩,⟨(R u71 Z736 71),Z2060,(R Z2906 u128 128),(R Z3948 u76 76)⟩,⟨Z1076,Z2276,Z3237,(R Z4070 u96 96)⟩,⟨Z1500,(R u57 Z2503 57),Z3445,Z4157⟩⟩,⟨⟨Z410,Z1866,Z2765,Z3784⟩,⟨Z772,Z2140,(R u57 Z2925 57),Z3970⟩,⟨(R u7 Z1139 7),Z2339,(R u64 Z3274 64),Z4103⟩,⟨Z1536,Z2573,Z3514,Z1536⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u1 Z1677 1) 37),Z2649,Z3639⟩,⟨(R Z572 u28 28),(R u101 Z1934 101),Z2797,Z3859⟩,⟨Z917,(R Z2219 u123 123),(R u57 Z3013 57),(R (R Z3996 u84 84) u124 124)⟩,⟨Z1197,Z2377,Z3331,Z4128⟩⟩,⟨⟨Z287,(R u66 Z1756 66),Z2665,Z3670⟩,⟨Z686,Z2011,Z2839,(R Z3895 u76 76)⟩,⟨(R Z996 u28 28),Z2238,(R u121 Z3150 121),(R Z4050 u96 96)⟩,⟨Z1463,Z2463,Z3388,Z4145⟩⟩,⟨⟨(R u7 Z341 7),Z1834,(R u101 Z2732 101),Z3733⟩,⟨(R u71 Z745 71),(R u57 Z2074 57),(R Z2911 u128 128),(R Z3953 u76 76)⟩,⟨Z1089,(R u101 Z2307 101),Z3257,(R Z4074 u96 96)⟩,⟨Z1508,(R u121 Z2525 121),Z3454,Z4161⟩⟩,⟨⟨Z447,(R u37 Z1873 37),Z2772,Z3792⟩,⟨Z799,Z2145,(R u57 Z2929 57),Z3974⟩,⟨Z1151,Z2348,(R u64 Z3279 64),Z4108⟩,⟨(R Z1550 u96 96),(R Z2592 u122 122),Z3530,(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨Z159,Z1726,Z2653,Z3651⟩,⟨Z609,(R u101 Z1939 101),Z2803,Z3863⟩,⟨(R Z938 u27 27),Z2225,(R u57 Z3112 57),(R Z4002 u96 96)⟩,⟨Z1224,Z2404,Z3339,Z4132⟩⟩,⟨⟨(R u7 Z304 7),Z1773,Z2676,Z3696⟩,⟨Z704,Z2049,Z2850,Z3931⟩,⟨Z1032,Z2243,Z3194,Z4061⟩,⟨Z1471,(R Z2485 u128 128),Z3425,Z4149⟩⟩,⟨⟨(R u71 Z366 71),Z1844,(R u101 Z2742 101),Z3756⟩,⟨(R u71 Z751 71),(R u121 Z2096 121),(R u57 Z2917 57),(R (R Z3957 u76 76) u124 124)⟩,⟨Z1102,(R u101 Z2316 101),(R (R Z3262 u123 123) u128 128),(R Z4078 u96 96)⟩,⟨Z1515,Z2559,Z3500,(R Z4165 u124 124)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),(R u101 Z1891 101),Z2781,Z3809⟩,⟨(R u1 Z814 1),(R Z2166 u122 122),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3978⟩,⟨(R u71 Z1167 71),Z2359,(R u64 Z3283 64),Z4112⟩,⟨Z1557,Z2616,Z3595,Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z1603 u96 96),Z2636,Z3616⟩,⟨(R u91 Z538 91),(R u37 Z1906 37),Z2790,Z3828⟩,⟨Z868,Z2188,(R u57 Z2952 57),(R Z3989 u84 84)⟩,⟨(R u71 Z1175 71),Z2368,Z3320,Z4118⟩⟩,⟨⟨Z247,Z1749,Z2658,Z3658⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u7 Z1971 7) 37),Z2824,Z3874⟩,⟨Z977,Z2231,(R u121 Z3136 121),Z4009⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2418,Z3372,(R Z4137 u124 124)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1813 u67 67) u97 97),Z2700,Z3713⟩,⟨(R u7 Z723 7),Z2055,Z2882,(R (R Z3940 u76 76) u84 84)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2273 u76 76) u124 124),(R Z3209 u122 122),(R Z4067 u96 96)⟩,⟨(R Z1496 u89 89),(R u57 Z2493 57),Z3436,Z4154⟩⟩,⟨⟨(R u1 Z389 1),Z1854,Z2758,Z3780⟩,⟨Z769,Z2126,(R u57 Z2922 57),Z3964⟩,⟨Z1129,Z2329,(R u64 Z3270 64),(R Z4097 u124 124)⟩,⟨(R u90 Z1533 90),Z2565,Z3509,(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z1627 u28 28),(R Z2646 u123 123),Z3620⟩,⟨(R Z569 u28 28),(R u37 Z1915 37),Z2794,Z3835⟩,⟨(R u90 Z908 90),Z2194,(R u57 Z3002 57),(R Z3993 u84 84)⟩,⟨Z1193,Z2372,Z3324,Z4125⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u66 Z1753 66),Z2662,Z3665⟩,⟨Z675,(R u101 (R u71 Z1997 71) 101),Z2833,Z3879⟩,⟨(R Z992 u28 28),Z2235,(R u121 Z3143 121),(R Z4014 u124 124)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2434,Z3384,Z4142⟩⟩,⟨⟨Z334,Z1821,(R u37 Z2716 37),Z3721⟩,⟨(R u71 Z739 71),Z2064,(R Z2907 u128 128),(R Z3949 u76 76)⟩,⟨Z1079,(R u37 Z2278 37),Z3251,(R Z4071 u96 96)⟩,⟨Z1502,(R u57 Z2506 57),Z3446,Z4158⟩⟩,⟨⟨Z440,Z1867,Z2766,Z3786⟩,⟨Z775,Z2141,(R u57 Z2926 57),Z3971⟩,⟨(R u7 Z1141 7),Z2342,(R u64 Z3275 64),Z4105⟩,⟨(R u90 Z1543 90),(R Z2588 u122 122),Z3515,(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1678 1) 37),Z2650,Z3641⟩,⟨Z599,(R u101 Z1936 101),Z2798,Z3860⟩,⟨Z921,(R Z2221 u123 123),(R Z3076 u28 28),(R Z3997 u84 84)⟩,⟨Z1199,Z2380,Z3333,Z4129⟩⟩,⟨⟨Z288,(R u66 Z1757 66),Z2666,Z3689⟩,⟨Z699,Z2033,Z2841,(R Z3909 u96 96)⟩,⟨Z1023,Z2239,Z3158,Z4056⟩,⟨Z1468,Z2466,Z3390,Z4146⟩⟩,⟨⟨(R u71 Z362 71),Z1839,(R u101 Z2734 101),Z3739⟩,⟨(R u71 Z746 71),(R u57 Z2076 57),(R u57 Z2914 57),(R Z3954 u76 76)⟩,⟨Z1092,(R u101 Z2310 101),(R (R Z3258 u123 123) u128 128),(R Z4075 u96 96)⟩,⟨Z1509,(R (R Z2537 u81 81) u97 97),Z3458,(R Z4162 u124 124)⟩⟩,⟨⟨Z453,(R u37 Z1879 37),Z2773,Z3801⟩,⟨(R (R Z805 u76 76) u96 96),Z2148,(R u121 Z2939 121),Z3975⟩,⟨(R u71 Z1161 71),Z2349,(R u64 Z3280 64),Z4109⟩,⟨Z1553,(R Z2593 u122 122),Z3534,Z1553⟩⟩⟩,⟨⟨⟨Z161,Z1729,Z2654,Z3652⟩,⟨(R Z620 u5 5),(R u101 Z1940 101),Z2804,Z3864⟩,⟨(R Z943 u27 27),Z2226,(R u57 Z3118 57),Z4005⟩,⟨(R (R Z1229 u84 84) u96 96),Z2407,Z3341,Z4133⟩⟩,⟨⟨(R u7 Z306 7),Z1787,Z2679,Z3707⟩,⟨(R u7 Z713 7),Z2051,Z2855,(R Z3933 u124 124)⟩,⟨Z1034,Z2250,Z3204,(R Z4062 u124 124)⟩,⟨Z1472,(R Z2486 u128 128),Z3427,(R Z4150 u124 124)⟩⟩,⟨⟨(R u71 Z368 71),Z1845,(R u101 Z2745 101),Z3763⟩,⟨Z758,(R u121 Z2102 121),(R u57 Z2918 57),(R Z3958 u76 76)⟩,⟨Z1104,(R u101 Z2317 101),(R Z3263 u123 123),Z4079⟩,⟨Z1516,Z2560,Z3501,(R Z4166 u124 124)⟩⟩,⟨⟨Z493,(R u101 Z1892 101),Z2783,Z3816⟩,⟨(R u1 Z825 1),(R Z2167 u122 122),(R u57 Z2947 57),Z3979⟩,⟨(R u71 Z1169 71),Z2361,(R u64 Z3284 64),Z4113⟩,⟨(R u91 Z1590 91),Z2617,Z3596,(R u91 Z1590 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462676 ok2462676)
