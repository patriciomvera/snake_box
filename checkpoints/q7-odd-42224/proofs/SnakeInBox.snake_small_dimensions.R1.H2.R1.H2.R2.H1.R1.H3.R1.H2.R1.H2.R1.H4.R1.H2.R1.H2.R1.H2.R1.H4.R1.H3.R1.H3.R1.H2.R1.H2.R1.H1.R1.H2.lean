import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2464210 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 125358554316997) (lf 62129722662957) (lf 1638472)) (node (lf 972865490711134344) (lf 14832804051) (lf 111830139851395718072385586) (lf 972865490711134344)) (node (lf 127005875364007) (lf 53332555767837) (lf 8523735103) (lf 127005875364007)) (node (lf 105015642742935) (lf 13134604257418583777348) (lf 3490133) (lf 105015642742935))) (node (node (lf 24740957888517) (lf 8560262138234951729288) (lf 9298226494919463764140) (lf 125357748158536)) (node (lf 10671579287) (lf 999917328870719638) (lf 7852564565) (lf 10671579287)) (node (lf 32438747488291) (lf 53332690034775) (lf 8523751489) (lf 32438747488291)) (node (lf 11585104751532957909018) (lf 62129454243941) (lf 3408231) (lf 11585104751532957909018))) (node (node (lf 1237139) (lf 14832738445) (lf 1080995317913796782) (lf 139652339056726)) (node (lf 106113677861009) (lf 136903762043093) (lf 7986667575) (lf 106113677861009)) (node (lf 16040452263) (lf 1843297) (lf 3514795) (lf 16040452263)) (node (lf 106115691405487) (lf 136904835916005) (lf 3449251) (lf 106115691405487))) (node (node (lf 100615582834835) (lf 6107603027) (lf 132507057856689) (lf 100615582834835)) (node (lf 15369347235) (lf 136904298930329) (lf 16980599003) (lf 15369347235)) (node (lf 106114751733905) (lf 6913040483) (lf 3522875) (lf 106114751733905)) (node (lf 1581121) (lf 132506789159081) (lf 138548666662936) (lf 1581121)))) (node (node (node (lf 1122313) (lf 15436677319) (lf 132507057873125) (lf 1867876)) (node (lf 50031738707987) (lf 1761367) (lf 2007219) (lf 50031738707987)) (node (lf 1384489) (lf 139103322218715) (lf 140204511707358) (lf 1384489)) (node (lf 100617260679318) (lf 108203214782563847118798918) (lf 3424599) (lf 100617260679318))) (node (node (lf 1433745) (lf 1925325) (lf 62129856897071) (lf 138551887888456)) (node (lf 14966841503) (lf 66526426882133) (lf 16980549861) (lf 14966841503)) (node (lf 1417261) (lf 69825364418591) (lf 8389533793) (lf 1417261)) (node (lf 12953542813) (lf 62129454243913) (lf 3539303) (lf 12953542813))) (node (node (lf 12013756563) (lf 62127843385361) (lf 7584211053) (lf 139653278580836)) (node (lf 7084274890716363292816) (lf 123709622509721) (lf 136905641238745) (lf 7084274890716363292816)) (node (lf 62125695672361) (lf 123710025212121) (lf 3211535) (lf 62125695672361)) (node (lf 106115691372703) (lf 132506789404841) (lf 3416479) (lf 106115691372703))) (node (node (lf 118209782145171) (lf 14430150867) (lf 1085498367919390896) (lf 118209782145171)) (node (lf 15302230184) (lf 9150593986187843240088) (lf 17114816699) (lf 15302230184)) (node (lf 8855234388183685070992) (lf 6913024035) (lf 3424585) (lf 8855234388183685070992)) (node (lf 46734412161093) (lf 9150634525732254580904) (lf 1376296) (lf 46734412161093)))) (node (node (node (lf 40134926016521) (lf 99135754527523827993837576) (lf 139104396091621) (lf 2064508)) (node (lf 1319069) (lf 103367511432038939215052822) (lf 1859795) (lf 1319069)) (node (lf 15637749927) (lf 139103322218709) (lf 8523849849) (lf 15637749927)) (node (lf 3691323417) (lf 131407277777095) (lf 3514795) (lf 3691323417))) (node (node (lf 10805715081) (lf 5436448837) (lf 140203907735787) (lf 136353669906516)) (node (lf 106113677910169) (lf 53332287332425) (lf 8523817079) (lf 106113677910169)) (node (lf 1433647) (lf 140202833862871) (lf 8121098305) (lf 1433647)) (node (lf 16980123805) (lf 66528037642341) (lf 3441009) (lf 16980123805))) (node (node (lf 10470228114) (lf 132506252353737) (lf 7583965233) (lf 139654083887216)) (node (lf 1400995) (lf 123709622493385) (lf 136905574121688) (lf 1400995)) (node (lf 132503030849705) (lf 123709890961617) (lf 3522851) (lf 132503030849705)) (node (lf 105015911309487) (lf 136905372803301) (lf 3383707) (lf 105015911309487))) (node (node (lf 963870386419851410) (lf 14698569875) (lf 958563) (lf 963870386419851410)) (node (lf 56628540153895) (lf 16846135515) (lf 16980599021) (lf 56628540153895)) (node (lf 3959840787) (lf 15504007331) (lf 3244363) (lf 3959840787)) (node (lf 55530236715013) (lf 16040943843) (lf 125355600674856) (lf 55530236715013)))) (node (node (node (lf 110512261177481) (lf 128107132035269) (lf 139104396091565) (lf 136351656640566)) (node (lf 14832345229) (lf 999917878962176198) (lf 8121131109) (lf 14832345229)) (node (lf 1044931881915957384) (lf 139103053717709) (lf 8523817073) (lf 1044931881915957384)) (node (lf 8120705065) (lf 1044962122311188646) (lf 3457381) (lf 8120705065))) (node (node (lf 14027071633) (lf 14832738501) (lf 140203907735727) (lf 126458199326806)) (node (lf 123705863938201) (lf 66526426865689) (lf 8523800663) (lf 123705863938201)) (node (lf 16040468655) (lf 140202699579551) (lf 3227907) (lf 16040468655)) (node (lf 69823216705591) (lf 57731139051561) (lf 3391859) (lf 69823216705591))) (node (node (lf 1237015) (lf 1008921229187940496) (lf 132507192107185) (lf 1237015)) (node (lf 12013854883) (lf 119311307448473) (lf 8389615675) (lf 12013854883)) (node (lf 132503030833321) (lf 1013431976714698912) (lf 3522863) (lf 132503030833321)) (node (lf 140200551833775) (lf 136904835899561) (lf 92369177608216) (lf 140200551833775))) (node (node (lf 10268893321) (lf 12544308438262711230546) (lf 1007699) (lf 10268893321)) (node (lf 127005338443943) (lf 9224371956933029675162) (lf 16980484317) (lf 127005338443943)) (node (lf 837769598262853778) (lf 107598678076773038304280644) (lf 3375445) (lf 837769598262853778)) (node (lf 125908377215173) (lf 1941613) (lf 139649520484396) (lf 125908377215173))))) (node (node (node (node (lf 1335443) (lf 1630279) (lf 68727060930605) (lf 1736788)) (node (lf 32437673631771) (lf 14832836821) (lf 2056437) (lf 32437673631771)) (node (lf 819750800968704162) (lf 68725987057693) (lf 115457101795695841518534718) (lf 819750800968704162)) (node (lf 855784546461073558) (lf 15906709733) (lf 3539285) (lf 855784546461073558))) (node (node (lf 112161730035853) (lf 8560262142083443769480) (lf 1957999) (lf 126457259802696)) (node (lf 12819095707) (lf 1777753) (lf 16980582645) (lf 12819095707)) (node (lf 58827831861283) (lf 69825498701911) (lf 8523620417) (lf 58827831861283)) (node (lf 12819325099) (lf 66527500755045) (lf 3424615) (lf 12819325099))) (node (node (lf 1728659) (lf 1712209) (lf 1144046262788374702) (lf 131956697071716)) (node (lf 123705863905425) (lf 119311441764505) (lf 2039929) (lf 123705863905425)) (node (lf 16040583343) (lf 53332690051153) (lf 3522821) (lf 16040583343)) (node (lf 106115691405471) (lf 128108608659625) (lf 3187075) (lf 106115691405471))) (node (node (lf 118207768879251) (lf 5704933395) (lf 132507057660081) (lf 118207768879251)) (node (lf 15369347241) (lf 136903761928345) (lf 16980598971) (lf 15369347241)) (node (lf 132504104607913) (lf 7181475939) (lf 3547567) (lf 132504104607913)) (node (lf 12953575601) (lf 136904835670185) (lf 139648178307096) (lf 12953575601)))) (node (node (node (lf 40133852209157) (lf 15436792007) (lf 139104396091627) (lf 1884262)) (node (lf 981871590655615122) (lf 103367511432038939215151174) (lf 2056419) (lf 981871590655615122)) (node (lf 2751782921) (lf 123709890977949) (lf 140204511707326) (lf 2751782921)) (node (lf 104465886920854) (lf 108203214782563847118798886) (lf 3473751) (lf 104465886920854))) (node (node (lf 1433759) (lf 1925339) (lf 69826438324327) (lf 139651399532616)) (node (lf 8191210140627843104918) (lf 48934106603545) (lf 16980549845) (lf 8191210140627843104918)) (node (lf 1417357) (lf 123710025195735) (lf 8389533761) (lf 1417357)) (node (lf 16980123835) (lf 62129454243881) (lf 3391851) (lf 16980123835))) (node (node (lf 10537345171) (lf 12396716473473078755344) (lf 62129856946257) (lf 136354877866086)) (node (lf 8264866511433774596240) (lf 136903762043081) (lf 136905574121688) (lf 8264866511433774596240)) (node (lf 106114751783085) (lf 123710025212113) (lf 3326223) (lf 106114751783085)) (node (lf 140200686117047) (lf 136904835915977) (lf 3441021) (lf 140200686117047))) (node (node (lf 118209782210711) (lf 14698586323) (lf 1085498367650955440) (lf 118209782210711)) (node (lf 1368103) (lf 9150562459341049888920) (lf 2072701) (lf 1368103)) (node (lf 1466419) (lf 15504023779) (lf 3457353) (lf 1466419)) (node (lf 55530505183301) (lf 9150666052579047833768) (lf 100066832859176) (lf 55530505183301)))) (node (node (node (lf 40134926082057) (lf 99135754527527676485877768) (lf 132507057823949) (lf 2080894)) (node (lf 1286285) (lf 122610110881991) (lf 1728691) (lf 1286285)) (node (lf 128104984289447) (lf 123709890928797) (lf 8523849841) (lf 128104984289447)) (node (lf 8120623145) (lf 131407277777063) (lf 3375461) (lf 8120623145))) (node (node (lf 11879456905) (lf 14027432133) (lf 132507192090799) (lf 138552693194836)) (node (lf 123705863954585) (lf 66526963769429) (lf 8121147495) (lf 123705863954585)) (node (lf 91277957943850287122169894) (lf 123710025162911) (lf 8120967233) (lf 91277957943850287122169894)) (node (lf 105565599924380) (lf 62129454227529) (lf 3482023) (lf 105565599924380))) (node (node (lf 14228324498) (lf 123709085524113) (lf 111225344864161882050265136) (lf 138555109113976)) (node (lf 1466531) (lf 136904298930389) (lf 16712007896) (lf 1466531)) (node (lf 132504104607919) (lf 123709622460577) (lf 3375401) (lf 132504104607919)) (node (lf 140200551866551) (lf 132506789388489) (lf 3441023) (lf 140200551866551))) (node (node (lf 1253401) (lf 1744981) (lf 958547) (lf 1253401)) (node (lf 56628540203047) (lf 14832853147) (lf 16980599005) (lf 56628540203047)) (node (lf 12550856883) (lf 15772442787) (lf 3342667) (lf 12550856883)) (node (lf 55531042021381) (lf 16846282987) (lf 126455112319016) (lf 55531042021381)))) (node (node (node (lf 110512261243017) (lf 8560262142083443769540) (lf 132507057627309) (lf 138550679928886)) (node (lf 10805829783) (lf 999917878962176150) (lf 8121131093) (lf 10805829783)) (node (lf 32438747504683) (lf 8265136760400524181660) (lf 8523817057) (lf 32438747504683)) (node (lf 8120705049) (lf 1071984270166769830) (lf 3506533) (lf 8120705049))) (node (node (lf 14027202705) (lf 15906480325) (lf 140203773485287) (lf 131955757547606)) (node (lf 106113677893777) (lf 53332287234073) (lf 8523800631) (lf 106113677893777)) (node (lf 11745452199) (lf 1008928926708973726) (lf 3252619) (lf 11745452199)) (node (lf 69823216705583) (lf 62129453998121) (lf 3473779) (lf 69823216705583))) (node (node (lf 47830433718291) (lf 1080978823225868432) (lf 132507192074449) (lf 47830433718291)) (node (lf 12013887651) (lf 136903762026649) (lf 8523833403) (lf 12013887651)) (node (lf 106114751766673) (lf 1013431976446263456) (lf 3359031) (lf 106114751766673)) (node (lf 140200551833759) (lf 128108474212521) (lf 1245208) (lf 140200551833759))) (node (node (lf 14563877015) (lf 12544308436063486623812) (lf 811091) (lf 14563877015)) (node (lf 127005875314855) (lf 1810525) (lf 1139548161054703836) (lf 127005875314855)) (node (lf 1499191) (lf 13134604257418583777378) (lf 3391829) (lf 1499191)) (node (lf 125908377247941) (lf 62129722712109) (lf 1490998) (lf 125908377247941))))) (node (node (node (node (lf 1327250) (lf 56630687899719) (lf 68726792429645) (lf 1753174)) (node (lf 32437539397651) (lf 14832804037) (lf 2007267) (lf 32437539397651)) (node (lf 1035923583082487970) (lf 68725718556701) (lf 140204578824415) (lf 1035923583082487970)) (node (lf 104465887019174) (lf 9003074085041039229124) (lf 3359063) (lf 104465887019174))) (node (node (lf 148437157003280) (lf 181426532859980) (lf 62129856929895) (lf 131954818023496)) (node (lf 12819095703) (lf 53332287348821) (lf 16712114405) (lf 12819095703)) (node (lf 837765199746654370) (lf 53332690001951) (lf 8389599345) (lf 837765199746654370)) (node (lf 9224227823600260169882) (lf 57731273498697) (lf 3457383) (lf 9224227823600260169882))) (node (node (lf 10403111059) (lf 62128917192777) (lf 1144045712696983726) (lf 136354743648356)) (node (lf 123708011454617) (lf 123709622509769) (lf 991337) (lf 123708011454617)) (node (lf 1450033) (lf 6510338129) (lf 3547567) (lf 1450033)) (node (lf 140200686117051) (lf 136905372803303) (lf 3219847) (lf 140200686117051))) (node (node (lf 100615985504407) (lf 6107619411) (lf 1085498367919587536) (lf 100615985504407)) (node (lf 11544101026) (lf 9150593986187843240136) (lf 17114816747) (lf 11544101026)) (node (lf 132503030800529) (lf 6778806307) (lf 3375433) (lf 132503030800529)) (node (lf 12953575585) (lf 9150666052579048063176) (lf 1277980) (lf 12953575585)))) (node (node (node (lf 40134925950981) (lf 1646665) (lf 132507057873069) (lf 1966192)) (node (lf 1286173) (lf 103367511432038939215151126) (lf 2056403) (lf 1286173)) (node (lf 10920940892388331929608) (lf 139103053766869) (lf 140204511576254) (lf 10920940892388331929608)) (node (lf 4362526745) (lf 108203214755541699262988326) (lf 3490135) (lf 4362526745))) (node (node (lf 11678236816) (lf 15705260236) (lf 69826438291503) (lf 117661971955796)) (node (lf 53328528777241) (lf 53332287348761) (lf 16443547861) (lf 53328528777241)) (node (lf 1941677) (lf 140202833862875) (lf 8389402689) (lf 1941677)) (node (lf 12953428125) (lf 66527500755017) (lf 3441003) (lf 12953428125))) (node (node (lf 14295441555) (lf 132506252353741) (lf 7584211025) (lf 139653412798566)) (node (lf 10699552943005631823907) (lf 119311441666201) (lf 16712106216) (lf 10699552943005631823907)) (node (lf 132503030849709) (lf 123710025212065) (lf 3522835) (lf 132503030849709)) (node (lf 140200686117039) (lf 136904835915945) (lf 3473789) (lf 140200686117039))) (node (node (lf 819742003801809042) (lf 14295916691) (lf 1085497268139327664) (lf 819742003801809042)) (node (lf 56627600613411) (lf 1794139) (lf 8389615709) (lf 56627600613411)) (node (lf 3959873587) (lf 15772459235) (lf 3490121) (lf 3959873587)) (node (lf 55531042054213) (lf 109412288176133265261609002) (lf 105564391079976) (lf 55531042054213)))) (node (node (node (lf 92919001391241) (lf 99135754527527676485861384) (lf 132507057823917) (lf 116560447045686)) (node (lf 14832345229) (lf 122610110881943) (lf 1126034062429536434) (lf 14832345229)) (node (lf 11879653513) (lf 139103322218701) (lf 8523849825) (lf 11879653513)) (node (lf 8120623129) (lf 1071984270166999238) (lf 3391845) (lf 8120623129))) (node (node (lf 14026940553) (lf 14832771277) (lf 140203907735783) (lf 139652204838996)) (node (lf 123708011454623) (lf 66526426865737) (lf 8121147479) (lf 123708011454623)) (node (lf 11879702695) (lf 140202833862815) (lf 7584096321) (lf 11879702695)) (node (lf 138550948757660) (lf 66527500738633) (lf 3539313) (lf 138550948757660))) (node (node (lf 14228357266) (lf 132505178546321) (lf 132507192107241) (lf 139654620758136)) (node (lf 1859747) (lf 123709622493337) (lf 2056315) (lf 1859747)) (node (lf 106114751766697) (lf 1013431976714764496) (lf 3408169) (lf 106114751766697)) (node (lf 140200551866543) (lf 132506789388457) (lf 3473791) (lf 140200551866543))) (node (node (lf 10330573015638421454856) (lf 102762974726248130400632900) (lf 974947) (lf 10330573015638421454856)) (node (lf 100616656707747) (lf 14967070931) (lf 16980549869) (lf 100616656707747)) (node (lf 12282388643) (lf 1053968771944571042) (lf 3178833) (lf 12282388643)) (node (lf 117111747322053) (lf 16040943787) (lf 1409068) (lf 117111747322053)))) (node (node (node (lf 109961364504713) (lf 7969930299079227113608) (lf 139104127590605) (lf 136352327729216)) (node (lf 12819112095) (lf 972895731106496662) (lf 8389566565) (lf 12819112095)) (node (lf 32438613270563) (lf 9298154428528259072156) (lf 8523817025) (lf 32438613270563)) (node (lf 8120508441) (lf 1071983720075411622) (lf 3539301) (lf 8120508441))) (node (node (lf 7674638256168252833928) (lf 13758931085) (lf 140203773485231) (lf 136353804124246)) (node (lf 123705863938193) (lf 66526426767385) (lf 7986798679) (lf 123705863938193)) (node (lf 12819226795) (lf 1144037465621479582) (lf 3350935) (lf 12819226795)) (node (lf 69823216705567) (lf 66527500509225) (lf 3506547) (lf 69823216705567))) (node (node (lf 47830836387863) (lf 1728595) (lf 132507192074417) (lf 47830836387863)) (node (lf 11611218083) (lf 136904298930377) (lf 17114833147) (lf 11611218083)) (node (lf 132504104607917) (lf 1013430876934635680) (lf 3408183) (lf 132504104607917)) (node (lf 7084410014100092207262) (lf 136905372803273) (lf 105563317338136) (lf 7084410014100092207262))) (node (node (lf 119307817394327) (lf 12544308438262711230532) (lf 811059) (lf 119307817394327)) (node (lf 100617059360931) (lf 68725718605909) (lf 2089087) (lf 100617059360931)) (node (lf 3691307031) (lf 13134568226422340206660) (lf 3424597) (lf 3691307031)) (node (lf 116561924391109) (lf 68726792478821) (lf 1523770) (lf 116561924391109))))) (node (node (node (node (lf 1170973287317045253) (lf 14362935495) (lf 68726792429613) (lf 1835104)) (node (lf 32437673615379) (lf 9003002018649834406084) (lf 2007251) (lf 32437673615379)) (node (lf 1035927981531652258) (lf 123709890978005) (lf 140203773386943) (lf 1035927981531652258)) (node (lf 104465887019158) (lf 1892455) (lf 3408215) (lf 104465887019158))) (node (node (lf 1302673) (lf 1794253) (lf 69826572574823) (lf 136352864600136)) (node (lf 14966579351) (lf 48934106603593) (lf 16712114389) (lf 14966579351)) (node (lf 1053937981860438178) (lf 69825364451415) (lf 8389599329) (lf 1053937981860438178)) (node (lf 12953542829) (lf 57731273498665) (lf 3506535) (lf 12953542829))) (node (node (lf 12013723795) (lf 53331750363153) (lf 1974385) (lf 138553766936676)) (node (lf 123708011454609) (lf 136904298930391) (lf 991321) (lf 123708011454609)) (node (lf 26941055115281) (lf 6510223393) (lf 3162383) (lf 26941055115281)) (node (lf 106115691372719) (lf 132506789404873) (lf 3391869) (lf 106115691372719))) (node (node (lf 118209782161559) (lf 5839151123) (lf 1085498367919587504) (lf 118209782161559)) (node (lf 15302230178) (lf 8265118743802991411352) (lf 17114816731) (lf 15302230178)) (node (lf 132504104607889) (lf 7181492323) (lf 3408201) (lf 132504104607889)) (node (lf 106115624206496) (lf 8855486620552901755048) (lf 117658213859356) (lf 106115624206496)))) (node (node (node (lf 40133852274697) (lf 99135754527527676485877828) (lf 139104127639781) (lf 2031736)) (node (lf 14832345243) (lf 103367511405016791359471638) (lf 2056371) (lf 14832345243)) (node (lf 11342766217) (lf 123709890928845) (lf 140203706269886) (lf 11342766217)) (node (lf 8120705079) (lf 108203214782563847118569510) (lf 3539287) (lf 8120705079))) (node (node (lf 1187857) (lf 1679437) (lf 132507192090855) (lf 131955623329876)) (node (lf 106113677910173) (lf 48934106505241) (lf 1135043461982748884) (lf 106113677910173)) (node (lf 15906218125) (lf 123710025195679) (lf 8121098337) (lf 15906218125)) (node (lf 16980123821) (lf 66527500754985) (lf 3375473) (lf 16980123821))) (node (node (lf 14295474329) (lf 132505178579089) (lf 7584194641) (lf 136355548954736)) (node (lf 1368227) (lf 136903762043033) (lf 16712106200) (lf 1368227)) (node (lf 106114751783081) (lf 123710025179297) (lf 3522841) (lf 106114751783081)) (node (lf 140200686117023) (lf 128108608430249) (lf 3359103) (lf 140200686117023))) (node (node (lf 963857191877664914) (lf 14430134419) (lf 974965) (lf 963857191877664914)) (node (lf 56628003282983) (lf 14967087323) (lf 14020088513050675347548) (lf 56628003282983)) (node (lf 3959840803) (lf 15772475619) (lf 3195211) (lf 3959840803)) (node (lf 46734143692805) (lf 16040960235) (lf 109962437656616) (lf 46734143692805)))) (node (node (node (lf 110511187435657) (lf 119310502125705) (lf 139104396091597) (lf 125356540198966)) (node (lf 1810589) (lf 119311441649815) (lf 2007157) (lf 1810589)) (node (lf 15637815465) (lf 123709890863261) (lf 8523849793) (lf 15637815465)) (node (lf 4362412057) (lf 1071984270166999206) (lf 3424613) (lf 4362412057))) (node (node (lf 11879587985) (lf 15906513101) (lf 132507192058031) (lf 125358687682646)) (node (lf 106113677893785) (lf 48933972287513) (lf 8523800679) (lf 106113677893785)) (node (lf 12819243183) (lf 140202699612375) (lf 3195139) (lf 12819243183)) (node (lf 1564735) (lf 66527500738601) (lf 3359091) (lf 1564735))) (node (node (lf 14228357272) (lf 132506252353681) (lf 132507192107217) (lf 14228357272)) (node (lf 11476983971) (lf 136903762026697) (lf 8523849851) (lf 11476983971)) (node (lf 97318390276241) (lf 1013431976714764448) (lf 3522857) (lf 97318390276241)) (node (lf 140200551866527) (lf 136904835899593) (lf 3506559) (lf 140200551866527))) (node (node (lf 10805780631) (lf 12544200349672429731908) (lf 1007715) (lf 10805780631)) (node (lf 100617059377319) (lf 16846151899) (lf 16980549853) (lf 100617059377319)) (node (lf 12282388627) (lf 1876069) (lf 3211601) (lf 12282388627)) (node (lf 125907840344261) (lf 9224444023324234498218) (lf 136350985551916) (lf 125907840344261)))) (node (node (node (lf 109962438246537) (lf 8560226109437932765320) (lf 8855504637150434525356) (lf 116561655005256)) (node (lf 14966595743) (lf 999917878962077846) (lf 8389566549) (lf 14966595743)) (node (lf 58827831877675) (lf 1826911) (lf 8523751521) (lf 58827831877675)) (node (lf 11585104751532957909034) (lf 1908841) (lf 3359079) (lf 11585104751532957909034))) (node (node (lf 10109185075051814371347) (lf 15906611405) (lf 140203773452463) (lf 138552827412566)) (node (lf 123708011454621) (lf 123709622509781) (lf 7986798647) (lf 123708011454621)) (node (lf 12819226791) (lf 1144036915530088606) (lf 3391749) (lf 12819226791)) (node (lf 106115691405495) (lf 132506789404901) (lf 3252619) (lf 106115691405495))) (node (node (lf 47832447000599) (lf 5839167571) (lf 132507057856721) (lf 47832447000599)) (node (lf 15369314467) (lf 123709622395033) (lf 16980599019) (lf 15369314467)) (node (lf 132503030833297) (lf 1859683) (lf 3359035) (lf 132503030833297)) (node (lf 9371806279240076607646) (lf 136905372803241) (lf 136349643374616) (lf 9371806279240076607646))) (node (node (lf 119307280507017) (lf 121510599237843) (lf 679987) (lf 119307280507017)) (node (lf 127005875298467) (lf 68725987057749) (lf 8523735135) (lf 127005875298467)) (node (lf 93696104730988573316399126) (lf 13134604255219359170628) (lf 3473749) (lf 93696104730988573316399126)) (node (lf 125358017413317) (lf 68727060930661) (lf 1572928) (lf 125358017413317))))))
set_option maxRecDepth 524288 in
private def p2464210 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6b42f2478384c209d230fc24b04250af615e861e8f03072c0c3477f8952104427d477b8ef61df620e822c8ef7190c3bcc41704591b1625a86c4851b0c7c30385fb06620a3430247778baa15641c4472b83ee1caa3bac29703111dce16386068ee308441bf876f8b2a159a2cec59d06fd1c9e20e840f04591bde0bb817500091b96020806e8cf319e414546a38272110232cc361071917461dc81ed0de517260c885da8b8b108c3384537858e14da2e1c1b10bc9170620086f68b7b0ee42e845bb878a133229fc01305761b92006c02103de003429f45b9823614ea2d9c4a30c2105a601381688b5b095c23645ab88760dbc1fb45a5895a0db424a4591802e095401e458d895a19622c0c1cd0b010a36260828c8ac7138435140018b8a0002012c5c3004904ce2b18132819b158c066403f8ac600fa003c563000d155e2b185568ad317042b445478b92151a2a1c5c90a8514fe2e4853e8adb16442c6456b8b2215b22acc5b30b4915462d9856a890316ec240454d8b7a12022a3c5b909010fb62d683ec8a8716ac1f641338ab204ca066c551019900fe2a6803e804b151c01240078a86001a29fc53f000d1c6e25e871a8de71284379471589421c52338c3a70ce10a36155828c8def128437b427d893609f238bc3e10e4d1a8e1358716830705cc0c1468f89361a3a24cc4990d451ca61e48728899712942654685894e1a1233ec4a50cf91db61b0838a8ed7072c0f3453786620d5a146c25f00be0a32000c537000117460f682108ac3158c2b0455f8ba2157a34ac0370d291da62e584ee8b6f17442db476782be0534016476580d6061a3b1c48f0a191d860a081848ebf061407b865e85e30bc4177850c8ebb1ce428680f70eb7123c0c2475980c201523abc43908d10a7e033829e81b3036424a475586520c9c2b747538876142a20dc41b08d11b8601380c7034e1b823a8c3c7086a11aa3a7c08d06391d36031829a8e9701643624749830e061403286b48e8f1cc412080228e8b03dc0c2474388d611b411f83ef04591d0612f8278843708e411a821a8e7f01640c5473d84be0aa413c473b8392071c016469182c21a4239cc50f0a1a123c1f9818501f6110239bc065030d1cd60ec81db00591cce03380808e63005401e466184521982397c16100591cb612f828e8e570f4c1c24729890a03e421b83968e4f0594392c01902311b3e24286ce8e470994190828a8e43006c08c471f80b20a3a38ec43507291c6e1d48205041e0a2c2c285648e33105c27d45538cda154a2b9c3df09a508962b982248e2f0c3417c4247848e084a349c189030e04fc349471584be0a9c0f6827b0d3a0de21b4c36706d216fa389c2dd09a51c4607581888dff07b437f470f8b0a154a35fc49f09de1afc13c470d858e133a385c4830cd51736102838c8b33056c0a5802c8a9f17342cc45458a8a153a2a4c54900491c26119846c8e0f08141b083888e0b120c266470386fe1a7413d470180d206222b8c57104491bfe1b083788dfb137430946fb80ce0a7237cc2e309a11bde0f683b307011bd618086ee8de70dfc23d827a8ddf0ac437746f183da0aca377c1ed04ed1bb616784ce8dd7019c0c346e987c211b2373c0f503091996254848b06da199427d46e58776091410946e380ce0622370c02902b6077c0f346df894a0f4426645858ba2161236ec0c102c2079a36dc48d0db507ee0fd82868db70a1c26f84e10db307ec11646d788621b5620584648da70194016415182a200b2204c4090da30db41c246cf81f60e62366c16702a600b2365c02300791b2612a802c8d8f082c1e782068d8b097c14646c389b6067a360c1410272046235fc5cb0afb17042be41d7827e04620e1c1d503ae00b20e0c1c10385060e07b81d103051af61f186b28d77137c270822c8d7307340e7802c8d07033c08c459f8d06167a35bc1bf030d1ad607b802c8d670b8c26946b18c061284304441982b2106423646af83b6061a356c23b047213ea355c4dd09f51aa625284d08d4f19bc1c645cd8b661732352c0f502ea0622351c36107460dfa350c1cb0a151a7e24c86088387070c016469d8b3216cc2bf469b81ee1a660e3818a8d2f03d40ba81828d2b04dc349c09d00591a460a7802c8b2b17242ca42238232033c07342218446088411982008d1f0aa4159c25f04f509f618082b304f91a3600180548d170f5c2684689809a00122cbc5c10b2d1a1e0b1846a89970f0426546858582133a341c5d10b5d15be01282250a9217142b74681814e143233fc18503120294037467d878213322e9c2690539173e2e885ce8b47168c2e085d28cf70dac1e183968cf3174c2c4c5c10b1119de05182f888df11c423780f1071519d613482988b03072c2c045b78b6e12022a5c1630162079a29ec0250a7a152a32fc0b5018e00b22c0c1cf02c600b400a865e8a8315042c045c78b92171a339c2db094e133a338c4bf06c203c41bd838b0cdf164c336c5d10b3d156e2e8855a8cd70f7c266453b8002009429b85c50a9114e6000853b0a7119a62d985988ccf0c3418c822c8af717242bd466586120c54116466386c20dea2dfc001044a14e42df85708cc308ac18e465f8232033c083465d84ae0594235465b879203ec08c42ad8982017c156828e84ef09dc239827c8cb307e41434657831e183a0c6c18d0bb5) (q (ReplayFast.packedGroup 6 0x17c14684cf099a0e7c3d985db0d9e11d422585290c0d0976147856d0a99044e12f83050d7d017e3ce860900be1844089818c83b307b412287410ddd044e1468113099e1814163825c8227137414684cf099a0e7c3d986cf0c02182c0ec811304bb181c29a85fe83b31b3c223828d0c021ecc3058205097a0d8426e84cf099a0e7c3ce850d0a120764211844107120fc41f785a109f615ec12e82ad8dee125213cc2d30c0d097617d82a304ba09fc35882790c05044e18f8205097a0a8c16983490c0613ec12f83f90516044c37f414f814e1b92089c56d0b35017e14684470bb61b3c089814f039e18443d9879d099e13341cf81b1035e112c2fd86010bca17d420086070c1612fc1b084dd099a0e7c223805f0dfe180c3428605040a0ab42d383890846142419d822704560c3420f84fa855b0814200856d055a11cc331405f897e0d8426782a3099a0e7c2c9859b0b0a19b42a086f50c061a14302820500be0e2414884230f61112e169870d0c061814300844b0c15053e223828d0226133c367855b029e079c30884dd036214341a785368ab713f42ad86fd0c21156e22387b30a1a142c2118441045208ac1f78611099a0e7c3d984cf09f606c40d783490636181c342833b0c0a009c40381450c02182c2fd85f5048a0d8425f82050802167c22941138396133c2be8739099a156c089457d839600ac34d8811091e05dc286829500dd156e267870d0ab600ac34d881102ee01ba2adc1cb0e720d3c19a872f0ed514de014802b029e2002089c53702c2044c01680a7031514de0e58739099e13340f387630a6e123c3ea87d88a6f072c0f387630e721ecc26784cd0d421104115833b052a04440c5428d88ea0a342d944758f3a1822146c6cf0c02129c30185db0d9e0a3429585fe851b14a41ff82b703da0ecc24284970c0e1da42f280bf035217f426c82b305f614dc30282070556112c38a85790c1611f423a855b0b0a0f343eb83990bf60a34075805f02fe06dc40d42b389de172c2be859705651da615b81ed0ed204a42518483092e023418281b50fd209dc0e285870afe1434334828d0dfe055e0ab860a8ed3125c2fa8785034e0c142fe827709b215f43b448278e3a10d410382930a11209601687350d5e029c40d4823813600b237fc4a10dfd20860f684a106c21bfc2c9876f0cda11341c4481181ee07640c246e782ea1b9a367c3e30f3e1b3a389c4d90d7d1b3e36783e30c22184c3898607103a204440fc52d0bfd2076294860c90371334241850c903314a430841bf82e606fc40bc185102b03ec30546cf902a0f8c40b84cc808b011436748178a2a16ca16ec2dd0c0d20561f187130c0d204e251866a8d0305940a887350d02061a408c3e309a60b2c33584830dbe13444058163100e1b2400c82550416087c236823b84760802407c49d0c111f2e07d87ca901b1454309480b839a1faa404c3f908d9134625384d0831b06342ff4807805a1ae40f3809f0a192016236846b0282200e1f784449003032c0f347ff82da06e40bf47fd86c20e841c5418d831a17ea3acc4a70c051b3e050806e8ae305d407f8188803f007c0404217860a15c20abc0fb0f66122425381890eb21ecc24483cd090a03ec25286cf030a0e5c0a18189014a00b42698189052e085c33f81190006055c073470182ee1c023fdc0df0009085e10b820686cb105c205822c86c70d8c1b247f982c2053c39d802d0fef01940c547f589ba14323f9c43f039a142a3f8c06501011fbe1df87af86d61d462548384815f02ec057802c8d931d443f686c885e30bbc17887af0a111fb621a85090152142a3f5c4390a151fa62e3857b04ea11e4277479b894e1e6a3f3c4bf00be1f96102872c8edf0de43b7820e8d530f6435447e38b421f862bd8274864b0f442694321864a0c842b747df8ab215fa3c6c31f0f191f760e586cd08ba1a8428787db891e029c35747d9891e13942738187030a0cec037850f00060e4c08283df08811d8e04d809f0ec51e76252879c8faf0f3436787b28fab0a540c347d383da09ea331c3a10cc513461f182d709a11f46075838e8e831d0410a47cf8752081410947078972109c38347638ec6061a3e6c23904011f2e10582cb04111f260fe83848f8f0104038471182d61c423e2c25f05151f0e10783890cda15923e0c05901011efe13482868f7b0a2c3ddc47b07111ee61b784948f6f1bdc0c447b588da119409c84448d670f7435947ad874a0d843d647b3879a13323d8c31f0a11167e2cf83888f5f073422047ad8b0e16541bf47ab84be09e43d3828a8f5309e43d3c57b0b0d1e9625184ce8f471a7413a47a1813e0cfa3cfc4a309991e761ec84cc8f370b4c267479982ea06123cbc56d0b4d1e363c685088f2b0dac1cc4793858219d209dc13f0282142a093c13b01ae049a0a8c16502a11d7e3af81e6889707b42508361056e12f41028715055615e42bf866d0aa20e24225820e8d6f05cc35b46d38e7606140c381010da51e4613282670b7d14ee0bb80048837017402d853a82bf057c127841a8f1f10f4285478d88460e223c5c4cd0912061a3c4c40706f50ace1bc847b04e90aae15582b28e8315442bf457185561d021e5c6010796182a29cc43109ca14221b2c57106ca14e23c3c3c706e203fc1cb46f3833a176a0f9c5950af607cc37947858bea) (ReplayFast.packedGroup 6 0xa9c102872d0f2e0e3a389c5db10aa1c4a291c4fd0a4521562ed851f032e183400e85e88a87048c2a147138336183a036c3cd00d908e63bf82390dc10976389860e80bf08141d283610a8e09742d0805e89030d84240485383fe1efa30cc6570c310e06290860c86fb0df423883808cbf0c3436c420f876607b432f820e90a303c4096484f8f2e0e32426c1ed09311bc625086f0909705440b280650d261fc2424c3e3044121161ef88448bc7019c38085e2908f12a4304484582a20462421c6a50d112106033883f8dee061a41ec4a5099d1c4e24d8602874f0d841d387128cdf20cc30743a184be07b433783a089031564240483b8a3e18ba41cc51f0c191ad635a818a8bc71bdc2f18188906f128441b47a386c207b43d1837e906f07b43d6462d8c7a0b6c3164835906617fa1d8c60d076218223e2c3230f8908e611c8830906706642f4433d867a0a822e8c5950af61742418c1fd0dc1148e30385230c2520be25185ba905b0b3c30747b989be1ee23a4c3710e911e263c48612905703ec3db48298672143a412c0fb0ff11d4e27287529043059c236481f81f61fe408c40b1818202c4016414f83961e2c0a7881a9023194425c863a81b7036c1fb480582a2196a400c4650fff00ec233474981fe0e62363c7350e91193600b802c8c73012c00242bd8c9a12dc25c863885730ae415e4397873a1b1c1cb45a5879210d41cd436f88760dbc1ce436b89ca1692156c36b05590ede1de83b70c411fce13780048fdf12b418c841d0d551fa602080508fcf072c2868295030e062c0ba813b02091f7e22a86a08fb301cc018464d8c9a12f4320404980920be23ebc2870d5a07fa3eac0350076046217bc2f7092901b63d984d3091201b23e5c20505151eee13680048f6301840c446ff858619d2353c361040a1a9c37f47958c1217a41db860e8f1312e43024775833217fa3b4c2cf05c6081a3b2c011048d1d8e0c38489091e13ec308475f891e202a3a6c46b046e119a3a0c40703da0aca39cc26f0e990e561cd839509160dc435087f302051cbe1ee84d28e571bf4394c4ab061a13ea0ecc2b103b10bc627382f08567127c1594707875220820ecc3b303b10bc611582f08cb312f432c43a187421c1a38ac2a70fcd076e0ed87628e2712743c445ad895a16b237fc3a50dfd12ee25d87fe8e07104c39546c585521b12377c4730bd11b8620887ee8b5713942d546d185de0cfa360c04101011afe33186488d030d84250825f040a0a9c0f6838d0cdf1f7c13d4663854e097c2508361074a07b4381465f8fc2159a32ec2450752083a2a7c54f09dd01c6013801500e2020232cc5850cda1eec147447581f611d22f1c0f50009173607d81850dce14ea2dfc0dd000916b60fc83db0da1167e1b5860a8afb1b9c002440187fe10042adc2970c21153638080048a6f0c042e1447587861e52239c19d0c1d112e02c807487e31cec3b2802c83a305cc07b81d103090b4e3a082748557100414bc1af0be90a4e30781950bf50a362fd824f832217a20bec3a50cb104b61d283610b99017e0be838c803b017c00e818c814707ac0f885be80d707b4250837e803b00741ef84d300be00c4367879d0cd6125c2448487094e128c036815100d6029407580a30bc6177428b85e08147182430586050c26180430181ed074a0d8425b820501460e32052c189014a0612051c5a10af60aaa035c20902a201ac3b280a9054100761ef84d300be1b3c00e87b309120634036c7d701f61dd4103401d87be00c4367801d04861e74036401d88da0074235406d87be134c03682c705a60a8c01886cf0146108c23383f90d62181430086090c16180c0f68205074a0d843b740a38c0a184c30086090c16180c0f684b9040a0e941b087c280db00c4036866a80bf017c335401d87de1114014801d0d81017e1ef84d30062017c163806d8c2616cc28a860680bf1b3c018805f094a128c2538487090a0f7c0b184d30e160b9c103806d072a1ca4217865f03ce04b401681c10152028c2fe824f049a0d4417c822c849f134c151846d06b20fe417d84a70c26180c30284db04be1afc2d9412d804e1b8412b846d0842089c11f833f06b101b60b1806d02320074014865d04ae11141f7846c80db058c402835304ae079c09f8107003a1a0a02fc48907be058c269805f058e1d7c103873b0fae04b412b88050311017e253848907be058c26982e700be01b414b812d00d61f5c0f38185100a03dc01c802c825b12140b181c70e76060408c8399006a11b4401846a80db121c24481890f960a8202fc4a5094612241ef816309a60a54149869b0f1606243eb81c90e76201419e824f04561114233812d084100c6018805f0b6619aa018c031051a207c3034031851a1e74367805f07be19ac38581631016134c2428487094e201c41382e704120fc4236846b0062072c40d82950f1500c6018812d01cd00c601380030d0601b401882a10a0e079a1f8c163006a00e408c86830ed6041a02fc05f0c190a36146805f0c1a0f7c335870b02c6202c26984a70cbe201c15182c703ce197412b85ad0c0618140e2850706b20fe412f85fd05f61c4a146c05f0f3a1b3c304818d0c0218341ef866b09a612142448483094e209c16388110d02180c3058605104a16b41d28361097a081432e83f908461bfc337838880bf))) (q (ReplayFast.packedGroup 6 0x1eec269465b903e196a42fc141020d1ec60bb87b090b704140c246c98d9a1b2242bc3cf00361f1207dc0fb0fce006c1034851902a0622425c5bb090a0fd2345c4a505c61a2a276c4ed04e91c5e40a87170e761732423c0df0d1120c6405802c8903167c24a401f80ca007a1c0c25f09020e02417c3050a9d1cf621a85088ccf0f241cd41f58956199c0fa42ad8e7a0ab22d6c40f0b5920ae1e48163081610bc23345b9823a16e2413c0b1010120961b881750929200626e84350792142c2848467100202a40e181370e6a077240fc5cd002a1cea408c73b03cd1d7e0e5875e8e1b018c02a46798952103c35541f783ee0f5c3a8442d87ce1332123c70d0c0d06ee26d81bb085a19e2007c00f048d20160b087309007033c082433d8df6019c164833c843f0f8412a821e8f470f2440a83988f3710e40e6850e870f0e1c3d145f3870e17ca351c3870f35182e1c386a28b7716ec3054397872e182a1cac3950c151a9e353860a81f703ec30545218a42182a1fac3f50c1516de2db860a88eb11d430542398472182a3f6c8310c1515c62b8860a8f731ee430547eb904a182a33dc67b0c1517362e6860a8fcf201430542bd870e0af23a9c7530c151f5e1c387e686df0dbc30542ad855a182a3e2c81f0c151ef6415860a80db01b430547bb904e182a3dac3870f690bc61c382f08d931b2430546e18dc2182a3d9c7b30c151ebe3f6860a8da71b4c30547878f0e182a2d5c5ab0c15132e265860a8203040430540f981f2182a07fc0ff0c1510de21b860a87270e4c305443f887e182a21dc43b0c1510be217860a86e30dc430543e7870e0f9a1c8c3910c150f061e0860a8b030e1c2c043c98792182a1e1c3c30c150f361e6860a879f0f3c30543e9870e0fa21e3c3c70c1504161c3810488830e1c2204107870e041a1cec39d0c150e6e1cd860a87330e643054435886a182a1bac38706e9082e1c3820a888b0e1c22243e5870e0f92104c3870411196e32d860a877f0efc30543c5878a182a1f5c38707d519f633e860a8d3b1a741be47a782c60f54236404386c6010a3aac3670ea91e8e0a184448e67006c03387330d3602c237cc4dd039614322f9c39f0df217ca03ec0b100fa1a6a399c2cd0e651e6e12a802907c211ac40186e88ebf058c3b586dd01621d7c36347778bb21702361c2cb099d09be24e83ff07660de211ec23d0401018e13780630539153e24e854f074d19e63bb850308f619e22dcc4db03421b0c04180850b711e663398602872b0f1421a83948a9f101c2a7479184ce09943c880a308091dde3bb85028f1f13943c744b5896a18121cbc0e9019e0e5a3cbc2930bb510a621480ef071d04f6285813d07ed1dee12f877a8f0713643a0477b85fe148a3a4c25508d5014600180508e7b037c3dd442586460a421b3c42506cd04960d1813d024917b616d87a48bbb089c115841e8843089c11584208bb31a74388409b813601ba0ccc1990bda06742ee4199833606642ec471f819e1e621c6c4b5040a0eb41c645a58b1e16a43de43858db20e1207dc0fb0b490d8e1b181970c251c7642386108e2716cc30746f1805a070c3f54217893e085a374c2550dd11ab618f87aa8d4f102c2d541978336065a311c7270ef6102c321409d813a077210fc019043d178618f812c8aeb0f7426645218d5a10743d741978c1e01cc01881968a2f1c443d3812c87eb0f1438e412787ea049a1b1c19b001504760b7811d0d850b1e163836306fd0b1e17e87828497180c021c00b0962010a0fac28703ea08b2005c60f0a2e178403981970e26181c00e82c70f3614840054025804a15d4125438588260e121b3c367071117ce34085f30776188a340c3a9075617ba332c66b0bd1194e0c885fa8017002c301452189fa1484408464b884e0ea41c445b7877e16da2f0c60f0bb619cc2f046198a2618322f0c6030c1e002c25b85210a2e1834417860a8a2f145c3084405880a0de22efc63f00ce17822cec08d00ad065e0cb85e8858f0b1c3d243a189420e82291c3a50a450ab625682ac885712f42154419854a106202fc4bd00bd001e0f88006841f128410743a1854e0e82291c4a10f4513fe25587d6898312f43cb442b874a1a9a20cc4b90f890e06260885083fb12f4340417d89361cf2096c4bd10b5029625e812c8097181402c872c8043097c25086f10af208142c2871f02f9002e021819b0096183a003c0210016001c2ce404b808601cc0cb85e9003a0e02021c51d0e921864290851d0e92193c2ef866f008603ec37b8189014a01e440240438e920784291851d0a42145c329866f0c9e177c0fe84110952199407180df0dee0014021804b0366138c24a41fd8e92148c28e85210a2e194c337864f0bbe19140fe862705be006c1f0825108321bdc425822283fb14743a4864b0a46145c329866f0bbe13f4139820d03fa0824215885f10b910ae1b0851d0e92177c29182a30592181410286f10af21614336885b09fe0e221f6c42b07d91d2628b852310ae176a388c2a70de116de3a480048307060c0d941fd8c9608341cf83a50752191432784110b6e07f4114824d0f6916de25483d5082219941c2417d8cda0d840be87110b6d217e03386fb0fe71a943f946638cc618fa42ec6630c09216e12f82a70f95216603080048d030e94340485785c221563d286108f2f) (q (ReplayFast.packedGroup 6 0xfce00280df07c905a634d80b1021e02040b4860e82c31cec0b0869b01620d4c398812b012618920b4c10f05b605a4170410f821e005439d818a82d31a6c05883f3037e05a40b186df07be180c409811901d6189c32081fd0c91189e30281fd0a2a191a0b4c69b01620fcc35286390c4e03ac0b4462b907618d2313c18902ee01521f9c1cb0ed6045c3c541698c2606fc10686050a3e05a41f94625804617de12087bc888718341ea860887e7189431781fd0c850e5e00d82df01010cf60f387f10d2106fe40f865100521f141e685ab0fd6196c40a86f7102e1b8c0e5862701ba0dc41cb844307de0fcc2fb862b037e0cf2315c4ab0f720a0427d45f78fd6196c42b85f70c19189e40a85f98dee21640c445f78c8a17e428c86270c7a18c43bb85f68bf318ac32086350eee17e2322c6450a321922328c6f70da5193e327852f0a3e1952327c64f0a36194242fc0c3016600b204ec5090a1a1cd40e1814301392046061825306b51f96129835c863b025c18e47d1867e0d623e5c2d104a20d723dec227049a0d64054833e8f23064c2f44195832a176a3c7c1470efd1dd62fe81ab0bfd1d9e0b1872108ce006c341885e826b1cec06282e103ce007c267802d091204d40c24753818a079a3a2c45f09f5083e12f8205041d02e612880b905be0d721f8c73b0e8a0fc2387c2e10d511c16255831109f51c0e1988773053116ae3de80610ff50dbe09481b281af103c2d5875306de035c09246eb816a0ccc1ad46a382ca1a8a33fc1370f1d187e29983308b6f0c5427d458d87ce218a2bbc11f0add15c63b384688ac302d4063802c86ab0cac1aa404180821dfa2a9c25706b51406366815300ca061c279c18b02ea04121a9c25706a62042278c3e10f95122e198850c88eb0b743b9820687a30c241dec315045908e60a38238803f009c00f438d80ce031404086f7002e1cec375433d809e06d20fbc251018e02d43c841b984d60c1c2c6416f861e0c1c11641478082130c0b4804109861bf400585ff035e010437e84e109be123c2548709045a051c2fa85e90e0a18041cf83d1078218340a4816f0bb6133c41c82e082df109c25b8073002606442fd816f0a3e091a0b7c6050cfe0814075838f0aa604320a3c04109e2122c0fb410b809617fa020c00d008217fa072c44508d1010637e80410097010c301400d8c1e137c270822d0dfa122c254800d0e061b6a008c6ef0bb500360d8804108ea138408481af0bca17d430184dd091a123c30081930dde17ec2ed80e5041206e430282050096161c00686fd09be138408481af045a1804020860309620ef40c985fb01ca123c24684dd041206e430282050096146c2c585590aa213ac27884f30bea0ad400884e30bfa08bc0a3847d02de05c40008577071a192c085861e81cb06bc38484dd09be123c24586d301ca081c03385710009039601487090b6e110c072839c828f180426e84e1091a123c1048147040a18140dcc6eb03920cf20a3c1b10bca06bc2fa84e30bfa1bf4258848f0096163c2c585610ab216e40dc85010fa1012e10480410c06180415a86fd096206bc38484f309e21374270848d091e13ac02588030eea1b6a025c02b038e0cf40258762802300bc00881470e761b4c37581850ec618140758059040a0434387872c81cb033c07247758c0206243718059040e1dd430241b9836e06e40c285fa8efb09341ae447588ea17a23bac7e50b6d1c2600180e488eb1aec30786fd08ea1b6e28c860c88eb13c424583d502c61c243a843d988ea2054380820682d31e743074051805605a2020c0410bd20f64307877507b212a435d83190c1e1b6c020848f036206bc07280cf00a201ec0c486d9832617ea1ecc3d90dfa0f4441c886a87b3137c27086d90ef9010626f84e10db2122c02084f10ea101061ec80df02221a2424780050bb601040c4829290d712a418882790db51df6245877d0ea121a6129821c85ef0bd417b486784a6031c1ad47438d9a1d0a432c24d061e0d52425c2570d7100e61ab803906a92016198853883eb07d41a0840b09f51f2e128846c8edf083c23d876e8f2300b4366843708d5127616f80c506b90b1e24e82c68b4b12743c84021897a00820ddc4bd03750e161138384897312f42d241f585a207d2007c2bb001d10a625e87ca87570eac214442589721092325c4b70c951c861f087208c0f0304402434185a2212a172c34105c90ba61a082e881970d04065431b86820c6a173c34105cd09661a0825886770d0419d435b86b6181a1acc3590c0d0d5e1ab860686ab0d54303435d86ba181a061c0c30c0d031e0638606816702cc30340b5816a181a195c32b0c0d0c2e185860686130c243034307860e181a062c0c50c0d0d3e1a78606857f0afc30342c98592181a162c2c50c0d0b7e16f860686a30d44303435386a6181a12bc2570c0d094e129860684a30944303434d869a181a1a5c34b0c0d0cce1998606866b0cd4303432f865e181a196c32d0c0d0cc61988606849b0934303430f861e181a18bc3170c0d0c5618a860686270c4c30340b98172181a05ec0bd0c0d0d261a4860685ab0b5430343118622181a170c2e10c0d02fe05f860685a30b4430346d5885e1b52425c48d09be13840fa4769878a212c3b484d290c70e4c0c2472182c61c82157c2af0f9d21861e284850906) (ReplayFast.packedGroup 6 0x99402e856e853f1aec382428b857e19d2110c431044214e2136c1ed056a09dc2bf86691099098e3ff825880970dc407f87870095092e0d885fe847b142428581cf067508ce16283310916219c35c41f7862207dc3e541b985a206e20d1c43107ee068c2854183857e060a110c50b01520cea107c0c102ce00f20fec47b04c6101416341bf828e06fa04cc815079e02620ecc79b0ac20d620e8c0eb0eda20520dfc4a9090106ce18081d8830702fc18987bf10a608cc1ae418184f2133a0b4c1cb0ed61f7436683351035058641b812d063e142421187c307120d0c3f1415783961434287848f09ca1d842204113861a138413584fe8223072c350850f09ce0cea087c56103cd03ee351873a8137124c13682690136061a07ac8090565039e06381e681bb081421385030bae17542b68559051611ec32540d588420cfa059c4d9022502660e4873b0d221c9203dc3d90ff5019e196830906b1012e103839c8087010c05980dd00960354087404b8166009c021804b00e60264125861300ce180c304828905c20b7c30786010a62183403d80fa81bb010c05980c3002a009c02580730132092c30980670c06182414480dd0c1a03ec0a88257041600f411e821f0c02038c03dc06700f607f4352800501d61ec2071c0c30c61037602180dd0a62183a06ec2e10f4a14ac30840b380e6026412586130dee1b1a04cc04b008601340278005016601dc06e80e3022203d404c84c302ae0b54073822082af094c0b040f58ce6183a04cc0e30132013400280f50232039e0b280e6822302640598065009e055c3f3860f01cf14c430640e3809a0014059806501ba013c016807903a206ca059c099009a0014027804305aa01e40878081016600b406e8182813301340028175002a1b1c309851d0015012e04c80df000a013402540998086184c387860f01ce03d4002817700c21abc36380150186026404685310c1a095c0a880e30d960ddc306844302a2104c23640e78f621fea021c04301cd035603085be8087010c2f6818080870354030800501ea019407386030086184c0ba86c7002a211429a860c81cf14cc30740d581aa1a5c29d818681ab035407a80e70e6a026442186030602019c00a88150512082c299860f022218040b481818a5a18420b4c2a5102618343ce8245041e1822088c2e30d162122073c8430221035635285f880cf181403386a501ce0b3406a8209102a153206ac60501ce0b3c06a860e8223180c021861281ab181407382c30c060354302804300ce0444150861f0c25044630280670fe5039e30280670d4a039c031800481cf039c06a85330c0a1bdc371881504121af430740e781ce181403382c90dee1b8c07b8815021e1a4c01683970152082414f410f802a030c04040e79082181206ac0790bfd033e0f686f50afe19a424c40998c72179203ec12901cd01e603e8079021d01f608885e300fa05a403080050222045c3488119019e0f8403f809909860602067c1bf00fe033c04c807d02d2018406f827300aa149c0d886470cc618a204cc07d0222045c348811900fe130c0df80c50132037c06a83e50ebe08661bf8753067e0bbc39d825706b9035603e816900c2033c1398055018a0cf439d80970fc9026603e885902d101f608885f900fa044408b8691019e09cc03f84c301a6037406f80d504321c843af82e50ea60d4c39d87310bee008c0d88099095e0d6417b833e8433037c08881170d22046403f81bf09860f9416f81818dce072c327416184ae0f92088c11101ea2162088c111039603dc058808100fe184c28c860d0a360582088c18701ea14ea067c111019e180a0b0c2c902c1033e34480cf0ff21a0a08bc1c90fed044608883e10c06013408b82bd0432060215ec1bf0e66082c16c821d009a094c39d857c8433072c2be4117809a0b641f080050432045c0c081cb0dcd060603f84c30c9d045e062828506b904460888181057a01fc0888117098606fc00280d301ba037c37183e50ebe18d428d8511018a1d4c319873b0362095c3128606857b01fc0bb80610e021a6c0c58781016218d4040851b02c214643174181809a0604002807f037e130c06f83e50ebe184a0c0c04d03020b5402782bd00090dfe06287530aa61cea15ec0c5022e01fc26181bf01ba037c1f287530e76095c110c74706b9060628d807e82d31a6c413407f8c1e05a403f860082d306fc00d873307c6134434582e30416088203fc07f00ce1a6c08780b1105a020203fc60f02d201843fd816900ca0fcc03e807f030206fc348876b057a0b8416d82a300b20dfc313862b040a20dc39641818d2221140c081e680d70d841d2806a86ff0fcc03e816900ca1a443b582e1037e18b4320863703da12841b083a506fe166c2a086f50bce06c428a863e87e705a42ef807707e5189e324851f0c85177e03c816887e70fcc39d833c87e705a4032869100c208340df863d0bbe00141f986828bbf189c31e816900ca1a440df80730d521dac322804f0362177c32086bf0c69177e28f85df064618ea322c16900c219cc02a463d8ae6183a313c16900ca1a44030833d0396060408c862704ae16fc318c35d012e1d1a313c16900c208340df807307e619cc35484cf00aa128c04b8357063e177c32086350a2e19222efc6090bbe144c31d85170c5d177e2ef85170c65)))) (q (q (ReplayFast.packedGroup 6 0x1f64013832500fe176c00b85e9099e120c1b185ff04ee202c05740278dbe182414e85ff004e1804056861102c2137440985db101617a411080af8ac206440b485fa815b0a742ff82a70dbe18240138601074a0d84151880f01760ac42ed80ad0eb2180c266866b04f20b042f486050322004c25e82050bf61f740f381db0222108c21c8389015e00b42d485a10b4e179401785950b8e15ac2b68303074e084410985f503e207ac0d385fd09b213bc1a283fd0852099423f85a501de048406640ad8562176c05d80270c020a742ff82a70dbe18241448605054a1dcc266866b05fe17a412781e7015a00a4015880b01961354046854f0f09093e366845d105102b62f481e7049e02bc2fd85e50fae123c056428984e60ac405d8027053a17fc14482e7056617a438581631016043a159c2730562009c14482e70c020a742ff82a70dbe18240f685db101e06443d685fb025a05a418f879b0ac10ac636f80270c020a742ff82a70c120a8c16d82cf05c2180c3bd860481771b7c40780270c020a742ff82a70c12072c0e285fb0bfa13640b680bb0bb60b3c17087990c0a09dc158866481770a742ff81cb0bf602ec3ac82b281770a742ff81cb0bf607142fe816d09b21b7c40780270c020a9c30482a30176181415282b38cd6093a05dc25f00bd009e36f829d0bfe0a8c26182d705961acc1ee857505ba180c2ed879f09061c4c40582b3100e0954236846b004e14340e580b38ca61b3c2f4402787f2009c30285070676079c21080bb034e179405985fc8567130c2ba871309061b7c16b86b107ba0a742ff82a70c1205740b386cd02c617d435c85e9080e143428580a708461e2c33885fa854f16ec1e284850906202c3d786c90f750a7614e81970bb50a760b0852d05c108ce0ae85f482c316cc332861109ba058436f860882c30ddc03f817f05460b8c16d82cf0c02180c35886050ed2097c0f683b906c2081425e81608443184415d87d90bd2004c110860306c617fc2e885670b7a080c1ca806b80d6166c2a086f50b85088630884dd0b66065c2ff8233044209be18c87188467137427e872b032217ec3ef84cc844308b43428220826f0ddc09b85ff02fe08061b185da82ff0b8403f413790aa09e430187730c0a097c1bb86b1054618443e981358afe19a42e0829681cb147c309407f899e05fc03f85ff0c12005c3ac8487041a039410486fb10b9039626184d30e260f1409b407f82fe134c2418489002e0834261807f04ee031407281cb0d4205a42c640e582fe005c1068277098601fc09a84d3073e1d6438984870c12184c26b820104120f9c37d81670c0a1d4c15380e48403130c38984d303870f1430c417f8c12005c26185fb099e125c24187130eb207b410085ff04ee134c1cf81c30c1a0ffc137817f07fe03140f685cb0a26184c27782fb06ae0cc4119860484df07b423b847909ae136413786130bfa166c0e285410916181415384ec838717ec10085ff002e09dc269875903da130c3898487092e15cc1e285e9053a070c0d381a90c2617d42f284d7105d0a762fd84d3078a15cc2f480f1002e083410485fd09b205b415886050e060a743098059097615742ca806a856312fc1c04201802e1d642618713090e125c106800b0c26080415885fd09b205b4295860d10c20824381860504be0a9c02f42b18402005c261800b0c261d640f68713090e120c0e1860d05660ac430242b38986002c3098017041a0cc4381850904120e4426942b183da08ce38883ff07661a720e1c7590906121424b8017041a070c18f8331066a181410386f104be0a9c1fa8257018610a41ae858705f61f820e1c4830a1a07540e1885f0aa50806261852d0e2505fe2cb837c802f133c26180170bfe180438984d307ba04de295860c81fb04dc28540178c021cbc07e85fb0c02134c1e582010c0a133c26983d70c120f8c2f4860d0986125c24187130eb20ffc289825f0c26005c2fe81c50b8a142a00bc36101e212fc26c816d0a8e15742d087fd0322108c2ed850b036e1ae40bf80c1002e1f02100c6010c1a130c36184830e26144c3098529046503f630686010f4a184426983cb099e120c07e82010533144c30942018c1a072c294848a81fb183426983e30f4a0f5c26784a70906122410580fd0c26072c35087810a1a06140a080a7005a04142208003045208ac03782010676193443440fd8a261842034c75906c617fc252860909861c4c2438489041a0adc13b82090e060a6414e84d30c260ccc03483e709ae1b340728185021e03f400240e583da128c25381c70e76158412b835d05f60b3415981ad07f2198407242a584ee1dca13dc5670af616540f981fd04f509de26187130a52183410684a70906121413b85e90ae60f7c15e82d9058d09de25286090772130c389875905620bfc15282770bc90b6626187130a5218341068483090a058c2b983df057a1eec40585810dba201a163c2e7058e1eea166c7410be90af6261880d0e2509de2618713101a130c3898759094a1824294860d0912042405685db0ed21d64252860905620bfc0f682bd04ed02b61588013015a1bd414685830f02151422542c7894a18243ac82a30ee60b2c17f8601074a0a942f282c58dea0af62bf866900d50a9625286090eb202340d485fd0f061e12150c7750c21099610284290522) (q (ReplayFast.packedGroup 6 0x15bc2a48001011200fa02dc017008e176c01880690ee618143ce85e9032217ec26180270c26002c2ff81ab0bfa004c10282b70752109c25b8327065201b4039838f0b5216842d3856b055e0844118824903de016c02c81b7107d016e02d836909b6109c2278451010e04cc08d8296810f15bc2a1841a80e7016407587b680db004c10282b70752109c25b86590e5a13042b2858b01de0abc1088559046209243aa4069803a133a023c031003a0b842674031804e039200bc0270c26005c30082dd003a13341ee8838803b130c01386130e26007430080170a2a0b7200ec031008e17a4034801d0c1901a626180270c26144c38940478986009c30987130c32011c26180270c26002c2ff87130eb201b418285e5017e0bec03482a50c0a132401884a50c12128c03981e7035a17242fd81c906a60d6406a846c80e70ee40f6815d0bea101c2ec837c80db130c0138613001617fc03482a50c0a011c23a84c90062176c00984a50c120ee43ac82b703da1c4c26b8485092e021c0368513048615542b3860d0b7a08141cc80eb01ea051408640698062176c00984a50c120ee408484c3004e184c00585ff008e1d6415b8713092e134c039806d0ace16f405786050a2618341e280690b9217ea057c0270c26130c3898205038501b61dc82b703da15ec2ca81f300d9021e00983b9056e07b416982150ace15ec2ca81f303f901ce00983b9056e07b417d83050bca02fc1ae824304f60852036c1fd04e9011e01386130986002c13b85fe8063129426180270c26002c2ff806d04ee05fa013c0310bb6009c41e807e804f009c30680310bb6011c2ff853505c101b630082e3002d011e01885db004e183402384a5099e0b8406980310bb6011c25280270c1a133c17088190062176c023867d094a1bb430284bd0d16180410284cf05c20a8c013860d0f3a17cc2f486730c0606bc29b85f500da07a4043807308e202bc22081cd0d5a1432057c4710c0a12f410286ad0a1101ce3068149097a081403985650b5e1d9405786a10a1217ec18f80f1109e04b2057c4bd040a0914211844108a60e2409883fb0b4e0c842b6812c810f08a4115867903620c6a039c4bd040a1614336878d025901b6102825f048a1c6c32e831f0aca159c28486f90cda15ec21185fb08de09d2023c0310bb619cc30180270c1a182403f86b102fe0a8c17182cf0c02181429481ed04be184429b813504e900c60568031002e011c13b84ce808f011c3028031002e02b4013860d09860cc40368603056e01cc28686b9018e00e41ad82fb0486021c24b8487094a1c4c381860904060ecc0f683ff0edd021e01884ce80e700c424184ce80db011c30283310062005c10680ad00e6129c3c9826904120a6c26581830fd1011e01880470eb2133a023c03100da011c26983cd051901b602385fb0062005c0c887150bd2161c3ce80af0c11011e0188017015a009c30684c3099e072c2448483094a1c4c26981850d4218241ff80eb08560e4a018c0ad004e1834151804704f20b743b986030c02181401885fb00da1e74252867d0bd21a0410284bd02ae004c18f834f06920cd4196812d0ed6163c2c3858b0b3215ec2e385510ab217d41088213075607a40f78249010e184439386aa810f12f41b3825f093e085c20185e5035217f426c84ef089a0bf41c4856f08fa0da402e8087007d01b605680310bf6072c02387730c0a0b7430082790c060a8c0138609015e161c2b3806d0bd2004c2de82050166143c286881b091e218a059c0ad006217ec023877305ba180430280270c1a09e43018609069e0cd43b585990eee17d2036c06d0bc21d72018c07302f600c414640af8af61c42023c0af0c020b2c02383cb016602b4039814e808f02bc30082cb0d9e02b4039802701760a340e581570a0a035c19d822b088204ec34c8185008e01ba06bc1cb0056029c2798780817717a40568027017502be013860d01ae182405680af0f3a044206bc0af015a09dc013860d01ae1ecc088c5e9029217d429481af0c21035e0138377015a09dc10687d9085902be03980af006217a2057c0270c1a091415183bb002602bc30481110b62035c2b487cf042a18140f682c10c05044605786090026009c30683bb015a091429486110222180c0d985c282230b0427e84dd0556114c211823d044e08ac39581af083d035e05786090026009c30683bb015a09dc12282a30b6a16c42ab8569042a07b430182c101ae04443088121061a0c6411e843b0459048600981090d5606bc2ee810d051a03ac0e586f90316029c19d4111804e207206bc0270c1a034e26e8818815f19f4013860d015e02b440c860d0b6215a429f82050c0a137408481910fae17ea057c0270c1a0eec08480ad04ee09141068073015e034c21184530a520fe430886ab09ba06c406b82f1063608a4220860b005200ac065876b0519035e2cf83c10a421f22069c67d015a01cc10682e70212009c14686a102ae123c14a8780815f009c30680af103102ee0c885fb0d4204443ed8156815f004c013860d0776042412280ad09ba02bc22984230d42194a057c1af0fde137410682c1040e181413b80270c1a091415184fd07f21124355872b035609fc116823d06d6035c21e80d30e12200c10287cf02f215940e5873f0cb102b60cb85fe804f009c192807f0bb6) (ReplayFast.packedGroup 6 0x39c234835906ba06dc211831f052a140c057818880fb176c012c0010ddd007e000882b0ddd0026025800910560a5c20584df04521c1403387ed01ad0026062804b03620a5c20584df0e0a08a400482c9003e094437586cd08d210cc01680230b21007e104870c8013012c20584df0e0a180c025840b09be1c14000825d036204a414b807d00f217a404e86010c0a000c00f80c50452184c22380830d9a049c19f83530e760d6423482fb084600bc011803d0012081415484b102fa1eac2bc857f065219b42a8838f0422084c07781e90049020e03c8082813b01e406281b10816137c382800304a20b7c09180838056045c346810480fb0a5c0d885e50816137c38286d9010617ac30a805300e601f430b40838006184c20584df0e0a000412e86d903c213ac04185e90542181402984db02da0aa412f80730c02017c30440838816137c382860280e7102c114836d0952020a033c251078e1b52029c16309e1012e094804b0ef208b418a80390de60c541268003018a1df41ac82c9067e1ef405381870db1012e3bc8003000208b418a824d0bd2058c236846907920e1c22281410ea6176c01c8185052500e6244848f09f5000e0018039065a0d9201cc04b0072076442587f4809713e4001c0730072014c062800300ce0ef401c804b00a61374000877f03b201ac19a86cd005a11a423684350a0e1b741f4405380721374382809d00e6012c2b080ad03b2014c19a86cd09e217a2056c0730072012c2b0806700060ef2039c03904ae1ae426e8072813b176c000847280e71fd419a883080a700040ec835d06620baa025c1530ead00e626e804b00a600e418a824d0efa027442f80728073000c01c822c813b10e407e84688073012c26e803880a7012c26e836500730cb4184835700720272025c04b065a0d940298073815a176a029c5ff00a62004000866e80a7012c1a486ab09d61c7426e87050c06012c19882df0c0a0c7c28b86008097137402583510a12115c039404b8bfe012c00183630bb6030c1e883588097000c1e884dd013a0d62001c4dd0862142426e840b08622014000833502561b5c234867f02a200b401980030692014c35383f704160db40254053866a10c4205812b09ba03ec28580d101e5012e08383e8800710c4205812b08d20cd426e867f02a21b3407d86d70e0a2014000877f0d5612141fb850b034603cc0ee836f0006012c1f480b900a504ae19a840b09ba0d2c12b86ab005a121409e4107820e0872094c0010c1d00c601885fa8017002c30e41278d9a1d4a03ec273011a0ddc02a800300f904961af83610f45017600a805c82470d74368835a81330c2404c412187c203aa05fc0bf0bc9046e044807a82330a1c0ff8227049a21943d0835c803f031400f86cd0431011e02381188223000c0bb885a821b1ba411d821e820f0a143e640e38252038a07dc5710be90146094805081eb04a438440f382520492078c129024d03b62cc85f481d704a411140e9829a17d2072c14b0be9008e094802281c304bc2fa40dd82aa17d206bc12901d1035609481b481a710342fa40cd825617d2060c1590be902160ad85f4807f05c40428267007e163c14740bb84a20f4c23640b390be1df200ec311095609a400e40af8b460742052c6a30e2d02661958356811302642e6408781f60262041c3d50f9101ce03986aa80ff057c2fa4075882a17d2039c04300e6000430784830e7a13ac38e83a30956180c259850d036e142421186b9038a059c37c85fd0bf601d430082b503da0a4c0c985db0bd21604060801508b613dc0d781d9060201fc2bc827c80ff17d401e816d005e02341b0855f0cda0e2c0798523004611e4130822f0342067c041857680eb120c28686f90e7a17ec000860f0526064c2ed85e907c21602039c5e500e306c4021c0430bfd009e128802680870004307819b0bb60004307818f1066010c2fd406d80821b8432f823880d7094424e406981c217d202ec6c100e1016e12c87d5005200d4023c683020d00c600086570bfd009e42f835a803b09441aa81f4802f000430780138a221842007c19d0bd1000600e80310c1a16ec00e800100d2005c023860903da128403f85db056e0004018860d00da0f7c2f4801306c20e9400e8771040a016a000c0010c0a1a1430180470c12005c26180270c26002c2ff851500d61842000c07f0bb6005c15d80310c1a01b41ef85e90026011c3048361074a009c30984b70986002c2ff8323032208142fd807508521c8c212847f04ce016402e80730d6e02942fe85a90b4e06ec2b5800f042214f42a481f103d608940008123019901d600b807f0bb600c4306806d07be17a40c885fb008e18242c58559014a08141d2807300260aec2a882130b1e15141a3807480ff009c30980470c12005c00e817f0dda01fc16d86050c06081441b841880db0074266404780621b7c3064031808e19f400b80270c2600c43048513026d011e0188017003a009c30980470c12133c3b982790c0a0e8430140478062007402380698302180a023c0470c22009c14c405b848e1812023c0470bb6005c15b83a9004e184c21384b70062130c00585ff00d21dcc302820504be1e742f48013032217ec0d585fd09b6016c21484b901ba06ec2c581bd0aa215641578211071e192c1b38231049207bc076807308fa))) (q (q (ReplayFast.packedGroup 6 0x8fc018804302c61d4c0948611045a039c28880030132038c010825701c2181a018c08f00021e5c069822b012e118422f808f008208fc00180310ea6031405482d50e9e0254398801701c7029c052802c815303141ad80e3015200b400b80a4812f0104069800301d6058c3a9846b04ae070404b40eb811e00c2055c3e104a21a1a047c0410086058c047809103ce043c1a680870171023e000860f00fb14440018610808301f4055812901b2000c020808f00260242047c4930e6e049a020c0c50006023c18382d500821d4c093846306b6004c059404185aa0314048873b0392095c1ad80d100821bdc37d86e3009a082407f8004811f08fc001808f05de0c72047c0c5047e000c30880eb0ea6049c2318065011d03ae2888090815720d409440978042025a047c35b01560b5404782f30e9d032604880c2809f01b4033822c801b00341e4810b0dfa01dc060803581220432006c10b0dfa01dc0608297014e1b34052802d0202003404880c908ce1d34235840b09ea00d411682f50146081c1cd804f01d6040a086c12901b31b642f4406380c60152027c37101b100360018147009e10441df804b085e0032085c003020f146c0944101878e1d2207ec05f00e2030201ec253007902f605e80e706b103ee06980fa81e7021c06040cb810e00b2046c08d019503be046831a80ab023402a4023811a008a045c08d011502f605e85e481d30c5c2f240e78616179204ac0950bc9024e04985e4812f025c2f240b7816e1792047c08f0bc9035627e844481a313f419f40c98a12184a061c50d0c25030628586128173143c30940b3866a184a057c43b0c2502b60ea8612814f073c30940a5839a184a051c3370c25028619c8612813b10fc3094099838a184a048c1cb0c25021e21c8612810710c43094077886a184a039c5070c2501c60e9861280db139c309406789ca184a02fc4e90c25015e0b2810c804f0b7c013404f800201b2025c4a90a410116255826e80830b7c1c6403f85be204201cc1650dd100de001860c805f0cb43094021811a0352003c4ad03720b440fc83d3081208b41c28491000d007e1988612803b006c0b18120801b098c232400984aa2082003c4ad061e07ea001c071000e015c09480430012138418484eb003e13ec24380030d9a058c0f1832f0bd20be40c980a10ec617ea001c00909c20c2427d8487090a00e40018613008600742fe84db001a0b2430280070c061e2415180c504561d4c0db8021005e11b423483590846050c1c3831f0a06077c1c985d7031215b43a5402f80861d4c001861300120c2400e85fd09b600341648605000e180c12f806b0c0200040208609040e0a8c12e825706a600b42fd8143027e05b402f839c80430cbc33b401f80120c240218001008218240358601076a00341648605000e180c1fc800a803b06ac021400d808606ac0008009061201040218007018a01ac04c8357065e1b341ae8257025200b4103825d0006184c3a981c7028604fc30486030bfa181430085fb09b60aa412f816d0326017c33385e8800f010c000800906120104003806b05aa044a003c00d000e04a2006c4ab000200241848041044e0afc00e8852800f000c2ed8043001206c418480010dde0a4c00387cb010e02943f480b50d69001e00186130012138418480430356176c2fe84db00021bbc0b186050082182426284c705261a7c25881b10bca1c141fc82970226081c300801f06a6049434d8021000e15840db873b06b200bc18f800d06f2164c2af85850b9e16e4281847f084610a41e48686801b001c176837b0b26157c08e85b9001a05ac428400d89b608140dd841b052200fc2c4800d0145008602180010dde058c34d810e803f0b54022801f065e158a00fc2d50dc9003608f83ec801707b41be859b0a821a3a004c009001a0634010800b00120d9400f870509c6013c42f836f01d100360058021006e1a541b2801f062200e40068185030e04044114021800600241b2801f06220a7c126803906ba0d6416a82bf067e1ef405381870319002e001861300120d9400f8311053e09340068001001611b423483c9086e066416a80b2803f0024033400d80060004004800d00820c44025400d8012003400f8009045a105c01080678006012e085861280430d04382401f8006184c000800900160824006822d07a2105c00f860309561c14246804b02320b542ed80210336092a010c2090012000c006822d07a2105c000801f0c061c14246804b09c609343da83e906de03042348445005200ac010404b857e174c3be809100ee1fa2010c4ab0012000c08c82d501921f4200fc0090006184c139810a801b000c309840b04520a7c08540098252002400f800d075e17a2006c009003e00841cf8001009612a400685210472019c116404b803e00043ca800880430e7c0008311008200840fb83b70bde0ed42f8402187460ebc2f8401f80120004223801f0622010401083ad0746188c02986208043058c004839f10561de4010401f803e20ac3bc801f1056058c004839f004311b4126822c803f058c004839f088e0eb41d1862300a611b4310824d00e608b2004c04b0816137c3828129035600242ed801f00fa014c039870500a60ae40b180030c2612c400086030bfa180430484db04da0bec01c8293004218141f88257018e) (ReplayFast.packedGroup 6 0x1834036c5250c210036094800d0085014e03b809900da08cc233404d813a027a020c12900a61bdc020804d050202b2026c04100a602ec02680ab010e13ea05dc0ab009a09ac41280c680a7014c06c409f81f2027a029c05300021e5c02080ab0bb602ec37740c7800a05dc05640c1810208b2034c0690c190106000804080171e3c0054007800e002a05ec7a7001502ee156800a816316b400540af8176002a03dc07b001502b60df800a8157051c00540a58372002a051c5ab001502861e1800a813f19ec005409b8b3e002a025c04b001502661df800a811f1d440054015802a1c72045c7c90015021e393800a8103103c005407f8706002a03ec0df001501d61e9800a80e71074005407186da002a036c075001501a61ea800a80cb104400540618952002a02fc1f9001501761ed800a80af0f5c005404d895a002a020c0430c22010402e804d00be024402b80f50e3e001202fc5110251017602b801080b301b408c40578236002a020c0410bb604a42fd879100a7211c005404d80d2002a00ac3770017002c00a85190251006e00d811e802b002c094807d0252146c005c129002a149c0054047810e119a00ac611002a0a5c021400d801a008200ac00b0252008409480150086002c006c00d008d00e624786d2802b002c0948021025200543798129001600e4023c52f0c1900e60218015025217a42ed86fd0986058c149809103ce1b9c01c86030956026c29d810a8073010c09484c3002a182400585c30bb60a4c02385e902c602440f386fd0192027c0168273058a180401c805706ca028c10540478dfa02940794015801604a400a80218a4e184200ac129001614bc0218129002a042430680d9003b1bf4010401580861824094801d001618342e186010bd2033c301804d00861bf4022802300a612ac0b180790dfa038c05281e5002a0174107804705061d12026c0430dfa0114255801d04120b0c37f885300a6044c03984f9045a0134140800506e6036c24a40538dfa152c36e80cb018100ee0a981e68043008406a401d801604a4297801c8043021c01f401d8086007401d81290c1a036401f8087015a035437e8020807f024405880a900ca00b201dc00b00761834021801d025202dc06c80910a02079a00ec00b007e0074021403f8c1a00ee2978128804b0284061401f83ae011a005c0430016007c012806f0081009602180250dfa002c01a8041003d00d606480d30129007e005802500061bf402185db00f2031401a82d50e0a0c441ae823706ae02cc00f80f700ba096a01ac043001600942ed80c50dfa00d403881e6806b009402185db0b8600d400f82c90e72015201ac043004a002c00180a70bb601e430680c5052e03dc30286090c061ddc300403380f2031402e83510692014a005c1290986004402180250dfa043406480b301aa031404a8139005a00ec02f810d0086031404a80250dfa032405980d5027200b4019803b000604a41d88119006a0344304860d08021814301803f00c2002c300403f8dfa034430282a90006183425a8315069208b4040806700b203c401f860080bf0b54188835c806b00d40214053818e181c1ac82410045009630880250086014c03f812100de025406e805f004101fe0298129004a010c045860d02c6130c03f408b8a4a04a203fc1e7018a1e5a02fc05f00e31a4405980c280a701fc029804301320082029c0710086038c0638025014e1a4404881290986024c12b810f06b60d64041801700a605bc04786910116031c066873081270214094408f85921e5a03fc0710086038c0638025014e1a4409485250c1a095c0878359017a020c074822c80e3010c04c8071004201cc017807f0251022e0638691098602141758257011d01fe0218085014e038c12b807f01f608b2042c5250c1901c602180e3004a029c3488073003e031c09484c30a4a183412b80ab08d2023c00b81030d220bac0498730808300041494025804a182402080710086022c2ed861b018a02440f3808501da0394328806580ca045c0828175030d022e2ed81290086022c292860d04661d4a045c09101b1019e03380af018101c60bd810c80c3094c24e4051818a02440f381230042014402f81730d6e01c408c8061011503de3e3839681e30ad4102870680e3017c07e807101e20692013c02b004d02b602f80ad01e502d6037809501ba1a4401080b300be0322037c09100f202d42b080f70d3606143ad81770192007c0374123824e008403286b6804f02cc0134121817e02440f381630d2202cc06180b9091e019c3058816809f058c1e4804e823f1b0402a411d89c21ca208cc02f0191023e047835c822b01cc1ac410f86b2005c234404f80ee11ac3a68257009d042e24a80c101060dd2078c0f10309040e09480e30122095c2fd835d05aa0652080c0030db501a6034868880fb01f430640eb80fa03aa07fc0c506b503ae36d812881c3031400a80e3022a079a06bc0670185035604880c0809f038c027809681a702cc34840d1803e030a054c16703cd025e03b80c0812b02440f3403f84be126c16f803f06ba0c7c17d87a90d89023e00b835b08d20bbc068807280830ddc06b4031803e0a2a00bc03108b20fbc22a808f0082000c000879700861d4c04a801700ed02560a180d5008e005407140318002023c3cb80410006)) (q (ReplayFast.packedGroup 5 0x156c2e180610156004c00a400d800a003422380c503ce1a4405980b901ae182a00ac03300fe13ea009c005041200c4164806280230024007800b001a13ac036400d8c1a0364062806902c600343a9400f8016003c3cb8003800a002402c80070c22005405580030032021c00d80130e0a0fac045400f8012002c2758797001e02d4008400f8f2e002c0048121002100360b180e304ae02f423580170229002e0758009825214bc09480050042041c005800900f20072004c0090041002e01081070156183400587970bb60354064808305de002c032822d046a02f4007400981b20014003860d00d20194005816308da08d402d40078012001c02b879e801304a40128007001a00dc28c80050012009403c80c50046001c2e180ab0122035404a813902220152006c025004600240628007001a170a012c1290a5e0014004802500f2001c28d801d803a1832012c0090a5e183406c800500ea001c0328766801304a4003800901561e5c012801b0021009600380090201008e0038019015602940608704801304a40028023000e00942e180ab0f2e0324297860d001601d400482ef01de082c174821a8013001c055806500ea0022011c005000e00942e1802301561e5c04880d5002202c4305844103ce00a4015808c804b00942ce85c3000d009601280108047017c00380750045009602f800700ba20e4011c0ab00ca0114047811d0025001e0038610803701bc01a4007804604a42928006801b0b7c00d80d8800f00140108007004a082c306802105be0034035825100ea086c07f82ef0e9d009601082df0c1a01ac1288024800f001c30640258dd6005c0124023801a008c2ce40258d9a02ba011c021000e024a010c0010041002600480e3004a008a006c00102521844010802f0a2202fc16f800d010a01ac1288075004e1d0a017c1290c2200bc0848010805f00842f487970a220482016c005012201e401d803e80471b34023802c80430084307401380e208b2002c0010c1e004c0028023014620d2009c0050046004c01780a300820a5c07a8054805f170c009c0050046028c41a8023000a00bc00980790c2200e429380508073014c042402f800a008c05b801300ee024404b80a90071008e04c802f00460012017c00500f60042011c0890021003601780e706ad00160948043001a013c04e800501b10066055806100e616da002c5c3052e02ac030804101360284026804b0ac2019c05380e30d22006403e808b010208b4184802f000a09c402480ac8033008c00c803c80cf02ac0618067005e08b204ec00d0202013e06c804f0085026610085fe809f0034009804f00ef) (ReplayFast.packedGroup 1 0x43000204a4004800b001e001400180c5005a0212002c0d9000a0024005800f0022001c070800d014e038c348801f0c22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464210 : (runProg 6 (evenMask 217) (s2464210,get4 s2464210 0) p2464210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h64 h74 h82 h94 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2464210 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1763 u66 66) u97 97),Z2766,(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z597 u92 92),(R u74 Z2150 74),(R u57 Z2929 57),(R Z597 u92 92)⟩,⟨Z961,Z2342,(R u64 Z3220 64),Z961⟩,⟨Z1384,(R Z2567 u18 18),Z3713,Z1384⟩⟩,⟨⟨Z264,Z1868,Z2804,Z4108⟩,⟨(R u71 Z742 71),(R Z2222 u123 123),(R u57 Z2954 57),(R u71 Z742 71)⟩,⟨Z1034,Z2383,(R u64 Z3273 64),Z1034⟩,⟨(R Z1470 u30 30),Z2648,Z3786,(R Z1470 u30 30)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u101 Z1940 101),(R Z2855 u103 103),Z4146⟩,⟨Z801,Z2252,(R u57 Z3015 57),Z801⟩,⟨(R u71 Z1174 71),Z2435,Z3337,(R u71 Z1174 71)⟩,⟨Z1581,Z2675,Z3861,Z1581⟩⟩,⟨⟨Z522,(R u57 Z2070 57),Z2898,Z522⟩,⟨(R u82 Z897 82),Z2268,(R u121 Z3137 121),(R u82 Z897 82)⟩,⟨Z1225,(R u57 Z2490 57),Z3596,Z1225⟩,⟨Z1606,Z2692,Z3958,Z1606⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2780,(R (R Z4028 u26 26) u90 90)⟩,⟨Z618,Z2170,(R u121 Z2934 121),Z618⟩,⟨Z970,Z2358,(R (R Z3258 u123 123) u128 128),Z970⟩,⟨(R (R Z1391 u92 92) u123 123),Z2615,Z3719,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1892 101),Z2813,Z4112⟩,⟨(R u71 Z751 71),Z2226,(R u121 Z2977 121),(R u71 Z751 71)⟩,⟨Z1076,Z2401,(R u64 Z3278 64),Z1076⟩,⟨(R u94 Z1529 94),Z2653,Z3792,(R u94 Z1529 94)⟩⟩,⟨⟨(R u65 Z430 65),Z2030,(R u64 Z2861 64),Z4157⟩,⟨Z805,Z2256,Z3092,Z805⟩,⟨Z1195,Z2462,Z3384,Z1195⟩,⟨Z1585,Z2680,Z3875,Z1585⟩⟩,⟨⟨Z535,(R u121 Z2093 121),(R Z2909 u128 128),Z535⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2272,(R u121 Z3144 121),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1231,(R u57 Z2503 57),Z3654,Z1231⟩,⟨Z1723,Z2697,(R (R Z3981 u26 26) u90 90),Z1723⟩⟩⟩,⟨⟨⟨Z160,Z1842,Z2790,(R (R Z4032 u26 26) u90 90)⟩,⟨(R u94 (R u74 Z690 74) 94),Z2195,(R u121 Z2942 121),(R u94 (R u74 Z690 74) 94)⟩,⟨(R u82 Z1000 82),Z2367,(R u64 Z3265 64),(R u82 Z1000 82)⟩,⟨(R u28 Z1402 28),Z2626,Z3763,(R u28 Z1402 28)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1906 37),Z2834,Z4137⟩,⟨Z790,Z2234,(R u57 Z3000 57),Z790⟩,⟨Z1129,Z2414,(R u64 Z3282 64),Z1129⟩,⟨(R u94 Z1542 94),Z2658,Z3828,(R u94 Z1542 94)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z2054,(R u64 Z2879 64),Z4164⟩,⟨(R u82 (R u65 Z843 65) 82),Z2260,(R (R Z3102 u92 92) u123 123),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1215,Z2472,Z3486,Z1215⟩,⟨Z1590,Z2684,Z3881,Z1590⟩⟩,⟨⟨(R Z545 u67 67),(R u121 Z2109 121),(R u57 Z2916 57),(R Z545 u67 67)⟩,⟨Z926,(R u101 Z2310 101),(R u94 Z3193 94),Z926⟩,⟨(R u57 Z1254 57),(R u121 Z2529 121),Z3665,(R u57 Z1254 57)⟩,⟨Z1728,(R u101 Z2738 101),Z3993,Z1728⟩⟩⟩,⟨⟨⟨Z186,Z1856,Z2794,Z4047⟩,⟨(R u94 Z698 94),(R Z2217 u123 123),(R u57 Z2948 57),(R u94 Z698 94)⟩,⟨(R Z1021 u92 92),Z2372,(R u64 Z3269 64),(R Z1021 u92 92)⟩,⟨(R u28 Z1412 28),(R Z2644 u123 123),Z3780,(R u28 Z1412 28)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1936 101),Z2841,Z4142⟩,⟨Z797,Z2239,(R u57 Z3011 57),Z797⟩,⟨(R u71 Z1165 71),Z2427,Z3321,(R u71 Z1165 71)⟩,⟨Z1566,Z2663,Z3835,Z1566⟩⟩,⟨⟨Z493,(R Z2059 u103 103),Z2889,Z493⟩,⟨(R u65 Z851 65),Z2264,(R u57 Z3112 57),(R u65 Z851 65)⟩,⟨Z1221,(R Z2485 u128 128),Z3543,Z1221⟩,⟨Z1597,Z2688,Z3940,Z1597⟩⟩,⟨⟨(R u74 Z574 74),(R Z2140 u10 10),(R u57 Z2924 57),(R u74 Z574 74)⟩,⟨Z950,Z2325,(R u94 Z3204 94),Z950⟩,⟨(R Z1282 u90 90),Z2562,Z3707,(R Z1282 u90 90)⟩,⟨Z1752,Z2753,Z4016,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1765,Z2768,(R (R Z4025 u26 26) u90 90)⟩,⟨Z602,(R u74 Z2156 74),(R u121 Z2931 121),Z602⟩,⟨(R Z964 u67 67),Z2345,Z3237,(R Z964 u67 67)⟩,⟨(R Z1388 u92 92),(R u82 Z2580 82),Z3715,(R Z1388 u92 92)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1869,Z2806,Z4109⟩,⟨(R u71 Z745 71),Z2223,(R u121 Z2973 121),(R u71 Z745 71)⟩,⟨Z1041,Z2388,(R u64 Z3274 64),Z1041⟩,⟨(R u94 Z1475 94),Z2649,Z3787,(R u94 Z1475 94)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z2011,(R Z2856 u103 103),Z4154⟩,⟨Z802,Z2253,Z3052,Z802⟩,⟨(R u71 Z1175 71),Z2437,Z3338,(R u71 Z1175 71)⟩,⟨Z1582,Z2677,Z3866,Z1582⟩⟩,⟨⟨Z523,(R u57 Z2074 57),Z2901,Z523⟩,⟨(R u82 Z903 82),Z2269,(R u121 Z3138 121),(R u82 Z903 82)⟩,⟨Z1226,(R u57 Z2493 57),Z3620,Z1226⟩,⟨(R u94 Z1634 94),Z2693,Z3959,(R u94 Z1634 94)⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2781,(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z647 u69 69),Z2191,(R u121 Z2939 121),(R Z647 u69 69)⟩,⟨(R u28 Z978 28),Z2359,(R (R Z3259 u123 123) u128 128),(R u28 Z978 28)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2616,Z3721,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1901 101),Z2817,Z4113⟩,⟨Z754,Z2227,(R u121 Z2978 121),Z754⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2409,(R u64 Z3279 64),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u94 Z1530 94),Z2654,Z3803,(R u94 Z1530 94)⟩⟩,⟨⟨(R u74 Z467 74),(R Z2035 u39 39),Z2862,Z4159⟩,⟨Z806,Z2257,(R (R Z3099 u123 123) u128 128),Z806⟩,⟨Z1210,Z2463,Z3390,Z1210⟩,⟨Z1586,Z2681,Z3876,Z1586⟩⟩,⟨⟨Z538,(R u121 Z2096 121),(R Z2910 u128 128),Z538⟩,⟨Z917,Z2273,Z3158,Z917⟩,⟨Z1235,(R u121 Z2516 121),Z3656,Z1235⟩,⟨Z1724,Z2698,Z3982,Z1724⟩⟩⟩,⟨⟨⟨Z161,Z1843,Z2791,(R (R Z4033 u26 26) u90 90)⟩,⟨(R u94 (R u74 Z695 74) 94),Z2201,(R u121 Z2944 121),(R u94 (R u74 Z695 74) 94)⟩,⟨Z1003,Z2368,(R u64 Z3266 64),Z1003⟩,⟨(R u28 Z1403 28),Z2627,Z3775,(R u28 Z1403 28)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1932 101),Z2836,Z4138⟩,⟨Z791,Z2235,(R u57 Z3001 57),Z791⟩,⟨Z1151,Z2415,(R u64 Z3283 64),Z1151⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2659,Z3830,(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z2055,Z2882,Z4165⟩,⟨(R u82 (R u65 Z845 65) 82),Z2261,(R (R (R Z3103 u92 92) u123 123) u128 128),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1217,Z2479,Z3508,Z1217⟩,⟨Z1592,Z2685,Z3883,Z1592⟩⟩,⟨⟨Z546,Z2117,(R u57 Z2917 57),Z546⟩,⟨Z935,(R u101 Z2311 101),(R u94 Z3194 94),Z935⟩,⟨(R u121 Z1274 121),(R u121 Z2532 121),Z3670,(R u121 Z1274 121)⟩,⟨Z1732,(R u101 Z2740 101),Z3994,Z1732⟩⟩⟩,⟨⟨⟨Z187,Z1865,Z2795,Z4048⟩,⟨(R u71 Z736 71),(R Z2219 u123 123),(R u57 Z2949 57),(R u71 Z736 71)⟩,⟨Z1025,Z2377,(R u64 Z3270 64),Z1025⟩,⟨(R u28 Z1413 28),(R Z2645 u123 123),Z3782,(R u28 Z1413 28)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1937 101),Z2843,Z4143⟩,⟨Z798,Z2241,(R u57 Z3012 57),Z798⟩,⟨(R u71 Z1167 71),(R Z2430 u103 103),Z3322,(R u71 Z1167 71)⟩,⟨Z1568,Z2666,Z3839,Z1568⟩⟩,⟨⟨Z497,(R Z2060 u103 103),Z2891,Z497⟩,⟨(R u65 Z854 65),Z2265,(R u57 Z3118 57),(R u65 Z854 65)⟩,⟨Z1222,(R Z2486 u128 128),Z3572,Z1222⟩,⟨Z1598,Z2689,(R (R Z3942 u26 26) u90 90),Z1598⟩⟩,⟨⟨(R u74 Z576 74),(R Z2141 u10 10),(R u57 Z2926 57),(R u74 Z576 74)⟩,⟨Z952,Z2329,(R Z3205 u128 128),Z952⟩,⟨Z1341,(R Z2563 u18 18),Z3708,Z1341⟩,⟨Z1755,Z2757,(R (R Z4017 u26 26) u90 90),Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1773,Z2770,(R (R Z4026 u26 26) u90 90)⟩,⟨Z605,(R u74 Z2161 74),(R u121 Z2932 121),Z605⟩,⟨(R Z966 u67 67),Z2348,Z3251,(R Z966 u67 67)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2588,Z3716,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2807,Z4110⟩,⟨(R u71 Z748 71),Z2224,(R u121 Z2974 121),(R u71 Z748 71)⟩,⟨(R Z1070 u69 69),Z2389,(R u64 Z3275 64),(R Z1070 u69 69)⟩,⟨Z1499,Z2650,Z3789,Z1499⟩⟩,⟨⟨(R u65 Z424 65),Z2028,(R Z2858 u103 103),Z4155⟩,⟨Z803,Z2254,(R u64 (R u28 Z3070 28) 64),Z803⟩,⟨Z1182,(R u64 Z2443 64),Z3339,Z1182⟩,⟨Z1583,Z2678,Z3868,Z1583⟩⟩,⟨⟨Z525,(R u57 Z2076 57),(R Z2906 u128 128),Z525⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2270,(R u121 Z3142 121),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1227,(R u57 Z2497 57),Z3652,Z1227⟩,⟨(R u94 Z1635 94),Z2694,(R (R Z3962 u26 26) u90 90),(R u94 Z1635 94)⟩⟩⟩,⟨⟨⟨Z157,Z1818,Z2783,(R (R Z4030 u26 26) u90 90)⟩,⟨Z652,Z2193,(R u121 Z2940 121),Z652⟩,⟨(R Z993 u18 18),Z2361,(R (R Z3260 u123 123) u128 128),(R Z993 u18 18)⟩,⟨(R u28 Z1400 28),Z2618,Z3722,(R u28 Z1400 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2824,Z4132⟩,⟨Z771,Z2230,(R u121 Z2980 121),Z771⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2411,(R u64 Z3280 64),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1540 94),Z2655,Z3805,(R u94 Z1540 94)⟩⟩,⟨⟨(R u74 Z470 74),Z2051,(R u64 Z2867 64),Z4161⟩,⟨(R Z833 u18 18),Z2258,(R (R (R Z3100 u92 92) u123 123) u128 128),(R Z833 u18 18)⟩,⟨Z1212,Z2465,Z3410,Z1212⟩,⟨Z1588,Z2682,Z3877,Z1588⟩⟩,⟨⟨(R Z540 u67 67),(R u121 Z2100 121),(R Z2911 u128 128),(R Z540 u67 67)⟩,⟨Z921,Z2276,(R u64 Z3161 64),Z921⟩,⟨(R u57 Z1248 57),(R u121 Z2519 121),Z3658,(R u57 Z1248 57)⟩,⟨Z1726,Z2722,Z3984,Z1726⟩⟩⟩,⟨⟨⟨Z184,Z1844,Z2792,Z4041⟩,⟨(R u74 Z696 74),Z2203,(R (R u121 Z2945 121) u123 123),(R u74 Z696 74)⟩,⟨(R u82 Z1008 82),Z2369,(R u64 Z3267 64),(R u82 Z1008 82)⟩,⟨(R u28 Z1404 28),(R Z2641 u123 123),Z3776,(R u28 Z1404 28)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1933 101),Z2837,Z4139⟩,⟨Z794,Z2237,(R u57 Z3002 57),Z794⟩,⟨(R u71 Z1161 71),Z2418,(R u64 Z3284 64),(R u71 Z1161 71)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2661,Z3832,(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z2056,Z2886,Z4166⟩,⟨(R u82 (R u65 Z847 65) 82),Z2262,Z3105,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1219,(R Z2482 u128 128),Z3509,Z1219⟩,⟨Z1594,Z2686,Z3884,Z1594⟩⟩,⟨⟨(R Z568 u10 10),Z2138,(R u57 Z2920 57),(R Z568 u10 10)⟩,⟨Z945,(R u101 Z2313 101),(R u94 Z3202 94),Z945⟩,⟨(R u121 Z1276 121),(R Z2537 u97 97),Z3689,(R u121 Z1276 121)⟩,⟨Z1749,(R u101 Z2742 101),(R (R Z3999 u26 26) u90 90),Z1749⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1866,Z2796,Z4076⟩,⟨(R u71 Z739 71),(R Z2220 u123 123),(R u57 Z2951 57),(R u71 Z739 71)⟩,⟨Z1028,Z2380,(R u64 Z3271 64),Z1028⟩,⟨(R u28 Z1414 28),(R Z2646 u123 123),Z3783,(R u28 Z1414 28)⟩⟩,⟨⟨Z386,(R u101 Z1938 101),Z2847,Z4144⟩,⟨Z799,Z2243,(R u57 Z3013 57),Z799⟩,⟨(R u71 Z1169 71),(R Z2432 u103 103),Z3328,(R u71 Z1169 71)⟩,⟨Z1569,Z2667,Z3840,Z1569⟩⟩,⟨⟨Z500,Z2064,Z2892,Z500⟩,⟨(R u82 Z891 82),Z2266,(R u121 Z3132 121),(R u82 Z891 82)⟩,⟨Z1223,(R Z2487 u128 128),Z3574,Z1223⟩,⟨Z1600,Z2690,Z3945,Z1600⟩⟩,⟨⟨Z579,(R Z2143 u10 10),(R u57 Z2927 57),Z579⟩,⟨Z954,Z2335,Z3211,Z954⟩,⟨(R u28 Z1349 28),(R Z2564 u18 18),Z3710,(R u28 Z1349 28)⟩,⟨(R (R Z1760 u66 66) u97 97),Z2758,(R (R Z4018 u26 26) u90 90),(R (R Z1760 u66 66) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2771,(R (R Z4027 u26 26) u90 90)⟩,⟨Z611,Z2164,(R u121 Z2933 121),Z611⟩,⟨(R Z969 u67 67),Z2356,Z3257,(R Z969 u67 67)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2594,Z3718,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1891 101),Z2811,Z4111⟩,⟨(R u71 Z749 71),Z2225,(R u121 Z2975 121),(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),Z2394,(R u64 Z3276 64),(R Z1072 u69 69)⟩,⟨(R u94 Z1528 94),Z2651,Z3791,(R u94 Z1528 94)⟩⟩,⟨⟨(R u65 Z427 65),Z2029,Z2859,Z4156⟩,⟨Z804,Z2255,(R u64 (R u28 Z3071 28) 64),Z804⟩,⟨Z1194,(R u64 Z2455 64),Z3382,Z1194⟩,⟨Z1584,Z2679,Z3874,Z1584⟩⟩,⟨⟨Z529,(R u57 Z2080 57),(R Z2907 u128 128),Z529⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2271,(R u121 Z3143 121),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1228,(R u57 Z2499 57),Z3653,Z1228⟩,⟨(R (R Z1657 u92 92) u128 128),Z2696,Z3972,(R (R Z1657 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z1839,Z2784,(R (R Z4031 u26 26) u90 90)⟩,⟨(R u94 Z688 94),Z2194,(R u121 Z2941 121),(R u94 Z688 94)⟩,⟨(R u82 Z999 82),Z2366,(R (R Z3262 u123 123) u128 128),(R u82 Z999 82)⟩,⟨(R u28 Z1401 28),Z2619,Z3724,(R u28 Z1401 28)⟩⟩,⟨⟨Z334,Z1905,Z2833,Z4136⟩,⟨Z787,Z2232,(R Z2998 u90 90),Z787⟩,⟨(R u82 Z1121 82),Z2412,(R u64 Z3281 64),(R u82 Z1121 82)⟩,⟨(R u94 Z1541 94),Z2656,Z3826,(R u94 Z1541 94)⟩⟩,⟨⟨(R u74 Z479 74),Z2053,(R u64 Z2873 64),Z4162⟩,⟨(R u82 (R u65 Z840 65) 82),Z2259,(R (R (R Z3101 u92 92) u123 123) u128 128),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1213,Z2468,Z3439,Z1213⟩,⟨Z1589,Z2683,Z3880,Z1589⟩⟩,⟨⟨(R Z541 u67 67),(R u121 Z2106 121),(R u57 Z2914 57),(R Z541 u67 67)⟩,⟨Z924,(R u101 Z2304 101),(R Z3183 u30 30),Z924⟩,⟨(R u57 Z1253 57),(R u121 Z2525 121),Z3663,(R u57 Z1253 57)⟩,⟨Z1727,(R u101 Z2729 101),Z3987,Z1727⟩⟩⟩,⟨⟨⟨Z185,Z1853,Z2793,Z4044⟩,⟨(R u94 (R u74 Z697 74) 94),Z2205,Z2946,(R u94 (R u74 Z697 74) 94)⟩,⟨(R u82 Z1009 82),Z2370,(R u64 Z3268 64),(R u82 Z1009 82)⟩,⟨(R u28 Z1411 28),(R Z2642 u123 123),Z3778,(R u28 Z1411 28)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1934 101),Z2839,Z4141⟩,⟨Z796,Z2238,(R u57 Z3010 57),Z796⟩,⟨(R u71 Z1163 71),Z2420,Z3319,(R u71 Z1163 71)⟩,⟨Z1553,Z2662,Z3833,Z1553⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z2057,Z2888,(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨(R u65 Z849 65),Z2263,(R u57 Z3106 57),(R u65 Z849 65)⟩,⟨Z1220,(R Z2484 u128 128),Z3515,Z1220⟩,⟨Z1595,Z2687,Z3885,Z1595⟩⟩,⟨⟨(R u74 Z573 74),(R Z2139 u10 10),(R u57 Z2923 57),(R u74 Z573 74)⟩,⟨Z948,(R u101 Z2316 101),(R u94 Z3203 94),Z948⟩,⟨(R u121 Z1277 121),Z2541,Z3690,(R u121 Z1277 121)⟩,⟨Z1750,Z2748,Z4014,Z1750⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1867,Z2802,Z4105⟩,⟨(R u71 Z740 71),(R Z2221 u123 123),(R u57 Z2952 57),(R u71 Z740 71)⟩,⟨Z1032,Z2382,(R u64 Z3272 64),Z1032⟩,⟨(R Z1469 u30 30),Z2647,Z3784,(R Z1469 u30 30)⟩⟩,⟨⟨(R Z410 u10 10),(R u101 Z1939 101),Z2850,Z4145⟩,⟨Z800,Z2250,(R u57 Z3014 57),Z800⟩,⟨(R u71 Z1172 71),(R Z2434 u103 103),Z3330,(R u71 Z1172 71)⟩,⟨Z1580,Z2674,Z3854,Z1580⟩⟩,⟨⟨Z503,(R u57 Z2067 57),Z2897,Z503⟩,⟨(R u82 Z894 82),Z2267,(R u121 Z3136 121),(R u82 Z894 82)⟩,⟨Z1224,Z2488,Z3589,Z1224⟩,⟨Z1605,Z2691,Z3957,Z1605⟩⟩,⟨⟨Z581,Z2144,(R u57 Z2928 57),Z581⟩,⟨Z958,Z2341,(R u64 Z3219 64),Z958⟩,⟨Z1367,(R Z2565 u18 18),Z3712,Z1367⟩,⟨(R (R Z1761 u66 66) u97 97),Z2764,(R (R Z4019 u26 26) u90 90),(R (R Z1761 u66 66) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464210 ok2464210)
