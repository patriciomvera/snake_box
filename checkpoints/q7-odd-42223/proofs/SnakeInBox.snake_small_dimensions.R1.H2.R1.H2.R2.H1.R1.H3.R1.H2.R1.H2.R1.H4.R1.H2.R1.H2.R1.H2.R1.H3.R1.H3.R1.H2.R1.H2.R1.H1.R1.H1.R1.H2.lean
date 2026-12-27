import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (lf 11611185285) (lf 9371810785588483047582) (lf 66527500738633)) (node (node (lf 3288473609) (lf 139648446742556) (lf 3288473609) (lf 3288473609)) (lf 129204361715875) (lf 1794253) (lf 2056419)) (node (node (lf 2214797321) (lf 126458065109076) (lf 2214797321) (lf 2214797321)) (lf 864788446778294416) (lf 8120967253) (lf 9445881521099734106302)) (node (lf 35736342749213) (lf 7010609527555859234970) (lf 1843297) (lf 3391779))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 141300197744817) (lf 1117020816129196200)) (node (node (lf 3422773267) (lf 109962706092076) (lf 3422773267) (lf 3422773267)) (lf 130304812916909) (lf 15906480269) (lf 7986667575)) (node (node (lf 10404224882845128286226) (lf 1867876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685041829) (lf 14832853203) (lf 141304358969569)) (node (lf 123705863954585) (lf 4094009373) (lf 1153045214564843680) (lf 3522861))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128487) (lf 117111747322053) (lf 7315693613)) (node (node (lf 10537345173) (lf 1490998) (lf 10537345173) (lf 10537345173)) (lf 4228243495) (lf 14698569875) (lf 17181909238)) (node (lf 85837127537679366701088780) (lf 93696104730989123407855638) (lf 6510321693) (lf 3416479)) (node (lf 2886000675) (lf 69823350956091) (lf 59930162274341) (lf 3408193))) (node (node (node (lf 9887797121270329483268) (lf 1245208) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 15436677319) (lf 131407344877742)) (node (node (lf 10256777031044749778962) (lf 125357211287616) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416622121) (lf 1108007568553951430) (lf 1711438235333132380)) (node (lf 2080595991) (lf 66524279136281) (lf 1826911) (lf 3227927)) (node (lf 24741763391493) (lf 106115691405471) (lf 108203214782563847118569510) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 35738356260913) (lf 136904835916005)) (node (node (lf 82209907429036952849055752) (lf 105564391079976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 6241755205) (lf 1859763)) (node (node (lf 88520954912905) (lf 123159664394326) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 8120868889) (lf 9408965512754617893054)) (node (lf 35736342732825) (lf 9224218816401005428890) (lf 106390194929471084095471648) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (lf 100617059360931) (lf 1153027620231151792) (lf 16040960235)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707655931444491223180) (lf 123709085524113) (lf 16712130743)) (node (node (lf 102814874558611) (lf 136354877866086) (lf 102814874558611) (lf 102814874558611)) (lf 12617924772) (lf 14967070875) (lf 141304291852512)) (node (lf 123705863938201) (lf 12685107373) (lf 7181475939) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (lf 89462576903014139050622984) (lf 125907571875973) (lf 130307497500845)) (node (node (lf 14295441557) (lf 109963645616186) (lf 14295441557) (lf 14295441557)) (lf 11879702695) (lf 121510330785941) (lf 1040507)) (node (lf 121506840682645) (lf 105015642841255) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 11476967587) (lf 69823350956079) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (lf 1400875) (lf 128106595147973) (lf 974931)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 1108007568553853078) (lf 1711438234393477180)) (node (lf 86441664369572614550798358) (lf 66524279021593) (lf 69825364451415) (lf 3195163)) (node (lf 95119098552483) (lf 140200686117047) (lf 131407143526567) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (lf 30239724216359) (lf 96718788228421268288241712) (lf 136904835915945)) (node (node (lf 11879456905) (lf 123156577386536) (lf 11879456905) (lf 11879456905)) (lf 59926672416805) (lf 14027432133) (lf 8121147495)) (node (node (lf 84122707067016) (lf 136353804124246) (lf 84122707067016) (lf 84122707067016)) (lf 1532083) (lf 8120770585) (lf 8658083905)) (node (lf 53330676293657) (lf 35738222026781) (lf 141302345490641) (lf 3457321))) (node (node (node (lf 40133315338245) (lf 3187075) (lf 40133315338245) (lf 40133315338245)) (lf 1035923583082487970) (lf 1153027620096835744) (lf 16040943787)) (node (node (lf 46731190509573) (lf 102266795671606) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 5839167571) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 139654620758136) (lf 981886983952629915) (lf 981886983952629915)) (lf 12617810068) (lf 1810525) (lf 3187075)) (node (lf 106113677861009) (lf 12953559197) (lf 15504023779) (lf 3277113))) (node (node (node (lf 900803498022609028) (lf 94568200896536) (lf 900803498022609028) (lf 900803498022609028)) (lf 89464347826477860678582280) (lf 954875284611965060) (lf 1957999)) (node (node (lf 14295408773) (lf 125356808634426) (lf 14295408773) (lf 14295408773)) (lf 12819226795) (lf 120960574963860) (lf 8523833403)) (node (lf 8117414157133615939732) (lf 1107989974220161174) (lf 123709890928845) (lf 3162383)) (node (lf 12013854883) (lf 69823216705591) (lf 1062977070778040484) (lf 3227975))) (node (node (node (lf 148437157003280) (lf 109961632350236) (lf 148437157003280) (lf 148437157003280)) (lf 10994520702001000833058) (lf 128107132035209) (lf 1007667)) (node (node (lf 819742003801809042) (lf 125357748158536) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751783081) (lf 5839167513) (lf 115457138711704186634747966)) (node (lf 14966595743) (lf 33539064422427) (lf 140202833862871) (lf 3391773)) (node (lf 125905692565667) (lf 105015911309471) (lf 9076870067985174806694) (lf 3277149)))) (node (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (lf 10846928735012546469922) (lf 96718788228420168508112928) (lf 128108474212521)) (node (node (lf 14027202705) (lf 136350717116456) (lf 14027202705) (lf 14027202705)) (lf 90673421238059478307602444) (lf 15906480325) (lf 8523800663)) (node (node (lf 32437673631771) (lf 1835104) (lf 32437673631771) (lf 32437673631771)) (lf 12282388643) (lf 6376087579) (lf 8658034785)) (node (lf 88521357631641) (lf 4094124061) (lf 141302345375905) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 55531042086981) (lf 7315742821)) (node (node (lf 10537312403) (lf 117659958689846) (lf 10537312403) (lf 10537312403)) (lf 7449485359) (lf 14698586323) (lf 8658034793)) (node (lf 51129237069845) (lf 34638307581975) (lf 6241869853) (lf 3252619)) (node (lf 7084274890716363292816) (lf 1564735) (lf 15504007331) (lf 3522875))) (node (node (node (lf 42333143965709) (lf 109961363914776) (lf 42333143965709) (lf 42333143965709)) (lf 97318121824393) (lf 56630687899719) (lf 1648386740300103726)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 1761367) (lf 17114816699)) (node (lf 2214846491) (lf 35737953558553) (lf 1008927827197329564) (lf 3293455)) (node (lf 1351717) (lf 69823216672799) (lf 1892455) (lf 3195211))) (node (node (node (lf 11678236816) (lf 125354795368476) (lf 11678236816) (lf 11678236816)) (lf 102816082665643) (lf 1044949476249747592) (lf 2056439)) (node (node (lf 1677910037) (lf 139651399532616) (lf 1677910037) (lf 1677910037)) (lf 106114751733905) (lf 8120885321) (lf 141304358887615)) (node (lf 12819095703) (lf 94905178124557991190806554) (lf 140202699579551) (lf 3522845)) (node (lf 125905692598437) (lf 140200551833775) (lf 57731273498665) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (lf 15369347237) (lf 9371806279240076607646) (lf 66527500738601)) (node (node (lf 5435957257) (lf 94569274638376) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 1925325) (lf 2056403)) (node (node (lf 84626873552489231146975240) (lf 1736788) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1466419) (lf 6510256153) (lf 9445881521099733975230)) (node (lf 35736342749209) (lf 9224227824150620029098) (lf 6510338141) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 106115557105825) (lf 7449976939)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 8707854109071898083468) (lf 17114800375)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685041813) (lf 16846135515) (lf 141304358969537)) (node (lf 123708011454623) (lf 12953559227) (lf 1153045214430625952) (lf 3309873))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (lf 57727649128485) (lf 125907840344261) (lf 7315497005)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 981902380739747986) (lf 16712122600)) (node (lf 85837127663781805736280084) (lf 93696104703966975552176150) (lf 6241820749) (lf 3449251)) (node (lf 3422904355) (lf 35738356211759) (lf 13134568226422340206660) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 136349643374616) (lf 95118293082253) (lf 95118293082253)) (lf 1044928033423917192) (lf 15436792007) (lf 139654017663150)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 999917328870719638) (lf 1711438235333132348)) (node (lf 6375596059) (lf 35737953443865) (lf 69825498701915) (lf 3277079)) (node (lf 55528357437477) (lf 140200686117051) (lf 131407277777095) (lf 3457357)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 35738356228145) (lf 128108608659657)) (node (node (lf 9731940489) (lf 109962437656616) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 5167947789) (lf 1728691)) (node (node (lf 720660063086346376) (lf 125358687682646) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840803) (lf 8120967241) (lf 2105473)) (node (lf 35736342732817) (lf 9224227823600260169882) (lf 123710025212113) (lf 3375401))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 1153027620231151776) (lf 16846266603)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 8707709976289488486540) (lf 114912656949392) (lf 17114783975)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (lf 12617924756) (lf 14698569883) (lf 141304291852480)) (node (lf 106113677893777) (lf 12685107357) (lf 6778806307) (lf 3473719))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582308) (lf 125908377247941) (lf 130307833233580)) (node (node (lf 10537312389) (lf 116560715481146) (lf 10537312389) (lf 10537312389)) (lf 12819243183) (lf 117112149942421) (lf 1007723)) (node (lf 121508719763613) (lf 105015642742935) (lf 123709890978005) (lf 3383707)) (node (lf 12013838499) (lf 69823350956063) (lf 13134568226422339960868) (lf 3178821))) (node (node (node (lf 918820095555379332) (lf 100066027552796) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 110514274869385) (lf 974899)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 11215841098488869093392) (lf 6510272597) (lf 2089087)) (node (lf 10805829787) (lf 11511308765289750265880) (lf 69825364418591) (lf 3277083)) (node (lf 11342749859) (lf 140200686117039) (lf 9076870068535266394310) (lf 3473749)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 96718788228421268288241696) (lf 128108608430249)) (node (node (lf 14026940553) (lf 125355600674856) (lf 14026940553) (lf 14026940553)) (lf 90671650296583557193433100) (lf 14832771277) (lf 8121147479)) (node (node (lf 87971199107208) (lf 139652339056726) (lf 87971199107208) (lf 87971199107208)) (lf 1466531) (lf 12691900407449786155080) (lf 70927023808609)) (node (lf 53330676293649) (lf 4362575931) (lf 141302345490593) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 1035927981531660455) (lf 1613893) (lf 15772442795)) (node (node (lf 86321931657363) (lf 105565330604086) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 6107603027) (lf 16577781943)) (node (lf 981886983952621714) (lf 1499191) (lf 53332555817045) (lf 3195139)) (node (lf 123705863905425) (lf 106115557073053) (lf 15772459235) (lf 3359035))) (node (node (node (lf 900812294115631236) (lf 100065759117336) (lf 900812294115631236) (lf 900812294115631236)) (lf 89464347826477860678565896) (lf 1026932878649892996) (lf 69826438324327)) (node (node (lf 7822122132367603810436) (lf 126456320278586) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 117112082825364) (lf 8255135803)) (node (lf 8117414157133615939724) (lf 1107986125593821334) (lf 123709890928797) (lf 3211535)) (node (lf 15235080355) (lf 69823216705583) (lf 1044961022799544484) (lf 3260743))) (node (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 1044949476249747652) (lf 811091)) (node (node (lf 963857191877664914) (lf 126457259802696) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751766697) (lf 6510272585) (lf 115457138711704186634616894)) (node (lf 10671579287) (lf 34638576050203) (lf 123710025162911) (lf 3440925)) (node (lf 15369281699) (lf 140200551866551) (lf 1908841) (lf 3211615)))) (node (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 10847144907794660253730) (lf 106115691421873) (lf 136904835670185)) (node (node (lf 7674638256168252833928) (lf 100067101294636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292645) (lf 13758931085) (lf 8523800631)) (node (node (lf 32437539397651) (lf 136354475212896) (lf 32437539397651) (lf 32437539397651)) (lf 12282388627) (lf 6107586587) (lf 8658034753)) (node (lf 106113677910173) (lf 35738221912093) (lf 1153045214564942032) (lf 3391789))) (node (node (node (lf 9740205143287027277828) (lf 3441021) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 31338833174565) (lf 46734412128261) (lf 59930565189677)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 3154468903) (lf 14295916691) (lf 13872528070710259417144)) (node (lf 51129237069837) (lf 65424633159703) (lf 6510321749) (lf 3285391)) (node (lf 8265006124671624773776) (lf 35738356244535) (lf 15772442787) (lf 3277119))) (node (node (node (lf 24740957888517) (lf 116558433779736) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402121) (lf 179226167279687) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 116561118134336) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 6376054855) (lf 16846250171)) (node (lf 2214846487) (lf 66524816023607) (lf 1008927827197264028) (lf 3326223)) (node (lf 24741763391523) (lf 96114251522628260181950494) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 1044949476249731208) (lf 2023651)) (node (node (lf 18143619768329) (lf 117661971955796) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912544936) (lf 5839069209) (lf 141304358756543)) (node (lf 14966579351) (lf 105016045559979) (lf 1008928926708973726) (lf 3522847)) (node (lf 11342749829) (lf 140200551833759) (lf 66527500755017) (lf 3408225))))) (node (node (node (node (node (lf 141839281831940) (lf 3457381) (lf 141839281831940) (lf 141839281831940)) (lf 125905692565637) (lf 1581121) (lf 57731139051561)) (node (node (lf 3288604689) (lf 100066832859176) (lf 3288604689) (lf 3288604689)) (lf 837765199746654370) (lf 1925339) (lf 2056371)) (node (node (lf 84122774184073) (lf 136353669906516) (lf 84122774184073) (lf 84122774184073)) (lf 3959873587) (lf 8120868937) (lf 9445881521099197104318)) (node (lf 53328528793625) (lf 9224227824150620029082) (lf 6510338081) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 141300197728417) (lf 7315742763)) (node (node (lf 10403094675) (lf 117659287601196) (lf 10403094675) (lf 10403094675)) (lf 6936768500368374268044) (lf 1513262256791060552) (lf 16712130791)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12684927125) (lf 14832853147) (lf 141304358772929)) (node (lf 88521223381137) (lf 106115557187757) (lf 1859683) (lf 3359031))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (lf 57728185999397) (lf 125908377215173) (lf 13429720636300764741676)) (node (node (lf 10268876933) (lf 139650191573046) (lf 10268876933) (lf 10268876933)) (lf 7449600047) (lf 1744981) (lf 17181909224)) (node (lf 85837127663781805736230924) (lf 93696104730989123407757334) (lf 6241820701) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 35738356211743) (lf 13134568226422340206628) (lf 3506497))) (node (node (node (lf 95118293049477) (lf 139648178307096) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915957384) (lf 1646665) (lf 1007735)) (node (node (lf 118207768879251) (lf 1572928) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 1108007568553951382) (lf 1711438235333001276)) (node (lf 4228112407) (lf 66524816023593) (lf 69825498701911) (lf 3326231)) (node (lf 55528088969221) (lf 106115691372719) (lf 128108608413863) (lf 3211601)))) (node (node (node (node (lf 10872832132) (lf 3424615) (lf 10872832132) (lf 10872832132)) (lf 30239321546787) (lf 35738356228129) (lf 128108608659625)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 7315628109) (lf 1126035161941164210)) (node (node (lf 720660063086346376) (lf 126458199326806) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840787) (lf 6510157849) (lf 8658083961)) (node (lf 53330676293661) (lf 1548349) (lf 141302345490653) (lf 3408169))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 9445602264933595480224) (lf 16040943843)) (node (node (lf 46731190509587) (lf 1409068) (lf 46731190509587) (lf 46731190509587)) (lf 8707709974640019669132) (lf 123159329734800) (lf 17114783959)) (node (node (lf 120409073868947) (lf 2031736) (lf 120409073868947) (lf 120409073868947)) (lf 11946721428) (lf 16846119067) (lf 141304291655872)) (node (lf 123705863938193) (lf 103916399599773) (lf 7181492323) (lf 3522871))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 89464347790445215167578120) (lf 117111747289221) (lf 130307833036972)) (node (node (lf 117108525670533) (lf 117660227125306) (lf 117108525670533) (lf 117108525670533)) (lf 16040468655) (lf 121510330671253) (lf 1007707)) (node (lf 6936696433977169445004) (lf 855784546461073558) (lf 123709890977949) (lf 3227913)) (node (lf 15235063971) (lf 34638576148527) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 128106595147913) (lf 1007715)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 97318524526761) (lf 5839167561) (lf 70927023726655)) (node (lf 10805829783) (lf 1531963) (lf 12913153249393756520478) (lf 3326235)) (node (lf 125905424130211) (lf 140200686117023) (lf 9076870068535266394278) (lf 3211609)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 96718788228421268288176160) (lf 136904835899593)) (node (node (lf 11879587985) (lf 126455112319016) (lf 11879587985) (lf 11879587985)) (lf 90673421238059478307651620) (lf 15906513101) (lf 8121147447)) (node (node (lf 87971199090824) (lf 125359358771296) (lf 87971199090824) (lf 87971199090824)) (lf 1466515) (lf 6376104027) (lf 70927023808577)) (node (lf 87046200935750735069642768) (lf 33539064438813) (lf 123709890896033) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981531652258) (lf 55530505183301) (lf 9224444023324234498218)) (node (node (lf 10268876947) (lf 109963377180726) (lf 10268876947) (lf 10268876947)) (lf 3288719399) (lf 5704933395) (lf 16577650871)) (node (lf 1286173) (lf 31339772698647) (lf 6510321755) (lf 3219847)) (node (lf 123708011454617) (lf 12684992669) (lf 15369789603) (lf 3391803))) (node (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 1026937276964839556) (lf 69826438291503)) (node (node (lf 1237015) (lf 1523770) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 990909030104334484) (lf 17114816747)) (node (lf 8117414155484147122316) (lf 1107989974220062870) (lf 123709890863261) (lf 3244303)) (node (lf 15235113123) (lf 69823216705567) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (lf 10994736881380318609451) (lf 936859236700815496) (lf 811059)) (node (node (lf 963870386419851410) (lf 1638472) (lf 963870386419851410) (lf 963870386419851410)) (lf 97318390276241) (lf 8120967255) (lf 141304358985919)) (node (lf 12819095707) (lf 94905178124558541550665770) (lf 140202833862815) (lf 3473693)) (node (lf 11611218085) (lf 140200551866543) (lf 66527500755045) (lf 3244383)))) (node (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 96218610196643) (lf 106115691421857) (lf 1117020816129425608)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (lf 103915728511147) (lf 15906611405) (lf 7986798679)) (node (node (lf 50029725442067) (lf 139653010145376) (lf 50029725442067) (lf 50029725442067)) (lf 12550824099) (lf 104576584825608357357961242) (lf 8657838145)) (node (lf 123705863954589) (lf 4362575917) (lf 1013431976714698912) (lf 3440941))) (node (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (lf 57727112241189) (lf 55531042021381) (lf 7315742765)) (node (node (lf 14295408787) (lf 125356540198966) (lf 14295408787) (lf 14295408787)) (lf 4228243499) (lf 14698602707) (lf 140754200477928)) (node (lf 51131384569883) (lf 93694038668630720082395158) (lf 53332555767837) (lf 3326211)) (node (lf 8265006124671624741008) (lf 35738356244527) (lf 1053968771944571042) (lf 3350935))) (node (node (node (lf 42333143932933) (lf 117657945423896) (lf 42333143932933) (lf 42333143932933)) (lf 792726454291169416) (lf 127008023060679) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 26941189365801) (lf 6376054807) (lf 16846119099)) (node (lf 4228128799) (lf 31339772715033) (lf 995415378645057692) (lf 3490065)) (node (lf 55528088969251) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 2214731789) (lf 1277980) (lf 2214731789) (lf 2214731789)) (lf 129205167038635) (lf 876635) (lf 2023635)) (node (node (lf 2214797335) (lf 123159530176596) (lf 2214797335) (lf 2214797335)) (lf 864788446912544912) (lf 8120885273) (lf 140204310257855)) (node (lf 14966841503) (lf 138001528627387) (lf 1144037465621479582) (lf 3178785)) (node (lf 15369314469) (lf 7084410014100092207262) (lf 66527500754985) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 15369281669) (lf 35738356260921) (lf 66527500509225)) (node (node (lf 5436088337) (lf 102265856147496) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 15705260236) (lf 1859795)) (node (node (lf 88520954929289) (lf 139652204838996) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 5704851481) (lf 9445881518900173848766)) (node (lf 53330676293663) (lf 9224227824150619963546) (lf 6510321697) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 869299194305052832) (lf 7449960491)) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 123709085556937) (lf 16712130775)) (node (node (lf 102815008792731) (lf 1884262) (lf 102815008792731) (lf 102815008792731)) (lf 103366039732372) (lf 14967070931) (lf 141303956119745)) (node (lf 106113677893785) (lf 106115557187741) (lf 6913040483) (lf 3408183))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (lf 57728186064937) (lf 117111478853765) (lf 130307900350637)) (node (node (lf 117108257235077) (lf 105565599039546) (lf 117108257235077) (lf 117108257235077)) (lf 11879702699) (lf 12544200348022960848916) (lf 2056315)) (node (lf 121506572230805) (lf 93696104730988573316399126) (lf 6241755165) (lf 3514795)) (node (lf 11208532131) (lf 69823350956087) (lf 13134550210374361710628) (lf 3522881))) (node (node (node (lf 112711552966797) (lf 92369446043676) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915941000) (lf 40136939708425) (lf 974947)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605713) (lf 1108003719927611542) (lf 1711434935858593852)) (node (lf 6375596055) (lf 66524816023577) (lf 69825498701855) (lf 3424537)) (node (lf 55528357404677) (lf 106115691372703) (lf 131407143526599) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 56627600613411) (lf 96716463925156082222497824) (lf 136904835915977)) (node (node (lf 10805715081) (lf 117659019165736) (lf 10805715081) (lf 10805715081)) (lf 33538393350181) (lf 100344827939109294114897932) (lf 8523817079)) (node (node (lf 87971199107220) (lf 1753174) (lf 87971199107220) (lf 87971199107220)) (lf 1499315) (lf 8120967193) (lf 8658083937)) (node (lf 35736342700049) (lf 35738222026797) (lf 123710025212065) (lf 3424553))) (node (node (node (lf 22541129293829) (lf 3539321) (lf 22541129293829) (lf 22541129293829)) (lf 819750800968704162) (lf 1153027620231053472) (lf 16846282987)) (node (node (lf 15944596496389) (lf 136350985551916) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488437388) (lf 1728595) (lf 17114783927)) (node (node (lf 981871590655615122) (lf 2080894) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366039732372) (lf 9224371956933029675162) (lf 141303889002688)) (node (lf 123708011454621) (lf 12953559213) (lf 6913024035) (lf 3227961))) (node (node (node (lf 756688309946753156) (lf 92369177608216) (lf 756688309946753156) (lf 756688309946753156)) (lf 89464347826474012186542088) (lf 125908377182341) (lf 130307430383788)) (node (node (lf 14295474325) (lf 123157785346106) (lf 14295474325) (lf 14295474325)) (lf 11745452199) (lf 120960574963908) (lf 1007675)) (node (lf 8117288054694580748428) (lf 1107989974220161190) (lf 121510733455517) (lf 3244301)) (node (lf 11476983971) (lf 34638576148511) (lf 1062977070778040516) (lf 3211591))) (node (node (node (lf 385041) (lf 105563585773596) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 128106595131529) (lf 1007699)) (node (node (lf 118209782210711) (lf 123158724870216) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783085) (lf 8120885333) (lf 115457138711704186634747998)) (node (lf 12819112095) (lf 34638710399003) (lf 140202833862875) (lf 3375389)) (node (lf 11611185315) (lf 105015911309487) (lf 9076843046387410583718) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 96718788228421268019740704) (lf 136904835899561)) (node (node (lf 14027071633) (lf 1376296) (lf 14027071633) (lf 14027071633)) (lf 90673421184014633310388236) (lf 14832738501) (lf 8523800679)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 12550856883) (lf 6241869851) (lf 70927023611969)) (node (lf 87046201075363972919787536) (lf 4094124077) (lf 141302345474209) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 55531042054213) (lf 1941613)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 14430150867) (lf 2039929)) (node (lf 51129505521691) (lf 30239992635415) (lf 6241869909) (lf 3227907)) (node (lf 123708011454609) (lf 864795044787617948) (lf 15772475619) (lf 3440955))) (node (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 128104447402149) (lf 1630279) (lf 1648378493627318318)) (node (node (lf 30238247673875) (lf 139650460008506) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 120960574849172) (lf 17114816731)) (node (lf 8117414157133615890572) (lf 35737953558569) (lf 121510330736797) (lf 3260687)) (node (lf 8338730055520019054755) (lf 69823216672815) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (lf 10994736881380318601250) (lf 1044945627757707400) (lf 13651140118577370775602)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 6510272537) (lf 141304358887647)) (node (lf 14966579355) (lf 94905178124558541550665754) (lf 140202699612375) (lf 3490077)) (node (lf 95119098552453) (lf 140200551866527) (lf 57731273498697) (lf 3277151)))) (node (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 141300197744829) (lf 1049465172316979368)) (node (node (lf 1812127763) (lf 105564659515436) (lf 1812127763) (lf 1812127763)) (lf 97318390243469) (lf 14832738445) (lf 7986798647)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 14967087323) (lf 70926620958785)) (node (lf 106113677910169) (lf 4362575901) (lf 1153045214564941984) (lf 3457325))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (lf 31339370061863) (lf 11953868503918762827780) (lf 7315693645)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 7449468971) (lf 14430134419) (lf 140754200477928)) (node (lf 85835946946058649289785356) (lf 93696104730989123407855654) (lf 6510321741) (lf 3350935)) (node (lf 1335331) (lf 35738356244511) (lf 1876069) (lf 3375425))) (node (node (node (lf 42334217805837) (lf 125354526933016) (lf 42334217805837) (lf 42334217805837)) (lf 1044931881915957412) (lf 14362935495) (lf 140203773452463)) (node (node (lf 10256632915856673923090) (lf 123158187999296) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 35737416622125) (lf 52232641372183) (lf 8657936445)) (node (lf 6375612447) (lf 66524279136297) (lf 1008927826794610844) (lf 3211543)) (node (lf 55528357404707) (lf 106115691405487) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (lf 102816082649251) (lf 181426532859980) (lf 2023603)) (node (node (lf 1677910025) (lf 125358553464916) (lf 1677910025) (lf 1677910025)) (lf 864788446912512144) (lf 6510256201) (lf 9445881521099734106334)) (node (lf 1318945) (lf 138001528610971) (lf 1144036915530088606) (lf 3359011)) (node (lf 125905424130181) (lf 9371810785588751483038) (lf 57731273269289) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314499c1eb0019 0xca41958935816a 0x249a49cc67f126f 0x22ea49dc9210bea) (w 0x133a49ec8b909ea 0x13d447e493f888a 0x13e4477494191f6 0x142c47649439212)) (q (w 0x324a1c94309ea 0x7240064945816a 0x25260fd800c928f 0x1b5c243494b83d6) (w 0x20e4413494d8daa 0x1aec4a8c837129f 0x1b8a4aac6e312a7 0x12142ae49578d9e))) (q (q (w 0x1cdc41187da92b3 0x10e44adc00508fe 0x1cc03a83fc92bb 0x258641c87e692bf) (w 0x20124b1c7490f8d 0x1ce439b4965903a 0x46c3a78737800a 0x1860a2814300c2)) (q (w 0x1c439988330ea5 0x20ac3e14739800a 0x16f24b3c8290e9f 0x2c1044969839a) (w 0x21143d2496b800e 0xcfc4b6c7bf0f4b 0xd5c1718215081e 0x2114404496f8d3e)))) (q (q (q (w 0x17744b9c7ff12e3 0x169c0f182150b8a 0x1e9441249758d3e 0x20de41c883692ef) (w 0x20e43e049798f82 0x25f64bc841292f7 0x25fe2a58551090d 0x1e24c0c749105d)) (q (w 0x1d6a4c1c19f0362 0x3239fc0710e7e 0x19d41a1475b83ae 0xcba4c2c69f0bba) (w 0x33c19749878756 0x262e40f86769313 0x11424c6c1b300f1 0x1514372498f8932))) (q (q (w 0x174c4c785d09323 0x2dc25d84d0931f 0x207c42288349327 0x138240fc6770dca) (w 0x13f44764995896e 0x266642287be932f 0x1a324cdc2150bb9 0x20ac3d4499d8972)) (q (w 0x13924cfc8490f53 0xc6c00649a1896e 0x26962b086ee9347 0x7cc4d3c2070019) (w 0x5cc05380f09353 0x26b6189800c9357 0x25c441249af862a 0x16c430685ec9363))))) (q (q (q (q (w 0x26d641588289367 0x324dbc30f06a1 0x2f44a549b9804a 0x210a4ddc3290656) (w 0x1d243d649bd908a 0x2036415880c8f5b 0x32421c9991085 0x2f41954999817a)) (q (w 0x12dc27349bf862a 0x270e2e684d29383 0x1afa4e2c9790831 0x13424e3c6a50c12) (w 0x1c7420949c98aa6 0x273633f832c9397 0xd3c1a9817901e5 0x274641987d8939f))) (q (q (w 0x274e038847f0ea6 0x4ba4eac6a70d81 0x1e943c549d782ee 0x276e30b86c493b3) (w 0x1e1a4eec6a90d81 0x37c10c8763102e 0x11fa10cc0030002 0x1b4000812504de)) (q (w 0x9da137c7d90ed2 0x98a23ec47d023e 0x278630c89df83fa 0x277e42f89df109d) (w 0x22324f1c0c90221 0x27964f188ff13c2 0x279e44481b51121 0x27a647a89e510c1)))) (q (q (q (w 0x242c4f5c6a70d85 0x278449049ed9246 0x1e7c321829893df 0x151c0a287750e8a) (w 0x1fc00a80130022 0x49413783950102 0x1cd43b4879508fa 0x1bc00180010ebe)) (q (w 0x6d4089412580da 0x11f630c89de84df 0x278c47e826f11b5 0x23840da891493bf) (w 0x27ce25884c693e3 0x27a24fac9e31205 0x1e7c14c89f30c82 0x1dd43a187450fd2))) (q (q (w 0x44a4f4c1450ee6 0x279c08949f193e2 0x27de4f889e113cf 0x1e744fcc82b1005) (w 0x27f614c85c913f7 0x1fc040854513d1 0x5c00980150062 0x494070802b0022)) (q (w 0x82c036802d0002 0x2a2092c02f01aa 0x27d443049e98976 0x354016802b024a) (w 0x27fe05b800c824b 0x23d2500c1fd11e1 0x1c7c35d49e593ca 0x13ac4fb4a038bea)))))) (q (q (q (q (q (w 0xc441944a0581aa 0x281450088c9140f 0x216423e885e940b 0x28161058a0508fb) (w 0x492504c9e31209 0x14044f641258742 0x98c50089f713c2 0x1d2c40485db0be6)) (q (w 0x151423e81450ede 0xca405a89ac88fb 0xebc10181110bb7 0x22244418893109e) (w 0x7d4454447d88fa 0x17cc131474b93c2 0x1dc42a281448edf 0x103c404c7c10e82))) (q (q (w 0x16b4313847d13db 0x9cc10d845b06e2 0x1e543c387d304e2 0x1d7c3b187350e76) (w 0x3c001800101c2 0xc400980110056 0x82c06a808100fe 0x86419a833b0672)) (q (w 0x1b4037802d005e 0xdc4502447d824a 0x1d0c3b98145071a 0xac2a289f30fd2) (w 0xb400980170022 0x11f403f802f0062 0x11f64bd877086e3 0xdc43c3c39f13d9)))) (q (q (q (w 0x20403f80130022 0xbc10c83350672 0xdc6036806f005a 0x22241d785db0661) (w 0x224c42782030f0e 0x4400783711106 0xce4040807f0026 0xb40178219066a)) (q (w 0xdc6092806d00de 0x1a242da8999065d 0x175c2e982610542 0x217c222861903f2) (w 0x279442c885110b6 0x1a2c25d875a83f3 0x32410184d30d0e 0x2234449884f088a))) (q (q (w 0xdc40fc888b1106 0x354018802b001e 0x9a4016802f0416 0x20cc3ca41f9824a) (w 0xdc630a86c284c3 0xbc403c819f0225 0x4423adc25d0bb7 0x1d6c3c3c94b016a)) (q (w 0x68446f47d3913e 0x239c03c85010226 0x97430d82f305da 0x1f4e3e981f504c6) (w 0x86c13982610f05 0x25ee00185a70b52 0x279617981f504b9 0x1f4e3e988d91142))))) (q (q (q (q (w 0x12c439a875f01c1 0x4f413884c70f2a 0x1f043f5840f0722 0x200440287410e8a) (w 0x4c00b80030002 0xcd419c808100fe 0x1bc016802f0432 0x22b209ec12500da)) (q (w 0x171c3b7827183ea 0x5c01587d3027a 0x354018807b002a 0x4940fc897b0416) (w 0x228a092c06f005e 0x278c46d413d93c6 0x1dbe09e89e503f3 0x354015812513e9))) (q (q (w 0x225a092c02d10c2 0x49609287eb805e 0x42a4bdc1ef03ad 0x27b605a8079033e) (w 0x27bc46c8a010eb5 0x172c4fd82968eb7 0x9742ed88e4852f 0xbc44f6800c93df)) (q (w 0x27b60f5826511ca 0x27ce18a80b50655 0x27b42f98641052d 0x27a214bc75b13de) (w 0xa5c430475b817a 0x1e6e41c879a852f 0xe6c20782930f82 0x1f4c3b74297852e)))) (q (q (q (w 0x21444f288568edf 0x20cc3b4476f8ede 0xa5c3b747d38ebe 0x86419c8335024a) (w 0x354105806d00de 0xc4017807f0102 0x5c00a807b005a 0x1dbe007802b0022)) (q (w 0xac105874b04c5 0x1f1c4c086ba8e97 0x1d2c30c89208f8f 0x98a3a5c03111ea) (w 0x1ab427249818f0e 0x24640d0811293db 0x1e43a088271406 0x9742e382ed1002))) (q (q (w 0x22b449381f50b4e 0x17cc309861b125a 0xac3a588f51302 0x354018807b002e) (w 0x86419a833b0416 0x1b4037802d005e 0xa5c3b78861002a 0x5c008802b001e)) (q (w 0x1fc018807b002a 0xce410580d50102 0xb40178219066a 0x496092806d00de) (w 0x5143cf881d0ee9 0xa5e0f789448433 0x1a1c2da89ff09a5 0x3405a80a8866b))))))) (q (q (q (q (q (q (w 0xce634386890b6a 0x11e423b849108a9 0x1d2e25c84d08677 0x24e2092c1250fd5) (w 0x1b143618113084a 0x1404491476f8c36 0x23844f888ff0ede 0x15044ef47eb93c6)) (q (w 0x1d143ba81450a8a 0x18dc1d082990f3e 0x7f430c83390ba2 0x260618983289273) (w 0x19042a282190531 0x108c08942198742 0x169c32089fc93df 0x3411089ef11c6))) (q (q (w 0xcb419480b5071a 0x1e1c4d7826304ce 0xa644fd85ca93df 0x1faa4f8c3a10c82) (w 0x27be08b893913de 0x27c24fac1eb0651 0x24e43f589ef0be6 0x20e440047eb822e)) (q (w 0xac00787ea9273 0x5400980170022 0x1fae06a808100fe 0x1dbc09e8501115d) (w 0x1e209ec26f114e 0x253c40049ef85e2 0x1fac09e889e929f 0xc447a80d50056)))) (q (q (q (w 0x20f440e879e8fd7 0x1d263a4877893e3 0x1e23bcc3e50699 0x27f616589fb82de) (w 0x27fe10f83190699 0x19fc1aa4a01801a 0xd56111877907ca 0x1e23bcc61b1259)) (q (w 0x1f4c0704a0587c2 0x3410e80788fa7 0x44c088819f016a 0x12840354a0b93ca) (w 0x2512250c2a5054e 0x26bc2508327039e 0xbcc4f281f5075e 0x169c2fa85c6864f))) (q (q (w 0xac00783268943 0x1fae3f5813500f6 0x1a8c03c81a10e59 0x99c36286c30592) (w 0x279608981f504c6 0x283610f831906a5 0x2392507c4450ba5 0xc944f447eb8fd6)) (q (w 0x207441e49e99296 0xa644f886e29423 0xd4433c838493e3 0xb43f588609427) (w 0x28562cc81ba8fd7 0xbf250bc78704cd 0x10141318a198592 0x1ec06a87eb142e))))) (q (q (q (q (w 0xac06a87870056 0x1a9435384628f0f 0x279620289e49437 0xce419482a10ba1) (w 0x27944964339935e 0x35403d802b0f0e 0x1b3c37247878fd6 0x1e1c3bc88f493cb)) (q (w 0xb2413147878062 0x4440d0893500f2 0x23fc28089150226 0x24d450c89e0926b) (w 0x285e20289e3142e 0x285a50cc7c70831 0x1fac06a807b0056 0x25cc2ef4a178f0e))) (q (q (w 0x25ce2fa85a70942 0x287645d89170d2a 0x1404480869112e5 0x87c1108457143a) (w 0x25ce2df800d0676 0x8744b981a100f1 0x2d44a5800d04c6 0x25ce4f181130222)) (q (w 0x5c015800f142e 0x49406a807b002a 0x12ec2694a178f0e 0x1b2432086e2943b) (w 0x25cc19c8934943f 0xce60fa826713c6 0x246449ac5011205 0xce608b833892e7)))) (q (q (q (w 0x288622e86b109cd 0xac0078339142d 0x35403d8015002e 0xcb2092c787024a) (w 0x3244dd833993d2 0xc409288f493d3 0x285e380892e824b 0x2302511c70b0e2a)) (q (w 0x288c20c8a2586b6 0x20041c687410f82 0x19ec34085c7126e 0xb2c0eb834d0b4a) (w 0x87412e82cd058e 0x344a5892100f2 0x17cc03d800f135e 0x25cc0d08111016a))) (q (q (w 0x1e1c092861913c6 0x5403f80810fd6 0x3540158113002e 0x1aec3a2882c8fd7) (w 0x16e430e4801900a 0x97416381d70b6a 0x1e4006894b043a 0x44c08881a1016a)) (q (w 0x23ac28088ef135e 0x3c3f589af13d2 0x354018807b0056 0x4943c386b7022e) (w 0x11f623e8418824b 0xca416482a105f9 0x7f413182670ba2 0x1b0c33d8a1b0676)))))) (q (q (q (q (q (w 0x202420c4787935e 0x202611382628fd7 0x496092802d10c1 0x25ce35783fb06a1) (w 0xcba3f5c39f0fd5 0x49444b49e983de 0x1ab42734125805e 0x7b41314a23896e)) (q (w 0x28a61688078944f 0x28ae18f831d0019 0xa9a516c1a90225 0x1aa436142a784f6) (w 0x28c61118078945f 0x28ce13281c704cd 0x28d61f583ed00f1 0x131a51bc8010941))) (q (q (w 0x1da4091851b0a2e 0x13bc070875f0e6a 0x1b400980170002 0x48228dc125005a) (w 0x105c1dd84ef0fa6 0x1f9c3a087c10002 0x1fc016806d0a36 0x21da090c1250102)) (q (w 0x16223e9c86f04de 0x3822c4c5190a2e 0x1da439a875f09ea 0x28e600085890246) (w 0x186c4f1876f0f0d 0x28ee438887f0edf 0x28ec51ec0c10221 0xee4509886c947f)))) (q (q (q (w 0x105c1c6836f10d6 0x28e43e984190242 0x1fc016806d0056 0x45c06a80830102) (w 0x1d043fd87c1024a 0x1f4a090c51b0fce 0x9721b7c71b0e32 0x1e44ff821f0596)) (q (w 0x2d40d0894b001a 0x162443b81110226 0x1d7c39a87690246 0x3c00080df10d6) (w 0x14043e940df81aa 0xdbc09080df06b6 0x146c3f387410ff6 0x1b44d789e310e6))) (q (q (w 0x3540928a3f005a 0x1ec018807f0106 0x1052041c00f0056 0x37e3e0834d0772) (w 0x3540158a3d0105 0x26ec06783388107 0xca405c894a8243 0xec43c343398656)) (q (w 0x26bc30d81210672 0xdbe4a583288673 0x2e41954589935e 0x1fee4d785890ed3) (w 0xa4c1b9871b0829 0xec442a885110ae 0x1fec1c683ab076a 0x1d043a187c10f3a))))) (q (q (q (q (w 0x216c28d87e70fd2 0x20400a80110242 0x213419c8863135e 0x45c0188859024a) (w 0xac03d807f01aa 0x20e0168083001e 0xa4c14c862504ed 0x49451e88668243)) (q (w 0x354041802d109e 0x4fa041c02b005e 0x186c362412588fa 0x88c1f7834c8527) (w 0xdce1f983508673 0x24b44f1861b0f0d 0x11f647a840501aa 0x248c0fe85db04cd))) (q (q (w 0xc9c3bc88af0432 0x28ec3b78a0911ce 0x11f606a847d11ea 0x3c23e8135147d) (w 0x5400980110056 0x20403f803100f6 0xbb403c447d81aa 0xe240b78a2885db)) (q (w 0x176e0b5851b870a 0x1bca3b7c2230699 0xf7c50247798aca 0x3413f83828f0f) (w 0x146c03c80a507be 0x28ac0898111033e 0x1f9e13d83888f3b 0x1c0a3fdc3191345)))) (q (q (q (w 0x75a4d1c5710d5a 0xfdc03c49bb8416 0xc3c3b74a0587ea 0x1a0c16687088edf) (w 0x1ab410e84e504ba 0x23144a5800d0ae2 0x68403c876f1172 0x1dbe08880b50226)) (q (w 0x22ec48e89af12e5 0xee41e0876f0376 0x1014092841506b6 0x1dc43a087c10226) (w 0x2804458476f827e 0x10543b7835b0772 0x1f04277871b024a 0x4fc28087710e82))) (q (q (w 0x1dbe43e8111016a 0x27fc44d83a9126d 0xc4408880b5001a 0xd6c1dc87950242) (w 0x1d7c09284150e6a 0x1e7c27780e10e36 0x1dd43a087450f82 0xc000813f0ee2)) (q (w 0x1b400a80130022 0x20403f802d00de 0x3c01580d50106 0x1dbc43e836d08fa) (w 0x1fc03d80130022 0x35423e80830102 0x278c481800f0056 0x24da000c02b01aa)))))))) (q (q (q (q (q (q (q (w 0x41c68003935e 0x7f41964001801e 0x1be1ce88a680db 0x3540158a3d0001) (w 0x128430988e28003 0x87440189f704c6 0x1e44a5800d0e86 0x4fc0d080b50ee6)) (q (w 0x9bc3e981130222 0x8744fb41218b02 0x67c09e80790432 0x44c3e988df1416) (w 0x140408880b5001a 0xe8c3ce41218242 0x1b9436386cf1196 0x1d1c41f85410e32))) (q (q (w 0x21cc4ef813f0eee 0x4864f1812103f2 0x4f2092c26f11c9 0x237c505813d8742) (w 0x4f2092c1250fa6 0x14040fc8873064e 0x23d409089e3024a 0x7e428088de8243)) (q (w 0x30408581a70352 0x3c23e80010242 0x4c00b80110056 0xbc018807b002a) (w 0x20c06a808100fe 0x4861f783828003 0x2182092c3a90709 0x11fa000c02d0002)))) (q (q (q (w 0x19044f8413d8fb2 0x7e62da85d0827f 0x135210cc4450b9d 0x171c449426f8a62) (w 0x1a9c36185f30c2a 0x131c33984b1111e 0x1dcc3a187e91006 0x223443385450282)) (q (w 0x226408889e30182 0x4c00b80110056 0x20c06a807f002a 0x442780311116) (w 0x482018c02f005a 0xfc41c2412184f2 0x4860908079024e 0x37a193c6710dc9))) (q (q (w 0x22143b882290e82 0xd6c00680790282 0x2d40d08545073e 0x44408988670fd6) (w 0x22444f38a2d0e36 0x26bc4f1888d0a02 0x20c000884f0062 0x44015800f01aa)) (q (w 0xbc016807b0026 0xd02000c08100fe 0x2852007c69b07a2 0x20ac3f4401182da) (w 0xb64bc84148027 0xbe33586710de5 0x15f2018c6d106e9 0x20ea040c1770a52))))) (q (q (q (q (w 0x1b2437140839056 0x118c309845e81bf 0x11f62d385c48283 0x173e39887d708fd) (w 0x1cc6021844708ed 0x20d239ac0c709a5 0xf1c20847418f4a 0x1d1e07380788e87)) (q (w 0x1dbe0ff844f0ba5 0x16c4222860b0ba5 0x1dce22584ce8ee3 0x1b8a3bac1ff04c5) (w 0x205c3dd477792a2 0xf6e03883db0eae 0x10ba3cac3a3140d 0x4ba3cec1b105f2))) (q (q (w 0x1b8a052c0a50a4a 0x1e7e38e8191138a 0x1eee10a85ff049d 0xe0436e8173025d) (w 0x25b420847d38706 0x17e410a824a8faf 0x171433686e28fd3 0x107c1bd83b68fd7)) (q (w 0x1b8c4bc84109007 0x97a41fc6cf0776 0x100c217491d8c1a 0xcfa49bc07505ee) (w 0x17ba4efc69f042a 0x16c4358845d0c16 0x279e075835293c7 0x11424c6c1a11319)))) (q (q (q (w 0x17442e98499003e 0x11463b781ff04c6 0x17124fbc27d0559 0x174a4ffc6e70cda) (w 0x5cc0994a018892 0x1a0c22084ce82e7 0x8441e6833e9413 0x11fc39d87dc8423)) (q (w 0xe3c20843cd8fe2 0x1cee0f08252871f 0x9723eec21f069d 0x185435e4107820e) (w 0x282e1dc834e8fe3 0x5ca509c0eb06a1 0x186c36140a7814e 0x285607584e682e7))) (q (q (w 0x1e32514c5a70b85 0x6242094a2d9272 0x1f6e3ed847e9473 0xd4a51dc3911471) (w 0x1d3c3c74a3d81da 0x94c51fc4170e9f 0x277c4ec82509483 0x290e18283bb042a)) (q (w 0xca2522c203065d 0x20ac3c74a4783fa 0x29263a782528f1f 0x2a2525c227069d) (w 0x1d143c84a4d81ca 0x1e4630786bc8e8b 0x293e3e187a913bd 0xcaa528c0cf0655)))))) (q (q (q (q (q (w 0x1d4c0384a538192 0x1d9e41587668ea7 0x2012415c3af0651 0x284637088059422) (w 0x295617b82ef00f1 0xd0252bc4590bbd 0x273a52cc0db0d42 0x10dc5144a5b843e)) (q (w 0x20fe1c9883e9453 0x297606c80d70e71 0x297e30d804d08ed 0x298600f846f00a1) (w 0x134a531c3b10661 0xd32532c32d0d16 0x1a2c1974a67861e 0xcb2535c4d314d3))) (q (q (w 0x27ea1a6c34d04aa 0x27ee1a9835105aa 0x133a536c4b709a1 0x28b42e24a6f8cfa) (w 0x1fa62d385f90fd2 0xcba538c72d0d81 0x104a539c3110752 0xcb24b6ca5912da)) (q (w 0x1aa44db4a759296 0x1f863f0847e936f 0x1b3c53bc5410dc9 0x244c35088c494f3) (w 0x24ac34f88c48d43 0x6c084804e918b 0x12f42be4913811e 0x1a32495c4e709d2)))) (q (q (q (w 0x1d3253dc6ab0b72 0x134132474d9046 0x1f3641187cc94fb 0x29fe03181a502ad) (w 0x2a06364870f0de5 0x542541c04b04c9 0x9ec0eb4a858252 0x7a413d82a4950f)) (q (w 0x2a2e31882869513 0x2a3606a856109c9 0x1392041c0830dc9 0x1143ba4a8f81aa) (w 0x157c2408558808b 0x89432f85ec8ab3 0x1dd632089208abf 0x1c124acc48312b1))) (q (q (w 0x44a33cc7070cf2 0x12a42d0470581d6 0xfe41fd80788e0f 0xd3c113866087f7) (w 0x19e438186850c5e 0xbe44f74a918d5e 0x222c2fe88f293df 0x181c2fd88949527)) (q (w 0xf9403c4a939526 0x124c23943e587ce 0x147c2704a95892e 0x6d42ac45218a42) (w 0x39c5184a97834e 0x442518c351069e 0x1b243794a998056 0x1a4c34a88b89537))))) (q (q (q (q (w 0x148c2928384953b 0x14042778908953f 0xe1c34283809543 0xe1e26f85de8703) (w 0x13a23abc8170ead 0x1b9240bc6b108ba 0x19f42744aa38d92 0x1cc20144e389c6)) (q (w 0x20c43be440380ea 0x274a274c0710ea2 0xe0a3a8c56b0ad2 0xc5c3bec6db04fa) (w 0x2a9602681149063 0x24ba553c0eb09c5 0x127c1554aa98e1a 0x3bc1a8449f893a))) (q (q (w 0x15842704aab8d6a 0x20a43648082955b 0x1f6441988148107 0xe0a3ecc47f0cae) (w 0x9ec1c148298db6 0x262e422898a955f 0x1eca04ac09513f9 0x1f243dc47b3908a)) (q (w 0x27f630189208f73 0x972558c215049d 0x1ccc0024ab3807e 0x11fc4e887f28e67) (w 0x1b6438449d18ada 0x1d5e3ab8070956b 0x2ade358845d0bd5 0x177255cc5710b3d)))) (q (q (q (w 0x51c0524abb8b4e 0x51e1698a8a814b 0x27824a0caa11281 0xc1400749e1809a) (w 0x4604b8010801f 0x11f219cc3170671 0x1aac2af447d8bea 0x280e3488a028abf)) (q (w 0x290a4bac5f912e9 0xc5c0904a4386ae 0x24de03989368243 0x1c2002c73d0009) (w 0x1d64038473d8eaa 0x2263ae808880e3 0x7120b4c77b02d1 0x1dfc0e247558f02))) (q (q (w 0x11fe3ef847e838b 0x1472247c7e3091d 0x208433b451d8fde 0x71642281c48cef) (w 0x203a28ec8450a39 0x20742474759903a 0x2263fe8088891f 0x1d523aec8390f69)) (q (w 0x20e433b47559072 0x1dee3e487a08cef 0x5a23bfc7c90f25 0x20cc39941698f92) (w 0x4f6419813c8e67 0x1d823c0c8230fa1 0x208c3c247619046 0x1e4e41187ae8f0b))))))) (q (q (q (q (q (q (w 0x11fa038c7f900e1 0x1ef43b2447f8ff2 0x1db63de876c8ecb 0x1e623c4c7bd0f11) (w 0x1ef400247998f7a 0x4861d68120800b 0xe22096c12d0019 0x1b74006812d063e)) (q (w 0x1ebe34584d48f43 0x1e843dac31d0711 0x1f6a3d0c5250dba 0x1b8c29c85470d96) (w 0x49c1c047bd8dd2 0xbbc17b878700f2 0x1b641c142ef874a 0x127424c84d48f93))) (q (q (w 0x1f7e05b8a4c8fa3 0x11823f1c5b30d19 0x1fbe27184e50d62 0x143c3fcc50b10b1) (w 0x13e4288885c8ffb 0x203c4cb8858901f 0x219428888f8901f 0x22d42888852903b)) (q (w 0xc7c3be84869043 0x9ec41484868efb 0x168c37d859c9047 0x196c2db86349053) (w 0x20e634184d09067 0x211648a86031121 0x21962a0818d0285 0x23e6355865b0bd5)))) (q (q (q (w 0x94a4cbc69b067d 0x1a9c4864a4d83c6 0x189c4e94a8b8d4a 0xd5c1ac884e9543) (w 0x8340ed824e957b 0x9ae1358738957f 0xe3a39cc45d08e9 0x1a1c270438f85c6)) (q (w 0x2b0e22e85eb1583 0x138a3c8c6a50f21 0xc543b44ac588ae 0x17aa563c00d0ed3) (w 0x7bc1944ac98d0e 0x2b22566c3131597 0x1bde27184e70dee 0x32c564c0b90019))) (q (q (w 0xb9402b8298959f 0x2b4e019824e95a3 0x71613685af0389 0x2b562b1856713a5) (w 0x1dac139812306f1 0xde603887570f2e 0x177a3b5c1cd0d19 0x2b6610a8ad78b4e)) (q (w 0x1a7c10a85f915ad 0x1de634c877895af 0x174256dc2cd0cc1 0x198c1178629038e) (w 0x16c44f185eb05ae 0x1de445c462988ba 0x2b7e187832895bb 0x2b862d886090ba1))))) (q (q (q (q (w 0x1382571c2d50461 0x8c2077c0ef0afa 0xd4c16a8ae5838e 0x6440c4887695cf) (w 0x3ce05180f295d3 0x2bae1a7835302f2 0x1de2576c1e30b89 0x1cf2577c6d10782)) (q (w 0x139a578c3c90796 0xf9c52a40ef81de 0x28ea579c4310856 0x1cc17f4af58782) (w 0x10e44e94af780ee 0x2bee34c891095f3 0x104a57ec60f0d85 0x8041984aff9086))) (q (q (w 0x2c0e32885ec9603 0x12cc29985630a39 0xb841de84108967 0x60c1df8412877b) (w 0x14ce16d824a8a3b 0x18a6358860b0c51 0x93a582c30f0655 0xf041c74b078072)) (q (w 0x2c26065800c871f 0x56125801504a1 0x2c2e1c8818d0825 0x1d4a586c1dd0b89) (w 0x104a1ebc3d907ae 0xc3439b4b0f8322 0x2c4e1e783409623 0x2c5601981e504a5)))) (q (q (q (w 0x3258bc5b50ba9 0x8341254b198b6a 0xcc39d4b1b83b6 0x2c3239dcb1b0e6e) (w 0x2e44344b0d8b56 0x81c10181f3001a 0x2c761878b050652 0x21a258fc16106ed)) (q (w 0x1522590c3b1075e 0x144447543cd879a 0x32c4c0800c8a93 0x229a591c3310172) (w 0x22b2592c877076a 0x2ca643e8b27876a 0x2cae174818f0831 0x1916322847f1025))) (q (q (w 0x21f2409c3d10de1 0xc144ef4b2d8762 0x2c465888374965f 0x1d4a415c2031055) (w 0x1940ab4b3184c2 0xf242084b33801a 0x16ac39b4b3585c2 0x82c1a745ab8fb6)) (q (w 0x3645894b378496 0xc141084b13860a 0x243c4f189268423 0xae43ec4b3991ea) (w 0x5660ac83768573 0x2cee36783991321 0x19de18684b50ced 0x5661df81590825)))))) (q (q (q (q (q (w 0x10ac21882f71469 0x2cfe2d48aec967b 0x1e7a5a0c5b1124d 0x47c259479f85c6) (w 0x8040f78ac88967 0xcb2564cadf0656 0x2e41974b43861e 0x12fc5104b45876a)) (q (w 0x1a9c1b84b4781da 0xc5418989a69693 0x28ba5a5c32b0662 0xebc59e4b4d8c2a) (w 0x2d463908ab8969f 0x1894091876d0fc1 0x27c091c37506ee 0x1a9c35e476d86ee))) (q (q (w 0x2d5616b822e96a7 0x2b7a5abc64115d9 0x1b8a5acc203076a 0x2d5c3208965107a) (w 0xc3c1da8ac892cb 0x8040f78ac69593 0xe7c44e886d1646 0x1382563c38d073a)) (q (w 0xec44364b5b8d06 0x27164e286e896bb 0x26525afc68709a5 0x2d7c2e94b618ae2) (w 0x3245394b63888a 0xc1c184873296cb 0x2da614181d696cf 0x2dae35a80eb1381)))) (q (q (q (w 0x2cfa5b6c30f06a5 0x8b43a3463b8c76 0x2cfe1f2834f06a2 0x17c430981d1045d) (w 0x74633f86890bd6 0x1eaa5b7c02708a5 0x277c2f08b718eb2 0x30c2684b73842a)) (q (w 0x2b9c4db4b758aa6 0x116c3c087da95cf 0x282e1058a0a96ef 0xca25bcc43308e9) (w 0x2dee0fa83110752 0xe12587c717161d 0x2aba5bec31f0252 0x1f3c22d4aaf863a))) (q (q (w 0x12d42ef8b7f8e66 0x2652334c6690962 0xe4c5634b818d4e 0x2e0e0c38412958f) (w 0x113c0064b85878a 0x2e2634584d0970f 0x1fba524ca490831 0x2e1a5c5c0d50ac2)) (q (w 0xcb453283150626 0x2e363a78250970f 0x3252dc31314b5 0x2e4605e8b8f81a2) (w 0x1afa5c9c0c51289 0x1cd235fc6a50c22 0x7c0884b95888e 0x1a325cbc0c709a6))))) (q (q (q (q (w 0x3542714b998b6e 0x171c0158b789737 0x2e7625b84ce96f3 0x2aaa5cfc0c909a1) (w 0x139c495868b02fa 0x28c078492b89c6 0x2aae27384e102f6 0x1aea5d0c39d0821)) (q (w 0x3245324ba386b6 0x37c1e3897c974b 0x2ea640286e8974f 0xcac0ec838d0b8a) (w 0x2e1a5d5c30f1686 0xd425d6c0c90406 0x2854271868b0df6 0x941314baf81d6))) (q (q (w 0x26f45404bb18036 0x2ed6202872c9767 0xf245dbc3cb13a5 0x170c33686e09773) (w 0x1a8c39186c09777 0xba40c98418977b 0x1a9430486c2977f 0xf0c0c989d29783)) (q (w 0x2f0e2088419170a 0x1b8c24685350fb5 0x1b343724bc58dca 0x134a5e4c535178f) (w 0x30c0874bcb8cfa 0x185c3614bcd834e 0x2f461da8b22979f 0x1a8c5e9c7210d81)))) (q (q (q (w 0x2f5e353817297ab 0xd0a5ecc0ab0205 0xba452e875316ce 0x93c12881e503ba) (w 0xf0c1ae87ad0efe 0x29a44e44bdb878a 0x2722534c3b5019e 0x3543f749c9819e)) (q (w 0x2f7e28f857c97bb 0x2704555817b09a2 0x2f8625b86a71702 0x2f8e555858d09a1) (w 0x275237bc45d0ded 0x1a9457e4be58e4e 0x2f9e0bd80f095fb 0x2c3a5f4c7270d89))) (q (q (w 0x11845f048439086 0x5cc36187230c22 0x252a5f5c6a713aa 0x11825f6c32b062a) (w 0x1d0a5f7c6110c36 0x1c7420c47438e22 0x18f43714bf18322 0x19d42ee4bf38d96)) (q (w 0x1aea5fac9df042a 0x2daa5fbc6910bfa 0x2d5455b4bf988ba 0x1cf25fdc5b113c6) (w 0x5b408847858f0a 0x253c2e24bfd822a 0x2cfe3598b3e929f 0x16aa5e3c539178d))))))))) (q (q (q (q (q (q (q (q (w 0x82c12e45a98b52 0x1b2c31c86e28b57 0x30061da898897ff 0xdda601c44714d5) (w 0x7cc4c04c05872a 0xb4416a81d69303 0x302630886c2980f 0xa40064c0b8d4a)) (q (w 0x4961888124981b 0x32404c94b1011 0x28f20ffc1ff03da 0x1b2453b431b8636) (w 0x97c0488262947b 0x43c00d8112981f 0x304e02981129823 0x305618c822b06a5))) (q (q (w 0xe4c4ef87410dc9 0x1341334741860a 0xd644604c178c36 0x1b0c35488611833) (w 0xf441a34c1b8c36 0x13dc4874c1d860a 0x23945f48919183f 0x306c36186a710c2)) (q (w 0x20dc50f4c1b8c36 0x308e351892e9843 0x24ba612c3b50661 0x28cc11a47238e46) (w 0x27e441d8a1e9467 0x30a64cc84d0984f 0x2392615c72711c9 0xec45824c2d8e46)))) (q (q (q (w 0x30c630d8a2e985f 0x2a82619c39d143d 0x7ec1984aa1857e 0x30de1d5832a986b) (w 0x27d2065c0cb1869 0x32c2c449f58626 0x281c56340cb8ed2 0x2fb41984589871a)) (q (w 0xf2432a86f0940f 0xc643ee4bed8d2e 0xfc0fb82668fbb 0x764196403f85ea) (w 0x114c1378baa9873 0x25a445684830c82 0x1bd4196868d03ea 0xd3c00380bd0976))) (q (q (w 0xc3c38586a3139e 0x249c2fb85a70b7e 0x1a8c361426f91ea 0x88c1fc834e92d3) (w 0x97c60782fc9877 0x1bac60c8c2c987b 0x296c37d8994987f 0x2f4068800d0fba)) (q (w 0x310e5bd88ac9883 0x2d0c62084ff1205 0x310639089190d46 0x9bc5d5853b1205) (w 0x22b405180ed0c82 0x7ec0fa8353001a 0x169c620825703d6 0x23d4490892708c2))))) (q (q (q (q (w 0x1c8438586a31232 0xc3c30886170be6 0x95e4b48c1b187e 0x134c268849708a5) (w 0x14c45d485c284df 0x30fe26984d10866 0x12ec4a5868b0659 0x1b0412b88609883)) (q (w 0x5e41a742578d46 0x169c52b4c4586a6 0x4a40aa4a578bee 0x2c52d4c47875a) (w 0x3086610884694b7 0x174c16485b10469 0x6c5d8802704ce 0x2dbc26742358012))) (q (q (w 0x2dbe240851f14da 0x32624c68b09c1 0x1441314c4b8146 0x18640224051981e) (w 0x15942b18b76808b 0x7de0fb8ab296ef 0x15f2559c67b0ba1 0x1712293c17d0a4e)) (q (w 0x2442626c5a70bee 0x12aa627c905096e 0x19f45ba44918922 0x2dd607a81128957) (w 0x1ba2628c073008e 0x7bc0064c538c6e 0x315e40286e698ab 0x1d0636783bb0e81)))) (q (q (q (w 0x45423c80110221 0x11142694011809a 0x316e13e838898b3 0x317633d8615141d) (w 0x3d262fc08f00a5 0x1ffc2e34bfd97fa 0x3140fd832c98c3 0x1ffa19dc33b18c7)) (q (w 0x19ec4c74c659316 0x3540bf810e98cf 0x31ae051811298d3 0x8c2636c3b10195) (w 0x4a40064c6f839e 0xeb40ab815100ca 0x23e62db88f898e3 0x1fc2419c6d51065))) (q (q (w 0x30ac48c4c738d4e 0xc6e35a831a98eb 0x1f7a2edc0730bb5 0x1c5c57747df897e) (w 0x2d1618a8b4495df 0x28525b4c31d16d1 0x1abc61d4a158d6a 0x307634d8c1c9877)) (q (w 0x7da2fbc5f71451 0xe7c43241f785ea 0x71618581c490cb 0x2caa259c6d30965) (w 0x182c5fd46d386c6 0x2cae34a8ba29453 0x114253cc39914f1 0xc744114045808a)))))) (q (q (q (q (q (w 0x3be35a80ee88a3 0x2dca37bc6ab0ded 0x1a7c5fa48238d3e 0x2e8e3888ba696e7) (w 0x1cea3a0c3570e81 0x19cc334473b86ba 0xbec03a83008cd3 0x192c241864e85f7)) (q (w 0x120e2dd8b688603 0xcaa325c6b31811 0x2da633f864f8182 0x2d7a5d3c0470215) (w 0x2c0a5fac219088a 0xb8452e4b038416 0x94418381e505d2 0x1dfc4ef83450f76))) (q (q (w 0x85434f80390f5a 0x9bc00380f097f7 0x12dc4ca8aab02f6 0xe45ed8bfa98ef) (w 0x9425edc2150d3e 0x18145264a3f947e 0x16e40f48a86949b 0xbc4ef4a87863a)) (q (w 0x20343d6884917f7 0x8542fc85df1022 0x1752406c5a70d36 0x13a40ca4c798c92) (w 0x30de0608c36832b 0x16e41a7880303ad 0xffa401c00d0456 0x31141a781d705a2)))) (q (q (q (w 0x3411585b918f7 0x2d418788030752 0x2f5419280c50182 0x1aea401c6a90d82) (w 0x14d44e94bd58e36 0x2ffc06f86e50c7e 0x14fc3744c7d8d92 0x2c3c5d987be98ff)) (q (w 0x24941e388bc9767 0x320e1e388c09903 0x2d41d581a91509 0x1ed636d87b4950b) (w 0xcba40cc0711031 0x78c4f84c8583e6 0x113c3d74c878c82 0x1f261f187c89913))) (q (q (w 0x4ac36e8a2b0fcd 0xc44195412b875a 0x265e1e889968fcf 0x322e22380cd09a5) (w 0x32362208557099d 0x323e490860511e9 0xa94648c2ef0801 0x9ec1d6831d180e)) (q (w 0x24842fc89269927 0xb2c6484c95912e 0x2b7656e88ba9923 0x300264bc649090d) (w 0xa8c31a4c9983de 0x4842008c0705b2 0x16ec3da86db02ea 0x18c2438787140a))))) (q (q (q (q (w 0x4ac1d6831d00ce 0x325a151c27b0012 0x1b243bc44018c8e 0x7c420082ac8ef3) (w 0x11d43078462992f 0xbd41764c9b88f6 0x2a1a17aca8905db 0xa8c2284a878442)) (q (w 0x2409583ad00ce 0x327618e8c988547 0x198a64fc6a913cd 0x199c19f4ca1859a) (w 0x12740a94ca38cea 0x32960f782a482a7 0x8ac1a742ef85de 0xab2654c6b3194f))) (q (q (w 0xb2417f4cab83de 0xcf217fc2a503ae 0x94219ec3450cd6 0x3ee20b833d01f6) (w 0x3ea1a2c0c10661 0x20bc3d289630efe 0x3ee38d8b2b104a 0x1c740c88039147d)) (q (w 0x2d4439c891911ea 0x3ec496868d0986 0x2b2446040fb8d56 0x1ce4647441786ae) (w 0x29ec43084c301f6 0x25410580a50182 0x8cc16d80910132 0x301c53988c11926)))) (q (q (q (w 0x2b2415281d705fe 0x115418e800b03de 0xee436d85bb193a 0x105c64b840508a2) (w 0x1ed409382f5112e 0x9ec004812b090e 0x2392052c3ad0546 0xeb4151827b05de)) (q (w 0xb2411940a5814a 0x4ae27d88f481f7 0x20a448c42a5921e 0x2bdc4308c910a06) (w 0x8dc24e84951206 0x9ec1518cab012a 0xbfe0528c9d075a 0xab424e80c102ad))) (q (q (w 0xa8c04a82ff03de 0xbfe05283ad04f6 0xeb413d82a31949 0x2abc340897a882f) (w 0x8dc20b80fb05fe 0x3ee13d83ad063a 0xe0409382f5112d 0x3ec1d6827b0546)) (q (w 0x105e544889685ff 0x54a228c0fb112d 0x7a417a82ad024e 0xbfc20b809508a2) (w 0xeb413d82a301f6 0x9ec15182ef014a 0x7bc56f40fb875a 0x24b207dc3ad01f6))))))) (q (q (q (q (q (q (w 0x2b2a0a9c89713fa 0x287a0f4c3ad063a 0xa8e1ce8ba112f2 0xab61ce853b1389) (w 0xd9438d877717ed 0xbd63ae87a685df 0x265c17fc9770d75 0xd0a20bc3050e1a)) (q (w 0x11f206bc30901ae 0x2e1a228c5f51002 0xb9c4e944958192 0x130e0678c2e85cf) (w 0xcf239cc305132d 0x64c39f4777842a 0x1ed61718bf08327 0x29ca400cac10be1))) (q (q (w 0xeec58548298406 0x25ee35a8a1292ef 0xd4a4cbc21304a1 0xf1c5d94a1381c6) (w 0x2a261ce8964947f 0x298a0e7c1cf045d 0x3141984a638182 0x2b2e25d800c9583)) (q (w 0x270c57bc1f3040e 0x270e06486c3170e 0x109a585c0c11609 0xb6c1574b51834e) (w 0x37606e8732855f 0x116a5f8c3b51615 0xeec2084c078f02 0xc5c1a94c2f86b6)))) (q (q (q (w 0x324622284d6991f 0x222a224c4490019 0x992308c6110c1e 0x1342132c0930132) (w 0xf32013c4cf004e 0x7fc48e43cd8c7e 0x55c2928132923b 0x12dc49f4133829a)) (q (w 0x199438e8a769927 0x2f9e5f384e08ccb 0x31de25b8c7709cd 0x23d264bc6250c89) (w 0x111c26b4c9d8c0e 0x32ae11589ce994b 0x1a321b9c31706e5 0x112c2434cad8b6a))) (q (q (w 0x323625b8c8c8897 0x5540b6808d0379 0x112c2e9408d82a2 0x180447a41558dae) (w 0x1fec34641bd9242 0x32be30685b10ede 0x32c632d85b70be1 0x5062f881410bd9)) (q (w 0x2a8a2a4c5090a91 0x30c43f4cb3906e 0x32d6298854109a2 0x44a65bc6230571) (w 0x1a2c2c98c9f04b6 0x1b042308a1509c6 0x192c0758bd7145e 0x254012825c84b7))))) (q (q (q (q (w 0x2560208c110222 0x22e2022c60d0089 0x1a86350869b0d32 0x231434b869b117d) (w 0x23160248078917f 0x23aa01ec03d0229 0x23b250ac8fb09e6 0x32e650a84eb09fe)) (q (w 0x289a3f1c7e30895 0xfec5184a27843e 0x32f639089189977 0x112265fc4430ba5) (w 0x1bdc23b822101ca 0x183422e804d13c6 0x134c00f826e8893 0x1a6448746f7822a))) (q (q (w 0x1752661c92f1983 0x2df2102c44f040a 0x329c0064b7d8db2 0x15e403c4ca78ff6) (w 0x25ce0738972998b 0x175239ac44f0e69 0x1143fd4cc78c8e 0x1c0a022c689044e)) (q (w 0x4a40544cc5998a 0x24c657d89309993 0xca257dc00b1955 0x9ba4dcc32b1372) (w 0x1db2655c32d03f6 0x804006476d963e 0xd3a665c1ef163f 0x48403c837f045a)))) (q (q (q (w 0x48609386b3062e 0x49e44784eb1119 0x172a1bfc07300a5 0x741bf4ccd900a) (w 0x30dc19683ff06ff 0x31400643ff8182 0x334600e8052999f 0x227260ac6b31829)) (q (w 0x2e0a669c8a515de 0x62c39e4b838796 0xba45784cd58302 0x336636486f099af) (w 0x30dc592838f119d 0x2342467c13514a2 0x334c619890b15de 0x209441389bd106e))) (q (q (w 0xe7410088a4964b 0x140447d4cd3801a 0x6344344cdb8ef2 0xea4208841305c6) (w 0x14044394cdd871a 0x337e38a8413031a 0x1062670c365112d 0x29da671c36505c6)) (q (w 0x1cfa53bc6c9073e 0x338c3f081810316 0x33961cf8bc717e6 0x4ce09981750299) (w 0x532673c07f0329 0xba40ca41998332 0x31ba674c4110826 0x2b8c1a84c6f859e)))))) (q (q (q (q (q (w 0x2db2675c317191e 0x7cc0064ae395c6 0xedc0718cea99db 0x81c101800d19df) (w 0x194c56a4cf183e6 0x2b5638b86f117da 0x252c00680c50659 0x4f440a865899e7)) (q (w 0x33d60e3800c902b 0x1bcc2c2c5850825 0x209441789bd12c6 0xe6c6714cf78e2e) (w 0x15f40b8810c99f3 0x1344269851f08d6 0x270425b846109ca 0x27ea086c0eb0d6a))) (q (q (w 0x444047c10f011e 0x11ae35a80eb02e3 0x3267dc0430ff5 0x13ac4884cfd81c6) (w 0xc3c235894099ff 0xc3c2358cfe9a03 0x1aea680cd01120a 0xd94364839f19ee)) (q (w 0x140444688730bfa 0x1e44628113034a 0x118411483b907e2 0x24ac647835119d6) (w 0x1c5c2ec86b501d6 0x131a681c941062e 0x91c02e848b0cd2 0x104c20a814515aa)))) (q (q (q (w 0x258c3a480131502 0x210441d8971137a 0x21fc1cf8a3d106a 0x1ec089817f034a) (w 0x6fc2328079118a 0x82c11483b907e2 0x323c1a88ceb08c2 0x176435a80eb1256)) (q (w 0x1b2444c83170e2e 0x340c4828cff0a76 0x337a02ecd010156 0xe4c0608bd512ce) (w 0x232c2fe83650782 0x1744968501111a 0x28f443a405d9a02 0x21044b18ce287e3))) (q (q (w 0x21d445283f1031a 0x30dc1c683a909ea 0xc5c23587170656 0x259e27a888e8917) (w 0x2a0618b846b0916 0x2b562d385f916ad 0x2fda540ca811259 0xfc644783f112a2)) (q (w 0x2a0602e80c91501 0x258c66fc38f1149 0x2f541f8882f076a 0x17f41c68717119a) (w 0xcac4b384f506ca 0x1742ec810d061e 0xfc602e80c91502 0x81c0f98cfd021d))))) (q (q (q (q (w 0x30cc20a892302fe 0x29e443f4cff85c6 0xe3467f88af076a 0x20dc187832b065a) (w 0x2bbc425884712c6 0x1c5c2ec810d1222 0x226406488d50782 0x17602e8a8107e2)) (q (w 0x11ac086c4f511b9 0x44467d846087e3 0x1ad4075892b08d6 0x287650e800c9257) (w 0x2a0610381f3088a 0x239c2ec892b0219 0x140446d4cfb80ba 0x33ec02e88e70192))) (q (q (w 0x104c66b841880bb 0x246266acb3519aa 0x149c1c2405d80ba 0x335e27a890e8a4f) (w 0x33ee1c68a511281 0x1c5c66d83c11195 0x12ec6768b2499b7 0xcb426883b50052)) (q (w 0x14c466d8a5109ae 0x1c5c67d85011546 0x26f41878827106e 0x29dc43e4b25904a) (w 0x20dc187846b164a 0x122e2458717104e 0x287610381f31439 0x23b43018a811215)))) (q (q (q (w 0x142c1b284f50d76 0x11ac4a0832d14ef 0x122e38b848b061e 0x122c187846b12cd) (w 0x3ac60a800c8917 0x336e2808900964b 0x250260acc151725 0x3140648cdb164a)) (q (w 0x122e245805d016a 0x2c960758c1508d5 0x13ac4824c15861e 0x2394245892c99b7) (w 0x33b660a89408917 0x12ec0148c55114d 0x151c26884d719ca 0x2cd455188770a62))) (q (q (w 0x209c4b18837119e 0xcb438a8365105e 0x233e064832b071a 0x1aec4a18a811089) (w 0x33b4064832d119e 0xd9438a830f182a 0x245c44888df1236 0x259202ec05d0916)) (q (w 0x243448588a50b4e 0x2b2c137448b911e 0x233e10081ef108b 0x29c2245c6c90915) (w 0x17602e88df8d52 0x44203ec07d0329 0x75a676c0b501c6 0x33ee63d837b86f6)))))))) (q (q (q (q (q (q (q (w 0x246a67fca0d199d 0x33fc495491b9282 0x13d466d492b81d6 0x24ac4a0c919121e) (w 0x2502495c05d19da 0x24ca495c92b0d6a 0x24ce064832d18c6 0xc3c60a8ced1972)) (q (w 0x184c40449419232 0x33b4499892b1282 0x29d2404c30f00ba 0xc3c0068a0d020a) (w 0x24ae02e88090082 0x38c4a0c9fb021d 0xc3c49580b514eb 0x24ae02e8809008e))) (q (q (w 0x1ad40268cb91235 0x246e02e88091256 0xcb40f581fd1089 0x211602680410192) (w 0xc3c02e88091236 0x2114676893280bb 0x237c02e4809861e 0xa4269405d925e)) (q (w 0x12fc664491b84de 0x1d5c17480149257 0x1d7c3b18b671993 0xbc32a856701c2) (w 0x277c3bb8b730612 0x25c43d28717042a 0x20bc3bf8825137a 0x34064d4832e99b7)))) (q (q (q (w 0x340e1e383c11161 0x336e2fe83c719b5 0x2fee3d289bd17f5 0x34161c9839d1139) (w 0x2272683c43d0b8d 0xe5c1bb489d8726 0x1d8c66487329a13 0x59c32a80e10ebe)) (q (w 0x1ddc5b983070612 0xf1c10a89df17f6 0xe1a664c9710f4a 0x17f45fd87771946) (w 0xe1e4b887a5042a 0x17bc2f581c716a9 0x342e1718ba096ab 0x2a4c49485ff11ed))) (q (q (w 0x1c5c38988e69527 0x24ae072892a9a1b 0x343e06083ab0fcd 0xc7c4954d119a06) (w 0xd5c1b288c29257 0x22cc1af88e69a27 0x3043f34d139a26 0x342a68ac38d158e)) (q (w 0x2b1a68bc84112c6 0x114a68cc38d0fce 0x19b44a74d1b8046 0x1d0c1748c7c929f) (w 0xca23a1c3930422 0x25f45514d1d8406 0x64e0c381929a3f 0xa5a690c39f1a3d))))) (q (q (q (q (w 0xe6c20842978402 0x2cc4954d2385c6 0x24ae33f8c488167 0x2884040868b0a4d) (w 0x19444004527902e 0x19c401786f10ac2 0x1ac419e83410416 0x200666d8bf68ce3)) (q (w 0x19c2624c2c3067d 0x117440b867181aa 0x2cc1888d0099b7 0x2a3c1a04d258182) (w 0x336a547c3030d16 0x341a66dc9bd0f4a 0x24d44964d0783ca 0x2a3e33f8a8e9a4f))) (q (q (w 0xa9a694c9791479 0x1e8c17542a783de 0x85439c407180e2 0x1fbc51088c711c6) (w 0xbae25f80e50166 0x177a3d1c2151575 0x328c06a8abb958a 0x328e10a85fd0eee)) (q (w 0x17844c284571735 0x2a8a5cdc2150bfa 0x2a6c42388371a2a 0x344468ac7170a76) (w 0x1a9c5384d1180ba 0x1594696c8b91a57 0x22dc4358d1100ba 0x121a688cd2700ba)))) (q (q (q (w 0xc7e18f812918b6 0x1bca62dc0c1021d 0x267e3688739133e 0x345668883c71a29) (w 0x2a2a271c0e909c5 0x343c46a8a710e82 0x349c68a85650a76 0x23fa68acd110e2e)) (q (w 0x2b1c5a58b830e86 0x30468783b511aa 0x1eb441b8d0b1146 0x1c5c425884712c6) (w 0x23ea3a1c357078e 0x34543a187791a56 0x34441e387171a4e 0xcac14b83288e87))) (q (q (w 0x2c060628b00852f 0x34b23a1c74310f9 0x4ba5a5c05d09d6 0x2d2c45b417582ea) (w 0x104a5a5cd2700ba 0xd5c688c39f1a52 0x1d0c0c68b4b078e 0x34ac09347438e2e)) (q (w 0x49e47287431a4e 0x134c222850b1169 0x2d2e30186ba8e87 0x111468ac50b1115) (w 0xf1c67b4d2789a6 0xe1c4124cf78d92 0xf1c38b880117ee 0x259e4b388989003)))))) (q (q (q (q (q (w 0x2cc1888b1f1801 0x21ac458889b014a 0x2961cf8393073a 0x20ec30189b517a9) (w 0x2943a18aa3117a 0x13442698531092e 0x29625b87170192 0x26b23a1c3ab1a49)) (q (w 0x22741018a45168a 0x1d0c6858aa3071a 0x20bc4138963106e 0x1aea3a1c3c70e2e) (w 0x1cd42228743193a 0x134426985310e2e 0x22aa3a1c0c9096e 0x247c0068c331932))) (q (q (w 0x288422e8670923f 0x246c014891f0ce3 0x2cc18883ab1312 0x12dc06484d3078e) (w 0x20dc41289bd0f4a 0xe4c67b491f904e 0x6642be4d2591a6 0x1944c48a8f0102)) (q (w 0x12dc268854f0402 0x227404140818192 0x20c1da80808107 0x342c692867104de) (w 0x1e944de8963123e 0xf1c38b8825105e 0x134429880f71002 0x1aea040c0c9096e)))) (q (q (q (w 0x1c5c3a1808113fa 0x1c5c688408190fa 0xf1c0408083831a 0x2a6a040c92d014a) (w 0x1e944de83411716 0x1746898080814b 0x114444a4081824e 0x220c34686410d62)) (q (w 0xa40068c99039a 0xeac36d898903b2 0x66625b80b30622 0x26f444586711129) (w 0x20d42858a030f4a 0x221c1c98aa319ee 0x121c69388930332 0x134c2ab854f0a62))) (q (q (w 0x20c064886709a2 0x221444c83c706b6 0x49c02e84b70102 0xe7467b40818e2e) (w 0x20a44c488a514ee 0x66638b83110756 0x33dc53b87711285 0x1c5c0cc88cd0726)) (q (w 0x121c36d831e8333 0x13442ab854f039b 0x2d940f78cd30976 0xe741c988a5119a) (w 0x180c5ea8cf7071a 0x32448681991216 0x21f20ccc0f71002 0xf1c27a81990106))))) (q (q (q (q (w 0xe7c2094199927a 0x6644964671831a 0x17404089671a26 0x185410c4081824e) (w 0x2fec54687768333 0x5d41c447438f4a 0x1efc66f41758706 0x277c4cf87a50aca)) (q (w 0x20061828717042a 0xba45d68c7d1179 0x10445c18b351136 0x211c4b188371a16) (w 0x340c6958add1096 0x1c5c3648d0f158e 0x22f66958080913b 0x22ac48fc6a514e1))) (q (q (w 0x29c2400c3c71002 0x20041da8a510cfe 0x22f46858d0f11aa 0x174093889d078e) (w 0x29c2400c7170102 0x235418289df1516 0x1e944de87791a1e 0x22741e388010f7e)) (q (w 0x49c040871700ba 0x227666e87e69003 0x1eb40078c690825 0x227442588d5158e) (w 0x19c443a80c90ef2 0x21d244ec3c70e2e 0x1efc4de87790106 0x23041e38d2b113a)))) (q (q (q (w 0x1c5c093805d1002 0xd5c46040818102 0x20602e80811003 0x29c244ec8350dc9) (w 0x20444b48bd8cfa 0x1dc40e389e28103 0x180c46c88e11452 0x2fdc35d88e30a16)) (q (w 0x336c48d49439112 0x328c680832f11c6 0x2a6c2b082eb151e 0x25c43d284b70186) (w 0xa44a342eb937a 0xc4436d832f0706 0xee41e888c70166 0x2a8c243838d05d6))) (q (q (w 0x134c29885570a9e 0x2094413883709a2 0x343445984b71286 0x239c06188891a26) (w 0x2044738127021a 0x2e2c37940b380ba 0xe240e48b1e85d7 0x227c1888b650fbe)) (q (w 0x148c1c683a1118e 0x156c51e8a790a4a 0x134c4138497106e 0x32425b894309a2) (w 0x344c059810d10de 0x1740938d0d11ce 0x2f7a059c0811112 0x11845c084e702f6))))))) (q (q (q (q (q (q (w 0x1a9c53684d3088a 0x250e4b2889e821b 0x23624b3c32713bd 0x43422288dd09e6) (w 0x43606488bd09a6 0x2a7c1c683a91285 0x231c68783110ab6 0x250e36483b907a2)) (q (w 0x171c53881d91399 0x250c3bc88471272 0x17e42d38d2b11ba 0x125c219810d11c2) (w 0x32445e84d109a6 0x222402e88b311c6 0x20438781270166 0x3322040c0b3123e))) (q (q (w 0x209441783870efe 0xd5c1e385fd17ee 0x20448c40b38e2a 0x43658f83308103) (w 0x49e18883a9052d 0x394088804d0fdd 0x139a14bc0b5097e 0x12fc07286c317de)) (q (w 0x2e4c50348b38d4e 0x31461a48bd93ea 0x264519826491c3 0x21f204cc4ad00ea) (w 0x238e19882658182 0x24b21a2c1f50689 0x238400649438a02 0x161454d48e193ea)))) (q (q (q (w 0x20d442089bd12c6 0x250c6958cb88b0b 0x28ce396829293c7 0x278e040894313c6) (w 0x2a6a2c2c7170b09 0x1b942c1858715fe 0x1b2438b83c70b0a 0xd144514a7786b6)) (q (w 0x21cc53b838d073a 0xd161e3835b0106 0xd144828d2b1429 0x236c02e88b70102) (w 0xd144828a3313c6 0x1744f188b711b6 0x110404c43458102 0x13430d8a5f08f2))) (q (q (w 0x211407289ac8133 0x32408a810f0082 0xcb40fe8caa93c7 0x32449984bb142b) (w 0x26fc4fa89489467 0xfa545c33114ef 0x6ec23081f70bca 0xedc00680e9172a)) (q (w 0xc44189892b09ca 0x147c14b89330cfe 0x125c545814b0ab6 0x12dc26984d113c6) (w 0x24f4461403f8192 0x7de62084d08377 0xd6c2c28aa30a62 0x16161e380c90e2e))))) (q (q (q (q (w 0x1de465a8cb3108d 0x1c5c2c289111882 0x2e1a2c2c3c70192 0x16140dd45e583fa) (w 0x4520ddc0c91a32 0x13430d80110296 0x285426880118526 0x19fc33e85858656)) (q (w 0x6ec605846314e2 0x20402e80c9007e 0x26bc422405d868a 0x28520ddc1150082) (w 0x29c4231867f0022 0x134427a88e71816 0x310445e803f11ba 0x2041a2805d0192))) (q (q (w 0xc5405a832c8023 0x176344832c807f 0x2e8a008c0111231 0x287453543458c82) (w 0x28743b84717888a 0x2b040064845888a 0x314103833091cf 0x44497493d801a)) (q (w 0x278e0608c248023 0x10261dc8409166d 0x10fa538c5b30ba1 0x15146904a8b8f9a) (w 0xb9e5f982e6951b 0x29322eec2c10bb9 0x18cc1434a8f85c6 0x2a7e0f48ace8c67)))) (q (q (q (w 0xa52560c8671106 0x140c4304add84d2 0x2cde008886095ff 0x2b1c68c8a9f10a1) (w 0x2a7e1cf884d073a 0x1bac2028503166d 0x2e0e1d5887c966f 0x2b3a5c5c3a91a39)) (q (w 0x30961d5832b1302 0x30d61b1836510c5 0xc7a59bcb371231 0x2a403386830982) (w 0x2a6094808d188e 0xde20fcc1f303f1 0x1b4c04f86270a32 0xc41bb8a9b0de2))) (q (q (w 0x258c00782111626 0x21043d287b3137a 0x1b243888363106a 0x3a18fc3050726) (w 0x1efc3d287b30eda 0x1e94106873886f3 0xc7e1b18835063e 0x26f439c8b030de1)) (q (w 0x7bc62544c18f4a 0x944298851136e 0x1aa467a834e8edb 0xc441958329004a) (w 0x7bc44d4b0393e6 0x1db44f98b03001a 0xc441958329004a 0x2e4c582476d91aa)))))) (q (q (q (q (q (w 0x220a589c8af03de 0xd94625c94b1996 0x2c4e56f89f31626 0x340c44d8b7b1109) (w 0x1db44308b131a26 0xf1c1e083b9080a 0x326c25480788edb 0x3445084330452)) (q (w 0x31408284ed098e 0x1b9441d80130156 0x12c407380e30a8a 0x22b2114c0eb114a) (w 0xf0446a8b138752 0x1acc525476d8eda 0xa5459882769497 0x24840f1863b161a))) (q (q (w 0x27e4420877b0eea 0x9de2a286e51076 0x243c598c4ed11e9 0x15c13b8b4d18d3) (w 0x1b944208749028a 0xf2c1e483c10a8a 0x1db4203840b081a 0xee44db80eb0d92)) (q (w 0x9de4308a2f0be6 0x1d240a2805715e1 0x1b941b588410f26 0x2ac43e854504ee) (w 0x10341e386b71686 0x9de364876d080e 0x2843f085ad103d 0x1cfc39b84b5023a)))) (q (q (q (w 0x15c49480a195e2 0x6fc654805b00be 0x2ac5c981450286 0xc3c1e583c90772) (w 0x151437288410e92 0xd94496411d8d92 0x1e4e3ee800c896b 0x207e1a880eb111e)) (q (w 0x3448681bf0141 0x13bc40f86b50d66 0x50c02d805f00ae 0x31405a811d028a) (w 0xf2c1e483b90156 0x1b944208749061e 0x1d5a050c6c90a8a 0xdac51887b100f6))) (q (q (w 0x6cc08a411d9132 0x223c40fca31008e 0x28c61a880eb09de 0x101c20680a10659) (w 0x2bc618788610eda 0xeac13b84b510fa 0x326a13bc3c111aa 0x269c104861f0052)) (q (w 0x4542cc898d045a 0x21043bf824d0056 0x71c105823703b2 0x28bc2f986a90d82) (w 0x1b942a2887c8053 0xd3c07580e30052 0xc3c14486a9136e 0x169c2fc8aec8053))))) (q (q (q (q (w 0xeac014892c849b 0xee459b836511aa 0x1b24203840b0782 0x207c44b4029864a) (w 0x4fa25ac30f0d52 0x2524433413f80ae 0xc3c518811c8b33 0x1d5a08ec325096a)) (q (w 0x7f43d88923027e 0x22641b58c3710fe 0x11f209fc1d911aa 0xdae44988950c82) (w 0xce412a898d0215 0x7ec00680e314ce 0x9560ec836b03d6 0x27e412a81fd112d))) (q (q (w 0x15141db86e51076 0xce61928289026a 0xdae44383ab10cd 0xedc43c8c2704a9) (w 0x11f212ac3250512 0x234c50f8641100a 0x76412a83ab11a2 0x4fc19c836b03fa)) (q (w 0xa425a811d0d66 0x2cdc2028277064a 0xf241e383c10772 0x1db4203840b0796) (w 0xa618788610d92 0x1acc1a88b0b0fa5 0xa5456a82691252 0x210441d877b13f2)))) (q (q (q (w 0x26a44918a1f0c82 0x235456f81d91606 0x101c20583c106ca 0x4761dc89f3061e) (w 0x99209fcb0311a9 0x1db408e833115e2 0xf044308029027e 0x27d443342558772)) (q (w 0x27cc06080a10b32 0x2c141dc83c1027e 0x1034014811d04aa 0x320c430876d080e) (w 0x2866338bce8053 0x1d4208ec5370dc9 0x171420a863f0316 0x136c2ef823b047e))) (q (q (w 0x2a6c420896312e2 0x194c41d89f917da 0x1b9441a89bd0de2 0x2fc443e839f0a8a) (w 0x17cc2d38a89115a 0x2aea09fc6c9145e 0x243c64f80eb0416 0x26f454d8561027e)) (w 0x1514372883512e2 0x22b45f8887d073e 0xc3c36488971512 0x4fe51785a70be6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,103365435662468),(2,224852409729028),(7,11437553315291949621270),(8,1144037463540572278),(9,3449173),(10,89464347826477860678582277),(19,120960574963845),(20,316951037805644557952609624088),(22,115154906977544363202445344),(23,14093889002891697963059),(24,94905362591999278646181930),(30,720660062952104069),(31,11007107219),(34,1040457420286353577),(40,70125076996477583451422852),(46,15235055764),(48,3166831054731258442075770483596567635896172548),(54,125906028142740),(55,1008900880973963325),(56,1807988108998335512592),(62,29015916919841163728584717),(64,76775054551657472173531254),(65,4685909879624370159645),(68,129660245848911147956273160),(70,4543804502870635766708869174321300),(71,74355690216355528319336585),(74,7047417435763808321669),(76,5050889511435042327216342187712665),(80,616564265711220684234379526276),(82,562182197415578292728456314552609004773426),(83,119859250946199),(84,304929558425733114329430414417468262088851),(89,314473344338425440251804983320),(101,12617851037),(107,93696104703966974746763283),(110,14499532685342140456964),(111,1711438235668676668),(119,76775054668776904834203831),(121,963857191877664917),(125,1035930730243580061),(131,53198971810228306418278551),(134,846771848574304402),(142,14020102023847879548988),(144,69822365989282252313550992),(145,3501383072076922298810711849723603158101622802),(146,1126004372998037658),(147,12550774937),(149,13422485529),(150,986391133604241540),(153,472949921383446610264605212812),(158,216061149134924),(159,22746659977843016869315231395330586998762681909305),(160,74357719596934553090203814),(163,131403183644834),(169,136354744041577),(170,631425288764845945698136006820),(172,53175488824961706233567976411357397023),(180,130869688240410236721250326),(184,9076622340863711953044),(185,136905708085417),(186,619035913036677177452637946002),(201,1842025578270933025),(202,29015916919841163728584720),(204,9187541524128665870537),(221,959359640101134484),(222,125357748330601),(226,124825391170226766032961571),(230,65893984287358909412515987),(231,819750801170038951),(232,71939609568164878675763374),(244,102815948365981),(251,120960574627988),(252,129757943210147),(255,125905424130194),(258,8707894651364685750405),(264,93696104717478324525719593),(268,8707908163813708046537),(276,186344475147569444742970228967081212340390600464760861),(282,70126146966182303028650117),(294,13134568225872583958569),(299,1148554805519777849),(301,75264709082523057165508761),(304,3219755),(306,10268876828),(309,146090526637718666236546646020),(311,8412674679794329354372),(312,11342749740),(329,140754200109225),(331,999917326118887571),(337,316951037178365185804200181805),(338,14362935321),(339,8707709982337003790499),(342,2596415853635486821316679812096032),(343,8707709974639616819249),(348,4095654622005155168305),(371,63140926171064950437033200548648951838),(373,63474998036789785554076889804230344727),(374,97318390276254),(375,36876702096757416507441193),(378,2580791),(381,105564995944616),(383,11474451341128017707064),(384,15906668716),(397,118209782268051),(399,518611431075428588034196626674230690545689),(403,1711438233319473203),(410,8449631219985530691716),(413,4706083592785586594264687895060616),(414,11437260579666835849238),(418,314467297753778835560939757600),(422,57430728741759515966472329),(426,869295345141883030),(439,103366039773330),(440,136905708314825),(441,1148553157460549782),(444,29322792862347254105496504078561659066504651882524),(445,559606630938590013657701449891),(447,900812295525097609),(448,855787295844155546),(451,562167740377488537115842618016073093931049),(455,792320315454636805206386778153),(478,792320313167218022068265541673),(486,269902968825107387188026966044),(491,1765480877145907216),(493,38083487868852574695440400),(498,106115691372688),(504,475424290009563417201575993408),(509,140200551833744),(511,42207045823518517160077896663790985353),(512,130307497607341),(513,1144019321196298385),(516,402935199907383222460438280696784428015652),(523,314473344338429940552964694054),(548,636378257737113098487508312217),(549,1053968221517553861),(552,316949224417018739693548142628),(565,968374537145229460),(574,13134626775416653520932),(575,222658218901580),(577,1058448727910678691),(581,38219929798096290749909839012371808316),(583,128452353245149422426816524),(584,114912388489360),(586,125908376912025),(591,8154384221869138354346),(592,13134626772667739963428),(597,1112512817314111641),(601,124826276785104381853261853),(608,37727754321083773387929728640909207258639733555255),(609,117110941868189),(625,999917328065093785),(628,158882517467152),(653,75564800543957035869487248),(654,792320313167218022068265410585),(656,1108007019066613958),(659,5152351079170898170294341528412310),(665,89467041267289802433413156),(676,116561655308313),(684,123160135106716),(687,9408884439714182324393),(706,5050847417241912812770189584310420),(708,11006386237),(724,3726688208735562776580),(725,792726454156722215),(743,213862125879372),(749,9224218816401005355167),(750,886400735498763035597200678959),(754,125908376952980),(763,13134568225872584286281),(776,1121524415822626856),(788,76775312972733532064891048),(793,1022412784468844706),(797,13134563722822712401961),(802,4021867644610805334060),(805,136904701305001),(807,103366039675033),(818,14020061477705592832029),(820,7261360160768445546277880891457540),(824,96718788372538105765756957),(827,126035018231857714397929491),(828,1153061708313116862),(848,139652339515511),(863,140754200354985),(873,96718788228420167501291537),(891,68916630976875146876493972),(898,968374535937269896),(899,9445746397714729664657),(907,1031441426146623636),(913,141303955857534),(920,8560248627436069265541),(921,216056316706820),(922,1031441426750316677),(923,218255339962372),(924,11437553315291949621286),(925,8052849504587070771455789512204306),(926,217706389553168),(927,224853215133712),(928,38689426671314221564092457),(929,562187348275498766096507808976207419465769),(930,3481897),(931,824254399589310608),(932,3547421),(933,120960977641620),(934,3252489),(935,2629929),(936,38387305910397901178519568),(937,215507366297616),(938,126034132481866612198375459),(939,220455168622608),(940,3481959),(941,959364587500781715),(942,3416379),(944,3252503),(946,3350807),(947,3449113),(948,12617752723),(949,9224480037823776596131),(951,8560320698775009304709),(952,1040457422299799716),(953,1031445275242807501),(954,15301713965),(955,93695551328666912121233430),(956,14093889002891899494462),(957,3547437),(958,65893984296366659362726035),(959,3547433),(960,3252551),(962,162181052350480),(963,106115691405456),(964,3350823),(967,3449129),(968,140754200355017),(969,9076653868810956324996),(970,12953542820),(972,3350827),(973,3416365),(974,9445602264932320223377),(975,2474721396012838906492049584103449),(976,8154447272264659714180),(977,886400735498763035597401940009),(978,3383607),(980,3449143),(982,3547447),(983,990909029164671124),(985,3383611),(986,792310943992116007042155880473),(988,3547451),(989,732891635790277066021579030536),(990,14611532744612358094877),(995,11843386222602208739384),(996,9408708775686597656746),(998,3252549),(1000,1067470223769706644),(1001,470474041341850409802881228946),(1003,93998705134288352645152816),(1004,4095654622005155168302),(1005,217710416576588),(1006,1107989974220087459),(1007,7933059316282608001171),(1008,224307486343244),(1009,619044377030187124733630783666),(1011,12617998484),(1012,267426182051991750787713015844),(1013,940942028977687639730667618340),(1015,999917328870736022),(1016,1153058410315161801),(1020,900803496478777368),(1021,12282388612),(1022,109961364316257),(1024,100059920670761),(1025,616563963332101749948487508117),(1026,3121509),(1028,117110270664857),(1030,21270224053624494666641532201210404905),(1031,117661167190137),(1033,945824880326280696911855312951),(1034,4649079464413601824814),(1035,1040453574143320214),(1036,201763470950416),(1038,1144024266716463225),(1040,900819991233765430),(1041,2231322579062277784232364159156265),(1044,125906632155284),(1045,125907034849453),(1048,8670825501939333521581),(1049,1148547663124029610),(1051,3416445),(1052,138003474981012),(1055,38689611017154469984395312),(1057,948300457066335173413345624089),(1058,1040457422299799700),(1074,10478187518766954528788),(1102,1855553423408857148),(1113,1121514516057890963),(1118,12617851033),(1119,139653413257335),(1122,905319193217540233),(1127,8412674674294959415444),(1135,1144051209583722679),(1136,103365435662482),(1137,103365100118044),(1139,846766900772020370),(1148,1148547113166889158),(1161,92369782481033),(1165,8412674679794329493652),(1166,8523427183136846692498),(1167,1144051210053746880),(1173,122060220711091),(1176,1144050659156230263),(1177,959364588507439250),(1178,14228070497),(1179,633902074024941211750692552849),(1180,3416421),(1181,126459139006569),(1182,1031427679633744018),(1183,1031445275242807497),(1184,74355690216355528319336592),(1185,16643792981),(1186,89070710726788),(1187,94019318333572),(1189,11342749842),(1190,17114816716),(1191,13909399033711776538660),(1192,3121529),(1193,14056995511447354933304),(1194,316949526759199146538353262648),(1195,1711438234393215035),(1196,129207449059484),(1197,3911115109376611991556),(1198,262473817026242664836754456580),(1199,864796144299327633),(1200,3416405),(1201,3547457),(1202,316949526131933281338052157481),(1203,63144617663704419272154851815201366057),(1204,17114800360),(1205,1026915284316102803),(1206,21269412663145117332952779528645902361),(1207,2089249140121793214143371439054880),(1208,3383655),(1209,1148518522240098457),(1210,33249445000048514215288873),(1211,792320314347832160783813763101),(1212,3121473),(1213,968378385771675801),(1214,115154906977544363202510880),(1215,128657961754837),(1216,15369470115),(1217,106114550341785),(1218,7261870194180952373614738944606230),(1219,842270997860294804),(1220,959370086669648029),(1221,15237560108916392214578),(1222,123706736386201),(1223,70126147164364328548991108),(1224,14020102023847476690973),(1225,120960574496915),(1226,1108007568553976006),(1227,732891939128536610253557800968),(1228,117108861214852),(1229,886400735498763035597200613417),(1230,9224480046622621474994),(1231,2596462901704172246628106840236070),(1232,1108007568553975958),(1233,9445881521098324631742),(1234,115460643597584540124495982),(1235,125905155670162),(1236,15369281682),(1237,100065961246871),(1238,12013682820),(1239,1466500),(1240,3088743),(1241,9076870067985375895718),(1242,3449209),(1243,136901949841558),(1244,103366039715986),(1245,8338730055519884828711),(1246,3383679),(1247,14295728275),(1248,1108003720128938134),(1249,1121531562515144857),(1250,316945294448680621889336770592),(1251,140754200355045),(1252,123709354033309),(1253,96717644530288698296041504),(1254,16577233044),(1255,74356833937019841417511058),(1256,32040076422541273759055902),(1257,3911115109377417396240),(1258,17181909207),(1259,1004422574141300882),(1260,2548009),(1261,140754200338601),(1262,17181909175),(1263,93695551328666912121307177),(1264,1031434826929193113),(1265,95118762942617),(1266,1711438233319473211),(1267,9076766458802244731033),(1268,846774598091694228),(1269,16712007895),(1270,1148539965200285846),(1271,106114751733918),(1272,316949526279322558854208978956),(1273,12617719955),(1274,12617851043),(1275,71335294173757310690951308),(1276,3449189),(1277,9076622340864248823952),(1278,125352446599209),(1279,940942028239799860733904650276),(1280,8560320698774203957381),(1281,113643491619767273600327736),(1282,140200551866512),(1283,12617851028),(1284,1130524467044917449),(1285,1107986125592977447),(1286,1107986124989816982),(1287,8560320698775009566884),(1288,1607855443903610972),(1289,9076622340864584392851),(1290,7859258841285126332564),(1291,9445859000902036734078),(1292,2596448046424069770457630879645728),(1293,16712130759),(1294,1031441425810890900),(1295,14020102026597329502253),(1296,1040449725517078678),(1297,1148536116775272598),(1298,100063678832697),(1299,8560320675132556468360),(1300,69823915659915026832359586),(1301,12550824068),(1302,2924841),(1303,16712007863),(1305,959376683739455641),(1306,140200686117008),(1307,2596448046424069941616957513465892),(1308,792320313167227029817275949081),(1309,792320313167227029267520135193),(1310,14020102026597061066781),(1311,2576158202832952899893756875431961),(1312,21269757464108379263739997547701469192),(1313,257522660409556646080314417160),(1314,1031427680707649684),(1315,125906699305129),(1316,21269757464107774800830190233114116104),(1317,1040435979809603753),(1318,732891031327367254858969456648),(1319,97020097332607142351749161),(1320,117110606282909),(1321,117110606282905),(1322,106114751766686),(1323,108203214751036999385817126),(1324,93694961032856553415655449),(1325,9076761955202013356184),(1326,16624427273292065200537604),(1327,9187383881097264046233),(1328,1049447025274388617),(1329,106113879220377),(1330,117111143039124),(1331,104465886920854),(1332,1013427025757896861),(1333,959374485387247764),(1334,120960709206164),(1335,135804451725508),(1336,1062978720246833316),(1337,102815948374164),(1338,74355690216355528185110672),(1339,117110606209189),(1340,1711438233655009309),(1341,9408965504506401276067),(1342,8560194570494699421849),(1343,66497856833785376866992273),(1344,1031441426146435220),(1345,8560194570494699421841),(1346,8302025727902194278547),(1347,1040434329870999715),(1348,316949526131933281338387701801),(1349,14647093138680357363716),(1350,316951036588069375445494399005),(1351,732891031327407791653662302216),(1352,77380661294717442215755945),(1353,9150620998436670742569),(1354,1044956623343788230),(1355,995412078834753689),(1356,84122707066889),(1357,14093889002893308837950),(1358,117659958976631),(1359,83567246286872),(1360,4095582550114311585808),(1361,1711438235668545596),(1362,905316444572688532),(1363,999917328065290393),(1364,17046708345),(1365,74356870952116174965637269),(1366,1108003719927611487),(1367,9224227824150619988131),(1368,732891939128536614101445804040),(1369,1112518865903722660),(1370,9408947493956987895995),(1371,8781695141208057897161),(1372,9445881507354093740192),(1374,756688304644497463),(1375,732891937394538162075562434568),(1376,6899838970221339934748),(1377,74357719601440902033891529),(1378,122060220317767),(1379,12482781245),(1380,12282339485),(1381,117112149655684),(1382,12617883811),(1383,10872922261),(1384,742796666782169733297973993489),(1385,732891937394475107832152924165),(1386,1603338098971090985),(1387,13208332683067693391913),(1388,886400735277397602011667947561),(1389,131407344877745),(1390,90675745743992145096056868),(1391,12617965732),(1392,1121526065091354788),(1393,74357424268861746055495830),(1394,1035923583082487973),(1395,616568496988352207100021350550),(1396,1008892082800304153),(1397,74356833937019841417511061),(1399,14093884482798926438459),(1401,9445602263833748283552),(1402,792320315454636805206386647065),(1403,125908377297061),(1404,262473817026242664837559861264),(1405,74357461265932685575217304),(1406,16711999689),(1407,10201342037),(1408,103365704097925),(1410,12617965716),(1411,732891938021731961982089986073),(1412,89070979162258),(1413,103366375219353),(1414,13134568226422339739683),(1415,792320012116377258776055971865),(1416,8052894075868909541879441277599748),(1417,12685107244),(1418,732891939054749633958316810245),(1419,1062975419295498403),(1420,125909316288644),(1421,732891937394538163725098360867),(1422,1031427681042137116),(1423,95118830092434),(1424,106115556016156),(1425,12617810077),(1426,1040449723704950937),(1427,12684861484),(1428,12683935772),(1429,13872528070709319573559),(1430,12953559068),(1431,93695551328668561455898665),(1432,13422485589),(1433,544750443182392329141432254610),(1434,792320315454636805756142608425),(1435,1008876143438897217),(1436,1031415580978757704),(1437,1711438232849702941),(1438,9445881489759759868064),(1439,8523265057399155925136),(1440,15369789542),(1441,12282265748),(1442,95118762942611),(1443,1040449724912951443),(1444,136904567349449),(1445,113643749955258444943917097),(1446,136904567234743),(1447,1153061705292816544),(1448,7121298999746992775321),(1449,140754200363223),(1450,609136625549358428175966994597),(1451,13134550210374361522217),(1452,125906363719837),(1453,1130538761300140230),(1454,869298644414054428),(1455,124808865546388),(1456,9408947486809692741830),(1457,8560320691627378376852),(1458,959369536578289817),(1459,216057726263300),(1460,135802303783065),(1461,968391031162069145),(1462,135252212498582),(1463,68916999952297267608305864),(1464,2941239),(1465,7261870194180952373618037546737705),(1466,64684246684888303190294664),(1467,38387305919409498479984711),(1468,7221052862712165203837777665622025),(1469,12550774953),(1470,9408695264887715373203),(1471,3173164278886158188548),(1472,1121518367436087494),(1473,12685107228),(1474,792320314347832161333569576991),(1475,125908376912020),(1476,120960574709908),(1477,125906632196269),(1478,97020134199069293020495880),(1479,117108861214866),(1480,14295515285),(1481,10872889493),(1482,959382182840967301),(1483,959382179619717253),(1484,9224480051571229081778),(1485,487335861518847827971550978396889958244393),(1486,120960709206212),(1487,120960574963865),(1488,96718788228421268019740717),(1489,38387379562251362446532640),(1490,117111143039129),(1491,6235720156976914792593),(1492,1607855442963955772),(1493,453130789356627850703328264284),(1494,125908376985753),(1495,77682892857721235468378265),(1496,1044928033423794309),(1497,2576158202832952899894856655503385),(1498,141304291655745),(1499,314468809833462620075262853136),(1500,38387305887873854989656080),(1501,940942028977687639730667880516),(1502,17114800321),(1503,792320314347832161333569462289),(1504,16711999717),(1505,435582699456909397445419526332692031791152),(1506,119697676243872137182191676),(1507,1711438233252364317),(1508,1711438233655271484),(1509,135803981824148),(1510,959372834039341206),(1511,136905708314793),(1512,11611177117),(1513,140204444664033),(1514,13872496543862660538424),(1515,136903627710633),(1516,84630304754977180672507912),(1517,71946574897503527557893653195078836249),(1518,999917328870735895),(1519,1144037465621504158),(1520,628948803854353926367921750168),(1521,42706439394493343953883065994165272728),(1522,136904298913985),(1523,609131486839735705318500524178),(1524,136904768757953),(1525,616561847343077120664371798168),(1526,115457138711704185627746351),(1527,136904835653801),(1529,1711438234326106157),(1530,8707908163812835532948),(1531,13872528070709252390953),(1532,8523364153085176242329),(1533,8376952117345392167856703013314601),(1534,64684246653359257172459656),(1535,1711438234326442044),(1536,959364588775964829),(1537,7859218302290470535301),(1538,777463219196379063835288641562),(1539,218258830065735),(1540,136905708331177),(1541,16711999657),(1542,108312969625746),(1543,1044928033423917201),(1544,87971199107205),(1545,60452489807400288230965380),(1546,127008022913177),(1547,9187383869000824160409),(1548,100059920670745),(1549,1121506819476488249),(1550,11437553315291882373142),(1551,14362091545),(1552,14130782491039586811949),(1553,16712130686),(1554,125906632196253),(1556,990909030104055940),(1557,141303956119616),(1558,141303955308608),(1559,792320315233275876871829381168),(1560,136902688039081),(1561,14020102026597329543213),(1562,1116976274834137129),(1564,11946590245),(1565,1148518522240229545),(1566,70124781871093701105991844),(1567,4320673225129283838686312404893756),(1568,117112149713044),(1569,12550742060),(1570,1107986125593821343),(1571,66497819940297229112336524),(1572,767558491764070840328545255471),(1573,90719507546152),(1574,13134568225872584187940),(1575,1117008714118381652),(1576,64684246725421799348256913),(1577,1711498159119368252),(1578,95118829961348),(1579,1607852144429072444),(1580,1031441426750709908),(1581,87971467567254),(1582,9187591063723694432420),(1583,900812295256481924),(1584,15200585546629831491620),(1585,97867877523589),(1586,13171524772660922433586),(1588,14362935381),(1589,720660063019229320),(1590,12953395357),(1591,126455314186407),(1592,66497819940299978696794260),(1593,1153058409174196425),(1594,141303955062848),(1595,609135416033184457493516304536),(1596,8449626711987856973988),(1597,42207978898540510334966603661945634979),(1598,7707632600424813270399847581859856),(1599,14020102016151700742204),(1600,9371972910221762240575),(1601,100064081485887),(1602,1031427680707567764),(1603,316949526021068141822275297292),(1604,8449599694786998206597),(1605,959382182841000069),(1606,968391031631978653),(1607,1107988324952621206),(1608,1031445275242733716),(1609,1031445275377049801),(1610,126459139391593),(1611,4021840617514543185963),(1612,959364588775956637),(1613,9187442433390313767048),(1614,109959283810345),(1615,9187446923244502040729),(1616,139654017663153),(1618,990909029499961477),(1619,9076838520244908736644),(1620,1040435979809603747),(1622,9224480048271284650147),(1623,619044377104023640624369950889),(1624,9408947492308324499622),(1627,4095668132804037279793),(1629,77078097622773474673238160),(1630,141304358969440),(1631,8560320698774472695972),(1632,14362337399),(1633,17047404663),(1634,633902378359595173931600167056),(1635,8671001163216125796516),(1636,4605506799089232125968845371788759454051541016),(1637,11611185298),(1638,14056905430107817541668),(1639,89070710726802),(1640,900812295524974729),(1641,64683619504590394753556541),(1642,8032626523361516124688867651821597),(1643,14362288225),(1644,14093889002893308969022),(1645,562184856114995938068133870680656786686007),(1648,92367097438265),(1649,792320315233275876870889742368),(1650,63144820487805895364765049861857157149),(1651,29015916919841163728584713),(1652,3568293472288817682704936829769882106421542936),(1653,74357424250847347546013846),(1654,100615582802056),(1655,334876068249772904929979877332076234743955),(1656,40878426391629576381728754039671455897),(1657,801733653277384850),(1658,91820295078020),(1660,792320315233275868624284024861),(1661,345767763136843862175425075170424965595299),(1662,824247802519543940),(1663,74355690175823131673010322),(1665,837769594772398143),(1666,102266124640317),(1667,107598235323386772274356229),(1668,94905178124557991190831130),(1669,96718788228421268019716137),(1671,12550643865),(1673,1116998272918429737),(1674,900812292571799592),(1675,115154906977544362933985321),(1676,9932644413),(1677,1026932878649893005),(1679,316951036846323792477696753696),(1680,316951036846323792477428121629),(1681,792320313167227027617514594333),(1685,1144051209583911104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9c11dc4ed121d 0x8fe4de8a9b0ac2 0x316c5a180e31351 0x227212ac1a90182) (w 0x21f41cf8545047e 0x2d3447a846104aa 0x2cdc2ec86c91242 0x4fe0148861027e)) (q (w 0x4fc12d817318d1 0x4fe4308b370d52 0x278a12dc39f1321 0xd94491427783ea) (w 0x18fc3a843399126 0x4fc670892c86d7 0xf2e12d887c8793 0x14144964407906e))) (q (q (w 0x23b2206c13f0817 0x11aa25ac461154e 0x243c35a80eb19fe 0x13bc25a804d19da) (w 0x26f454d8561061e 0x228225ac5d9106a 0x23c44388c3304ee 0x136e594833084ef)) (q (w 0x21f44a58c330182 0x9dc0268ced1242 0x9de36484b504b6 0x13430c8a270019) (w 0x318c19680b511ea 0x1034496827703fa 0xc3c43080290792 0x28345c9413f827e)))) (q (q (q (w 0xc3c35a80eb08d6 0x2b7c4018b4284ef 0x8ac1ff834e8793 0x74029800d00ea) (w 0x6a462d811501c6 0xf261e486a9061e 0x327c235822b1725 0xc3c517861f0476)) (q (w 0x78c66643ff88ca 0x2442206cc330c82 0xffc49484ed182a 0x12d65e0892687ff) (w 0x249a1ffc3ff125a 0x13b448845999816 0x2f3a3a8c2770b32 0x1d441ff476d8d52))) (q (q (w 0x1d462dc8cf287ff 0x31ea3d8c50507fd 0x2d44d4800d0456 0x16c4359830f018a) (w 0x244457e88ec9007 0x8ac2dc8cfa903f 0xc3c1948b93194e 0x221e05a80c50d66)) (q (w 0xa542b4856b1541 0x17c02b8a9b0de2 0xb8c64389bd0ef6 0x22bc41a88410c82) (w 0x21fc0f7839f04b6 0x23d457e83391726 0x1bac202888703b2 0x17e060881f0d92))))) (q (q (q (q (w 0x184644c86110d85 0x2312449cafd11e9 0x2634087811501ce 0x10542b5807c91a3) (w 0x21044de89631536 0xb8c6438135106a 0x332c45783b71866 0xd3c1a983ef01c6)) (q (w 0x23dc46882b1045a 0x2c1468c88930672 0x1b241878581065a 0x184402f881f080a) (w 0x1ec44938b370d66 0x17e0148861027e 0x23142368573154d 0xb5449488f30d86))) (q (q (w 0x1ad4075835116da 0x26340898c15061e 0x3ac5b6835105aa 0xc3c59b805f0d6a) (w 0x3384430813f0f62 0x24a45a688f280bf 0x2d44d4888680fb 0x8b450989a88563)) (q (w 0x1acc18788d1065a 0x2f0447b82b10673 0xdec4c0407d80fa 0x344d48ca90456) (w 0xce406280b51006 0xd9444588950b62 0x1bac202805f00fa 0x4fc3d8830f166e)))) (q (q (q (w 0x30c4479405f90c2 0x184c607407d9252 0x1e432588f71296 0x38c3a8814105b2) (w 0x89c1a78353188a 0x9dc187807d0d66 0x1cac38388f480fb 0x1e433184850afe)) (q (w 0x1d440a082d9131a 0xd3c1a98c4501c6 0x1adc49386b3044e 0x1ec402f827700fa) (w 0x1bac202830f027e 0x1b0a02fc861166e 0x4840a8407d8c3e 0x11c08a412194fe))) (q (q (w 0x5066898898827f 0xac64608357112d 0x344c0a0835b1109 0xce602f82b08283) (w 0x2860fe86170141 0x190441d89f90bed 0x12bc556437b9866 0xc144de898b0de6)) (q (w 0x2dec12d88d5106a 0x169c1bd88ad1652 0x238446089210d92 0x249c3538bcf1166) (w 0x2732236c46508c2 0x185c5e780a1046a 0x11b411d40a183fa 0xa8425482fc846b)))))) (q (q (q (q (q (w 0x27841648a4708f2 0x2acc33f8a1b009a 0x185c5e780a1182e 0x286c19d40a183fa) (w 0x186c0b9804d0cfe 0x8d405088f50543 0xa459b84c5080a 0xa6430833900be)) (q (w 0xa411aca251259 0x2b4263402980be 0x1a946048338815b 0x10140a040298052) (w 0xce63588ac28283 0xcee0d480c10229 0xa602f80290469 0x2634104801d0229))) (q (q (w 0xa202fc22d0456 0xd8c44b40298e22 0x11b62838028846b 0x23d2028cbb100a1) (w 0x3dc11a8c1b08da 0xa41b3892d0052 0x11b6354807c8053 0xee44db80eb121d)) (q (w 0x13b442089631a16 0x21f4364802904b6 0x23545c58228895f 0xc3c1dc83c1136e) (w 0x96c41a823f0d92 0x12bc43e86c9166e 0xe3423284610182 0x32114c8610e22)))) (q (q (q (w 0x2d4114823f9302 0x11b444b8861018a 0x327c11d422988ca 0x8a6114830f10c2) (w 0x1cdc334830d1315 0xea466a8d0711aa 0x22b44b8896313f2 0x259441a88411076)) (q (w 0x342d3825b037e 0x1b24014892110fa 0xc3467a8ade861b 0x33d42c4430d8416) (w 0x12bc1868926895f 0x194c57c430d8e22 0x2fb437884c70ad2 0x62c4de8013005e))) (q (q (w 0x20d441d898b0302 0x151412d84b11a42 0x248443e890f0b4e 0xee449386c90052) (w 0x2d41868c9f069e 0x1c4443080c1018a 0x8a4055830f0d52 0x23d2186c897192a)) (q (w 0x8a6114830d169a 0x2594186cccb1159 0x1b241c689210b4e 0x32545828b43124e) (w 0x234403a894101c6 0xc3c354871110c2 0x225c59b846d0452 0x3412a8cee895f))))) (q (q (q (q (w 0x101443082558d52 0x80c0f98b05166e 0x8a45a184af040e 0x34c0518cea8453) (w 0x2b7c582802503de 0x34e3548ac90752 0x2484257c5a71511 0x141c47a44ed992a)) (q (w 0x22b42768b4d0a0f 0x3dc26280d30ad3 0x15ae0c48a8c81a7 0x15ac43e8ac90ad1) (w 0x1b2406988d50782 0x249c11487110052 0x137c66440d3912e 0x2fec3c7877715b2))) (q (q (w 0x1efc3e187a512e2 0x57c6744229878e 0x96a0afcb350826 0x49c43e88ad1a2e) (w 0x2b1c0af44df9a1e 0x1d043d285450f7e 0x137c46a899f0e72 0xa459b858110c2)) (q (w 0x137e10a83c70d92 0x1da418880fb1371 0x37c0ac812281f7 0x19dc3df8ac70d92) (w 0x1e942a185370eba 0x1d04182831f0f4e 0x2ca407d88d50e72 0x248427685a7115a)))) (q (q (q (w 0x15ac43e82150d92 0xa41e3892709be 0xc7e1888c2481f7 0x1b241ba8c9701bd) (w 0x20dc3df8d0b158e 0x1e942a185370eba 0x1ce43a083050f4e 0x3ec2df831f11aa)) (q (w 0x85426f856b10fa 0xa449388c1078e 0x34e44b80d30e22 0x3ee2a685550399) (w 0x18c28d86dd0399 0x3ec623815100ce 0x29cc100800d0252 0xe41284063959e))) (q (q (w 0x220c5608a7280cf 0x146e0e0821a89bf 0x8e42e5453786ea 0x20ec3d289f90e72) (w 0x1b24371883f106a 0x2a6c28c87d88473 0x26f410883770de2 0xc1436487a50f66)) (q (w 0x27cc00e8c548ad3 0x21f4594833b13c6 0x18e42b4883504b6 0xffc46082390c7e) (w 0x49c56388d50782 0x23d421b840d115a 0x1b0c57e89210be6 0x176435b80291782))))))) (q (q (q (q (q (q (w 0x8e659b86c90d4a 0x2182090c3ad0241 0x141a11cc8970472 0x7a403143ff95fa) (w 0x21f4031c3110756 0xe4c1cf88ad11aa 0xffc11c440d873a 0x1dda069c0d30e22)) (q (w 0x29ca11cc7ad01aa 0x1efc0af44378402 0x249c1bd88ac8a0f 0x1c4460588f51242) (w 0xa84430456996f6 0x10422b4c4c50ad2 0x62c0c08bed00e2 0x210469089bd12c6))) (q (q (w 0x21f459d8545106a 0xdec45681f513c6 0xa8460588f5124e 0xf044908861158e) (w 0x13142b488d50da2 0x34c38882370052 0x15a6278890e8303 0x34c1bd88f517ae)) (q (w 0x2dec456837b8b32 0x32a2b9c92101a6 0x15ac1bd887d1652 0x24842b988d50782) (w 0x1c4406980290302 0x101405088608197 0x32c2b4876d098a 0x185c4f58b3701a6)))) (q (q (q (w 0x24b2050c0d30196 0x28448780cb89de 0x209c060840681a7 0x21845fb830f08d6) (w 0xa40698897125a 0x34e36487110142 0x3140c0cc5510d1 0x2c1458589f30652)) (q (w 0xe7c1ce838d153e 0x1ad44f3437b861e 0x24b405988c0880f 0x2ce06980a1112e) (w 0x284069c5091259 0x76420440b38166 0xe3418786b315be 0x2a8c29881208813))) (q (q (w 0xf1c46a88c10812 0x2cca090c0c10782 0x7a406081a9150a 0x1944fb84868813) (w 0x1b8400686370402 0x14c42a6855501f6 0xe4c46a81e90812 0x6a409086f302be)) (q (w 0x30cc43e88ad1652 0x258c3bf883704b6 0x20944178827137a 0x16044fe89210d76) (w 0x24b43648029166e 0x243a07dc8610142 0xd44075812189de 0x235446083110d66))))) (q (q (q (q (w 0x10261dc83c1078e 0x17cc64e8ab7121d 0x1bc435d84ef0ca2 0x20d441d89bd136a) (w 0x28449686c90052 0x258c0af86f28a9b 0x57e412882f137a 0x81c5148b470019)) (q (w 0x13bc2e881f9121e 0x57c35d85f3193a 0x153412d80df0c6e 0x16c43648b370b02) (w 0x218444b80fb0812 0x103401480a1125a 0x24b44938509166e 0x2ce05987110142))) (q (q (w 0x24b407dc2770241 0x2cc1e388c10142 0x9de284886082bf 0x57e050892d02be) (w 0x21f416d839f0821 0x1344a5833b04ce 0x141448788f5052e 0x1aec2b085f309de)) (q (w 0x26f44b189b51536 0x2cdc41a88411076 0x28449687110052 0x23d2014c0b302be) (w 0xcec026815f8a0a 0x21f405980a1125a 0x1c44364802904b6 0x2844968277166e)))) (q (q (q (w 0x2ce0c584188053 0x131a0c5c6b31251 0xb3c0e742978ce6 0xb3e24d8d1a839f) (w 0x326219dc3b116d1 0x286c36144098626 0x131e3558cb08937 0x2a4a1b9c6af06e5)) (q (w 0x6c45d3454d846e 0x15ce38787788ad7 0x7322c4c39f0cc9 0xea415341cd875a) (w 0xeb634e8a56854f 0x2bea228c69108a1 0x1c3c51e45f78632 0x19962fc87a28c23))) (q (q (w 0x2eba334c71d0ce1 0x7a463846718d6a 0xa8e38882a28ce7 0x267a33bc6b3195d) (w 0x1a6c20b469d87a2 0xab638e82ac882f 0xe1a383c31918f5 0xd7c5cd43878d32)) (q (w 0x1db634d8cda8ea3 0x33923bcc60517b5 0xe7417347a38e36 0x1ec61888b8a85cf) (w 0x32ea2fbc6b30bed 0x1a7c33247d98d5e 0x1a7634d869c8ccb 0x1d421c3c35f070d)))))) (q (q (q (q (q (w 0xd743bc47518d3e 0x200e3878c7c8ef3 0xb9a40fc203119d 0xbc1a042e785be) (w 0x26f43d2816302c2 0x1b4429b8738910f 0x7d45394537860a 0x2256050892c9127)) (q (w 0x277c34e87a50a0d 0xe3a283c305042a 0x206a44cc305149e 0x189c29b86570f12) (w 0x1ce401886f10586 0xc143d287b3137a 0x243c59289268587 0x1a5c460830f10c2))) (q (q (w 0x14de44a869b0d32 0xcb2014c68f0051 0x240a32bc0c5040e 0x8dc27646998192) (w 0x1e262ec86c90e22 0x29d2093c1271159 0x7bc468800d00ea 0x22b45a1846d0402)) (q (w 0x8dc3c4830f125a 0x101434b80110bb2 0x14dc43086990dd6 0xcac678832c88db) (w 0x14dc202869908da 0x21842ec8237061e 0x1aa44964789826a 0x95449647898f12)))) (q (q (q (w 0xcb40f98203040e 0x14dc34c846d0656 0x442ec8237061e 0x1bac202869710c2) (w 0x2414255887e84ab 0x14dc3c482550d52 0x101434b88610022 0x17e425742558dd6)) (q (w 0x38c0478cec88db 0x1234091408f9352 0x26f466186f08957 0x167429886e5106a) (w 0x19444c681150126 0xee41f780790afe 0xedc1a78c450be2 0x117c34384b900be))) (q (q (w 0x2bf41e4891b103e 0x8dc3758405124e 0xcb419586c90e22 0x240c18780c908d6) (w 0x95429b892d06f6 0x270c480405f90c2 0x23c19643c99782 0x17c1e489050192)) (q (w 0x218412a830f0a6e 0x24a460a893080bf 0x17c040872d0d82 0x95411b86eb080a) (w 0x1aa40c5405f90c2 0x225a02fc25500be 0x218402f89031012 0x14dc481405f8a6e))))) (q (q (q (q (w 0x4dc3ae8376811f 0x1d0418285070f4e 0x85446a84130e72 0x230449081270452) (w 0x17c64a84ed0562 0x1b24388823710c2 0x9220c5c6970bb2 0x1ddc0ec80d51532)) (q (w 0xc443d2878f065a 0x2e8446a87bf0f86 0x85438882e31132 0x9265d688ac8453) (w 0x62c15888c10452 0x346411b805f1906 0x62e430808f0192 0xcb2114c01f0229))) (q (q (w 0xb8c1514255903e 0x9bc2cb82288547 0x95434584d109a6 0x2bf436082a3115a) (w 0x249c15889210d4a 0x12d411b80c91906 0x23c02f85810316 0x247c45f418b90c2)) (q (w 0x10140c580810453 0x8dc430805f0dd6 0x134020826e8103 0x2f3c0fe89cc8317) (w 0x19f450d85848563 0x4521e4c0c90cfe 0x1a2c268818b0b2e 0xf2436081731466)))) (q (q (q (w 0x32420288970562 0xac411480108563 0x23c04086eb080a 0x274a02fc86100be) (w 0x24b2040c63f0a2a 0x169c61f405f80be 0x2e1459a8802811f 0x211c4b18837177e)) (q (w 0x732114c7111096 0x2a42ab82b18a9e 0x18d416b82328153 0x32119c2830906) (w 0x133a05dc0bb019a 0x1a0c36d86dd0896 0x31e06384d6819b 0x31a059c2e90165))) (q (q (w 0x126415440c7889e 0x240a141c2cf08a6 0xffc49342a98142 0x17c15486971206) (w 0xb5e28688f4859f 0xd8c1ce86410f3d 0xd161ce83448793 0x1aa42ec823700f9)) (q (w 0x143427d890887df 0x120e2b28bb287ff 0x12dc5c08b6f01dd 0x23bc27b88ec81df) (w 0x1d3c20943ff87fe 0x22e2257c3c70f76 0xd8c38884af09f6 0x1cda283c1890072)))))))) (q (q (q (q (q (q (q (w 0x1e943ed833f0612 0x18fc31c87bf178e 0x8545d184131082 0x1c4445c83c70ef2) (w 0x7940c4869706c6 0x141e27d850703ba 0x2ffc3728bed0101 0x60c0c78bfb189a)) (q (w 0x1e2c40388411096 0xf1c3dd8779095e 0xd8c36487111172 0x12ec58f40818072) (w 0x1941578a428307 0x1b8c00688d50c6e 0x7644208b4514e6 0x1de406783b50812))) (q (q (w 0x122c45c88750102 0x176411b850709f6 0xe438886c90bf2 0x1a9c63b406580be) (w 0x2cd41b58a9a8103 0x1b8c5ff818f8da6 0x1ea441b87bf1092 0x36c3bb87a70f4a)) (q (w 0x19445a88ed078e 0x1a5c23083ef0102 0x1c4416780f70bb2 0x19602f83630d92) (w 0x82c209874f049d 0xc3c4db83530772 0x13ec48742af8d52 0x1c1a1b5c05f06a7)))) (q (q (q (w 0x16e411581d704f6 0x954068800d03de 0xc3c354807d115a 0xabc17180ed04ab) (w 0xabe20282371492 0x78c5a180bd04a9 0x8dc20282af03b2 0xd8c38886eb0312)) (q (w 0x21f212ac6050072 0x101446f82af9392 0x95416784b70dd6 0x95602f82cf06d6) (w 0xae43f08b150009 0x1bc41838309178e 0x26f405288370f1e 0x18e43df87c10f86))) (q (q (w 0x1a6c5d184130c7e 0x1c440c488c1078e 0x12dc15783630d92 0x142868918800b) (w 0xb3c302825506a6 0x1647a806500be 0x296c5c88c411429 0x196354830f00fa)) (q (w 0x194052c64b112d 0x14167805f01ee 0xa0c0ea870680cb 0x287c16d88ad054e) (w 0x211c4b18837082a 0x12641dc8a9b1096 0x2e4422987dd043e 0x252c50a8b9d004e))))) (q (q (q (q (w 0xc3c4ea807d0b1a 0x3bc25b8711080a 0x1aa44e080ed0dd6 0x1f62308b810ac2) (w 0x3bc03e8189055d 0x1bac2ec869708c2 0x294493407d896e 0xb3c02f806500fa)) (q (w 0xf1c0414065800a 0x2961da8a0680fb 0x28fa076c2a500bd 0x223c442856506b2) (w 0x95637586a11122 0x1a9c44b8bef0d85 0x19407680f70102 0x16167805f000a))) (q (q (w 0x26fc4e780d119e9 0x1aa41c68d1915be 0xc5c02f82cf01ee 0x196002839311aa) (w 0x27244df80d10301 0x101446f8d1915be 0x12dc1cf839d071a 0x1416786eb00ca)) (q (w 0x272425d8cd280cb 0x229443a81e91802 0x60c4e440ed8622 0x228443881e91802) (w 0x2a466941818622 0x21d40f48c01019e 0xc441c68405114a 0xa0e27b88768307)))) (q (q (q (w 0x7a410080a90019 0x2624067840500de 0xa0c27b838d0622 0x3dc206806f8306) (w 0xaba054c39f073a 0x9c6144183896e 0x10140c1891e804f 0x3dc04084610dd6)) (q (w 0xb3c02f80650152 0x141c988d5073e 0xbac00740059242 0x1964de87a50da2) (w 0xaa2040c7bf0825 0xc7c43e40a99982 0x28434d88c08507 0xbae28188ba8573))) (q (q (w 0x6241718b8d0831 0x1ec43888283115a 0xc2401c88f48613 0x15845c0430980be) (w 0x1d9c5ec8b42863f 0xb8c52087c303b2 0x22b401c81891a46 0x3541dc88f50506)) (q (w 0xc241058c8f069e 0x28bc3d885f3112e 0x1aa411a83170e22 0xe7c58e428380be) (w 0x14141838d073a 0xc260c480808507 0x1a9c15783178e86 0xf1c27d890f096e)))))) (q (q (q (q (q (w 0x1c4447a89271182 0x1a321a9c8971832 0x174c26584cd019a 0x33618882031052) (w 0x82c25b8bdd0679 0x19442f585ed08be 0x26f454d86f10ac2 0xb8c20887bf0f4a)) (q (w 0x230445683c70d36 0x33460c86c90e22 0x225c35286090b62 0x60c07640cd86a6) (w 0xe741cf818109f6 0x1402f8283019a 0x2e0448740cd859e 0x2a6c076c56109f6))) (q (q (w 0x23d449389bd0d2e 0xf04388838f0f7e 0x23d20c0c36308c2 0x26f434b8a9b01da) (w 0x17c1b18a3b0f7e 0x21f449387110782 0x17c0c088ad16b2 0x2f0423088d5059e)) (q (w 0x3b60668897000a 0x13ec34e831f121d 0x306446088f5042a 0x606493871108c2) (w 0x29a20c1c69b0981 0x2bd4456887d0406 0x23040c187bf1a16 0x60435286090b62)))) (q (q (q (w 0x30641e086c90e22 0x33446a80ed112e 0x336167800500be 0x33430b89eb0549) (w 0x2d4a002c00500be 0x12dc3538b8117c6 0x1bac20288de819b 0x2f8448f846081db)) (q (w 0x1bac20280ed07fe 0x14167805f01ee 0x3b64d6832c800b 0x24b20c0c3ab1311) (w 0x18fc1bc4005800a 0x1b243888ba30826 0x60e18283930782 0x2bd454d85190799))) (q (q (w 0xddc5ff80df1546 0x1d7441b87bf1092 0x1c443d387a50f52 0xa0e1c983c10d92) (w 0xc7e321863d0fc1 0xc440c043538a6a 0x123428a8cb68303 0x29621b5c0df1546)) (q (w 0x210c5774379860a 0xfbe5e08460879b 0x30121e6c3c10799 0x1b4408c8567005e) (w 0x3dc60d8234805f 0x21ca11ac00500be 0x13b449342b98572 0x23046188afd112e))))) (q (q (q (q (w 0x1c4449086c9068a 0x6244568005046a 0xeac43e83a900be 0x24841518896868b) (w 0xedc4e4867d02e6 0x1411a84050512 0xffe1a288d50782 0x171c0ee82731621)) (q (w 0x13742894415887e 0x105401980af0206 0x1a5c5f685a70de6 0x142328927192a) (w 0x62449086d10782 0x24e43df89bd0f66 0x2bd43e187670f82 0x243a019c89700be))) (q (q (w 0x30c45eb88c106f2 0x1e643e58afd0066 0x1f842e787db0fda 0x1b8c5e3863f027a) (w 0x1f043d2883717fe 0x2ca44908af50f7e 0x23541e086d107fe 0x16041c68235068a)) (q (w 0x17c0028711098a 0x2be62e83708067 0x2bc1928bcb06e1 0xb3c0028033088a) (w 0x101446f8c188067 0x28434d82ea815f 0x20c1da88728143 0x22dc1e483c71146)))) (q (q (q (w 0x28447f88fd111a 0x1bac5da41038d92 0x2bc08142eb8066 0x17c37582eb13ba) (w 0xa0c00741038066 0x229c1d488d5060a 0x22ec06d83c70546 0xd1602f8909122a)) (q (w 0xf2444d807d10d1 0x120c48543798d92 0xde21ffc6eb1902 0x60a1bcc3ab0752) (w 0x2ecc04188b90ac6 0xde446a8d03079a 0x9541a2819107fe 0x22720c1c38d00be))) (q (q (w 0x22ec48b83c70e86 0x34aa1a2c6c91122 0xde63758033080a 0x27741bc88bf0305) (w 0x17c01980af098a 0x40c00287910dd6 0x1cb4639410385d6 0x307c01989188307)) (q (w 0x10140c182eb80be 0x1408180330dd6 0xcc5eb82ea8067 0x3cc4db4033800a) (w 0xc3c575807705aa 0x2bf45758ae50d52 0x1aa456f830f160a 0x1e94184887c81e7))))))) (q (q (q (q (q (q (w 0x36c456833d00c6 0x24842368215078e 0x1b2448789271182 0xa0c52c40638e22) (w 0x243c4608921060a 0x17c03188d51a06 0x225c37586a10b02 0x1c5c068804e80c7)) (q (w 0x111423b84730126 0x103403181038c2a 0x306405484c508c6 0x3dc002803301e6) (w 0x16e4013406380be 0x2bf403140f38d0e 0x13dc45c4063800a 0x2b5a141c05f1176))) (q (q (w 0x194c31f897116ee 0x2c3c66c8ba30f7e 0x243411481911766 0x14232805f1212) (w 0x37a114c3c70e22 0x1efc4248bff031e 0x1e9c3d287a9106e 0x36c27b89170eee)) (q (w 0x17c14183c70452 0x37e38886eb0d42 0x95406f83ff1229 0x37e37586a100be) (w 0xe741cf806f11a9 0x1be02f80f70726 0x118c037810301bd 0x17c057803301ee)))) (q (q (q (w 0x14054806311be 0x1e42037c4050dd6 0x1014031806f0e5a 0x2d8a031c0050dd6) (w 0x24c027801d0036 0x6e222847708e6 0xd3c46a8c6f0fa5 0xcc1dc83c1136e)) (q (w 0x7bc456404f861e 0xa8c06fc00d00df 0x8d402788971242 0x2c145a689bf01a2) (w 0x2724353803315be 0x1403182cf096e 0x2063a18080809f 0x230415783c7062d))) (q (q (w 0x13c44b84b7124e 0xb3c11a87110d4e 0x332027c05f00c6 0x13c307845d145e) (w 0x18c02f80f7059e 0xc9a027c40d000a 0x1db448089df0b06 0x1f042b087a5106e)) (q (w 0x1a6c2098bb30f7e 0x23f445b8191078e 0x237c38880a1111a 0x18c02780af080a) (w 0x286375805f000a 0x101446f88bf0551 0x232066c6eb009e 0x2aac4d5817b17be))))) (q (q (q (q (w 0x23622e8a2109c2 0x3c40e781790705 0x1a0c25f85ef0a4e 0x117415c808d0d0e) (w 0x235418880cd0c1e 0x3dc0508393073e 0x237c353803300be 0x1bac0028063009e)) (q (w 0x1d0c48b408d880a 0x104c04187bf1176 0x20e02f8ae91906 0x21ac43d83c70101) (w 0x20602f8ae90106 0xd140c88c831a3d 0x1a9c0678a6d0a62 0x117425b80af0e22))) (q (q (w 0x17c07b808d17c2 0x14031804f11be 0x219a041c6eb080a 0x204448888500fa) (w 0x2bc38886a70106 0x2345f0845d096e 0x1014375804f11be 0x14031805f01ee)) (q (w 0x204411c84e48103 0x320c4068ad70ac2 0x20e43c886b10f6 0x2860f481cd0019) (w 0x1d0c63040cd9136 0x22aa078c5f90b4e 0x28445441038142 0x320c066810301e2)))) (q (q (q (w 0x134c0ec854f0866 0x3234645818114da 0x12dc3538083019e 0x1bac5f0845d08ae) (w 0x20e002805f01ee 0x323462582b114d9 0x219c26f8ac11106 0xe741cf88d50106)) (q (w 0x2340c180810726 0x1bac20288df015e 0x14031871100be 0x1104243404f809e) (w 0x6a031c4cf00bf 0x16d45c8401b8c2a 0x5cc33f836e8103 0x140278033137e))) (q (q (w 0x140278bd70152 0x150c3224005925a 0x174c0408b628067 0x13e222861903fa) (w 0x12040c30f12f5 0x27cc06f40298052 0xa448140838402 0x28610e81d6811b)) (q (w 0x2a6185826d0061 0x121a057c6cd0239 0x1b6449740cd8932 0x40e65e892e81e3) (w 0x4762a186430dd1 0x21f20c1c207065d 0x14a44eb418f873e 0x8a61b187b4839b)))))) (q (q (q (q (q (w 0x8d649689dd1181 0x71211ccab7124d 0x19820e2c1db041e 0x24ea0edc63105a6) (w 0x1c6c496420f88ba 0x9b632f892684ab 0x2462141c97d0dc5 0x308c28182a397a6)) (q (w 0x1b8a154c02901a6 0x169c2d686e50066 0x24ba019c0af0cda 0x1392154c0290552) (w 0x312a157c4bd0aee 0x432158c237073a 0xe4c43642b99612 0x308c15142cf873e))) (q (q (w 0x1b345e242a38dd6 0xaa448142d38fb6 0xc26525892685d7 0xb5a0aac68102a9) (w 0x24b415189690c36 0x6e218bc8970617 0x25e43344097812e 0x6e638e83bb14f2)) (q (w 0x7d45398a871721 0x29606780a4868b 0x312a1b7c64714e1 0x6444e54379937e) (w 0x18b42f38660879b 0x268c37f868d07ea 0x15c435686d90622 0x166c0b6809687ff)))) (q (q (q (w 0x15c425b89ed1572 0x5e416c8078812f 0x1b544d186ff12be 0x27241ff809712fe) (w 0x12dc4f686ad16c2 0x25e20280f70ae2 0xb7e1e182df1741 0x25c1ffc4fd121d)) (q (w 0x18ca04bc31705d6 0x4a45be838907ea 0x1a340c081eb0562 0x2462158c31110d2) (w 0x25e18b80970a1e 0x51a206c18910f9 0x1c24346838b03aa 0xeec46a86d90622))) (q (q (w 0x83a0eac4130772 0x26d435d88f5009e 0x2d8434a81d50f86 0x103425b85710d5a) (w 0x26ac28884b71392 0x1c2c07b857113da 0x206432c41d5896e 0x10140ea872e841f)) (q (w 0xbac18b80970d6e 0xe7c36c82b0812f 0x25c1c68d05073a 0x25e17586ad096e) (w 0x230404b83ff062d 0x756187834e812f 0x460d989830021 0xac60e381cb069d))))) (q (q (q (q (w 0x1c218bc0c90229 0x1044206c2b30516 0x1ecc4b1837502b2 0x2f544aa8825105e) (w 0x1b8a20ac71b0d9e 0xdd40ac8411081a 0x209c3d98963106e 0x10363678825105e)) (q (w 0x2e62220c6d70a5d 0xd9442744538daa 0xda442b448386ce 0x1dc2241c4831112) (w 0x25343b5448b9352 0x227c1cb88c6895f 0xb8c44b44c19a0a 0x13764a789548997))) (q (q (w 0x172226fc71b1a15 0x8a433687c11272 0x13b60f186410792 0x19045268a2d0b95) (w 0x13ee30282e303c6 0x2d52283c3bb165d 0x2ff408845138d56 0x149e32087ea8a33)) (q (w 0x2b7a04bc237012d 0x2f4539452f86f2 0x150e3028b568a6f 0xf4c1ba82bf0de1) (w 0x6c50d87f0857f 0x158e3538bce87a7 0x1b22b2c5f5146d 0x604426406d861e)))) (q (q (q (w 0xddc0b186f28303 0xc4c013416387aa 0x160e35884b70d1a 0x2a6c378836b0821) (w 0x209c4de8963106e 0x1c543478825105e 0x21421b5c6c9000a 0x1b6c346458583d2)) (q (w 0x14ac257800c8b2f 0x1b641c481750902 0x27cc32780051846 0xc441958329004a) (w 0xca41958025128e 0x1b82012c31113e6 0x1ba21c4c6cb0c72 0x12dc61f44818742))) (q (q (w 0x146600f8518895f 0x21ba2d8c80515a9 0x5bc09945c98756 0x172e18989e88267) (w 0x2b9a033c5ff00cd 0x3ac1b945cf861e 0x17b636888128bcf 0x181634385bb00c5)) (q (w 0x18b618a80bd1429 0xd0c19f816501c1 0x1b0433f8a328c67 0x30c404c463d8526) (w 0x13cc47a40999816 0x136423180990c97 0x2dbc2be40999816 0x2fbc4e084e101d2))))))))) (q (q (q (q (q (q (q (q (w 0x27ac25b86a717ae 0x31d404c890f0ac6 0x240c5de863d1856 0x270c30f4099880a) (w 0x243a26cc9eb0d4e 0x23d426c856389e6 0x43a26cc40518ea 0x158c47a463d8192)) (q (w 0x193e2028c750ac7 0x7c08a84250661 0x32448d84d304de 0x2f0432784b70cb3) (w 0x17345c344d989b2 0x1a9430f80c909a6 0x136436086c50cfa 0xc5c23784d289b3))) (q (q (w 0x6d45f4867d0192 0x101448c8c750d82 0xebc0418330862f 0x2e540064083915a) (w 0x27cc34581cb0c9f 0x72e06483310656 0x248431b861517e9 0x24e441b8ad50dd2)) (q (w 0x1c3c2b98541108e 0x24bc1c683b110fa 0x20c18b8927177a 0x136444b81cb0192) (w 0x190450841cb921e 0x29b4041853115aa 0x1c2c49086c90192 0x249c0e589d51692)))) (q (q (q (w 0x13645de892f112e 0x20e48184d915fa 0x9bc26980070a31 0xc5e3208c568397) (w 0x13663878c210ae5 0x20a28ccc111825 0x46c13540838132 0x1b441bb80310232)) (q (w 0x10a40d887868133 0xc5c56a426b8862 0x81c02e85d4862f 0x394273405d889e) (w 0x184c13144bf897e 0x1aac2294263809a 0x197e4a886e888a7 0x1a6649c883713fd))) (q (q (w 0x1f0449c88370a4d 0x180c38d81e319f2 0x78c293469d873e 0x339a383c8371272) (w 0x92c129815d0582 0xb063bf89630822 0xd4e37283530dc5 0x146a388c401162d)) (q (w 0xad404282410f0a 0x104c19f837502b2 0x258c3d687b9185e 0xeec182835b0d2a) (w 0x6545e382e68a37 0x3f40ad858700e2 0x104c15a8241010a 0x1b8c372848d185e))))) (q (q (q (q (w 0xd0436783930e36 0xc141ad8695067e 0x129404440fd8776 0x410d86070482) (w 0x4dc09d87830fca 0x256c09e89d30372 0xaec0e086250246 0xdd40b0809f0a2e)) (q (w 0x1efc3e287b306ee 0xc141a0833f01fa 0x1b8c372848d0776 0x1a545ea851b1082) (w 0x1b3c1c9871b06b6 0x145c09b84aa8003 0x104c4aa86e5013e 0x20dc1a0837702b2))) (q (q (w 0x1e943d989630a36 0x1a54412882f104e 0xeec182835b0e36 0xba044c6cf0726) (w 0x2b8c1a8402f87aa 0x48e187800b01c6 0x255209bc5810e5d 0x56e320813b8e1a)) (q (w 0x10c421583e713dd 0xa6c1638286832b 0x86e06883308383 0x26fc4fa800d03f6) (w 0x2b3466588e683f7 0x2445ba424193e6 0x2e3c198428780e6 0xa6e4df8ccb159a)))) (q (q (q (w 0x180c1618835143d 0x1b3c1e8815b0e1a 0xc443e442b58d2a 0x1b3429a86e08577) (w 0xb1e18a875a8587 0xb9e1d383dd16a1 0xe9e3568a351989 0x10c421582f70f0d)) (q (w 0xf56266811485ef 0x2c18e81cd0709 0x258c1608418839b 0xa9615288608583) (w 0xe1610185b3198d 0xdd21eec0391561 0x271c49344a58f66 0x161e2ec86208a37))) (q (q (w 0x1872230c5d908c1 0x1764231461d8bb2 0x16de2db892688c7 0x249a2dec5d90b79) (w 0x176449d45e98bd2 0x17ae2f589268c43 0x249a2f7c5ef124d 0x176433045f18be2)) (q (w 0x8c62ec82308cc3 0x249a305c60b124d 0x1acc493460f8c1e 0x184e30989268d67) (w 0x249a306c60d124d 0x1ac449346a58d4a 0x1aae35589268d63 0x249a304c609124d)))))) (q (q (q (q (q (w 0x176430f45e38bc6 0x89e11389268c3f 0x249a2dcc5b9124d 0x1174493465b8cb6) (w 0x8ae115892688bb 0x249a110c221124d 0x8b44934225844a 0x1cbe5108926845b)) (q (w 0x249a3a1c771124d 0x157c493474f94f6 0x18a631489268abf 0x249a3adc8f9124d) (w 0x2b8449347679066 0x1db659f89268ed7 0x249a0e8c1d1124d 0x1e4449346bf8d7e))) (q (q (w 0x1de651489268ee3 0x32523c1cafd124d 0x247449347858bb2 0x1e2e40b89268f13) (w 0x249a33bc677124d 0x11449344c7898e 0x1e464d98926808b 0x249a224c449124d)) (q (w 0x2fe449345f78bee 0x15362ec854c8f33 0x8ca3cfc845124d 0xce449342338bb2) (w 0x3ce07989268673 0x249a1a2c345124d 0x98c493448b8916 0x114e229892684c7)))) (q (q (q (w 0x173a2c1c583124d 0x144c49345cf8bb2 0x76e2ec81da8a27 0x2b6a091c5d90245) (w 0x1a3c00245d98bb2 0x1b0430f86a48f63 0x1c3435d47b58d8a 0x2f9c27347c58d1e)) (q (w 0x2d0430485d289cf 0x19c633886c08f93 0x1f2e3fd80eb1821 0x218204cc3950131) (w 0xc021cac92d0106 0x2e4419789a90402 0x1e00480070622 0x2625b86b10d19))) (q (q (w 0x37c3e9c2890601 0x28ac19489bf1352 0x7a40ba4007800e 0x2352005c00b04f6) (w 0xa3c1284007800e 0x9fc05040df849e 0x2fbc4e040a1863a 0x29b20bac6a713d6)) (q (w 0x2fac28f81e98192 0x2ef40bd80ef0afa 0x3be5c08be502ea 0x454226814b0ab5) (w 0x62c269826f0662 0x143443080c914da 0x24bc3908cbd0aee 0x18b4472894b000a))))) (q (q (q (q (w 0x2f3c5f78b8101de 0x23d435b89eb13aa 0x299a077c6a7096e 0x10844f7817581ce) (w 0xa3e1f2842e84ff 0x1e2204cc0a90131 0x2a611386770976 0x108633d81d3069d)) (q (w 0x60a32bc30f0cad 0x1abc0914183818a 0x1c8622e84be8247 0x122e24580bd0f3d) (w 0x1a942dc899d0015 0x19e436a85d88f13 0x1aa407185ce8bb3 0xc4c60684d28b9f))) (q (q (w 0x32419583310d16 0x1c3455147e593e6 0x125c249847a8fd7 0x1aa41f7867088f7) (w 0x169c6328c4c87df 0x30444a2810e8ce3 0xf941a6810a8fdb 0xc3c1aa856b1306)) (q (w 0x65e2748196869b 0x4fa135c3a304d5 0x76c384413f8362 0xe8c1f181cd0576) (w 0x76e1108262839b 0xcb2274cb910659 0x4ea2b5c31303d6 0xd439e413b8d92)))) (q (q (q (w 0x56a01ac73b04a2 0x1fc636486910bea 0x2f52401c5f50c89 0x38c1b940fd81fa) (w 0xa241d7852e86e7 0x88c08383548a5f 0x85420b41079306 0xe4c61743558bfa)) (q (w 0x10de0688436882f 0x201618783af0655 0x119e3dd846715ad 0x1bba19ac4450669) (w 0x119c2b247bb8e1a 0x2dc41a144678d22 0x11742f7480d8bc2 0x6bc48c48118d62))) (q (q (w 0x1c963928918835f 0x2462393c7271231 0x6a448c41ad835a 0x154e2a989188353) (w 0x2462253c4a71231 0x154448c45558aaa 0x16362c689188aa3 0x24622b8c5711231)) (q (w 0x15d448c456f8ade 0x16462c889188aeb 0x24622c9c5931231 0x163c48c458b8b16) (w 0x12a625489188b1f 0x24622cac5951231 0x152c48c41b5836a 0x68e0d189188a97))))))) (q (q (q (q (q (q (w 0x24620d0c1a11231 0x6dc48c419d833a 0x6ce0d98918836f 0x24622d1c5a31231) (w 0x167c48c459b8b36 0x16762ce89188b3f 0x15622d0c5a11231 0x16042bd45598b02)) (q (w 0x15f62c0857c8af7 0x156a256c5810959 0x1604394455b8b02 0x16062c0872c8e53) (w 0x17b2008c0750021 0xe7411445ed8d36 0x1cb634d88868453 0xf72276c39d09d9))) (q (q (w 0x1b440b143dd8bfe 0xafe36882be82c7 0x1920adc6c902b5 0xe4c20a40658d36) (w 0x17fe22e84e0882b 0x8663058b410431 0x6e2409c1b5021d 0x246c5a1481786ae)) (q (w 0x33240cc0c90396 0x144c2e885d3097a 0x182c5a0875b09c2 0x336356845d0892) (w 0x2f52224c1fd007d 0x12c12e451386ca 0x1f7462283e513de 0x174618781eb043e)))) (q (q (q (w 0x1d6e25481b70b41 0x44c21780e913dd 0xe9a40dc04d036a 0x27bc17885790bb2) (w 0xaa443043a785f2 0x1a3240fc0c10af3 0x11d2295c52b0a5a 0xcdc2ef48338952)) (q (w 0x89c3c843378cea 0x71e0e382308bbf 0x8c62a8854b090d 0x172a079c0f30b05) (w 0x12dc2ff45838192 0x1e462b085ff8d62 0x210e18283d11a11 0x211618786b30d19))) (q (q (w 0x1f123b4c3b10ed1 0x211e1b4892f13fa 0x212e1b48aa917ed 0x214625c854b127d) (w 0x1444425848b11e9 0x211e2848903108e 0x1bde25b80c90ded 0x1f2c02483e512f5)) (q (w 0x1f2e07581b50226 0x212e24686230c89 0x1c0a2efc6b30bbd 0x29e242bc6ad0ae2) (w 0x1052433c71912a6 0x277c20b8413010a 0x20bc04487a512c6 0x1c6c5ea83bb104a))))) (q (q (q (q (w 0xcfa20ac3050d2a 0xc141ae83dd13b2 0x6bc2164417842a 0x27cc0c1823e885b) (w 0x29720c1c3110746 0x2afc0f082dd05ca 0x85401c83dd00ce 0xb763208450847f)) (q (w 0x2caa1eec7f10569 0x137634a835b09ba 0x21a60d181b700f1 0x28e23d8c7b11535) (w 0x1174290486b873e 0xe4c20a45218d62 0x1a541af8954882b 0x21be1af86ba90db))) (q (q (w 0x15c427048718d2a 0x295451a842890e7 0x1bc243bc1a3036e 0xe645e346f18e1a) (w 0x1894246880290f3 0xdd443c86e51656 0x1f0c3d98837136a 0xc1436787bf0f82)) (q (w 0x1572312c3bb0e36 0x68c4f74803892e 0x256a43dc4290856 0x10c243fc11b023e) (w 0xfb451a89ef036e 0xc942d583469107 0x106c089811501aa 0x21ea20ec3b9083a)))) (q (q (q (w 0x7022d5c3a307c6 0x1b6c1c0879513ea 0x10ac4f785db02d6 0x255a0b5c3110852) (w 0x2de412941c1872e 0x20bc413877f1272 0x221e18789728bb7 0x17c2448c68f02b5)) (q (w 0x45244ac20b0b4a 0xd7c1aa48998352 0x1d4c06e898486ab 0x2fcc1e2807f041e) (w 0xb7c12880151636 0x258c3bf883709be 0x20bc41387a512e2 0x8545fb8a19104a))) (q (q (w 0xd6c34f82e30bfa 0x31fa06ec71b073a 0x27cc49e489b863e 0x38c1a6489d9302) (w 0x163c495434d816a 0x72e26881cb022a 0x1c14075801113f5 0x1c1606088988023)) (q (w 0x25b2240c53d0901 0x1ba229ec3bb060a 0x7fc61e48998c82 0x311425d82cd05da) (w 0x177c30680a9008a 0x11635982270cee 0x2b4a054c619141d 0x14942ae41ff83ca)))))) (q (q (q (q (q (w 0x1e413c849f0702 0x68c0db8a550f0e 0x45213cc3a50ab2 0x341c4ae42cd9306) (w 0x2c34370866d0b86 0x8343aa42ed8712 0x1cdc2d481dd060e 0x10f414b8d0683bb)) (q (w 0xaf419f42978162 0x7740e1820d04ea 0x11fc3ed895b0f2e 0xe2449c82ed0c7e) (w 0x80410d41c3906e 0x27420eec9bf001a 0xbc44c1416782ce 0x86e5ae88c6841b))) (q (q (w 0x86e10d83a30b91 0x2ea0c0c18110b5 0x2ee42a884d0b0a 0x6ea13ac3c706d5) (w 0x169c49041bb8192 0x16e4110881085db 0xe061758860860f 0xe260d984a90b41)) (q (w 0x1e21d2c4a900f1 0x21ca0d0c1b30342 0x118221ec4b70d5a 0x11c147447f80be) (w 0x252a2aec25d020e 0x4141964585869a 0x97402383e514ce 0x43a082c30f04fe)))) (q (q (q (w 0x9fe4c1813f0e8e 0x304410f834d0019 0x16a608282231306 0x9fc071821f199d) (w 0x41608282230b52 0x1e2083c20d020d 0x836073834b0f3a 0x15744f7841b02e9)) (q (w 0x5d60828107032a 0x5d411181050419 0x8360268112832b 0x4140238259051d) (w 0x333a082c175020e 0x414085821f069a 0x16140838175032a 0x41e0da8114820b))) (q (q (w 0x243a0bac0c90119 0xd244fd41958102 0x3ac60880950366 0x96648781950d6a) (w 0x11c0d9c1b30225 0x5f42308aa684ff 0x27ec03c820d051f 0x101c111822704fe)) (q (w 0x1ad407582590ff6 0x1e2106c195121e 0x101c1118227051e 0x304402680470ff6) (w 0x65448780eb0226 0xd2404a87fa8447 0x2560ca890f01d6 0x243c04a80c508d5))))) (q (q (q (q (w 0x2834676800c832b 0x1ad4075846b0212 0x65448780950446 0x4263e38412812b) (w 0x1aca0cac887125d 0x71e5338351038e 0x5d40b780e7021d 0x5d4196416f832a)) (q (w 0xc3c0ca816f038e 0x24ba03bc0e700ee 0xc3c0b8416f800a 0x1e446281b282e3) (w 0xb720bac34b05aa 0x16dc31a41958e36 0xf944f78a828367 0x21a421741c787ce))) (q (q (w 0x186413342238e4a 0x15c182809884b3 0x5f4462405780b6 0x25ec203801105aa) (w 0x11845cb84e50ff6 0x3ac5b586b5096e 0x16e2db85968023 0xc1a04cc5b50151)) (q (w 0x27bc11142678c26 0x9fe18c8cac8447 0x71e1138613038d 0x2c1a0b6c16d00f1) (w 0x266a147c60706d2 0x22216ec6950bfa 0x20943d2835f0a0e 0x1b2c36687da8113)))) (q (q (q (w 0xc6635585ea860f 0xc762da831d0d19 0x2f521a4c65b0e11 0x2261af86950112) (w 0x2a9212cc04d04b1 0xd6c20a434b8192 0x189428b84aa869b 0x1b8c3728161013e)) (q (w 0x1b3c1c9800106ee 0x1f0441b87b30e36 0x1e941a087c3136a 0x1a541dd83050f7e) (w 0x32426b400186b6 0x1cb42b3816882c3 0xf0c624416981b2 0xf9e1c48a048683))) (q (q (w 0x167c2d185750749 0x5dc2bd43a590d2 0x34426941778a52 0x1241664415888e) (w 0x12dc07a40498192 0xf640b442cd8976 0x1d6c51a4169830a 0x29f20c2c57110ae)) (q (w 0x73c1c14225844a 0x24ac34386830be2 0x121a1ecc6b109c2 0x19f4013441b894e) (w 0x14342858862888f 0x7b60f680988957 0x4460878c5f0221 0x223228bc2c50bb9)))))))) (q (q (q (q (q (q (q (w 0x14a6447884f16d6 0x21744a584b70c59 0x1422aec20d10b6 0x2d0c5c8821f0c3a) (w 0x14a4106855d10b6 0x72a028c4610b7e 0x12dc0648a330316 0x208444288b9116e)) (q (w 0xd94028c36700a2 0x1adc2df8b2b0d76 0x1420e5c4610d22 0x118435b85bf06b6) (w 0x1a44300815a80a3 0x2654481415b925e 0x11840ad86ad0ae2 0x144487850b08ca))) (q (q (w 0x72c417896319c6 0x1414285860108ca 0xb2c03c405189f2 0x10ac218840302f2) (w 0x5e61dc877682b7 0x5e20e5cc070e79 0x2b54456417981aa 0xb2e1f38702841b)) (q (w 0xf9e2a0818d1389 0x1f043d2883712cd 0x5ec28c44038f7e 0xc620cfc073033e) (w 0x1c0218ccb410c12 0x88a294c6d907c6 0x154450442238aea 0xc141e880308abb)))) (q (q (q (w 0x10cc2988bba8063 0x21c22b3c4d309a2 0x1c94217457b904a 0x178c23a4585836a) (w 0x277223ac49708f6 0x11c4362447b8e4e 0x218408985190b42 0xbcc2158a5502fa)) (q (w 0x2d3c0ad89370862 0xcc20adc3af05ee 0x1da45678133053e 0x4ce52a83af159a) (w 0xbdc099855902b5 0x4ce1d7842b0862 0x15a20adc7690571 0x4cc481817d93aa))) (q (q (w 0xebc14d83af15e6 0xa7e1d7829a8267 0x2b343b481490219 0x105c47a410d875e) (w 0xae6278888e8293 0x52615c81491181 0x216425883050ce1 0x52442e885310be)) (q (w 0x1ac64d82ab0c6e 0x7d4100891308aa 0xcac368849f03b2 0xee416883291056) (w 0x10a433f86a51846 0x23543508a550d82 0x68c0db88690b2a 0x9e423d89d510ee))))) (q (q (q (q (w 0x240c54b810d0ab2 0x1ae1d78133053e 0xebc566815b0ab1 0x2b34035872703ba) (w 0x26fc006406b875e 0x14f40dc8874821b 0x9ba099c19106b2 0x308c34685bd0f06)) (q (w 0x121429188e5000a 0x52600684bb0d6e 0x5242ad849709a5 0xc94190800d0976) (w 0x804035810d076a 0x23020a4c20303de 0x1e8400541338266 0x10dc36c8b9104f6))) (q (q (w 0x56e18883a914e6 0x2e020d1c06b11c9 0x125c40c855b0aee 0x3245d284611882) (w 0x21840b989c30b32 0x14611830b014a 0x2960a486b70346 0x6de13f86d70e21)) (q (w 0x2f42052c0a5112d 0x205c46041dd8292 0x218443e80c91686 0x5240d1815b11aa) (w 0x314a0f7c1dd014a 0x100c3e0876b106e 0x9be1c983bb12ee 0x133426481b71721)))) (q (q (q (w 0x14c413788c11686 0x14611815b11aa 0x7fc39941b78d6e 0xd3c08d85f30416) (w 0x1d4c0a18a2f037e 0xef40558b910772 0x2d0c5df851d079a 0x258c3a4877f061e)) (q (w 0x1b940dc88411182 0xe4c36781b71242 0x7bc0c8836310fa 0x56c46a80a503ba) (w 0x308c0a4870b0a62 0x29635b81a3000a 0x4fa0a1c6b702dd 0x12b40d88c5118d6))) (q (q (w 0x297c026844308f2 0x226c5e1413f8c36 0x320a4c3530d9a 0x2fcc0a4415b8b72) (w 0x27f20a4c71d073a 0x22b20b7c6071672 0x127424340a5814a 0x68e62c8c910972)) (q (w 0xa620d8c1f11159 0x21043d9877b00ae 0xe5c1e886e9106a 0x3c17a8376836f) (w 0x1b2418283d1072e 0xf441cb84d883bb 0x85435286c283df 0x23920f8c92d0be6)))))) (q (q (q (q (q (w 0x9be49781ff800a 0x86e46a821b0fcd 0x8540f886071671 0x82e0f889fd0416) (w 0x240a13cc2031159 0x3274245827f89de 0x27f410581f1042a 0x6d437b41f183e2)) (q (w 0xa7e2b8875a8417 0x8bc3b3800b0601 0x131c0e88613039e 0x16dc242845d0472) (w 0xe8438341cf8cb6 0x8be1c288ac83a3 0x280211cc765063d 0x32fa155c2070c16))) (q (q (w 0x20d407e42b983fa 0x1a543db87b30f52 0xacc03840fd86b6 0x103407e837502b2) (w 0x42098c2f010a 0xd6c38d83930d9e 0x10a2000c3050776 0x220c43d407187ca)) (q (w 0x26943a840fd8e4a 0x32120acc971137a 0x545bf42b38626 0x1bbc492406780ce) (w 0x23fc29a8515087a 0x16b433680330c8a 0xb940e54033891a 0x19c15b8033047e)))) (q (q (q (w 0x115c372886d1216 0x19b42d780db01b2 0x19945b989850bc2 0x1dfc41b80d705ba) (w 0x209c3d28971137a 0x1a5435d8825105e 0xce10a85fd06be 0x23d40c2855d1299)) (q (w 0x13f42888719121e 0x211c38585091206 0xb744b8882511ca 0xce019871b05da) (w 0x34466827b0575 0x15444a6818480cf 0x10f45ce84610397 0x2f443e839900ce))) (q (q (w 0x76453580d1019e 0x170c23e88e50866 0x22b438586df1206 0x2b54423851310e2) (w 0x143c2848939104a 0x1994405897109fa 0x21842fe86950b4e 0x21840198921071a)) (q (w 0x19e28489028067 0x11144288385090d 0x15843dd881c847f 0x203c25b87ef1446) (w 0x111463c823e84f7 0x784456806704f6 0x93c3e781d90e66 0x115c28880ff08b6))))) (q (q (q (q (w 0x3542d2866d0b5e 0x35c4c282dd0bc2 0x1e944b889bd0efe 0xd7c34a8825105e) (w 0x218401982150bfa 0x8fe21e890e81ff 0x118423181cb1925 0x1c2c48188e5047e)) (q (w 0x211c28485130d76 0x17f41af869501fe 0x13f4287803310c2 0x764299403390c2) (w 0x3fe1d88a6316a2 0x23920e5c7191789 0x209435d423f8f2a 0xd7c34a82fe84f7))) (q (q (w 0x25c42bd42b78bfa 0x17f41af8b730577 0x17f42bd42f3856e 0x3244d48a6485eb) (w 0x242c47d88ed088a 0x18cc04e86650a02 0x178422d87d50eca 0x1a5401980f70a16)) (q (w 0x25c427a82dd0cea 0x8541af85fd05ea 0x1c4445642f7856e 0x22741c681ca85ff) (w 0x116c3c085ad0066 0x209c41b850b09ea 0x178416e866d10e2 0x17f410a82f512e2)))) (q (q (q (w 0x288c49241cb8d2a 0x158437781cb11fe 0x115c06a82f70ea2 0x19942f089850cda) (w 0xbd44b889bd05ba 0x17f41af8695056e 0x72e38c8501042a 0xaee2fe82bb0cc9)) (q (w 0xbd63438b950669 0x944673848d0f45 0xb8c67182ef0dca 0xbde38d85fd073a) (w 0x2aa449c8b4f0419 0x199415d880b0e16 0xcc0e581b51242 0x3245408b86841b))) (q (q (w 0x13e447a827f0653 0x836487820d0066 0x20a448180c10795 0x22b4336820316ca) (w 0x25c441b80dd05ba 0x209441388d5078e 0x1c6c289834d05e6 0xcc2fe869511ca)) (q (w 0xaea06ec20d121e 0x37449088e50e36 0x20b435d40dd841a 0x17f41af86950e8a) (w 0x44c0518114841b 0x1f140ac88248147 0x24bc38682b70d92 0x3742fe835f0d2a))))))) (q (q (q (w 0x215c1f188d482b3 0x16842cf8493129a 0x15c401988e5036a 0xcd60e580dd02b2) (w 0x1b9c146828b0495 0x1d7441b874506ea 0x8544ef87a70f56 0xa2e1cb86cf060a)) (q (w 0xee442b85d90b09 0x167c45685310516 0xa2e2b881b5169e 0x138406a84571019) (w 0x138a146c6ad13da 0xb6441183fd08ae 0x1a0c42b86ff0772 0xdb4182828b051a))) (q (q (w 0x15c435682150666 0x20944b88750851b 0xcd438d8513056e 0x17f41af8695051a) (w 0x3740ac85710066 0x25c413d41598396 0x1a542b8827b8ea2 0x72c06e85fd06be)) (w 0xa360ac870b056e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4464404832252774940712),(1,103365435662468),(2,8523808833),(3,130306423619642),(4,9224389968582357172326),(5,75565907353110007013286051),(7,11437553315291949621270),(8,76774722604847983913517159),(9,3449173),(10,89464347826477860678582277),(13,75264081839173659937538200),(18,77078208325760861795713089),(19,120960574963874),(20,8523522113),(22,115154906977544363202445344),(23,7748657933629921458304944926089245),(24,11585127268431583174698),(25,5608355194442667712553),(26,3300651856152882957226847099102325376385490962),(30,720660062952104069),(31,11007107219),(34,75566313294072368422264934),(36,7859218305039920734353),(39,125908377215145),(40,2596448041890487302469875283632160),(43,6368991071057167078767476240261133),(45,9076856545638803193958),(46,1062975420436217989),(47,1053962173867958469),(48,3166831054731258442075770483596567635896172548),(49,8634067138275155001545),(50,68625756520456334561579109173508374583),(51,14228070425),(53,136904030298285),(54,125906363687060),(55,11074297900),(56,9445602263833748308112),(59,824251101457096769),(62,4685909879623967498269),(64,118210252169369),(65,1121502420355678270),(68,4464580475937045798953),(70,14228119617),(71,4320673225129283838686312539136060),(74,100616656592982),(75,77075736389987489167114265),(76,8449568162991865888931),(80,8338770590665645785251),(81,87971199082632),(82,77682892871235333891301420),(83,119859250946199),(84,8449626716386238996644),(86,102762089251004095274393619),(87,1711438233252569148),(89,792320313167218020417991319569),(93,64380908375745644525223960),(99,1031445275242340485),(101,16643711061),(102,5213210686777709338585322445021286),(105,16643694617),(107,93696104703966974746763283),(110,7895751459582652112937),(111,732891937579010106412285345800),(118,90169886785668),(119,1121514519011066025),(120,16845856894),(121,1126020867551830118),(125,824251650809995349),(126,1148524020469407840),(127,6004071144965828000716449391124518),(129,141303955308640),(130,106115154387097),(131,869278850655256672),(132,2596448046424069770458730659774496),(134,117110606151812),(136,7379454318343925956740),(142,14020102003505974706221),(144,14362288213),(145,9408663728692925718631),(146,1126004372998037658),(147,12550610988),(149,13422485529),(150,986391133604241540),(153,4340886312508587117483084525035545),(155,141303888740449),(157,38387859416314450645844024),(158,216061149134924),(159,41376866570503835419016419428590100577),(160,1116992774420832313),(161,17047691329),(163,131403183644834),(164,8276164049437382952264801284653101),(169,136354744041577),(170,77078282319927483605622948),(172,9445277961774254448681),(173,124804368728166),(175,13422764117),(176,120960574849177),(177,7748657933629921552881087796363295),(179,32040076422541273759055895),(180,8783305935543935155219036171919385),(181,9445602264933595570345),(182,95668317380752),(183,6124864025757689233449),(184,1107986123915968660),(185,136905708085417),(186,60755569916121824711876704),(187,122609909063777),(188,93698798356470090428768297),(190,140754199158809),(192,6899820957474782150680),(193,125907034923161),(194,77380661420831976885592160),(197,68916630976858103976460425),(199,10469515325),(201,1842025578270933025),(202,36573806527521016953282596),(203,29016581061176261829918736),(204,9187541524128665870537),(206,88521357631584),(207,8228148682914081792153),(208,95668317397088),(209,8744810659159509377172),(212,88521223381088),(214,88521223315552),(215,106113677893728),(216,125905155678252),(217,9224444023324234039398),(218,106113677860960),(219,21270224066001173685061555183159640093),(220,3578961116714783662109),(221,117109331067033),(222,125357748330601),(224,1711438234393206829),(225,20942311779512391768810166610328924277336662995855645815750660),(226,15237474508084322050083),(227,7416460417374965014630),(229,4464607518428081086505),(230,631424986975937236330431610983),(231,347129557401156333856906268767491267608678),(232,126035239529737850712301597),(234,135252682399910),(237,7416352316139158839398),(238,38385571740796992746635286),(244,120960709206169),(246,1031441426146468003),(247,38387121451964362196967469),(248,57728051781671),(251,120960574627988),(252,129757943210147),(253,14295728297),(255,12885942392),(258,8707894651364685750405),(261,68916704777362242811404384),(262,10957942507063143227433),(263,4649079464410648657936),(264,93696104717478324525719593),(268,1062975420436652134),(269,81368155897884),(272,92919941062758),(273,77077249117588677713010784),(274,70125113921495876399997030),(275,100616656707686),(276,11806353092075116109849),(277,100616522457190),(278,100617059360870),(279,129207985799212),(280,128657693253728),(281,41543162098845212495303009005561208935),(282,17180852278),(284,153389187678253),(285,14361993289),(287,12550701120),(288,12617883801),(292,125908376821804),(294,13134568225872583958569),(298,16644055105),(299,1148554805519777849),(300,8449514106052442095769),(301,14020102023847476731933),(304,3219755),(305,7416352317238737576038),(306,10268876828),(307,968384432145981542),(309,1153027620029726873),(310,140203772993638),(311,17047224440),(312,11342749740),(314,113945944431076422088851511),(315,10201538645),(316,15369281580),(317,3456917712239671215059630184508760728994766889),(319,14228070487),(321,316949526279345084549934022688),(323,64684246761450596367220881),(325,2854842509153096389963511330778208906294779945),(326,9408384473626835345449),(327,89464975092333711976595481),(329,140754200109225),(331,7221379649562506696173298448048133),(333,14295728301),(335,77380661263198292808966240),(336,9187505485984119988377),(337,17114800224),(338,14362935448),(339,1062952328209211555),(340,5704785945),(341,1031448572971753574),(342,267424368073007051431647485984),(343,1148553159608295574),(344,1107989974220054691),(345,125906699182228),(346,2576165631984604118592176779616301),(347,11474451341127010672681),(348,8560320698774472695977),(349,38690090835186561940119593),(351,7748657933629921552881087796363311),(352,4828285577335654648111974222582752805631787032),(353,1711438234393518171),(355,117108324352147),(357,5192928283521803696378914146558048),(358,959382731321753751),(359,102265050898493),(361,119697676243863340485017660),(363,13422567449),(366,108203325463027739284398121),(367,96718788228417969417740333),(371,7121285486199331594393),(373,14227611673),(374,15301664867),(375,36876702096757416507441193),(377,38690090835186559322873897),(378,1031449123533430937),(379,2329632701583552160631401675223483469439475699058961793048),(381,105564995944616),(383,8449590678240888119340),(384,15906668716),(387,26576117836),(388,855784546461098086),(389,140199074922521),(390,11074158636),(395,36876037982439517922369577),(396,9408961004756339834982),(397,118209782268051),(398,9224480048271284723875),(399,224307687669805),(403,1711438233319473203),(404,125908377215129),(411,886400735277397584968231051287),(412,8781695136259517259878),(413,135802639327385),(414,11437260579666835849238),(416,767558491764084351127427366959),(418,959369536578330726),(420,77078245480484180512456806),(421,959377232891216025),(422,544992733879033911),(426,4686017986905946644521),(437,113945944431076422223102008),(439,1058473471150235812),(440,136905708314825),(441,1148520721598849171),(444,959370085796249640),(445,100609676517400),(447,900812295525097609),(448,14228324417),(450,129207985799341),(451,8376952117346056291189497501507625),(452,9445732875367754113120),(455,792320315454636805206386778153),(458,869260704417824792),(466,77380661285716290946056288),(467,633902377068084384246913114215),(470,13208332683068834390054),(484,36875964177433980161040409),(489,77380439965326400684359832),(490,8154420255612885737608),(491,1765480877145907216),(492,39549036101907323621116346240024772710),(493,38083487868852574695440400),(494,314473343711042483663235637293),(499,316945294633148062626432286749),(503,77078208510423842835325081),(504,475424290009563417201575993408),(509,140200551833744),(511,14362288153),(512,130307497607341),(515,968374537145335961),(516,117109599527069),(517,16643694665),(522,117112082866309),(525,1053962173599522912),(526,51511499814669217835095024076857991218),(528,1022421581300121763),(534,77378373754336014173970528),(539,117110539133061),(544,9408839397670125191322),(547,135804451725474),(548,125905424031891),(549,1053968221517553861),(552,38690090826179362685386788),(553,1148547111690059878),(558,118210990497894),(560,13423403111),(561,14362927207),(563,487333533463075963457337181168449597284388),(565,968374537145229460),(566,38690127697148410040000553),(570,72241472119716108735414374),(573,136902151168096),(574,13134626775416653520932),(575,8634058128326181560423),(576,114852675716314733016883229),(577,864783497633407033),(581,125908377215078),(583,128452353245149422426816524),(584,114912388489360),(586,125908376912025),(589,16712007879),(592,13134626772667739963428),(594,124826092160020613624643626),(595,114912724066400),(596,114912455172192),(597,136349643186249),(598,114912656490593),(599,4361245471976822891815856302211132),(601,124826276785104381853261853),(602,16711983206),(607,1108003719121936531),(608,105565599924285),(609,117110941868189),(613,92363339210797),(621,90169885949980),(622,2596448043401755383553393575780388),(623,96718529974004236085993513),(627,74356870952116174965637266),(628,117109935079586),(630,30528955919900198123675673),(637,250085953340904741301685395464),(643,93695551342179360338010153),(649,13872496543862660538409),(651,108203214755541699262930991),(653,140754200338534),(656,995415928602173542),(659,940942028977669623680139108388),(660,9445881518900173611195),(661,1108009767845380251),(663,959372835784335400),(667,959369536578289811),(673,13134536697924534247465),(676,116561655308313),(677,121510733455456),(678,1117002665797935145),(680,121510330736736),(681,121510330343520),(682,121509793472608),(685,995415378107793505),(687,9408884436961980653670),(689,14362935393),(690,316949224416996220593685069860),(691,7708197127078654145448766073536613),(693,11342733460),(695,140202699612256),(696,140202699579488),(697,1720444883154165822),(698,140202699120736),(700,10201243713),(702,1144036915529629793),(704,141304291393633),(705,959370086334095513),(706,9408708776785370882144),(707,1117020814115668071),(708,1711433285852733469),(709,122610379268192),(710,141302211256416),(711,122610378874976),(712,141302211158112),(713,141302210764896),(716,16711491686),(717,1153043565163184224),(718,999920077515260000),(719,1153043565162791008),(720,1153043564357484640),(721,1153042464845856864),(725,9445881489759692726368),(728,1715928089655353385),(741,103365704179860),(743,75262384536037101197746279),(744,9076703413905355251875),(749,513180373321920196740805166459732214751268),(754,125908376952980),(755,1148536115030319257),(756,131406874599526),(757,9076870068534930620518),(758,14093889002892771680311),(759,9076843043636752203878),(763,963870936511217766),(767,999917329072070758),(770,8375812721243221205155),(772,136904835899494),(773,128108474212454),(774,128108473950310),(775,136904835670118),(776,1711437683899203613),(777,128106594902118),(783,1049464070926041191),(784,125352446599271),(788,76775239122699144586920038),(790,959382182773989523),(793,51513223638715148482154902050486550546),(797,13134563722822712401961),(798,117108727029910),(805,13422567511),(807,7859258841833808273554),(811,125906363555973),(812,77681896584919718804594841),(813,140203773485158),(815,1697927435511365692),(816,131407344418919),(820,11806353092076257083421),(825,8117409660681015500948),(828,1153061708313116862),(844,126034501659974905484509220),(846,36573732578404139406721053),(850,16712130662),(853,17114783846),(856,16577650790),(857,16577388646),(863,140754199847014),(873,96718788228420167501291537),(888,115457101795697491322978366),(898,86321931550816),(899,126035239529737851718967337),(907,1031441426146623636),(912,9076766468696171503718),(913,141303955857534),(914,141304358510688),(915,141303955857504),(916,141304291852385),(919,968389382095683686),(920,8560248627436069265541),(921,216056316706820),(922,1031441426750316677),(923,218255339962372),(924,11437553315291949621286),(925,8052849504587070771455789512204306),(927,224853215133712),(928,38689426671314221564092457),(929,1031441426146426982),(932,3547421),(933,120960977641620),(934,3252489),(935,9408965492959381577830),(939,220455168622608),(940,3481959),(941,9445732875370438467680),(942,3416379),(944,3252503),(946,3350807),(950,7121267469050499432550),(951,8560320698775009304709),(952,140754200109158),(953,1031445275242807501),(954,15301713965),(955,93695551328666912121233430),(956,69218936178212807294337126),(957,3547437),(958,65893984296366659362726035),(959,3547433),(961,16711753830),(962,125355600715879),(963,106115691405456),(964,5071218959434718437885429394202726),(965,999917328266346598),(967,3449129),(968,968391031362732127),(969,9076653868810956324996),(970,12953542820),(972,7933059328928937877606),(973,3416365),(975,1031441426146295910),(977,7708107967585587645676894881652765),(978,3383607),(980,3449143),(982,3547447),(983,990909029164671124),(984,14093889002891697987646),(985,3383611),(986,1153058409106964648),(988,3547451),(990,14611532744612358094877),(994,1693423287000694840),(996,1121522214451314790),(997,7933005281335362920544),(998,3252549),(1000,1067470223769706644),(1001,15906668589),(1003,93998705134288352645152816),(1004,9408663734191557648528),(1005,217710416576588),(1006,1107989974220087459),(1007,7933059316282608001171),(1008,224307486343244),(1009,619044377030187124733630783666),(1010,14295728281),(1011,12617998484),(1012,267426182051991750787713015844),(1013,1711437685510078524),(1014,89071180521622),(1016,38387859348756604991766573),(1020,900803496478777368),(1022,109961364316257),(1024,100059920670761),(1025,995415378645000348),(1026,106115154419860),(1028,117110270664857),(1031,117661167190137),(1033,869278850789572704),(1034,4649079464413601824814),(1036,8412679185043895681177),(1037,633890287293379403890761605216),(1039,86321662697537),(1044,125906632155284),(1048,8670825501939333521581),(1049,7416482938119330529376),(1051,3416445),(1052,138003474981012),(1055,38689611017154469984395312),(1057,94905362862214706264121370),(1058,1126024165750923366),(1061,4095668131704727093292),(1064,1031444725486919776),(1074,10478187518766954528788),(1075,36574359943371619509403677),(1076,106114550341728),(1077,96718788228421268019585049),(1078,316949526759154108340103471145),(1079,113643749955258445145235497),(1080,13872528070709319491625),(1084,1711438233252356125),(1087,32039338390617948640468996),(1096,38387859353260204619137069),(1097,102815948415124),(1098,9076870049834910638119),(1100,14020102012303074361389),(1102,15369470105),(1118,12617851033),(1122,905319193217540233),(1137,103365100118044),(1165,8412674679794329493652),(1177,959364588507439250),(1178,14228070497),(1180,3416421),(1185,16643792981),(1189,11342749842),(1190,17114816716),(1192,3121529),(1194,316949526759199146538353262648),(1196,129207449059484),(1200,3416405),(1201,3547457),(1202,316949526131933281338052157481),(1205,1026915284316102803),(1207,2089249140121793214143371439054880),(1208,3383655),(1210,33249445000048514215288873),(1216,15369470115),(1217,106114550341785),(1219,842270997860294804),(1223,70126147164364328548991108),(1225,120960574496915),(1226,1108007568553976006),(1227,732891939128536610253557800968),(1228,117108861214852),(1230,9224480046622621474994),(1232,1108007568553975958),(1235,125905155670162),(1236,15369281682),(1237,100065961246871),(1239,1466500),(1240,3088743),(1242,3449209),(1245,8338730055519884828711),(1246,3383679),(1247,14295728275),(1249,1121531562515144857),(1250,316945294448680621889336770592),(1257,3911115109377417396240),(1258,17181909207),(1261,140754200338601),(1262,17181909175),(1263,93695551328666912121307177),(1266,1711438233319473211),(1269,16712007895),(1272,316949526279322558854208978956),(1273,12617719955),(1276,3449189),(1278,125352446599209),(1281,113643491619767273600327736),(1282,140200551866512),(1285,1107986125592977447),(1287,8560320698775009566884),(1290,7859258841285126332564),(1291,9445859000902036734078),(1292,2596448046424069770457630879645728),(1294,1031441425810890900),(1303,16712007863),(1305,959376683739455641),(1306,140200686117008),(1309,792320313167227029267520135193),(1314,1031427680707649684),(1315,125906699305129),(1320,117110606282909),(1321,117110606282905),(1322,106114751766686),(1324,93694961032856553415655449),(1328,1049447025274388617),(1329,106113879220377),(1334,120960709206164),(1335,135804451725508),(1339,117110606209189),(1340,1711438233655009309),(1349,14647093138680357363716),(1351,732891031327407791653662302216),(1352,77380661294717442215755945),(1354,1044956623343788230),(1358,117659958976631),(1359,83567246286872),(1361,1711438235668545596),(1362,905316444572688532),(1364,17046708345),(1365,74356870952116174965637269),(1367,9224227824150619988131),(1370,9408947493956987895995),(1374,756688304644497463),(1378,122060220317767),(1381,117112149655684),(1382,12617883811),(1384,742796666782169733297973993489),(1386,1603338098971090985),(1387,13208332683067693391913),(1390,90675745743992145096056868),(1391,12617965732),(1397,74356833937019841417511061),(1401,9445602263833748283552),(1403,125908377297061),(1407,10201342037),(1408,103365704097925),(1410,12617965716),(1413,103366375219353),(1414,13134568226422339739683),(1417,12685107244),(1420,125909316288644),(1424,106115556016156),(1425,12617810077),(1427,12684861484),(1428,12683935772),(1429,13872528070709319573559),(1430,12953559068),(1432,13422485589),(1434,792320315454636805756142608425),(1437,1711438232849702941),(1438,9445881489759759868064),(1440,15369789542),(1441,12282265748),(1444,136904567349449),(1445,113643749955258444943917097),(1453,1130538761300140230),(1455,124808865546388),(1459,216057726263300),(1461,968391031162069145),(1469,12550774953),(1472,1121518367436087494),(1473,12685107228),(1475,125908376912020),(1476,120960574709908),(1480,14295515285),(1486,120960709206212),(1487,120960574963865),(1488,96718788228421268019740717),(1489,38387379562251362446532640),(1492,1607855442963955772),(1493,453130789356627850703328264284),(1499,314468809833462620075262853136),(1500,38387305887873854989656080),(1502,17114800321),(1503,792320314347832161333569462289),(1507,1711438233252364317),(1508,1711438233655271484),(1510,959372834039341206),(1514,13872496543862660538424),(1515,136903627710633),(1529,1711438234326106157),(1531,13872528070709252390953),(1533,8376952117345392167856703013314601),(1535,1711438234326442044),(1537,7859218302290470535301),(1538,777463219196379063835288641562),(1542,108312969625746),(1548,100059920670745),(1549,1121506819476488249),(1550,11437553315291882373142),(1551,14362091545),(1553,16712130686),(1556,990909030104055940),(1558,141303955308608),(1562,1116976274834137129),(1564,11946590245),(1565,1148518522240229545),(1566,70124781871093701105991844),(1568,117112149713044),(1569,12550742060),(1575,1117008714118381652),(1580,1031441426750709908),(1581,87971467567254),(1585,97867877523589),(1588,14362935381),(1590,12953395357),(1594,141303955062848),(1604,8449599694786998206597),(1608,1031445275242733716),(1614,109959283810345),(1616,139654017663153),(1618,990909029499961477),(1630,141304358969440),(1640,900812295524974729),(1643,14362288225),(1649,792320315233275876870889742368),(1660,792320315233275868624284024861),(1662,824247802519543940),(1665,837769594772398143),(1669,96718788228421268019716137),(1671,12550643865),(1673,1116998272918429737),(1674,900812292571799592),(1676,9932644413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f41af869504f5 0x56438582b701ba 0xf1c0c188da84f7 0xcd6465890711fe) (w 0x2204456881f0ce5 0xd7c1e1825b05ee 0xbcc01980f7042a 0x164c2c6828d041a)) (q (w 0x20dc41789630396 0xb7433686ef104e 0x26f434a856112e2 0x5643858871104a) (w 0x26043f6420d8bfa 0xcd410688e90746 0x1bbc49288d703d2 0x25c44de82dd0cda))) (q (q (w 0x3540b28871104a 0x17f41af86950686 0xadc01980dd042a 0xa3438582bb05e6) (w 0x9ec2c9858d0ac2 0xb72019c1590396 0x17f433a88711362 0x24ba06ec1590e16)) (q (w 0xa3406e80330e72 0xd7c0ac870b056e 0x141c4724033842a 0x3761af88250f4a) (w 0x37606e80ff10f9 0x20bc3bf82150bfa 0xd7c3d289df0772 0x20dc59d8825060a)))) (q (q (q (w 0x2bc40a40ff904e 0x4761cb811d17e6 0x56642680db10e9 0x29540ac83b30859) (w 0x1c9433c85710aea 0x24bc32888e502b3 0x2cec1dc811d115a 0x209c01980ff106e)) (q (w 0xd0c39c82110a0e 0xd7c3d289df042a 0x3fe34a8825060a 0x12dc356857109c9) (w 0x205208ec8db11ba 0x1b8c37286230a8e 0x596367839910f2 0x2fcc01a82e5041d))) (q (q (w 0x4740ac88ad072e 0x59443080d701b6 0x20dc417877f0ca2 0x1ce41088507104e) (w 0x3544ef83cf0772 0x85418287a50686 0xcc2fe892f104a 0xd7c3d282150e72)) (q (w 0xd607f8695104a 0x239448181b50c79 0x20943d2834301aa 0x141c07f8035060a) (w 0xd7c41287a5042a 0x17f443340358d2a 0x3fe01a835f0d2a 0xd6430850f0069))))) (q (q (q (q (w 0xee401a80ff01b9 0x20bc3d2877f13be 0x8542fe835f104a 0x68c2ea4035860a) (w 0x32422282f5070a 0xd435d40dd8406 0xd62fe835f0d2a 0x184c13387310019)) (q (w 0x3fe358872108ba 0x16ec10e828103ad 0x23942818726823b 0x56649688610552) (w 0x2e42077cbd701dd 0x252c49083ad1376 0x18b44ed88f5142a 0x1afc33d867f0cfa))) (q (q (w 0x9a439386c10526 0x1d6442480310ae6 0x1e9c3d587a90eba 0x5961e880ef121e) (w 0x59452c8c1b0255 0xf441ca80830732 0x240c077890f0d6e 0x20e636887d060a)) (q (w 0x20c6118c2d0d81 0x4ac4304083880a 0x2304354810502e6 0x240c077890f0106) (w 0x1e541d18a768107 0x240c04188d50257 0x59627f88f48107 0x20c07b815902f9)))) (q (q (q (w 0x59404141598d6e 0xa84231813e82fb 0x13142cc817d17ae 0x20c0ac8861020a) (w 0x27541498c68827f 0x20e041813f0e4e 0x1adc13786a30d81 0xcb20acc083027f)) (q (w 0x5920bec1fd0622 0x56465e86a302e6 0x56635b808304de 0x185c0648c411031) (w 0x56448180ef0d86 0xc2c43086a302e6 0x20e04186b704de 0x29dc59140ef9286))) (q (q (w 0x13440c583d50296 0x3bc4818c4109a6 0x154c0fb414b8b7e 0x23044d787d882b3) (w 0x2394046834d125e 0x343c46a80030762 0x6f40ac8083125a 0x16fc041892d154a)) (q (w 0x6a408a80470082 0x10438240038296 0x240c189800d0a02 0x11240fe8b87065a) (w 0x20c49680031242 0x143c0ac40038182 0x23941548903019e 0x24b4001886118da)))))) (q (q (q (q (q (w 0x188408440038106 0x52e00183b6808f 0x23041db82890001 0x235400182371012) (w 0x566041892d11ca 0x56c1dc8691008d 0x11e18784210b6a 0x4243df866b0949)) (q (w 0x6241b383911476 0x72e357892e8347 0x68c1dc83c10fba 0x9a414e825f0be6) (w 0x2e4410f804703ae 0xc3c5a180d1017a 0x1c6c36780011182 0x6240a5828903ea))) (q (q (w 0x8dc0ac886106ce 0xc43e88d50722 0x11e041892d11ca 0xa2400080fb1181) (w 0xc46a8237076e 0xaa44308083125a 0x6023890311ca 0x11e15481fb1205)) (q (w 0x239400088bd10c2 0x3ee28788608003 0x52e041850f1259 0xc22077c0ef1205) (w 0x5660de8621038e 0x68e001839910f9 0xfa461d82231521 0x218404180d283af)))) (q (q (q (w 0x240c4608001020a 0x75e39281d681a7 0x57a065c0830195 0x28d4065890f053e) (w 0x1c944818083125a 0xe9c2c282768197 0x43928083125a 0x24b406581211206)) (q (w 0x140448180010106 0x32e041892d1206 0x24b20fac2d90cc1 0x206a0fbc08304fe) (w 0x23d43d2804d083a 0x2aa459d8505106a 0x1a54481800310fa 0x34c1828083125a))) (q (q (w 0x32c45e800111aa 0x240c13b81f7121e 0x123a101c083125a 0x10ec3218145010e) (w 0x85c39b82730162 0x1d5c0708059183a 0x1fdc3b08261027a 0x47c2b687f50fe6)) (q (w 0x1bcc28486270236 0xddc0b182bf0bda 0x1ecc4de87490062 0x20d4420883d0f4a) (w 0x1c2c1cc85451676 0x1a54481800310fa 0x1b441828083125a 0x34c065892f07a2))))) (q (q (q (q (w 0x140410181f711aa 0xc6041892d1206 0x24b202cc1a311a9 0x240c552808302be) (w 0x98c0af4087836a 0x3144a5800d0442 0x24b44818087016a 0x3bc00080310106)) (q (w 0x20c496890304ee 0x21e27c890e8063 0x1e9c09c88370fd5 0x2182058c00f03ba) (w 0x2c406a881301f2 0xc43e8083125a 0xebc456805911aa 0x2ac000803103f6))) (q (q (w 0x17940c581068163 0x3104058836110c2 0x4041892d0156 0x179401840b18062) (w 0x32e28888f4816b 0x2d45c880d38132 0xd841ee892103fa 0x109449781bb10c2)) (q (w 0x20c49680590e4a 0x7ec1d788ad11aa 0x218205ac0010062 0x32404c80ef8196) (w 0xc4041892d1722 0x26601885e503fa 0x3e6487820b10c1 0x340778041020d)))) (q (q (q (w 0x24b4000856b062a 0xc5400684150106 0x106018856b1882 0xd840a28085032d) (w 0x15c0db8163057e 0x2aa41e880b1056a 0x27e423e8453125e 0x20ec3d989bd0e92)) (q (w 0x17c37388351082 0x9c26985310a96 0x1a54202800310fa 0x20c4968059060a) (w 0x1dd449088d50d9e 0x7ec1d788ad0132 0xcb40ec856b1882 0x246c01880010082))) (q (q (w 0x2646208041065a 0x32407740418062 0x20c49680310082 0x128c2b78486810b) (w 0x97c2388a610b36 0x87408e806904ba 0xc1d2807505e2 0x25340c283fe80d3)) (q (w 0x24bc04280690aa2 0xc94430836107ba 0x3445c880c90646 0x26449083010082) (w 0x7ec1d788ad016a 0x2354041892d00b2 0xffa020c0310002 0x20c49685d10d6a))))))) (q (q (q (q (q (q (w 0x2e44000810510c2 0x32c02088c10062 0x4144308083125a 0x16600080411182) (w 0x218404185111259 0x402088c1020a 0x5643ba808e80d3 0x310455488ad1242)) (q (w 0x24b411b852f009e 0x68c0eb80590106 0x235400080411182 0x13e018806911ea) (w 0x2d0c4a5831b010d 0x89c18481c711ea 0x2304041892d009e 0xc3c02c80010082))) (q (q (w 0x32020c0411182 0xc543458031082a 0x142c47a404f8626 0x20c496804f00b3) (w 0x52c020404f8082 0x260c211822480d3 0x11f447a834b0c26 0x7f449087750a16)) (q (w 0x2184064832d03b2 0x29e441d89f900d2 0x7ec1d788ad0e32 0xc43e8083125a) (w 0x104018800111aa 0xa9c4564031809e 0x20c069892c8083 0x13e154890303fa)))) (q (q (q (w 0x17ec2eb844511e9 0xf1c31b81090be6 0x230404b892f1746 0x13c5c8889300da) (w 0x21f4154839f1206 0x24b434880310006 0x291a027c1fd0106 0x13c034c8e50746)) (q (w 0x1a2027c0310622 0x21f4188804f0312 0x2392027c0310006 0x1c6c38c8aa90b56) (w 0xc4027870b00d3 0x1e52027c083125a 0x13c1b388e503fa 0x13e0188083125a))) (q (q (w 0x1b64a589bf00cd 0xd9c47283a30f2a 0x216041892d0062 0xe8c041806d1259) (w 0x1b601887950062 0x1ef437484891515 0x1443ba81e70b86 0x11c1d488ad032a)) (q (w 0x2f544138939106e 0xaa40c4871b073e 0xc43e806d11ca 0x24b431086910062) (w 0x13c49085a70106 0x2dec0184047810a 0x7e430c815e809f 0x318c064800d1206))))) (q (q (q (q (w 0x22b43ba844902fa 0xc431b8311009e 0x11c4308083125a 0x17cc0fc8620809f) (w 0x1c6c32f8bd480a3 0x243c35681cd11ca 0x324481854509de 0x11c430800310fa)) (q (w 0x13c09d892f0db2 0xc4041892d0d22 0x7ac028832d00db 0xc41888083125a) (w 0x20dc39b87bc80a3 0x65441381e703be 0x24b4348871b17aa 0x21f41d0804f0106))) (q (q (w 0x24d407e404f8006 0x13c47283a314a6 0x248431087f1125e 0x20c496809d0892) (w 0xc4188804710c2 0x13e001887d0742 0xc440238c6310c1 0x15c42ce40858062)) (q (w 0xbf44ac82870952 0xae412c821f0c9a 0x263c61e81a1125e 0x240c2f98501011a) (w 0x239405080c900da 0xc043ca85b502fa 0x252c042800d00a2 0x21f414483a1009e)))) (q (q (q (w 0x20c49680310006 0xc4621804710c2 0xfcc3578792809f 0x11c430803106e6) (w 0xa4404890280a3 0xd6c4608051125e 0x22f463183a311ca 0x21840188311009e)) (q (w 0x11e041892d008e 0x9ac0b582f90f0d 0xe8c45e404f8746 0xd6c5d140518062) (w 0x4543ba88c102fe 0x5f462088090316 0x240c5bd80c9115a 0x20c49680310052))) (q (q (w 0x1b6001887d073e 0x134402d854b00bd 0x32462084d31466 0x1c84090405b8622) (w 0x76446084dd037a 0xfc1b989210eea 0x1d3c346800d1682 0x1b641cf8083125a)) (q (w 0x24bc355805b1206 0x11c02888e500da 0xc44631800310fa 0x2160188b7b115a) (w 0x28c19281db0019 0x1342af81a1154a 0x1a1c0af80470c26 0x24b445e8c63010a)))))) (q (q (q (q (q (w 0x16c48183110106 0x2394036892f0d56 0x136018804700a2 0x240a028c0830815) (w 0xc4423280511466 0x335c02640518062 0x20c496804701fe 0xc22028c05111ea)) (q (w 0x1404026405b87e6 0x1444818083125a 0x1c6c02788e4809b 0x20c496804d0e16) (w 0x1a4496404d8062 0x13e38580310106 0x1ec2028c345012d 0x26f447a890f0f22))) (q (q (w 0x21ac3df851109fa 0xccc028892f078e 0xd9c02780470062 0x20c496800310fa) (w 0x13443082a91206 0x1b243ba828280a3 0xdf449788ad008a 0x16c5bd81fb0772)) (q (w 0xc4402888c10612 0xd9c0c4839f1206 0xc43e84050552 0x13443080470062) (w 0xe041892d009e 0xc472812b0061 0x24b4026886100ce 0x2d6c0c240038106)))) (q (q (q (w 0x1c94355857108ba 0x37c14886e28063 0xe41b4828f04a2 0x11e1d78240808b) (w 0xc444c3404f915a 0xe4c12187d680a3 0xeec182823d067e 0x16e34a835f0112)) (q (w 0x1c6c02d805111a9 0x7640608a6311ca 0x70a028c003112e 0x1dd40f285c1015a) (w 0x151400188971242 0xf14107406992c2 0x1b601989df0682 0x19bc3658069019a))) (q (q (w 0x2bc37286e9064e 0x1e944b188370166 0x2f54412882f104e 0xc44b835f0666) (w 0x24bc1cf85450d2a 0x17f406689fc80d3 0x1ab436c82cb00d2 0x1c6c014892f0ae2)) (q (w 0x21f41998003112e 0x235411f88d500a2 0x2544438406983b2 0x2cf455440839676) (w 0x22b41d780830e16 0x225c49089fd03c6 0xa2c01840858006 0x23e1af8aa90d72))))) (q (q (q (q (w 0x23a04bc0310c51 0x21404b80350e16 0x23d40018897036a 0xccc277890f0a0a) (w 0x239438d805a810b 0x14443e8069010a 0x141447a8003112e 0x5d2028c4ef121e)) (q (w 0x1f2c20388e500ee 0x16e001830f0102 0x3a446a80350f15 0x1a6001889707ee) (w 0xd41fe82d502dd 0x216202836d0112 0x117429088031065 0x23543288ab48113))) (q (q (w 0xc44b80350066 0x231423a859c811f 0x121c13684a70342 0x1a0c25e87090692) (w 0x11743c584e101d2 0x23e3568571011e 0x155430581cf090d 0x22429083390756)) (q (w 0x12a42ce88c50db2 0xe2437c83f50342 0x1a404288d5140a 0x23c2b88003112e) (w 0x230438d8029125e 0x23d4277890f00b6 0x218448185010a0a 0x2b1419b406980ce)))) (q (q (q (w 0x25c44ef877701aa 0x17f45fb88250f4a 0x15c404783b900d2 0xd7c38d8029125e) (w 0x230434a8003112e 0x23d4277890f00b6 0x218448185010a0a 0xa2c46a402980ce)) (q (w 0x225c39286ad0a52 0x5e408940698006 0x93c16d802b084e 0x1e943bf83a30496) (w 0xd54412882f11aa 0x1944034892f0f8a 0xd7c2fe82150066 0xae0da8003112e))) (q (q (w 0x158438280890b39 0xf8437988c50952 0x6d41dc83df0f0e 0x176c44a824a80d3) (w 0xf6421582db0b22 0x6d41d18069084e 0x20944de845d0d62 0x316a042c82f0efe)) (q (w 0x20c007887d01aa 0xd7c3e288250f4a 0xe0a007c003112e 0x109c65086db0c62) (w 0xc441d18069010a 0x20944de800f11aa 0x24844fe86c90f8a 0xc404b892f1552)))))))) (q (q (q (q (q (q (q (w 0xa447281b50056 0x23041af869500a2 0x13bc47a890f00b6 0x19c43085010a0a) (w 0x3e4818003112e 0xc5c49086151661 0x1a9443e85450742 0x1b1436088ad0676)) (q (w 0x1b240018897008e 0x1c9c4ea890f125e 0x2182014c92d04de 0x243c481802909e2) (w 0x24b4137872713aa 0x3c49682a3001e 0x26a43ba883e8053 0x304687833111aa))) (q (q (w 0x132c4f9889706ae 0xae0018241115a 0x1d0441f84b50ee9 0x343c59488d50996) (w 0x2184014853b026a 0x3c49689030552 0xc44b88c106ae 0x1dd41b881648063)) (q (w 0xea445684cb055a 0x21f40c681b911aa 0x24b448180290062 0x225c4608357001e) (w 0x9446a40318006 0xc4015887d0372 0xc44b88c106ae 0xaa443086a30052)))) (q (q (q (w 0x96007892d1206 0xac424083b90059 0x343ba818d0996 0x3144d4887d115a) (w 0x2b7c585824113e6 0x21841bd8003160a 0x13ac487402b8552 0xa241db85e7005b)) (q (w 0xc647282a910c2 0x243c03d83fb0101 0x2ac21c84eb00c2 0x1d245d58b0d0b86) (w 0x17e414b85a71082 0x4c27f88f50f06 0x20ec4fc8003112e 0x21fa028c53b14f2))) (q (q (w 0x314432800d037e 0x18fc016846b0156 0x48c14b80510c72 0x4c4fc87830bf2) (w 0x210441d88f50e92 0xea446a8a7909fe 0x225c4908031115a 0xdec187853b0006)) (q (w 0x1c7401582a910c2 0x21f40c6892d0d46 0xfbc11d401391ca 0x2184009837111ea) (w 0x239438e80250552 0x3c49680290d46 0x1be41a840139206 0x38c22f851b0632))))) (q (q (q (q (w 0xdc44d483ef0b9e 0xb618786a30006 0x13fc236878311e9 0x2354367802d1242) (w 0x3046878b291686 0x940158013026a 0x2394154871d10c2 0xa44818003112e)) (q (w 0x2ef4007892d0d46 0x183a009c00f125a 0x1dd447a86e10b62 0x14ec001889709fe) (w 0x96490870f0d92 0x20ec4fc8ad50f05 0x13fc3ba88f50dc2 0x1b2429d8003112e))) (q (q (w 0x243a015c9210e1e 0x11c43084f713d6 0x2bfa015c02b115a 0xac01288ad008e) (w 0x2d240b24025925a 0x9bc01284eb121e 0x240c0148013125e 0x22b2009c00f125a)) (q (w 0x8044564025875e 0xb614483b68057 0xa12018c6491159 0xa2410440478512) (w 0x16e32388ac80a3 0x22b2030c2890c99 0x20c4456406784fa 0x1ee144814680d3)))) (q (q (q (w 0x22b2041ca551159 0x49445640858efa 0x23e14482fa8113 0x22b204bcaaf1159) (w 0x100445640998812 0x28e52288ac8143 0x22b2055c8291159 0x172c45640ad86de)) (q (w 0x2c629b88ac815f 0x25aa059c2890981 0x2b3445640b58512 0x31657988ac8183) (w 0x22b2005c00b1159 0x10dc45640cd8f12 0x35658088ac81a7 0x22b206fc8051159))) (q (q (w 0x81445640e98b06 0x3fe14d88ac81fb 0x22b2035c06b1159 0x2d401f40dd81ba) (w 0x126424e84ce8227 0x4860378c0c823b 0x48e35b872704dd 0x14092cc230d81)) (q (w 0xac006412b8d6e 0x48c09f4139862a 0x4c22386c0827f 0x4fc01280c100d6) (w 0x4a035c2a30246 0xac5654123898a 0x33636c80cc827f 0x9c5658b911949)))))) (q (q (q (q (q (w 0xac594832e828b 0x9c3458acb1722 0x52e064832c828f 0x3361898b130199) (w 0x2660a3809910f9 0x51e60c81b91181 0x2b422581551339 0x2af2056c7c90c12)) (q (w 0x51c42981b904ae 0xc4c037814b028f 0x2b20aac09900d6 0x51c04c40ad9682) (w 0x4fc40c409980d6 0x3244e18a6d0296 0x308c0aa81450132 0x9a04cc6b7000a))) (q (q (w 0x55404c81458d16 0x34c066810c8133 0x26604c88d51626 0x1ac04c80a50255) (w 0x2b613c80ac8133 0xd3c00486f513a9 0x56c006822b0bee 0x52c5a180d1017a)) (q (w 0xc3c35b80051846 0x2b2c192891a8013 0x24015806f021a 0x2641878783015a) (w 0x2635b80051846 0x218204cc68709a1 0x2c4c46a80ad8266 0x1ac0608aeb071a)))) (q (q (q (w 0x33635b80051846 0x2b646a82cf0159 0x324067870b0199 0x29404c8b9103a6) (w 0x26ac22040cd80d6 0x11843028577055e 0x1182086c68709ce 0x28bc37d8b8108d2)) (q (w 0x3345ce810d0842 0x26405e80c91722 0x14611806b014a 0x308c36080090d6e) (w 0x267204cc6b7000a 0x4fc19740cd8dae 0x304006410d815e 0x2b2a060c0bd01a2))) (q (q (w 0x1a0c58980d30016 0x1c2c056806a8017 0x1b5423f40ad8256 0x29b45ce868d1556) (w 0x1a32099c0cd096e 0x2b209fc6d90016 0x4ac05280090266 0x264066813f00d6)) (q (w 0x2b635b80051846 0x28bc267844b0c3d 0x150443e406380c6 0xac0378aca8267) (w 0x1ac60f8860828f 0x1a3436a806282ab 0x240568155096e 0x4ac0528099019a))))) (q (q (q (q (w 0x1ac35b80051846 0x18e5938a508013 0x4fc20280010011 0x308c0318099019a) (w 0x135a000c6b7000a 0x3240a589930242 0x1ac09580a50002 0x1ac0528b888003)) (q (w 0xc4c18a800d01a2 0x1461186c10002 0xac60140018d6e 0x40a1400981a2) (w 0x9407f400191ca 0x43426a40018002 0x400940638f5e 0x2c4c01288c68003))) (q (q (w 0x3544d7832a80d7 0x29600188968133 0xc3b883d305d9 0x3365de892e815b) (w 0x52206ac3970001 0x1bb43bb412b8326 0x25d43ff89650f4a 0xe74671413f8742)) (q (w 0x2f405141438e36 0x6c417f4149862a 0x19041d0869882ab 0xf4028415983c6) (w 0x1db420f84250562 0x41878b051686 0xf635286c1020a 0x265a082c39d0e0d)))) (q (q (q (w 0xf144e9415b85c2 0x58e25b872e82bf 0x2262005c4b90015 0x1d40244165873a) (w 0x1d650e8b428093 0x279207fcb2101fd 0x1c9c4ea416b8732 0x5d60d7887c82df)) (q (w 0x4aa0bcc0c10655 0x1c640a182df05c6 0xd94036412b86ca 0x154c43e406d8d2a) (w 0x616061887c82fb 0x62e298854109ae 0xb340a782e7014d 0x14c03980910116))) (q (q (w 0x7c33e86c308de 0x2f3408a84d10e96 0x62c09980c3034e 0x24c256408b8a62) (w 0x19f408e847308ee 0xdc417a81990c2a 0x192a061c4f311ea 0x12d423180c3088a)) (q (w 0xc72061c90f1242 0x3446a857d0dba 0x2e0425f83d1033e 0x1a5c00884611182) (w 0x248425a8b490e6a 0x1adc07b892f072a 0x13406184b70d4e 0xdfc0a540118b02))))))) (q (q (q (q (q (q (w 0x43c01e868b059a 0x32432c8425022a 0x1b0c30f87830fca 0x16fc2c0804d0d52) (w 0x30e1d187e4807b 0x43e46083d111aa 0xf62c0892f007a 0x235406a83170001)) (q (w 0xe5401e87830186 0x1340458011014a 0x24bc36486b701ee 0xe52008c9030b02) (w 0x240c4ee88e5021e 0x1adc00280f70022 0x27740874011925e 0x240c4728c75072a))) (q (q (w 0x4435b800501ee 0x21f2008c123125e 0x2ef4008403d8352 0x11144288154809b) (w 0x30e25b8c588117 0x35618780490ed9 0x5b2067c0cf10f9 0x43e1a78351045a)) (q (w 0x19208ec41b0b35 0x15443b9406587a2 0x52e2a7887c8267 0x14c42a9818f0fd5) (w 0x51c269414f800a 0x39408841218242 0x16e02d80fc81cb 0x283a088c4c310f9)))) (q (q (q (w 0x3820a3c5b503e6 0x27c08c82990472 0xd741228247023e 0x1ce41a38057180a) (w 0x7c43d687b90ef6 0xc141e886c90d36 0x27e0ab887c80af 0x46625c854b09a1)) (q (w 0x47e2688b890219 0x24ba086c68b0219 0x19c0d941558ae2 0x21042c48bd480cf) (w 0xb8c50c4157905e 0x2e7a0b6c6910bfa 0x2e443e8418b8cfa 0x64e38a8004831f))) (q (q (w 0x24b20cbc3650149 0xc0a941998002 0x46151801082a7 0x16a005c3110015) (w 0x2b2c614405b8b66 0x176068805c833f 0x19a068cb410555 0x64c1c740678db6)) (q (w 0x68e0c98b348343 0x15920d4c36509bd 0x1a3c09d41af8d22 0x6c636486f08277) (w 0x43a0d9c6030149 0x16ec119410f8d66 0x6e61cf83e6836f 0x119a0b6c36502d9))))) (q (q (q (q (w 0x1ab449741bb86be 0x6fe36a892e837b 0x24ba0e1c6d7125d 0xfcc49741c78d56) (w 0x73e37e892e839b 0x24ba0e9c3e9125d 0xfe449741d784da 0x7761f5892e83b7)) (q (w 0x24ba0efc3ed125d 0x197449741e587ea 0x7ae32d892e83cf 0x24ba0f8c725125d) (w 0x19e449741f78aea 0x806381892e83f7 0x24ba101c6ff125d 0x1bac2bf42058e12))) (q (q (w 0x83637586628413 0x1caa108c6eb0af9 0x1bac39442178dd6 0x4a6094887c843b) (w 0x21f210fc55710f9 0x69c43e40b98172 0x6960d2887c834f 0x21f20d5c1ab10f9)) (q (w 0x66c43e40bf817e 0x6b60d6887c8337 0x21f20cec19d10f9 0x53443e415182a2) (w 0x4c609a8130829b 0x156a097c135025d 0x4d40164221826a 0x80c0fa8200805b)))) (q (q (q (w 0x10c05f8114826b 0x2fe0bd82108087 0x5ee07881cd0409 0x11dc239804b0959) (w 0x6140be84d68097 0x80e0c28a6c83eb 0x8160de81551341 0x2fe0b180bf0bfd)) (q (w 0x58e0e581d30401 0x1e2108cb411089 0x21620eec1df03ba 0x2652111c5490a0a) (w 0x1aea112c155037a 0x1c6c1ce82278cbe 0x8ce09481508457 0x33c594817d023d))) (q (q (w 0x33c0be8a6c8473 0x3cc29080be8477 0x13d43cc888e81e7 0x248211eca031696) (w 0x8fe36780a50792 0xc4c15481451205 0x23041a6892c828b 0x113c269424191aa)) (q (w 0x2e4418a800d0487 0xaa4481868b0626 0x8fe18888d5047e 0x11c03d82d1142d) (w 0xc4c18886850cfe 0x26c001808e808f 0x1e42698023003e 0x1a2c2c5858f03ee)))))) (q (q (q (q (q (w 0x240c18a800d1722 0x1411f84050552 0x29200fc313028a 0x230a011c18912de) (w 0x8041dc80230d82 0x18d40f581e7003e 0x19fc1818689008e 0x5f4059830f0d0a)) (q (w 0x240c2a8854b090e 0x1411f84050552 0x24b200fc311028a 0x11e00280238206) (w 0x11c00f82430fa5 0x240c5c8868b047e 0xc4c18a800d0552 0x1054065401f8332))) (q (q (w 0xc54189800d003e 0x7e34582a91206 0x1f545b387650c65 0x6fc10040478f9e) (w 0x89422e80ca80f7 0xac2047c68f0d22 0x45402888c503b6 0x76c087409b8086)) (q (w 0x1c2059c1a500f2 0x3140cd81ab0106 0x85406c833c80e3 0x24466840c587ae) (w 0x43e189805081b3 0x10c421581df0105 0x3ae07582048107 0x3a08ac0111259)))) (q (q (q (w 0x240a0a2c115098a 0x149a0a2c1450472 0xb8c16088071082 0x4520cdc39d03c6) (w 0x66c05241a5801e 0x239438d81450366 0x51607b8921022a 0x7c0d5cb2902f1)) (q (w 0x15e448188610367 0xa20edc14511ca 0xee468541df898a 0x7243e088d50706) (w 0x343cd86c70d9e 0x2d4010829913e2 0x78c04f832f00aa 0xe74490864105c6))) (q (q (w 0x40c3604055803e 0x1b3c23681c7125a 0x1e6c56e8382816b 0x106403c87c103ca) (w 0x1540bf819d035a 0x2d446a8b8301e2 0x248432082e303c6 0x7c067817d073a)) (q (w 0x1c2c092825480ab 0x77c481886100aa 0x1560a288e503b6 0x1e340a1810104a5) (w 0x1c6c0cd81050f82 0x2394171860303c6 0x29449081db00aa 0x2d60cb88e480ab))))) (q (q (q (q (w 0x1541b1811510c1 0x29402a80b511ca 0x2d61cc88c680ab 0x240c15481a510c1) (w 0x12bc54e410191ca 0x18fc11341458cce 0x49c120417f8a8e 0xccc5958827020a)) (q (w 0x66e38d86030d6e 0x1a4c082882717a9 0x2d0c071890f061a 0x23040e5817101d6) (w 0x180c38d80c90336 0x23944908115032e 0x2c4c0bc40eb8202 0xaf40af41158622))) (q (q (w 0xa5431d8539081e 0x24e40ac87c315a2 0x1e343c784350f36 0x23d401c8a8f09f6) (w 0xe7c35e87710be6 0xb8c0f187e90312 0x1fa40e3892d0c82 0x6640f182e30c82)) (q (w 0x2394075892110c2 0x8e011823500aa 0xe661a81030249 0x40e30186b70481) (w 0x274a047c08f121d 0xefc31c8837178e 0x5fc0848955104e 0x1b3c38d839f17aa)))) (q (q (q (w 0x23e349808e82b3 0x171a08ac1150481 0x154426a81d90866 0x121c5c880b10b4a) (w 0x25c006812d0d1a 0x34c00580690112 0x56446a80f11626 0xb8417483b91272)) (q (w 0x2f5450c8109104e 0x7c38d8603073e 0x23c0e581890d3a 0x21840c4869d022a) (w 0x248401186b70c06 0x404075803900aa 0x238a005c0a511ca 0xe613880239652))) (q (q (w 0x1342005c0030015 0x49202ac17d019e 0x1a6496800b03e2 0x3240df82311071) (w 0x12410580f48113 0x1260da863d00e6 0x152c01981eb090d 0x7ec2cf86510aa2)) (q (w 0x7c40da8082811f 0x20e0058861004a 0xccc00781130091 0x2184034800b03ba) (w 0x55407a40498106 0x23c089863d03ee 0x2c0da833303e2 0x1244308069001e))))))))) (q (q (q (q (q (q (q (q (w 0x2302024c0a50106 0x20e024800b03a6 0x24400780c9020d 0xd4416480e700f2) (w 0x72c217830f03aa 0x1a40f880831182 0x218400581b50092 0x1e63ad80ca8093)) (q (w 0x1e4041c15507fd 0x1e600581dd03e2 0x19440eb80331181 0x2304047800e8123) (w 0x20c0fd809110d2 0x1e600581f100f2 0x20e03480830091 0x32c48185510239))) (q (q (w 0x6fc0e184870a12 0x1e404181f102c6 0x29402480690016 0x1adc0a9400b8006) (w 0x169c3c285c48093 0x2040bb40699242 0x3c40e6817b0716 0x1f9203cc30f0396)) (q (w 0x1c7432081b91706 0x20fc460408185c6 0xb8c320808111aa 0x144a040c71d0332) (w 0xe740828827028a 0x2482041c6030c82 0x2ca4529408f8206 0x24409c80228123)))) (q (q (q (w 0x23a011cb2901d2 0x24840408083024e 0x2004064800b0e3a 0x20643088e50026) (w 0xe2c2f4852b025d 0xa54126826900f2 0x210441d877b13f2 0x2e0c1a7854102ca)) (q (w 0x72c38e80f1039a 0x1e632082e3061e 0x2cc2b181cb0135 0x235401686cf08da) (w 0x24840cc811300f2 0x2c1403b800b0e3a 0xc3c23588e51a32 0x4c0648b4303b2))) (q (q (w 0x33f41a840798102 0x55c4b186690772 0xc3c594802b00de 0xae0648b43160a) (w 0x142c059809b11d9 0x19040ca81b909ea 0x65c301802b05c6 0x2d0c23581d900f2)) (q (w 0x1c7449080770192 0x72c00988e50016 0xae4308081061e 0x1be1258a0b0821) (w 0x10fa015c02b0149 0xa642a187cd0032 0x14fc3cd8939060e 0x13b433689c50f82))))) (q (q (q (q (w 0x78c320839d0452 0x24840cc83c905c6 0x1c741b181910552 0x2394005850f0016) (w 0x6600188970056 0x3c5298043021d 0x2cb4132892d0662 0xae00c804d034e)) (q (w 0x64021c04d1259 0x15045d48ad480ef 0x1e632083a10e32 0x24840158077014a) (w 0x238a03bc0030016 0x33400c4081965a 0x23b45b588b48107 0x140427a835f11d6))) (q (q (w 0x1184320871908a2 0x20c496850b03c6 0x24840058077014a 0x20e092892c80ef) (w 0x20c047c7231259 0x1dc07d80838032 0x1c8c36040778016 0x1dc0e38019125a)) (q (w 0x2304413886e8123 0x3541d081d1028a 0x1dc00c802b0192 0x19040528603046e) (w 0x3c00587191242 0x24400580fb0122 0xae005809100b2 0x27c0a68525014d)))) (q (q (q (w 0x14400e80210216 0xcac3f383310626 0x7659681a704ca 0x4d2010cb2100e1) (w 0xde444640518a3e 0xe601280390102 0xe601c80ff10b5 0x6402cc04f10c1)) (q (w 0x87c24340198056 0x87c22680628057 0x143c0414063819e 0x222a005c00b0032) (w 0x10c4724019847a 0x1f82021c00b000a 0x1cfc37082c30a7e 0x194c17281691076))) (q (q (w 0x1ffc40389f90caa 0x190456a89750fd2 0x78c005870f0d92 0x192038c35d1242) (w 0x1c4487883501e6 0x704342868b06ba 0x86c19588c103de 0x1c3c00980cf160a)) (q (w 0x21844908b2d0c82 0x1447280a50086 0x1e0c16b40658016 0x1b241d08541062e) (w 0x218449680a500ca 0x10e00589210086 0x21c2032c19700f9 0xe7444840718c06)))))) (q (q (q (q (q (w 0x1de0058921032e 0x21b447a80d51181 0x741d080790a16 0x190400780a50e26) (w 0x239400586c91242 0x10c024800300ee 0x1a2021c04301f6 0x2b42f98055027e)) (q (w 0x19f435280db06ba 0x243c11a87b50d8a 0x5bc39386c110c2 0x14472892d0022) (w 0xc00586c90c82 0x2940f180430052 0xffc43040059242 0x74034c23b00ab))) (q (q (w 0xc024807711ca 0xe0218029000a 0x169c1b480d510c1 0x21b44b288911182) (w 0x248432080030742 0x10c01480a50d92 0x1dc472800b0e1a 0x3e2001c0050092)) (q (w 0xc47a84f90a22 0x14024807711ca 0x664001c0430052 0x7632881b0800b) (w 0x10e11c839f0169 0x12605b80e31025 0x214a03bc0030471 0x37a03cc36906be)))) (q (q (q (w 0x30203ec0250182 0x72040c003004a 0xc04280670772 0x7646a800b0d1e) (w 0x7418a8c390941 0x18dc219800d02d6 0x134c298855100be 0x2bc08f81190ace)) (q (w 0x24e441b8081021a 0x1f144128827137a 0x94004807d00f2 0x180c386807701de) (w 0x294001800b1242 0x4841984009800a 0x2401280c913e6 0x7647280098006))) (q (q (w 0x2f1c36981a3176d 0xe7c4358bff02fe 0x209c41b8603003a 0x120c5a5882f12c6) (w 0x21843478921046e 0x294004800b0e1a 0x2e24090832c80bf 0x19e00180c91326)) (q (w 0x1a3c2898951029d 0x17c033801d00ef 0x2c05289210c06 0x17c00181aa80bf) (w 0x8c00e8861003e 0x240ff800300be 0x12004c0290016 0x7e262801d801e))))) (q (q (q (q (w 0x8a02fc4f50011 0x1fe2033c01d0006 0x24005814b017e 0x2bc013801f10b6) (w 0x216c42e84b7019e 0x2c8400f805f00ce 0x872013c0050006 0x2c01080050d6e)) (q (w 0x2c8404c40218012 0x19e00e81850006 0x27422d8017008d 0x340d781bb049e) (w 0x6040578ad703b2 0x1e944b8877f01a6 0x209441788550176 0x1e40388215006a))) (q (q (w 0x1a5c0018b21003e 0x13d449085f50e1e 0x24013801d000a 0xe4005806710a6) (w 0xc0108003003e 0x760a58486802f 0x5c010c50f0011 0xc0d94005800a)) (q (w 0x218200bc01f1206 0xc47280170046 0x16002801f1206 0x13a00bc02110c1) (w 0x2362010c0170006 0xcb428583130c9e 0xc4448271007e 0x262011c0c90012)))) (q (q (q (w 0x24001886700d6 0x324005868f000a 0x12dc01186031a26 0x248401084f511ba) (w 0x8e00b80090d6e 0x24064830f07e1 0x240c00b80230042 0x1940044017803e)) (q (w 0x50200fc00b000a 0x149450187df1266 0x26bc24b82210a42 0x3240f4841509a6) (w 0x218441d89b50d6e 0x12dc28588b50a1e 0x184402f801f1172 0x140048921073e))) (q (q (w 0x6200fc00b011a 0x7c04a81971696 0x142c41d89b500be 0x143c1cf88610c22) (w 0x1a3c4908005011a 0x5c004800b0e26 0x16fc001c0030332 0xcbc57b868c800b)) (q (w 0x72004c31101e2 0x3402d8c8900c6 0x33c05181490566 0x24001400b8006) (w 0xc24580ca8013 0x182c0a38778802f 0x5e00b892c8033 0xc13c80cf09b5))))))) (q (q (q (q (q (q (w 0x327412088e4803b 0x6600c8002803f 0xc0c08129134d 0x8442188548043) (w 0x5d41598151022e 0x131459680cf02fa 0xa010c0030d92 0x15c4644023913a)) (q (w 0x20ec4da850b0d76 0x294308835f1082 0x8c1c68b2d0746 0x1a3c387832909ea) (w 0x218449688c10006 0x23d2013c01700b2 0x343ef892d010e 0x22741d18321014e))) (q (q (w 0x464409820703e6 0xca40648027092a 0x9e001801710c2 0xe60018b2d1139) (w 0xd7c64e886711a9 0x1a5401183a3014a 0xe446080030652 0xc84346403f925a)) (q (w 0x81c0f9889d1596 0x218401f84950112 0x5c5a08027038e 0x112407640278006) (w 0x1aec13a88e4808f 0x9244304057993a 0x11a02cc003002e 0x2d04306876f03fa)))) (q (q (q (w 0x3452023c0030192 0x7fc27a888f0032 0x1aec00c8c9c80bf 0xf1c1ce836b121e) (w 0x344c472870d0d1e 0x7fc02384f500be 0x142c3cf88b48033 0xc0ff80c90032)) (q (w 0x124403982088033 0x7d40f485a30b3e 0x32408c817d007a 0x2946898056807b) (w 0x122c0ff870d0d1e 0xf446080030742 0x16400c848b042e 0xc00b802710c2))) (q (q (w 0x37400f80a48033 0x218406481990156 0x7e0018017004e 0xf600180c90f3d) (w 0x1e8c2a38643044d 0x1c6c12080091706 0x258c41b82df073a 0x1c6c595882f104e)) (q (w 0x2946898c9d11ca 0xc0e38b410d2a 0x24b401e80c91182 0x9c4308019003e) (w 0x18540014009802e 0x6630c8002802f 0xa00fc4450005 0x175c001402783fa))))) (q (q (q (q (w 0x11e2e68002807b 0xa018c0310005 0x81c001405783e6 0x17e2e9800280b3) (w 0xa031c5d50005 0x2ac0014065892a 0x1ae225800280cf 0xa038c7350005)) (q (w 0x1c5c001407d9352 0x20e0fc80028103 0xa042c0c70005 0x1f8c001401b8036) (w 0x17602e8002810f 0xa046cc910005 0x182c00140918e86 0x25e4e18002812b))) (q (q (w 0xa04ccb410005 0x122c001409b8cae 0x16002884a813b 0xa04fc0a90005) (w 0x86400140a390a2 0x2a61b88002814f 0xa055c1ed0005 0x8bc00140ad81a2)) (q (w 0x2860508002815f 0xa058c0fd0005 0x22c00140b384f2 0x2d619480028117) (w 0xa05bc0c30005 0x12d4001407580ea 0x2fe15980028177 0xa060c1470005)))) (q (q (q (w 0x16c00140c38306 0x31e099800280b7 0xa066c2110005 0x27407740039632) (w 0x8b4317820c813b 0x1acc04c85ef0bd6 0x27604e892c81a3 0x35600680e3058d)) (q (w 0x35206dc09b0a5a 0x2b2c06680db0262 0x2d0c1d1807300ae 0x32404d8a530eda) (w 0x24088830f013a 0x63c315806080e7 0x2b40598acb019a 0x29c04880950182))) (q (q (w 0xcc425d807c80c3 0x25607781fe8123 0x11c269409d80c2 0x15c56580cd01a2) (w 0x26c2358b4308be 0xc3c030809d0192 0x121c0188062808f 0x184065409d80d6)) (q (w 0x13540df806a80c3 0x18443040a7819a 0x12e44224061925a 0xaa04cc0990386) (w 0x29c07881bf005a 0x2cc02b8acb019a 0x32404d8a531686 0xc3c023809900c2)))))) (q (q (q (q (q (w 0x2605d800900e6 0x18c2f986370275 0x12ac42c402b80be 0x2cc5a1402d8196) (w 0x2400940478192 0x17e05c82328013 0x2d0c0b880e300f9 0x16c018848680c3)) (q (w 0x1a1c25c8acb0162 0x2cb4040403189aa 0x16e0918903019e 0x18e0be80cf0119) (w 0x27a039c7270d89 0x3ec4964081804e 0x20434484e8811b 0x4a013c0270156))) (q (q (w 0x2360468099816a 0x1d5c18f81e115a1 0x1d7c3b187650e66 0xddc15f811b01c2) (w 0x12cc3bd8c1d005e 0x1e943d989bd038a 0x2a8c1e888351082 0x1a7c36785410e1e)) (q (w 0xbe0048305042a 0x12c0b98a9514dd 0x4c00d801f002e 0x13404680170936) (w 0x77403d401b811a 0x5540de875b090e 0x12dc06380a303e2 0x22c1d0802a8097)))) (q (q (q (w 0x21845c8807d06d2 0x29405e801f125a 0x12c20a80bd0006 0x6c02d84b7016e) (w 0xc02a892c8007 0x1ca001c0990026 0xe00d8003002e 0x5e004848500a1)) (q (w 0x6e065822310b5 0xf5c172803704a1 0x6a015c009042a 0x24230880f044a) (w 0xde00188f48037 0x24b4596800b001d 0x142c01b40018002 0xdc28688608017))) (q (q (w 0x1f2028c0390097 0x313c032807101ca 0x244400184c50192 0x154017890480ab) (w 0x8dc06188d509e6 0x13c1d0850b01ee 0x14402588c1009a 0x1352017c037014a)) (q (w 0x2fc048832f181a 0xc440be80cf00be 0x2fec1c38166806f 0x2322015c02b0eee) (w 0x3c0108037008a 0x230410a8001006a 0x1b240018b2d02ea 0x20943d985fd005e))))) (q (q (q (q (w 0x209c41b882f0efe 0x1c34052807917ee 0x20c5c840018012 0x19c0098587000e) (w 0x2401286b70006 0x1c3401a823711aa 0x1cfa003c009014a 0x35c39d82e5018a)) (q (w 0x2410a869710b2 0xc7c3ed813d0056 0x21b43f58bc7091a 0x195432980070742) (w 0x17f401786c90066 0x1dfc41287a50006 0x2fdc4138837105e 0x438680a500f2))) (q (q (w 0xa92000c8c10012 0x4496800302de 0x15c0cf4001805e 0x1514481806500ba) (w 0x21b43f586370a62 0x13c41383a1106e 0x442a686c910e2 0x29400080390006)) (q (w 0x2304004870d005e 0xbc0008011125a 0x6c00187fc8003 0x4a003c0010006) (w 0x4600386b7007e 0x168426981cf010d 0x24c5658321085e 0x16401180d900a6)))) (q (q (q (w 0x194083811900ae 0x6d400180890192 0x29411b802903e2 0x1e0008011000e) (w 0x60038001011d 0xc49689d50549 0x24b2000c001000e 0x6000804d000e)) (q (w 0x12c026800b1259 0x24b400180ee800f 0xe003800108f6 0x12403a80571819) (w 0x1c00080c900ca 0x600380030052 0x740074003812a 0x2392003c00103fe))) (q (q (w 0x18c001400b8002 0x2941ce816d0322 0x7fc00582eb0326 0x40048861000e) (w 0x19c02089988007 0xf0446a800781a6 0xbbc08482db0c6e 0x1b241cf85fd1432)) (q (w 0x64c0ff8697014a 0xd9c0c480090002 0x7fc430800b05d6 0x292007c0010006) (w 0xe6c004801182da 0x3c00581930312 0x40ff88610006 0x2e445af809c8007)))))))) (q (q (q (q (q (w 0x7c051808b015e 0x6401e400f8166 0xe740084019803e 0x2c0c8801d0e3e) (w 0x145c1ed40218012 0x8e004866d0d9e 0x282010c02110c1 0x1a045c88031002e)) (q (w 0x2ac00c81370cf6 0x2cc001801f0102 0x5e35b802d0002 0x215431b82db000d) (w 0x17f443382271432 0x2a7c2a08017109e 0x840c6871f0d22 0x1e004850f0016))) (q (q (w 0x6340b68027109d 0x84003839b0e3e 0xb4004850f0016 0x5e03480078d6e) (w 0xc003800f0035 0x62438d8010800f 0x2c00b80070736 0x2a003c8610012)) (q (w 0x2182003c0070702 0x24b4003800b06ce 0xc61180a8800f 0x143400388f5001f) (w 0x894152401190c2 0xc003800f08c2 0x2c1c080090022 0x8aa003c0f70007)))) (q (q (q (w 0x2434886430a7e 0x116410188b8801f 0x76401d85311686 0x92c00a85e10dca) (w 0x56c10982c50046 0xc06489d31772 0x4ac3a680070012 0x6a4412897105a6)) (q (w 0x2f245f98bbf001e 0x258c0a18187073a 0x209c41b801d05c6 0x144c417877f0e32) (w 0x242fe83650d22 0x19c03688b0800f 0x33e45df86cb008e 0x219c3f583270dca))) (q (q (w 0x1c2a0818d073e 0x209c3d28963106e 0xd942898825105e 0x32405285fd0016) (w 0xc00487190d22 0x308c04b4007925a 0x400186b703fe 0x12003c007001f)) (q (w 0x6c409d87eb178e 0x20dc4de85fd0086 0x1a440038239104e 0x19c0528bf7104a) (w 0x2400180010192 0x32402380671a06 0x2c0c980a506ca 0x18dc0db40018006))))) (q (q (q (w 0x1ac030807d1162 0x20e400683c70276 0x5840c58993010a 0x46403b8ba1073a) (w 0x17f411b80070192 0x20bc4b181a105c6 0x241b2819317ee 0x29400580010006)) (q (w 0x17f400782408003 0x19c02380a50016 0x1600180090192 0xb7c128807f041d) (w 0x5743bf8033042a 0x2f5441789631742 0x1c6c17185fd0d22 0x1ba003c00906ca))) (q (q (w 0xc3c5a181cb03b2 0x20dc5f980071182 0x209c0b689630efe 0x1c6c5ea839d105e) (w 0xd942fe80c90d22 0x2400180a505c6 0x60058001000a 0x4c000800f1259)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h56 h58 h90 h92 h120 h122 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z907 90),Z1604,Z2661⟩,⟨⟨(R u7 Z340 7),Z3979,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1062,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨(R u44 Z564 44),Z4135,(R u44 Z564 44),(R u44 Z564 44)⟩,(R Z1234 u120 120),(R u44 Z2235 44),Z3259⟩,⟨Z761,Z1494,Z2435,Z3479⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,Z1641,(R Z2698 u120 120)⟩,⟨⟨(R u1 Z404 1),Z4005,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1117,(R u101 Z1941 101),(R u57 Z3015 57)⟩,⟨⟨(R Z620 u5 5),(R (R Z4154 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u90 Z1319 90),(R u101 Z2307 101),Z3296⟩,⟨Z791,(R u62 Z1520 62),(R Z2486 u108 108),Z3534⟩⟩,⟨⟨⟨Z181,Z3879,Z181,Z181⟩,Z977,Z1749,(R u62 Z2771 62)⟩,⟨⟨(R u90 Z478 90),(R (R Z4046 u56 56) u120 120),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z674,Z1364,(R u62 Z2345 62),Z3331⟩,⟨(R u1 Z823 1),Z1557,Z2560,Z3615⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3956 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z515 u3 3),Z4073,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1187,(R Z2217 u108 108),(R u62 (R Z3179 u58 58) 62)⟩,⟨(R u7 Z716 7),Z1404,Z2382,Z3425⟩,⟨Z876,Z1582,Z2619,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,Z1608,Z2675⟩,⟨⟨Z360,Z3984,Z360,Z360⟩,Z1076,(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨Z583,Z4140,Z583,Z583⟩,(R u57 Z1251 57),(R u44 Z2239 44),Z3263⟩,⟨Z770,Z1498,Z2459,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R Z1654 u92 92),(R u101 Z2729 101)⟩,⟨⟨Z436,Z4011,Z436,Z436⟩,Z1125,Z2055,(R u121 Z3029 121)⟩,⟨⟨Z631,Z4159,Z631,Z631⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),(R u101 Z2317 101),(R (R Z3311 u120 120) u126 126)⟩,⟨Z797,(R u90 Z1531 90),(R u57 Z2493 57),Z3575⟩⟩,⟨⟨⟨Z185,Z3883,Z185,Z185⟩,Z991,Z1754,Z2798⟩,⟨⟨(R u90 Z482 90),Z4053,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u71 Z1161 71),Z2150,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z691,Z1378,Z2351,Z3339⟩,⟨(R u65 Z843 65),Z1562,(R Z2566 u58 58),Z3620⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3961,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1023,Z1847,(R u57 Z2921 57)⟩,⟨⟨Z526,Z4078,Z526,Z526⟩,Z1199,(R Z2221 u108 108),(R u62 (R Z3184 u58 58) 62)⟩,⟨Z728,Z1414,Z2394,Z3443⟩,⟨Z891,Z1586,Z2633,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,Z1628,Z2682⟩,⟨⟨(R u71 Z366 71),Z3992,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1089,(R u101 Z1932 101),(R u57 Z3001 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4144,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u121 (R u90 Z1268 90) 121),(R u44 Z2243 44),(R u62 Z3268 62)⟩,⟨Z777,Z1503,Z2469,Z3512⟩⟩,⟨⟨⟨Z154,Z3866,Z154,Z154⟩,(R Z966 u67 67),(R Z1658 u92 92),(R u101 Z2742 101)⟩,⟨⟨Z458,Z4034,Z458,Z458⟩,Z1129,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨(R Z649 u69 69),Z4166,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2329,Z3318⟩,⟨Z801,(R u90 Z1538 90),(R u121 Z2516 121),Z3585⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3941,(R Z189 u67 67),(R Z189 u67 67)⟩,Z995,(R Z1760 u97 97),Z2806⟩,⟨⟨(R u90 Z486 90),Z4059,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u71 Z1169 71),(R (R Z2166 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨Z701,(R Z1390 u92 92),Z2366,Z3382⟩,⟨(R u65 Z851 65),Z1566,(R Z2589 u122 122),Z3645⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3968,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1044 u5 5),Z1863,(R u57 Z2925 57)⟩,⟨⟨(R Z540 u67 67),Z4108,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1213,(R u44 Z2227 44),Z3233⟩,⟨(R u71 Z740 71),Z1455,Z2414,Z3452⟩,⟨Z897,Z1591,Z2646,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z938 u3 3),Z1632,Z2689⟩,⟨⟨(R u71 Z370 71),Z3996,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1102,(R u101 Z1937 101),(R u57 Z3011 57)⟩,⟨⟨Z602,(R (R Z4149 u56 56) u120 120),Z602,Z602⟩,(R u121 Z1276 121),(R u37 Z2291 37),(R u62 Z3276 62)⟩,⟨Z785,(R u62 Z1510 62),Z2481,Z3525⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,Z971,Z1729,(R u62 Z2758 62)⟩,⟨⟨(R u90 Z472 90),Z4042,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u7 Z1139 7),(R u121 Z2096 121),(R u44 Z3069 44)⟩,⟨Z659,Z1358,(R u62 Z2339 62),Z3322⟩,⟨Z805,Z1553,(R u121 Z2529 121),Z3596⟩⟩,⟨⟨⟨Z262,Z3948,Z262,Z262⟩,Z1002,Z1773,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,(R u71 Z1175 71),Z2170,(R u121 Z3144 121)⟩,⟨(R u7 Z707 7),Z1400,(R Z2378 u126 126),Z3388⟩,⟨Z864,Z1572,Z2594,Z3663⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3974,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1051,(R Z1869 u108 108),(R u121 Z2935 121)⟩,⟨⟨(R u44 Z550 44),Z4113,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1225,(R u44 Z2231 44),Z3246⟩,⟨(R u71 Z748 71),Z1473,Z2427,Z3458⟩,⟨Z903,Z1597,Z2651,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z908 90),Z1605,Z2662⟩,⟨⟨(R u7 Z341 7),Z3980,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨⟨Z567,(R (R Z4136 u56 56) u120 120),Z567,Z567⟩,Z1235,(R u44 Z2236 44),Z3260⟩,⟨Z764,Z1495,(R u44 Z2436 44),Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,Z1646,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z4008,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,Z1957,(R u121 Z3026 121)⟩,⟨⟨(R Z621 u5 5),Z4155,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u90 Z1320 90),(R u101 Z2310 101),Z3297⟩,⟨Z794,(R u90 Z1527 90),(R Z2487 u108 108),Z3550⟩⟩,⟨⟨⟨Z182,Z3880,Z182,Z182⟩,Z983,Z1750,(R u62 Z2773 62)⟩,⟨⟨Z479,Z4047,Z479,Z479⟩,(R u7 Z1148 7),(R Z2112 u97 97),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z675,Z1365,(R u62 Z2346 62),Z3333⟩,⟨(R u1 Z828 1),Z1558,(R Z2562 u58 58),Z3616⟩⟩,⟨⟨⟨Z287,Z3957,Z287,Z287⟩,(R Z1020 u92 92),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,Z1193,(R Z2218 u108 108),(R u62 (R Z3180 u58 58) 62)⟩,⟨(R u7 Z720 7),Z1411,Z2385,Z3427⟩,⟨Z877,Z1583,Z2626,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z1611,Z2676⟩,⟨⟨(R u71 Z361 71),Z3987,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,(R u37 Z1912 37),(R u121 Z2944 121)⟩,⟨⟨(R Z593 u92 92),Z4141,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1253 57),(R u44 Z2240 44),Z3264⟩,⟨Z772,Z1499,Z2463,Z3508⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z958,(R Z1655 u92 92),(R u101 Z2734 101)⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,Z1126,(R (R Z2060 u103 103) u120 120),(R u121 Z3036 121)⟩,⟨⟨Z635,Z4161,Z635,Z635⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R u101 Z2320 101),(R (R Z3312 u120 120) u126 126)⟩,⟨Z798,(R u90 Z1532 90),(R u57 Z2497 57),Z3577⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,Z992,Z1755,(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u90 Z483 90),Z4056,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u71 Z1163 71),Z2152,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z694,Z1384,Z2356,Z3341⟩,⟨(R u65 Z845 65),Z1563,(R Z2567 u58 58),Z3632⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3963,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,Z1848,(R u57 Z2922 57)⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,(R Z1205 u56 56),(R u44 Z2224 44),Z3211⟩,⟨(R u71 Z733 71),(R Z1418 u26 26),Z2401,Z3446⟩,⟨(R u90 Z892 90),Z1588,Z2641,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,Z1629,Z2683⟩,⟨⟨(R u71 Z367 71),Z3993,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1097,(R u101 Z1933 101),(R u57 Z3002 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4146,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u121 (R u90 Z1270 90) 121),(R u44 Z2244 44),Z3270⟩,⟨Z778,(R u62 Z1504 62),Z2471,Z3515⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,(R Z968 u67 67),Z1712,(R u101 Z2745 101)⟩,⟨⟨Z467,Z4035,Z467,Z467⟩,(R u7 Z1132 7),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨(R Z651 u69 69),Z1341,Z2330,Z3319⟩,⟨Z802,Z1540,(R u121 Z2519 121),Z3589⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3943,(R Z190 u67 67),(R Z190 u67 67)⟩,Z996,(R Z1761 u97 97),Z2817⟩,⟨⟨Z488,Z4060,Z488,Z488⟩,(R u71 Z1171 71),(R (R Z2167 u108 108) u122 122),(R u57 Z3124 57)⟩,⟨Z702,(R Z1391 u92 92),Z2368,Z3384⟩,⟨(R u65 Z853 65),Z1568,(R Z2591 u122 122),Z3647⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3971,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R Z1865 u108 108),(R u57 Z2926 57)⟩,⟨⟨(R Z541 u67 67),Z4109,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1219,(R u44 Z2228 44),Z3234⟩,⟨(R u71 Z742 71),Z1461,Z2415,Z3454⟩,⟨(R u90 Z899 90),Z1592,Z2647,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z940 u3 3),Z1634,Z2693⟩,⟨⟨Z386,Z4000,Z386,Z386⟩,Z1103,(R u101 Z1938 101),(R u57 Z3012 57)⟩,⟨⟨Z605,Z4150,Z605,Z605⟩,(R u121 Z1277 121),(R u37 Z2294 37),(R u62 Z3277 62)⟩,⟨Z787,Z1514,(R Z2482 u108 108),Z3528⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3876,(R Z163 u3 3),(R Z163 u3 3)⟩,Z972,Z1730,Z2760⟩,⟨⟨Z473,Z4043,Z473,Z473⟩,(R u7 Z1141 7),(R u121 Z2100 121),(R Z3074 u58 58)⟩,⟨Z661,Z1361,(R u62 Z2341 62),Z3324⟩,⟨Z808,Z1554,(R u121 Z2532 121),Z3610⟩⟩,⟨⟨⟨Z264,Z3951,Z264,Z264⟩,Z1006,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2843⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,Z1182,(R u44 Z2175 44),(R u121 Z3149 121)⟩,⟨(R u7 Z710 7),Z1401,(R Z2379 u126 126),Z3390⟩,⟨Z865,Z1579,Z2615,Z3665⟩⟩,⟨⟨⟨Z334,Z3975,Z334,Z334⟩,Z1054,(R Z1870 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,(R Z1230 u120 120),(R u44 Z2232 44),Z3247⟩,⟨(R u71 Z749 71),Z1475,(R Z2430 u103 103),Z3467⟩,⟨(R u90 Z904 90),Z1598,Z2655,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3780,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z909,Z1606,Z2663⟩,⟨⟨(R u7 Z342 7),Z3982,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1070 u69 69),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,(R u57 Z1248 57),(R u44 Z2237 44),Z3261⟩,⟨Z765,Z1496,(R u44 Z2442 44),Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,Z1648,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z418 65),Z4009,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1123,(R (R Z2032 u39 39) u56 56),(R u121 Z3027 121)⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u90 Z1331 90),(R u101 Z2311 101),Z3300⟩,⟨Z795,Z1528,Z2488,Z3572⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,Z985,Z1752,(R Z2776 u56 56)⟩,⟨⟨(R u90 Z480 90),Z4049,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u7 Z1149 7),Z2117,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z678,Z1366,(R u62 Z2348 62),Z3335⟩,⟨Z833,Z1559,(R Z2563 u58 58),Z3618⟩⟩,⟨⟨⟨Z290,Z3959,Z290,Z290⟩,(R Z1021 u92 92),Z1818,(R u57 Z2919 57)⟩,⟨⟨Z523,(R (R Z4075 u56 56) u120 120),Z523,Z523⟩,Z1194,(R Z2219 u108 108),(R u62 (R Z3181 u58 58) 62)⟩,⟨(R u7 Z722 7),Z1412,Z2388,Z3430⟩,⟨Z880,Z1584,Z2630,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3787,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z919,Z1612,Z2677⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z594 u108 108),Z4142,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1254 57),(R u44 Z2241 44),(R u62 Z3265 62)⟩,⟨Z774,Z1500,Z2464,Z3509⟩⟩,⟨⟨⟨Z152,Z3862,Z152,Z152⟩,Z961,Z1656,(R u101 Z2738 101)⟩,⟨⟨Z447,(R (R Z4013 u56 56) u120 120),Z447,Z447⟩,Z1127,(R (R Z2061 u103 103) u120 120),(R u121 Z3037 121)⟩,⟨⟨Z644,(R (R Z4162 u56 56) u120 120),Z644,Z644⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R u101 Z2322 101),(R (R Z3314 u120 120) u126 126)⟩,⟨Z799,Z1534,(R u57 Z2499 57),Z3579⟩⟩,⟨⟨⟨Z187,Z3939,Z187,Z187⟩,Z993,Z1756,(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z484,Z4057,Z484,Z484⟩,(R u71 Z1165 71),Z2161,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z699,(R Z1388 u92 92),Z2359,Z3353⟩,⟨(R u65 Z847 65),Z1564,Z2583,Z3635⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3964,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,Z1854,(R u57 Z2923 57)⟩,⟨⟨Z535,Z4106,Z535,Z535⟩,Z1209,(R u44 Z2225 44),Z3220⟩,⟨(R u71 Z736 71),Z1447,(R Z2404 u39 39),Z3449⟩,⟨Z894,Z1589,Z2642,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1630,Z2687⟩,⟨⟨(R u71 Z368 71),Z3994,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1098,(R u101 Z1934 101),(R u57 Z3003 57)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4147,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2278 37),Z3271⟩,⟨Z780,Z1508,Z2476,Z3519⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,(R Z969 u67 67),Z1724,Z2748⟩,⟨⟨(R u90 Z469 90),Z4038,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨Z652,Z1349,(R u62 Z2332 62),Z3320⟩,⟨Z803,(R u90 Z1543 90),(R u121 Z2523 121),Z3591⟩⟩,⟨⟨⟨Z247,Z3944,Z247,Z247⟩,Z999,(R Z1763 u97 97),Z2824⟩,⟨⟨Z493,(R (R Z4061 u56 56) u120 120),Z493,Z493⟩,(R u71 Z1172 71),(R Z2168 u122 122),(R u121 Z3142 121)⟩,⟨Z703,(R Z1392 u92 92),Z2370,Z3385⟩,⟨(R u65 Z856 65),Z1569,(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3972,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1047 u5 5),(R Z1866 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R Z545 u67 67),(R (R Z4110 u56 56) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1220,(R u44 Z2229 44),Z3241⟩,⟨(R u71 Z745 71),Z1469,Z2418,Z3455⟩,⟨(R u90 Z901 90),Z1594,Z2649,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1635,(R Z2694 u120 120)⟩,⟨⟨Z387,Z4001,Z387,Z387⟩,Z1104,(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨⟨Z606,Z4152,Z606,Z606⟩,(R u121 Z1279 121),Z2299,(R u62 Z3280 62)⟩,⟨Z788,(R u62 Z1515 62),(R Z2483 u108 108),Z3530⟩⟩,⟨⟨⟨Z178,Z3877,Z178,Z178⟩,Z974,Z1732,(R u62 Z2762 62)⟩,⟨⟨(R u90 Z476 90),Z4044,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u7 Z1143 7),(R u121 Z2102 121),(R (R Z3099 u108 108) u122 122)⟩,⟨Z662,Z1362,Z2342,Z3327⟩,⟨Z809,Z1555,(R Z2537 u97 97),Z3613⟩⟩,⟨⟨⟨Z265,Z3952,Z265,Z265⟩,(R Z1017 u92 92),Z1799,Z2847⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,Z1183,(R u44 Z2177 44),(R u121 Z3150 121)⟩,⟨(R u7 Z713 7),Z1402,(R Z2380 u126 126),Z3397⟩,⟨Z868,Z1580,Z2616,Z3666⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z3976 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1058,(R u37 Z1885 37),(R u121 Z2937 121)⟩,⟨⟨(R u44 Z553 44),Z4133,(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1232 u120 120),(R u44 Z2233 44),Z3256⟩,⟨(R u71 Z751 71),Z1477,(R Z2432 u103 103),Z3469⟩,⟨(R u90 Z905 90),Z1600,Z2656,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z910 90),Z1607,Z2667⟩,⟨⟨(R u7 Z343 7),Z3983,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2942 121)⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,(R u57 Z1250 57),(R u44 Z2238 44),Z3262⟩,⟨Z768,Z1497,(R u44 Z2448 44),Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,(R Z1653 u92 92),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z424 65),Z4010,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,Z2048,(R u121 Z3028 121)⟩,⟨⟨Z628,(R (R Z4158 u56 56) u120 120),Z628,Z628⟩,(R (R u90 Z1335 90) u92 92),(R u101 Z2313 101),Z3309⟩,⟨Z796,Z1529,(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,Z988,Z1753,Z2786⟩,⟨⟨Z481,Z4050,Z481,Z481⟩,(R u71 Z1158 71),(R Z2142 u58 58),Z3105⟩,⟨Z685,Z1367,(R u62 Z2349 62),Z3337⟩,⟨(R u65 Z840 65),Z1560,(R Z2565 u58 58),Z3619⟩⟩,⟨⟨⟨Z293,Z3960,Z293,Z293⟩,(R Z1022 u92 92),Z1822,(R u57 Z2920 57)⟩,⟨⟨Z525,Z4076,Z525,Z525⟩,Z1196,(R Z2220 u108 108),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u7 Z723 7),Z1413,Z2392,Z3434⟩,⟨Z883,Z1585,Z2632,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z921,Z1627,Z2681⟩,⟨⟨(R u71 Z365 71),Z3991,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1087,Z1931,(R u57 Z3000 57)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z4143 u56 56) u120 120),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u121 (R u90 Z1265 90) 121),(R u44 Z2242 44),(R u62 Z3267 62)⟩,⟨Z775,Z1502,Z2465,Z3510⟩⟩,⟨⟨⟨Z153,Z3864,Z153,Z153⟩,(R Z964 u67 67),(R Z1657 u92 92),(R u101 Z2740 101)⟩,⟨⟨Z451,Z4014,Z451,Z451⟩,Z1128,Z2064,(R u121 Z3038 121)⟩,⟨⟨(R Z647 u69 69),(R (R Z4164 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u90 Z1339 90) u122 122),Z2325,(R (R Z3316 u120 120) u126 126)⟩,⟨Z800,(R u90 Z1537 90),(R u57 Z2503 57),Z3583⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3940,(R Z188 u67 67),(R Z188 u67 67)⟩,Z994,Z1758,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u90 Z485 90),Z4058,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u71 Z1167 71),(R (R Z2164 u108 108) u122 122),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z700,(R Z1389 u92 92),Z2362,Z3375⟩,⟨(R u65 Z849 65),Z1565,(R Z2588 u122 122),Z3644⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3965,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1032,Z1860,(R u57 Z2924 57)⟩,⟨⟨Z538,Z4107,Z538,Z538⟩,Z1210,(R u44 Z2226 44),Z3232⟩,⟨(R u71 Z739 71),Z1450,Z2411,Z3451⟩,⟨(R u90 Z895 90),Z1590,Z2644,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1631,Z2688⟩,⟨⟨(R u71 Z369 71),(R (R Z3995 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1099,(R u101 Z1936 101),(R u57 Z3010 57)⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3274⟩,⟨Z783,(R u62 Z1509 62),Z2477,Z3524⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,Z970,Z1726,Z2753⟩,⟨⟨Z470,Z4041,Z470,Z470⟩,(R u7 Z1137 7),(R u121 Z2093 121),Z3052⟩,⟨Z656,Z1355,(R u62 Z2335 62),Z3321⟩,⟨Z804,(R Z1550 u126 126),(R u121 Z2525 121),Z3593⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,Z1000,Z1765,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,(R u71 Z1174 71),(R (R Z2169 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨Z704,Z1399,Z2373,Z3386⟩,⟨Z859,Z1571,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3973,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1049 u5 5),(R Z1868 u108 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,Z1222,(R u44 Z2230 44),Z3245⟩,⟨(R u71 Z746 71),Z1470,Z2420,Z3456⟩,⟨Z902,Z1595,Z2650,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z1636,(R Z2696 u120 120)⟩,⟨⟨(R u1 Z398 1),Z4002,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1114,(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3283⟩,⟨Z790,(R u62 Z1516 62),(R Z2484 u108 108),Z3531⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,Z975,(R Z1734 u33 33),(R u62 Z2770 62)⟩,⟨⟨Z477,Z4045,Z477,Z477⟩,(R u7 Z1145 7),(R u121 Z2106 121),(R (R Z3100 u92 92) u122 122)⟩,⟨Z673,Z1363,(R u62 Z2343 62),Z3328⟩,⟨Z811,Z1556,Z2541,Z3614⟩⟩,⟨⟨⟨Z267,Z3954,Z267,Z267⟩,(R Z1018 u92 92),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2850⟩,⟨⟨(R Z514 u3 3),Z4072,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1184,Z2188,(R u62 Z3173 62)⟩,⟨(R u7 Z714 7),Z1403,(R Z2381 u126 126),Z3424⟩,⟨Z871,Z1581,Z2618,Z3668⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3977,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1060,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2938 121)⟩,⟨⟨(R u44 Z555 44),Z4134,(R u44 Z555 44),(R u44 Z555 44)⟩,(R Z1233 u120 120),(R u44 Z2234 44),Z3258⟩,⟨Z758,Z1489,(R Z2434 u103 103),Z3477⟩,⟨Z906,Z1603,Z2657,Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
