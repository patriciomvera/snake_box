import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 16107044943) (lf 123708011454617) (lf 123708011454617)) (lf 918844288368394372) (lf 7449976939)) (node (node (lf 7379454313395251101828) (lf 12886007872) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128487) (lf 647239) (lf 141303956185305)) (node (node (lf 46730922074117) (lf 105564391079976) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 103972048137830297584074776) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 13422362682) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661785629) (lf 1876069) (lf 3408183))) (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (lf 99135754527523827993837576) (lf 16175177901)) (node (node (lf 112711552966797) (lf 16107044871) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957384) (lf 62127843385361) (lf 70927023726687)) (node (node (lf 30238247673875) (lf 11543199788) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 6241869851) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 12885590080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956079) (lf 1612345848116068390) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 16107159664) (lf 125906229469349) (lf 125906229469349)) (lf 630851) (lf 131957436039342)) (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 90671650296583557193433100) (lf 52232641372183) (lf 70926620958785)) (node (node (lf 118209782210711) (lf 12080070708) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 1826911) (lf 3375389)) (node (node (lf 12819095703) (lf 14362894422) (lf 12819095703) (lf 12819095703)) (lf 35738356260897) (lf 66527500755017) (lf 3539273))) (node (node (node (lf 40133852209157) (lf 3178881) (lf 40133852209157) (lf 40133852209157)) (lf 88859811084653856798556166) (lf 5167947789) (lf 9445818464107210014896)) (node (node (lf 14026940553) (lf 13087506460) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 48934106603545) (lf 3195139)) (node (node (lf 88520954929301) (lf 105565330604086) (lf 88520954929301) (lf 88520954929301)) (lf 12282282134) (lf 53332690018337) (lf 3195179)) (node (node (lf 35736342700049) (lf 123158724870216) (lf 35736342700049) (lf 35736342700049)) (lf 565315) (lf 132506789404873) (lf 3473751)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 1032271) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 42333143965709) (lf 1695751) (lf 42333143965709) (lf 42333143965709)) (lf 10920940892388331929636) (lf 1695943) (lf 16712007896)) (node (node (lf 86321931657363) (lf 11274936360) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672337) (lf 123709622509721) (lf 3178765)) (node (node (lf 1286173) (lf 14362001466) (lf 1286173) (lf 1286173)) (lf 12953559221) (lf 128108474179749) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 126458870415456) (lf 24741763391493) (lf 24741763391493)) (lf 110514274869385) (lf 1080994217999302828)) (node (node (lf 253969) (lf 1106046) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 123709085556937) (lf 1720445434923302974)) (node (node (lf 47832447000599) (lf 109962706092076) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 53332555817045) (lf 3277079)) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 876623) (lf 62129856716849)) (node (node (lf 1187857) (lf 125354526933016) (lf 1187857) (lf 1187857)) (lf 97318390243469) (lf 12617996333166656798742) (lf 17249018097)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 53332690001951) (lf 3522845)) (node (node (lf 1318945) (lf 15302418532) (lf 1318945) (lf 1318945)) (lf 96718788228421268288176160) (lf 62129454227497) (lf 3260747))) (node (node (node (lf 40134926016521) (lf 10470088732) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 14027432133) (lf 991333)) (node (node (lf 1204243) (lf 10469670940) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 66526426882121) (lf 3285391)) (node (node (lf 119307280507017) (lf 13893025846) (lf 119307280507017) (lf 119307280507017)) (lf 1414164371881811994) (lf 106390194929471084095537184) (lf 3375405)) (node (node (lf 106113677910173) (lf 136352864600136) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 128108608430249) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 15301640276) (lf 2617548835) (lf 2617548835)) (lf 7896134315035445444742) (lf 62129722662957)) (node (node (lf 42334217805837) (lf 1106004) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331913224) (lf 53331750395977) (lf 2105565)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 136904298930377) (lf 3244303)) (node (node (lf 15944730714125) (lf 16107044922) (lf 15944730714125) (lf 15944730714125)) (lf 12685058221) (lf 129757741613220) (lf 3506491))) (node (node (node (lf 78582687194285503361908741) (lf 3441009) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517145063587) (lf 126459138850916) (lf 99517145063587) (lf 99517145063587)) (lf 119310502109321) (lf 69826572574823)) (node (node (lf 647215) (lf 98966247473176) (lf 647215) (lf 647215)) (lf 10994736881380318601250) (lf 8265082710607389065360) (lf 70927023808625)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320616) (lf 53332555767837) (lf 3424537)) (node (node (lf 6375596059) (lf 13422362691) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 1908841) (lf 3227975))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 1695949) (lf 111225344864161882050265136)) (node (node (lf 3288473609) (lf 10201579544) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486564) (lf 122060287959190) (lf 17248952513)) (node (node (lf 48929945346057) (lf 117659824472116) (lf 48929945346057) (lf 48929945346057)) (lf 170428463505430) (lf 105784551419033653416149022) (lf 3260711)) (node (node (lf 53328528793625) (lf 16107724912) (lf 53328528793625) (lf 53328528793625)) (lf 141300197744817) (lf 62129453998121) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 11543830572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298467) (lf 15906480325) (lf 827445)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 66526963769429) (lf 3350935)) (node (node (lf 972865490711134356) (lf 125356540198966) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738222026797) (lf 123709622460577) (lf 3522861)) (node (node (lf 123708011454623) (lf 14362001487) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 136904835899593) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1032276) (lf 11208532131) (lf 11208532131)) (lf 44535120453701) (lf 16175177957)) (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289445) (lf 53331750395921) (lf 17248919741)) (node (node (lf 810733705035423890) (lf 136350717116456) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751783081) (lf 1117015867454570696) (lf 3375377)) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564735) (lf 57731273252903) (lf 3277117))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 131956831289446) (lf 125906229436579) (lf 125906229436579)) (lf 8560262138234951729288) (lf 69826438291503)) (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 24741897609229) (lf 12544200349672429617172) (lf 70927023743041)) (node (node (lf 100615985504407) (lf 131952938975276) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827363070096) (lf 15101305037) (lf 3195163)) (node (node (lf 14966595743) (lf 1695939) (lf 14966595743) (lf 14966595743)) (lf 105565935550622) (lf 57731273498665) (lf 3408201))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (lf 56628003282983) (lf 5436448837) (lf 132507057856689)) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 1777753) (lf 141303956119745)) (node (node (lf 10330573015638421454868) (lf 131953475846196) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105015642742935) (lf 123160269275294) (lf 3424553)) (node (node (lf 53328528777241) (lf 13422420040) (lf 53328528777241) (lf 53328528777241)) (lf 1153027620231151792) (lf 136904835916005) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 12214919222) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 15906480269) (lf 8658034793)) (node (node (lf 15944596496389) (lf 94569274638376) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622125) (lf 53332287234073) (lf 3449251)) (node (node (lf 1269787) (lf 12214845494) (lf 1269787) (lf 1269787)) (lf 33539064438813) (lf 9445746397716005191840) (lf 3391797)) (node (node (lf 123705863938193) (lf 15301640271) (lf 123705863938193) (lf 123705863938193)) (lf 97926681079912863791333380) (lf 136905372803241) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 16107823216) (lf 123708011454609) (lf 123708011454609)) (lf 1026932878448541828) (lf 7315742763)) (node (node (lf 1155085) (lf 1597447) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 778319) (lf 140754200363224)) (node (node (lf 46732801155093) (lf 11274838056) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 103972048137830297449857048) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 647226) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11658630518499183001628) (lf 59930162274341) (lf 3424567))) (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 136353804124246) (lf 24741763391523) (lf 24741763391523)) (lf 99135754527527676485877768) (lf 15906676941)) (node (node (lf 774704907479523460) (lf 16107233392) (lf 774704907479523460) (lf 774704907479523460)) (lf 1044931881915941000) (lf 62128917192721) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 6376087579) (lf 3162391)) (node (node (lf 8117414157133615939732) (lf 117660629778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956063) (lf 13208364209916567142438) (lf 3473729))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 16644030584) (lf 125905424130181) (lf 125905424130181)) (lf 745549) (lf 131407076245678)) (node (node (lf 1695903) (lf 10201235480) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 1540282755513507910) (lf 70926084087873)) (node (node (lf 6715326495144419672198) (lf 105565196386356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12617949348) (lf 53332690034775) (lf 3391773)) (node (node (lf 14966579351) (lf 15033172035) (lf 14966579351) (lf 14966579351)) (lf 11806208975238779502624) (lf 66527500754985) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 10200743943) (lf 40134925950981) (lf 40134925950981)) (lf 88859811120685952352403462) (lf 7315628109) (lf 9445818464107209818288)) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 53332287348809) (lf 3219847)) (node (node (lf 84122774184073) (lf 12214362166) (lf 84122774184073) (lf 84122774184073)) (lf 104465886920854) (lf 53332689952801) (lf 3260715)) (node (node (lf 53328528744465) (lf 125357748158536) (lf 53328528744465) (lf 53328528744465)) (lf 581699) (lf 132506789404841) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 1695870) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 98531217785703672605851654) (lf 62129722712165)) (node (node (lf 42334217707533) (lf 1105999) (lf 42334217707533) (lf 42334217707533)) (lf 89464347790445215167578120) (lf 1827023) (lf 140754200363224)) (node (node (lf 99516071190675) (lf 13892911144) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 136903762043081) (lf 3195149)) (node (node (lf 18143888236565) (lf 15033172026) (lf 18143888236565) (lf 18143888236565)) (lf 12953559213) (lf 129757943210180) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 131956428636256) (lf 55528357437477) (lf 55528357437477)) (lf 128107668906183) (lf 1957999)) (node (node (lf 385041) (lf 85772107743256) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 132506252353741) (lf 14093889002892771967038)) (node (node (lf 47832446984211) (lf 11543371820) (lf 47832446984211) (lf 47832446984211)) (lf 132503030800529) (lf 53332555816989) (lf 3326231)) (node (node (lf 2214846491) (lf 131954281152576) (lf 2214846491) (lf 2214846491)) (lf 69823216705583) (lf 127558852591782) (lf 3178821))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (lf 6641602578041397330052) (lf 876611) (lf 62129722499121)) (node (node (lf 1140957193) (lf 126454038577176) (lf 1140957193) (lf 1140957193)) (lf 130304007577765) (lf 119311441649815) (lf 17249018081)) (node (node (lf 18143619768341) (lf 12080242740) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 69825498701855) (lf 3391779)) (node (node (lf 18144022470681) (lf 15435874371) (lf 18144022470681) (lf 18144022470681)) (lf 11806492703664705503264) (lf 66527500738601) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 14832771277) (lf 991317)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 48934106505241) (lf 3293443)) (node (node (lf 88520954912905) (lf 12214501430) (lf 88520954912905) (lf 88520954912905)) (lf 1414164371814563866) (lf 106390194929471083827036192) (lf 3391789)) (node (node (lf 123705863954589) (lf 13422805064) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 136905372803301) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 15435874388) (lf 2885984291) (lf 2885984291)) (lf 8486430125394151096454) (lf 62129722466349)) (node (node (lf 9887797112474236461060) (lf 14362001415) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 92919941079177) (lf 62127843418185) (lf 2105533)) (node (node (lf 99516071190661) (lf 125355600674856) (lf 99516071190661) (lf 99516071190661)) (lf 91882494582086001678942224) (lf 123709622395033) (lf 3260687)) (node (node (lf 51131384569883) (lf 16643981370) (lf 51131384569883) (lf 51131384569883)) (lf 12685058205) (lf 1062977070777794724) (lf 3522875))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130211) (lf 131956697071716) (lf 125905424130211) (lf 125905424130211)) (lf 128107668906121) (lf 69826572574767)) (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11678351531) (lf 8855446076609906966672) (lf 70927023808609)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855234388183685070992) (lf 53332555702301) (lf 3473689)) (node (node (lf 6375596055) (lf 13423370312) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 62129454243941) (lf 3260743))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 1679555) (lf 111225898279995991998988336)) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 118761685827734) (lf 17248821441)) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (lf 170427993604118) (lf 105785658228184424664121374) (lf 3309863)) (node (node (lf 53330676293663) (lf 16643981379) (lf 53330676293663) (lf 53330676293663)) (lf 106115557105825) (lf 66527500509225) (lf 3211601))) (node (node (node (lf 92919001325701) (lf 12080021511) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 13758931085) (lf 696373)) (node (node (lf 84672462880915) (lf 131951865233436) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 53332287332377) (lf 3391749)) (node (node (lf 972861642219094152) (lf 126456051843126) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222026781) (lf 141302345375905) (lf 3178801)) (node (node (lf 88521223381137) (lf 14362992726) (lf 88521223381137) (lf 88521223381137)) (lf 55530236715013) (lf 136904835899561) (lf 3293535)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 57729796874309) (lf 132507057823949)) (node (node (lf 112710479126669) (lf 15301640199) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 62127843418129) (lf 17248788669)) (node (node (lf 810731505810817156) (lf 11275321384) (lf 810731505810817156) (lf 810731505810817156)) (lf 132503030849705) (lf 1008925627905540248) (lf 3408145)) (node (node (lf 85837127663781805736230924) (lf 109964048269376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356244535) (lf 61029808136231) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 8560262142083443769480) (lf 110620845065368920025317422)) (node (node (lf 1695889) (lf 13087473688) (lf 1695889) (lf 1695889)) (lf 59927477723179) (lf 1761367) (lf 70927023611969)) (node (node (lf 118208171548823) (lf 136350985551916) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 15101304989) (lf 3244315)) (node (node (lf 10671579287) (lf 688195) (lf 10671579287) (lf 10671579287)) (lf 105565935485086) (lf 66528037642343) (lf 3424585))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (lf 56628540153895) (lf 6241787981) (lf 132506789224625)) (node (node (lf 11879456909) (lf 10469457948) (lf 11879456909) (lf 11879456909)) (lf 3288719399) (lf 53332287348821) (lf 141303419248833)) (node (node (lf 10330573011789929414664) (lf 136351522422836) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 104465886920854) (lf 122609909481630) (lf 3457321)) (node (node (lf 35736342732817) (lf 13893173320) (lf 35736342732817) (lf 35736342732817)) (lf 1153027620231151776) (lf 128108608659657) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 475143) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 8707854109071898083468) (lf 8658034777)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 66526963769369) (lf 3482023)) (node (node (lf 32437673631771) (lf 12885426234) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 9445746397716005126304) (lf 3424565)) (node (node (lf 123708011454621) (lf 15302516836) (lf 123708011454621) (lf 123708011454621)) (lf 125907840344261) (lf 132506789159081) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 16643981391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1630279) (lf 7449960491)) (node (node (lf 24740152582149) (lf 1597575) (lf 24740152582149) (lf 24740152582149)) (lf 57727112224777) (lf 909391) (lf 17181909224)) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605713) (lf 123709622509769) (lf 3227913)) (node (node (lf 87421711769747) (lf 1695802) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 13134568226422339960868) (lf 3473719))) (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 14362329174) (lf 55528357404707) (lf 55528357404707)) (lf 99135754527527676485861384) (lf 15906676909)) (node (node (lf 918820095555379332) (lf 16643981319) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 101553310987325458780586000) (lf 1720445434923434078)) (node (node (lf 30238650343447) (lf 11543273516) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 1558297154291458074) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 123158187999296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638576148527) (lf 130857454854342) (lf 3506497))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 876621) (lf 1974385)) (node (node (lf 1695919) (lf 117657945423896) (lf 1695919) (lf 1695919)) (lf 90673421238059478307602444) (lf 1540282755513507862) (lf 14167680482237615964224)) (node (node (lf 7895918115861830975622) (lf 12080144436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617949332) (lf 69825498701915) (lf 3440925)) (node (node (lf 14966841503) (lf 15033983072) (lf 14966841503) (lf 14966841503)) (lf 11806492703664705601584) (lf 57731273269289) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 10201653272) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 7315496973) (lf 9445818464106941382832)) (node (node (lf 14027071633) (lf 10469629980) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 66526963769431) (lf 3227907)) (node (node (lf 119307280507029) (lf 13087719478) (lf 119307280507029) (lf 119307280507029)) (lf 34638576050203) (lf 106390194929471084095537232) (lf 3309867)) (node (node (lf 53330676293657) (lf 126457259802696) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 136904835915977) (lf 3539287)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 8265006124671490523280) (lf 14362001492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 98531217821735768159698950) (lf 62129722712109)) (node (node (lf 24740957888517) (lf 1695879) (lf 24740957888517) (lf 24740957888517)) (lf 10920940888539839889416) (lf 1958095) (lf 140754200363224)) (node (node (lf 99516339626131) (lf 11274977320) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 119311441666201) (lf 3162383)) (node (node (lf 18143888236557) (lf 15301640250) (lf 18143888236557) (lf 18143888236557)) (lf 12953559197) (lf 129757943210148) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902597) (lf 136354475212896) (lf 29139809902597) (lf 29139809902597)) (lf 119310502125705) (lf 62129856929895)) (node (node (lf 647185) (lf 92369177608216) (lf 647185) (lf 647185)) (lf 58827831861283) (lf 132506252353737) (lf 1720444884026638398)) (node (node (lf 47832447049751) (lf 13892943916) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607889) (lf 51133398294557) (lf 3375385)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (lf 69823216705567) (lf 1071984270166769830) (lf 3227973))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 8412490009117514285188) (lf 876635) (lf 111225898279995991999184976)) (node (node (lf 5435957261) (lf 131951596797976) (lf 5435957261) (lf 5435957261)) (lf 130304812916909) (lf 122060287959238) (lf 17249018049)) (node (node (lf 13745439023113) (lf 13893009460) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 69825364451415) (lf 3211559)) (node (node (lf 35736342749213) (lf 15436636262) (lf 35736342749213) (lf 35736342749213)) (lf 11806492703664571285536) (lf 57731139051561) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875314855) (lf 15906513101) (lf 991285)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 66526426882073) (lf 3318163)) (node (node (lf 119307817394325) (lf 117659958689846) (lf 119307817394325) (lf 119307817394325)) (lf 1548349) (lf 106390194929469984315408416) (lf 3440941)) (node (node (lf 106113677910169) (lf 688207) (lf 106113677910169) (lf 106113677910169)) (lf 55530505183301) (lf 132506789388489) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 16107044948) (lf 2886000675) (lf 2886000675)) (lf 8486466157489704943750) (lf 59930162339885)) (node (node (lf 9887797121270329483268) (lf 14362402902) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447402149) (lf 44535388905489) (lf 1941693)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 97318524526761) (lf 136904298930329) (lf 3293455)) (node (node (lf 51129237020685) (lf 1032250) (lf 51129237020685) (lf 51129237020685)) (lf 12684992669) (lf 1892455) (lf 3195197))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (lf 7969930299079227113608) (lf 69826438324327)) (node (node (lf 1187975) (lf 10201022488) (lf 1187975) (lf 1187975)) (lf 11678343330) (lf 51132995510293) (lf 70927023808577)) (node (node (lf 100615582834835) (lf 125355869110316) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320592) (lf 51132995575837) (lf 3490073)) (node (node (lf 10805829783) (lf 1695811) (lf 10805829783) (lf 10805829783)) (lf 106115691372703) (lf 66527500755045) (lf 3342663))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 13826097346) (lf 111225898279995991730552880)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (lf 8707709974640019669132) (lf 999917878962077846) (lf 141303956250849)) (node (node (lf 48930482233353) (lf 125356405981236) (lf 48930482233353) (lf 48930482233353)) (lf 1396149973036613654) (lf 105785658223678075989245982) (lf 3375401)) (node (node (lf 18143888220177) (lf 16644595832) (lf 18143888220177) (lf 18143888220177)) (lf 141300197630113) (lf 108807751488355205487820872) (lf 3342673))) (node (node (node (lf 110511187370117) (lf 12080701492) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 15906611405) (lf 1675405038791065652)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 48933972287513) (lf 3416479)) (node (node (lf 972865490711134344) (lf 131953610063926) (lf 972865490711134344) (lf 972865490711134344)) (lf 33539064504365) (lf 9445746397716005191888) (lf 3309873)) (node (node (lf 123705863938201) (lf 15033172047) (lf 123705863938201) (lf 123705863938201)) (lf 46734412128261) (lf 128108474212521) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (lf 44535120437257) (lf 132507057823917)) (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915957412) (lf 62128917192777) (lf 15906611389)) (node (node (lf 810733705035423876) (lf 98967589650476) (lf 810733705035423876) (lf 810733705035423876)) (lf 132504104607919) (lf 1117015867454455960) (lf 3440913)) (node (node (lf 88521223348365) (lf 12885549120) (lf 88521223348365) (lf 88521223348365)) (lf 69823350956091) (lf 1612349146718330950) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 15436071014) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443753096) (lf 110621361578709332567638062)) (node (node (lf 1302663) (lf 109961363914776) (lf 1302663) (lf 1302663)) (lf 33538393350181) (lf 52232775720983) (lf 70926621089889)) (node (node (lf 118209782161559) (lf 11543756844) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136010772) (lf 14832738461) (lf 3277083)) (node (node (lf 12819095707) (lf 1597524) (lf 12819095707) (lf 12819095707)) (lf 105015575691422) (lf 62129454243913) (lf 3457353))) (node (node (node (lf 40133315338245) (lf 3506559) (lf 40133315338245) (lf 40133315338245)) (lf 56628540137507) (lf 7315529805) (lf 141303419117745)) (node (node (lf 10805715081) (lf 105563585773596) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 48934106603593) (lf 1157561459784024256)) (node (node (lf 10330573015638421454856) (lf 12080627764) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12752183462) (lf 1843297) (lf 3506473)) (node (node (lf 53328528777233) (lf 13422461000) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231053472) (lf 128108608659625) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 1105978) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 1695823) (lf 8121032793)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 66526426767385) (lf 3514795)) (node (node (lf 32437539397651) (lf 548922) (lf 32437539397651) (lf 32437539397651)) (lf 35738221977629) (lf 9445746397715736690848) (lf 3473717)) (node (node (lf 106113677861009) (lf 15435874383) (lf 106113677861009) (lf 106113677861009)) (lf 125907571875973) (lf 136904835670185) (lf 3473761))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 8265006124671624773784) (lf 16644694136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 56630687899719) (lf 1630363545496281130)) (node (node (lf 24740957921293) (lf 13422878792) (lf 24740957921293) (lf 24740957921293)) (lf 10920688686960707141640) (lf 1712335) (lf 17181909208)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446957) (lf 136904298930391) (lf 3326217)) (node (node (lf 10604470418) (lf 688186) (lf 10604470418) (lf 10604470418)) (lf 106115557138589) (lf 130307766132901) (lf 3506487))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 119310502125765) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 16644104312) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 101553901283135817486237712) (lf 1720445434923434046)) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 1810525) (lf 3227927)) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638576148511) (lf 130857454854310) (lf 3522881))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 745551) (lf 62129856946257)) (node (node (lf 927837191354318982) (lf 123155503644696) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915728511141) (lf 1540279456911376406) (lf 14167680478939081080896)) (node (node (lf 7896026205551422750854) (lf 13087703092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148048020) (lf 69825498701911) (lf 3473693)) (node (node (lf 8191210140627843104918) (lf 15301640259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806492703664705601568) (lf 62129454227529) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 10469212167) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 100344827939109294114897932) (lf 9445818463007429755056)) (node (node (lf 14027202705) (lf 13892812828) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 53332287348761) (lf 3252619)) (node (node (lf 119307817394327) (lf 109963377180726) (lf 119307817394327) (lf 119307817394327)) (lf 1414164371881812010) (lf 106389051217826615441096736) (lf 3326251)) (node (node (lf 53330676293649) (lf 131954818023496) (lf 53330676293649) (lf 53330676293649)) (lf 1630403) (lf 136904835915945) (lf 3178841)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 15033172052) (lf 1335331) (lf 1335331)) (lf 127008023060679) (lf 62129722662989)) (node (node (lf 42334217674757) (lf 688135) (lf 42334217674757) (lf 42334217674757)) (lf 10920940892388331929608) (lf 1712209) (lf 2105581)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 136903762043033) (lf 3211535)) (node (node (lf 51129505521691) (lf 15435874362) (lf 51129505521691) (lf 51129505521691)) (lf 103915996946589) (lf 127558718357668) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 15033417824) (lf 55528894308389) (lf 55528894308389)) (lf 128106595147913) (lf 69826572574827)) (node (node (lf 647199) (lf 94568200896536) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 132506252353681) (lf 2105473)) (node (node (lf 84022336846697872777953286) (lf 11543412780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 53332555767885) (lf 3408153)) (node (node (lf 4228112411) (lf 12885934144) (lf 4228112411) (lf 4228112411)) (lf 69823216672815) (lf 130857387475110) (lf 3211591))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 111225898279995991999184944)) (node (node (lf 2214731785) (lf 136349643374616) (lf 2214731785) (lf 2214731785)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 17248952545)) (node (node (lf 18143619768329) (lf 12080283700) (lf 18143619768329) (lf 18143619768329)) (lf 170428463505446) (lf 69825364418591) (lf 3227943)) (node (node (lf 35736342749209) (lf 16107044931) (lf 35736342749209) (lf 35736342749209)) (lf 106115691421857) (lf 66528037642281) (lf 3440973))) (node (node (node (lf 79791760533807327459983364) (lf 11543085063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059360931) (lf 14832738501) (lf 827477)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 53332287332425) (lf 3326211)) (node (node (lf 720660063086346376) (lf 123157516910646) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026805) (lf 123709890961569) (lf 3457325)) (node (node (lf 123705863954585) (lf 1695828) (lf 123705863954585) (lf 123705863954585)) (lf 55531042054213) (lf 132506789388457) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 1306066984232058915) (lf 16643981396) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1646665) (lf 13429734148749317144652)) (node (node (lf 86321394720901) (lf 15033171975) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402121) (lf 62128917192781) (lf 1810621)) (node (node (lf 702645114753925252) (lf 131952670539816) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751783085) (lf 136903761928345) (lf 3326223)) (node (node (lf 85835946946058649289785356) (lf 12885450816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 864795044384964764) (lf 61029942616103) (lf 3244349))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 15301853284) (lf 125905692565667) (lf 125905692565667)) (lf 8560226109437932765320) (lf 69826438324271)) (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 6241820693) (lf 70927023743073)) (node (node (lf 118207768879251) (lf 126455380754476) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497287824) (lf 12839366271999406669900) (lf 3522841)) (node (node (lf 12819112095) (lf 1597519) (lf 12819112095) (lf 12819112095)) (lf 105565935550638) (lf 57731273498697) (lf 3375433))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1679437) (lf 111225898279994892218925104)) (node (node (lf 82209907429036952849055752) (lf 98966515908636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488437388) (lf 122060220711062) (lf 141303956250817)) (node (node (lf 84628054144109948558278664) (lf 126455917625396) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396149973036613654) (lf 123710025162911) (lf 3408169)) (node (node (lf 35736342732825) (lf 1597566) (lf 35736342732825) (lf 35736342732825)) (lf 869299194305052832) (lf 132506789404901) (lf 3375445))) (node (node (node (lf 110512261111941) (lf 12214255623) (lf 110512261111941) (lf 110512261111941)) (lf 8486285992611741450374) (lf 14832738445) (lf 2039929)) (node (node (lf 46730922074131) (lf 10470015004) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 66526963769417) (lf 3424517)) (node (node (lf 972865490711117960) (lf 136351656640566) (lf 972865490711117960) (lf 972865490711117960)) (lf 33539064504349) (lf 8302034753247350751392) (lf 3375413)) (node (node (lf 106113677893777) (lf 15034081376) (lf 106113677893777) (lf 106113677893777)) (lf 97926090784102505085681668) (lf 136905372803273) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 126458199326806) (lf 93469629776035) (lf 93469629776035)) (lf 99135754527527676485877828) (lf 16175177933)) (node (node (lf 95118293049477) (lf 15436144742) (lf 95118293049477) (lf 95118293049477)) (lf 1044928033423917192) (lf 53331750363153) (lf 140753327849660)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 6376104027) (lf 3457297)) (node (node (lf 121506840682645) (lf 13893107776) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956087) (lf 1612349146718330918) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 136355548954736) (lf 99517145063557) (lf 99517145063557)) (lf 647245) (lf 132507192058031)) (node (node (lf 1433735) (lf 10201194520) (lf 1433735) (lf 1433735)) (lf 59926403915789) (lf 48934106488855) (lf 70926621089857)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 123160135041180) (lf 3326235)) (node (node (lf 14966579355) (lf 14362001475) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 62129454243881) (lf 3490121))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 5436448781) (lf 9445818464107210014928)) (node (node (lf 11879456905) (lf 10469531676) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 66526426882133) (lf 3187075)) (node (node (lf 10330573015638421438472) (lf 12214288438) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12752183446) (lf 53332690018385) (lf 3522857)) (node (node (lf 53330676293661) (lf 117661166649416) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620096835744) (lf 136905372803303) (lf 3424599))) (node (node (node (lf 7379382255801213173892) (lf 12885426183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 663631) (lf 1693423836756508760)) (node (node (lf 29138736029701) (lf 11274764328) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605737) (lf 103971162662587912732344344) (lf 3547567)) (node (node (lf 50031738724379) (lf 1597498) (lf 50031738724379) (lf 50031738724379)) (lf 35738221912093) (lf 9445746396616225063072) (lf 3359031)) (node (node (lf 123705863905425) (lf 15436734566) (lf 123705863905425) (lf 123705863905425)) (lf 125907840311429) (lf 8855486620552901755048) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c02b850303361d043a187450e8e1c0437a86f90df62034429879f10821f6c3b783c3058a185430984bf09fe12e426c84f10a032c54280863d129114060b9810b0a0226cc443890713c6166452b8a888a03140436389130be22462363c67b0d8b17f451a45018d8a2464280868c8d8b19ec1508a330652269a280c901122e1b5c48c44bf84a212fc27f84b90cd6140231ec63d0cf9140628086c7097a1aa227fc4ff0b32154c31ec9550bda25622ccc90713c617bc4f344ff8b3219f225fc11f0c7a1b1458c84ff097212fc3358500897f12fc25c44ff89fe2c1c33f84bf897e1672583cb13129225544ad85f10cf913fe27f867f160d2c4e2cc855316252c662d88b090cfa166425c84d902ea2c5c14f8241146d2c5e4808201122119f64a188fb12b219e619482a08b33154c483867913c5154e33e8a108a07218441d87e7015202ac02c805b04be0d3406980d1019e0174056802b005a009c02b84630a6614d416287690ed61db438086f50df21f7440688530f3e20bc420880907861664281855109fe154a58ac8bd1192233c2f88b08960f2c1c3508b13920e2c464f185f313d11a863508a108aa709442a985970d5a2862587c9430d9a256a586cadd13d12c2e28b850d14452c2646488ad0cf222c2583ca370d42241c33c89488d43253c33ec67b1219154e2c2859d0cea18ac33f86af0aa61ac44f5894f146e246c33dc5f50cf3090414f45538cf2241c4cd89e313ce17bc2a94679942224344d08a150bea154e19486190cc1140e2a98503097a19f433d859d0d52195c31e45538986154c33c86750b0a165c2d986c70d4d19e635085970cf21a9a350c59d0d4219fa2ccc0a90156016402d825f069a034c068805d015a00ac01680070002166c2cc84090b0a194426084bf0d5a1b1433f8674889b11340bf82b0960b1f1439c80ad0152001c00181830556113a581c381067a1dec37c87450eda066c16284630a42180c227425f800a000c000812f04be1ca4580c8270ea12b1656283c495bb2a6456e868695fb17643414af58be61a3256ec9dd15ea0e244cd839311c62bf44c0839112520db433789e315322b6c34289e50be617ac48389e705fe27ac1ce86310d722b7257fca8d07912bf60eb81df117a14544f04afb873629ea57cc46f0b152bd657a89dd0cde278c54c888713b626cc56d8685082627942f589e7068a26cc44389dd0cde278c26c8a9913b60d0c4f58aa90b0e18c4077810d02161a7c47188bd0a4e29744f0851b0d6e076426b85410ad21a9457bcac10fed2bd654c868695e7161c1a14af18c461644237869e95df29dc3aa4aed87521aa2575c77f10aa1cb2574c39d0d76151c354885f14c62a02573c0b3089e1c3c42787c495cb0d741b081c102892b8e53c835095c317ac3414adf823e03ca56dc5d90d092af63d287ff90021ffa55bc8510ff12a96560882c95332a6456d899a953327ac54c8ac8953f091c1a14a99957a2adc54f88bd0d5e1b243658a9913ce27840f28aa4954309045504a9995322af256ec3c9158b2a343534aa58bb217cc4f289070c620c3435383cb151b2a3442947a78f4e2a943544811908a204254fca9f15b6266c4c0839d13d52a7e56d899b158a278454f89ea95b71b345644ad987120d12562c6cb15912a7e5648ac5157a1abc44389db13661b2428789e70d12176420989e509a618c408f813d0d4e2a7c4b347898dfe1e22562cac515af252456ac67313b92b4e1be8ad183be0f1a567c625047a2b362f9858c958b277c35785470d52216437c87df10ae1bd43c688530e021fdc55e89dd09b6131408f8ac50222238c565c53103be15a2564c9e9158f19ac4ee4ac5910e26cc1a2834706da2aa44c080f3158705e41b44ac190aa214a55fc30d07952af64f18abb8cde277255cc811108a216255bc39d13012ad64228842956717742d34ab1837603c40a14aaf8c62193a556c5470ad12aae17f81d707992aa611c824900452a9e37c88430cfd2a9637f885e9547169c4f24aa18b1a1a641a14a9f86a22a7642c8783908a1e0a54dc26d0b552a6634288871366277433989490d921a4c36586cd0d1e279c4f5834513c2266c4c0858d0b161a2407a803d073a0904123823907d2136401189071252042c086830d06e222f447181e50a620f0c530ca6109712a5e2628a9590b22a4e42287de9523188c22a4a8f83ca0f2a546c8550f392a2e3bc88510e5d2a264d981130b1e1634238840083ff07fc0634a87816601c4386884d0e052a163da871781661bc438b461d8c3a091c2c64a8381ea0d12540c1e5078d086e16b82d304360ad253fc8510f3d29f642a880c94f70bfc12d83c3069e29e63ce8a7790aa1dfa53ac02304ee03bc1b04a73802600741264a718bf21a12537c3c714db210c535c8450f4129a60cd8199011a05f40bd8a67801e02cc370884f0e1d299600786e58dce1b92531c6ff0f4d29863cf8a5f90a21f6252ec53908a9296e07a83488f8f003c22786e5107a1f1a52cc77f06a11dce428877883f31c34426877283d707e40f580c694af08c411f802294ab178c13682a094a7096c2cf4a5186860d14527c23f0a93042c011412d825a15242624a4d892e14cc2b64a4b8a56150c2b444e989d2139427b89de89d3286c27489e0949328342728a0e948f264c49d8a3f06e20e6c522c3070789) (q (ReplayFast.packedGroup 6 0xb043cf86a190a21daa31ec381067a0b0431e877a8a031a8445e8501157719bc46146a18d420f4a55bc5fd0edb19a44ad46bd8cd20c644ad80c70a2e07b40ba46a1957619bc4d08669142e17f433ec67d05411a3652b8517021605ca33ec5170d1a0f540ba463d908a1db21e9c3d3129a21d44a48955128617d433e82a10632031c0f6817509b2145c289850d0a42254c4a789510a621af4350856d156e1f621e9c3d3088b278c31e829f0be62b221e9c5530cf622744e489fb134e0f4c14f82a114ae0c6408580c703da05ba0c9c4450326016c58ac66f12192c4e0858344960b19a446741938156016c0c984450152016412f834d04a20344067805d005600a402b8b0516261d8c584c92f13ba2c54584829e962b17f43348a169627094402b8671162324bc4d0831f05362c2611d894e960b19bc2224a7f863e08ec14d484394ae1fae08580f2888b016c22287eb107719cc486481f8cda2462406c5f10d111fae014802b019e034405480ab00b2016c12f834d088a1d8c0c9825100ba015c3f584628ec70df43b18779867a1dcc3cf44638ef2118c281ca11047a24ba231c4630a051fae33984448ef3266c4f18929063e08f414d476386fa0f0a3b0c7250cf3213c3b0459b8c4a1632281c9a70b3624d2222c05b04a2017402b84450a05197611e858e8b370c7c14d444583260a9402d805d01920094222890711f2244c47d824703120e4431282d5014a0fec2c84599920215ce1c28342888b064c128805d00ae11122a1c66b119d111622289490c7a130649484bf87220d0a222c2b10889118e2fa829e888b0a7c1e9c66b0d8d0aee53f874285630ac44aa823d12390ac633d823b1269064e05480ab00b2016c12f834d04a2047c02e8057000a000c00084bf026211141e9838106fe0de40c982bb11fe1304371874d04c2118c281825101a6034402d805d015602a4015802d00ae001400186790b66161440288070e021bd43ee882f0cae1944357862d0b360ac43b186e90e7a060c29184c30cd213644ee8a170bfa1a32231c251023e034c067805b00ba016405580a9005200b402b86a10fae1f6438086f5101a1fe4337825108c622f4280c5991191130605580050ec2113458244639302047c26084630a011306002800309b6159c2b6854309821abc0c1873d0dd21d8c15886050b3a19ac2d885210a6f145c346452192b619ec51a43d3823e094405480ab00b2016c12f834d0002000c25f8131088a12ec15b818901a2033c02e80c9015a00ac014802d004e015c0128007000a0f4c1df83c30f3e1e8437a86f90e861dac3bc884303360b1419e85270a4218243018b05089e1b8c3e1874d0dbe09843f5881f107616542b988090cde14dc2ae86690cba230a583c6c90d1919764ee890d151219742fd85fd147d19760ba820901820a8414f833502ea05cc10480bd018619d44a38397082a1a7c32e843a8ceb08c40858617937a008a2b9c595056e15cc30b85370d8619d427285bb0cfd15ce3048527077e12ec0c485310c2e19143358573117a232445688cf118e17d4527c511149d15ce2b989071222244c48c85130be2293a2b9c57316221b1e36385f512a915ce14f863d0ae6145c2898a2c8c7b252412089e28ae70a8414f817502e60cd405f80c1018a082431e867b128e0e5c20a843b0ae61a7a527c6cb0d1918f64aa89c90462293a1e9c11f04a202a4055805900b6097c1a68001000612fc098844501a2033c02e80c9015a00ac014802700ae001c002863d067a2c0c3bd87c30f961be436f86ed0e8a1db43f5881f0eca066c162844d0c0619c4128811f0ce6230c3048527056e062430b86450a6e1574336890d07a62772362c6cd0d190f4e54483d30bea1b12544c517142d0f4e150817507a60cd4060820887a70f541e9869e90c322444f780c68e4712b42bf463d823e094405480ab00b2016c12f834d0002000c25f8131088a0344067805d005600a4016802700ae00143918521160a1b8c3a682610c7a140c33c88098c2216cc16288090b0918f602d8001023e09440548059000612fc0988057004e00b4014802b00ba033c06887230a6219bc31e48098eda2114404484192fe21f4011463d8c7a21044a48501928614044a9484188c6241c4cd89e30fcf0e243d9c2410685118e231867b0ea3244458b875088c7289c23187518a2605d2391c19b0e8a1d1c37c86fb0fb61dbc16286a10a06184433cc9dd121a268433c8a148d4312e426c84db09be19bc58a86a11292256c58789550dcf17c434646a182ea2c5c231867b1619118e4d38201144d111606880cf00b6017402c80ab015200ac014802d004e015c002800308861114231837903060ac427fc73d104e1d8a231c6a10dea1e7c1e184ff067a1dec37c87450eda118a350c7430ed6118e0cd8463058913fe27f82c50ede1bec3a3819b0a6614d435088c28cf317ec33c46a193ba283c4d085018a26140231ec8bd119222b42ccc5f51611140e35089dc8a0308040ba44ff8c2a184c23184ff03361d1437c87db0972136426f8500897f02a4055805b01a2033c056802b0052009c00380050006000439187250e4e1ca436f86e30dce1ba439c87610f8a1fbc41187510f660984581844d03062c14155837910c21f9c05480ab00b2016c12f834d04a2047c06880cf00ba02b40158029005a) (ReplayFast.packedGroup 6 0x19ac584c9190be22c2240fc05b000201744838059103e22b2595c391046a0d22594c2470b352c9e33688fa903f166440f4b1f846a12fa582c8510e85000602e8059000222f458f85f50bfa2c144644b2587222c8e310869e963f01640008b1f14fd2c86136829e963f0164000805d117a034c0678029005a1f66461868909b21444463853109721f6437a87f90ada1abc342477f8ef20f32127c6731185000602e824f15aa0002127c0010cda00043bf824e963b19cc50b4b1b889a10e421d83fb09652c6615d83cc901319c43398a10849f000412786731511093e3398689142d0006127805d158e0004404824e908f1bec4234b1788a2121c244840308690b3633588908003093c02e8ac7049e015c00082cd000d221620784d28fd729b41e642cd84760a8c33482cd0f950006127866900011df633589bc8003093c00080c900ae001c1df877d0f9619ec12082e5059e0cd23bec2a304821f2a127c0d100ba00ac0168027049e1df444385fd114d1df63f589b3129227a4528836d0efa0e4449447eb8bea17f4194c7eb1469093e02e8057004a0ca4127888512922c5611d84be910b20344ad8a1704760a8c166868d8cde28d2166c343059a1632194c88500a6015443a8887114e19ec28b876e849f009402b80c900ba047c0bc8001049e0efc34689b3129227a45288329053e0b9419a88438d921a12346c11f02f21a3440689d51086256a588c5a712ad1a3601280570192017408f81790002093c1df829f05ca0cd4346880d0fd719bc50b468d901a28d4167c6190b19093e15082a300a6086412789b312921fac011424f85460a8402982cf0d1a19bc127468d85460904406895a849f0a8402982a3049e27243468a34859f2a244a7867502e5000602c805d00020b3c53fc8cf0cd6230a194ca57067e03ca167c8bd0bfa22dc10ec6cd0d09000602e80011336087411ec66b1341087615889ac800300040c4805d0192015c01283291366221c10e8949047a19b44f4423d80ba009402b80c9031226cc443821d129208f42f982ce8a931b343434503840214540ba423d80ba009402b80c9031226cc443821d12920c7c151823d059f19c44f1421d863e29fc11d8385059e0d0410e85488653000402b83290cda140a581c023156f0f941f384388a07140c404c5f5100d0b3e16782d108f20292403c6690f9719ac5084503863e0a8c11e823b0cd22552194c05700020ca4281877f8bea17f43388a348a070c7c15b82a30ce219cc281432980ae000419485fd12b6229c4ea836486530c7c151823d04760ca44aa477d8be617e42f389e313ce20244f2463d867618f23a8c2e70e9306dc06346ed8d962692371c26706c10ca633883288d7b1bec3be444d890e122421d40038dfe1d22000c05d000626cc443899b12520004226463d9366221c226c94906cb0e24528400380060d9218cc319018d0d96158892f058319ac49d418386da2942001c11f01a20324015802d004e015c01282c10002250c001895503062adc127419390a2201a0c1c875129a1af2001c003000f19ac4a740038aa6256a000c381032603440678059015a02ac054802b0052009c00380050006000431e833d16061ddc3e287c90f961c0437186e90dda1dfc392873d0eca04bc226834f06ca060a194c95b161e14da127c2a30542086412742c18ea20b0419485fb0bd22c444e889cd10120de44bf4b1196222944451889f10120de443e4b1186da0e244d5880913512946528876b84620d0a33eca3f147620241bc8992865319f41f283e708a626e44cc8439086e144c25983890da20ca43b1c3df02da0d1233ec1790ea20b04334876300a6220433e88a68ec7210c14f82a3068e0d0c085836d004609a43b1880d13591d8e1588329147e202451d4751848217d42c6867b0bea090415182e50c320cd41a6c38906850b0650882b10cd628d2158c51704bf17f4344419381a2033c02d805d00b202ac054802b0052009c12f834d03260ac448382c10ec623ec3b588f90ea22c2658a8912903f2464406c5170d111dbe21d843908d2100a3a8c2470b3617c43a3c9190b3319ac48644458df21fea160c05b00b222b402e8907023e0344067802b0052009c02b82c111f2111447d85990ce2244a363c5170d89166602d805900ba241c456844511f6207c2a9c5171019111648684450a0319bc4894445848e1662160c751121a14c422282c103361dbc41a8746888b0de447f43d386860d140858aa88563064c05480ab00b2016c12f834d04a2047c06980d1019e0174064802b005200b401380570a020f4c014802b019e034405480ab00b2016c12f834d0ec6094402e8057088a0ac2231ca6d079511163378b08856300a401580cf01a202a4055805900b6097c1a6876304a2017402b8445005200ac06780d1015202ac02c805b04be0d343b1825100ae0ac436385f512aa19ac2a942b180ae0944014802b019e034405480ab00b2016c12f834d0ec60ac414f43d380ae009c01680290056032402c805d00b6033c069811f04a202a4055825f01a20d340c9850107a619c402b8027005a00a401580c900b2017402d80cf01a6047c12880a90156097c068834d032614041e9867308c52b2611e859a8ef71c9439cc84f0e710f4e1e988af116e29fc45843d387a619bc58845018c7a14043b5c37f0786))) (q (q (ReplayFast.packedGroup 6 0x2efe28b85fd00fa10e25dec39b07862eee53c8bac977314443454bb7824a04845334bb580d61274212475b8a82135a35ec6bd0eb52ece36c8bb18a0e1a1a5d7c6d714e12eb609483509757101c2d04ba986460c5c06341f983f202ca5d3c4f917052e9636c868696d313e45b44731908a1cc239bc3d314311bfe37f87368e1f1c3c0594a8b867a2a2c0af4ba389f60c1c3f54ba1880e167252cc1bf030d1c06380812914b12e7e3d0878315a92e762f28682908f211c3ad4b9b8a221a1a5ccc5170d0d2e5e27887ea8df71bec3ad4b9584da2d025c9c26d06b91fae36081df0fd619fa5b1c21915c929d600e80ef14ea0d84177835e87a70f4c5aac66f146d1bf6236846b0d3d0f4e1e989eb13ae282c22a862307f6162c2f88b5487a71bf4349866f146e2d8c3358a430d9a1b2436589af148228bc27783430482246c11083d2955329ac1484759908a1d621e9c5d11152275c1a283d301ea2df44684a91848e0d2237ec6fd16a9297607e8b688dfb19bc51b841716c6275c50588a90d0a17cc2ec85eb08261a1c37e89af07122a441a1834507a6146c554824701de135c2ac80b70182071419983d88dfb19bc51b89d716c61a142f58a410be6246c186868709b222a437e88d10a2a28bc24e86c307a60db41c988f703be14c41e68735957a15b237ec66f146e275c505845516c61a142f58a410be6246c18689950d0e13642ec8a3d0b62188c0358b9312f229741b6839311ee075c07e8b4102be094439a828f0dfa1d7252eca0b13ae0d0c1a28a5d044203d45be8a2e97270e6c12d8ad515de0a3a5c8c6c914e12e3e3658a2e971b0a445c5c3cb14d729ac3ac4b898d0a1a4c1a24b87893a079421283cb170b29ac3dd4b83893a15b25c0c13f06c12dfe1b981d7078d2df60f28b7b861a01ac148815f16f31d6c41a873296ef0e4c47b497f8d0a16942d586c912fd2dd609e84d2837713cc0f2815881e303c40dd4b7389de0fbc25c4b718d9a26ba5b7c50f0d0d2da60ec8b6896db14443734b6b89ea2da6035815e96cf14543434b6587161b3434f4b638ce625725b0c13d06bd2d7e2ee858c96bb0fec2c5409b813606925adc6270d3d2d66311858c96af099c1ae4b558cd6290a3e4c37107891ba622786e90f912d4e08f888496a3028416b4b4b84ae0e941a741bb8376061a5a2c8010e692d061b0835d023e0e640ac8b3f87862cce535873083ff07bc0ff4b1789ee19fa586c5d1093a108a584c4fd0cfd2a461c48a9114bb297434f4ad7881e176c2d54ad584b60d3a563c04900960d4a53fc5b904b60a22106c20d08de115252bc39f0d720f12529c5eb14a31b5c34247dd90aa1f724dec5f304860a7a4bfc2f10c811f6647388e108a90c6e18d80c68f870cb418e80c68efb038c17480c68dbf1b7c3e1844e8e8718c42a386aa8deb213c37046f18622128c32b4675882a17a4208420d8d3e187c22a42078c6216fc52940d1840e02dc10640cf81a2033c1e545fb837e156202ec42101a6107a02dca150d9e283a02cc3a906a1000602c805b0002166202cc05b00b20004456805d120e246428b8b090d110d96318864c8307103c26b40298f8a113a000c00100b200a4067805d117a00b40698a7f000e219445d85fd0fb22d2c4554007918619cc45840018306001c00082cd0cd626844de83648003060c02e8ac7000e0004132c111004f0e4c1a24001800e060c166800106da1df4528400184ca060c00080d3019e00a40138b490a1a144c26c81970e861bd43fc866b141e2834360856b0a8e2862132c00704ca17ec434837310f917ee1b685fb11c229422fdc36d06e625fc528426583060b340128057023e001c3788173021605d40c1800101a2033c0648029004e295c47489bd0cea008c56a86c10d7e283c50a81ef0bf6031c132829e94af19ac0c146f193721bc23edc3a9135d1d163ce87010f160da237cc39f13291bc622685f5162d19f6395844f0c7b1bc43e640078306001c33681828a43151c35441838002047c06880cf00ba03240158029005a009c02b802515ae2d140c1431582220d120c1c183062a18f44cd43158562229c4ea83651359060e586811f167e0ac450b8183032e1d1437c87db168205d40b9810b15aa0c540f78b32862b229c4ea8a5700460cec50380c704ca148414f829b0bf617a418a867d12752d0626c8513097214c4516418393aa229c0c14b1987320d7a429c70110a61aa256bc05d15ad2b5658c81968003015c02d811f15aa01744838059115a2d0447d800111a604442cc89190a2e05ca5a6c5f70d052d0602d883b15ab01645a08ad500022d344554b4f821a0d125a6c86511762d2e1c983450686043452b4b478bfa293a5a0c11f00ae2b545a5805d00022d1c33589bd11222d025a5c05700ba047c0008ad5168e2d2633588e8968f2cfc5a2c11102e62d1428b8b42968b26cc4438b40968727544538b418726294259fc8e3056223d2254c4a90afd2b5659d8ad4967b12b4289857e967719b40034b3986f60dbc4904b3786de236a59ac2a104320a8a56bcb1d05622b5a598c26b018d2b5602e8b311292017456a4b3180b22cc44588059049d2cc659885f50bfa28d4338895a966728b435d8a429663203458ecb1d12b52cbe404894f0cde2552596c233053d207e33589188003016c000890d00b6000402e8907103e) (ReplayFast.packedGroup 6 0xd9a4e8c883174527364e489b7119d272607e81d7138b27141cd892113020bfc03583cd1666057a4e2c3c70f3a1e8453b87670e6205640af805f00d601944d889d9125226044e0c883174626e6129834e936f22bc45a88bd05fe0e6c1e2879d0f461e9453b87210ffe2b544658999118e14c44d981df0ada127446649b38d92177c34149998d9615fc3418afd091e16c42ef88c9119a259630886568d8b261c4a788c3121a285c4b588e9125e1b1448289a1128f0e2436683bd8d3e08741ed83df0cb20b9c1de8927816e0cca482c4d906f227b44dd839b16fe075c17f879d0f421e945de87670e621d6450688830a16141c4ee8a0f00d62da40ae80f9120a22345d14905810e127c38846c5925e23a448688c30d8a22442a489a091230de41cd8b7f03ae0bfc3ce87a114f62ef453b87591426283444889dd1432238602c88bb823e2922448c06b09f2283c365868315fa16c4508888b84560a42362c92f11d22434461888b003a22444d083890d8a1b341a1869f0b0e0932448c37907362dfc0eb82ff0f3a1e843d28a7b177a29dc3b387310eb2284c506888311222774442811f00b22862448c06b10aa22361298223050d222e47483791186045c30b820f15b226841cd8b7f03ae0bfc3ce87a10f4a29ec5de8a770ece1cc45098a0d110621544ee85e5081e1c4c2d5485593da26ec035815f02ba215407c8ba291070a9c1b34855810e1c4424784a1093e283c02d857e90a324244818a66909f270c4fa889714cd029600f8616807700ec052484d803e20723b7cb1b0edd211627c8b7c907b006453a40239146008a41ac899109920ce4328844904f229c41e482590f220d240ec8811065206e43a88268c2f224430b4813912a2092400c89f10391fd6434881a8fe7227440947e9915220023f1c86d0fe91f3e43887f28f37221c3f44675891219d222ac88b0f9d0116022879a87cf01541f3441589121052208c4890821104e2448412881b22343f143e389020f8a205c48108151026240840887c70f8c206440b87c6102a204c3e3081100860108454802f005c22a401f803e1152011c9d1004521364e28022908b22ec011483d93aa008a41ac965004520ce4cc8022904f251c01148259382008a40ec9cd0045206e470802290272724011480193ae008a3fac90500451fce49380228fd326cc01147e39372008a3e7c9b700451e6e441802287cf0f9c011445388a6008a1f2c3e500451bbe3cd86ee8e7f1e6c39f472b8f361caa383c79b0e0d02ce3fa80b2801f1fd400747bf8fea1fca3d8c82710491d3e41e874e8e4f20f439347a9907a1ec2014c84f00511b8642786e08f2b213c3ca470b909e1c2a37bc84d0ded1d7e3d4875e8ee31ea43b84031908a00c23ddc8450f751c6e428871a842f214410b46eb90a21baa3c6c8510f191c4640087108f7b20043f1474b90021efa38ac8350e291c8641a88328e3f20d4409471d906a1ef2292c8550a49181e40e86068e37206c30345258fd21492233c7cf08cd085e3a5821681af1c7406b47198e36035a38ac71f01ad1c4639080d68e1b1c6406b40b38e2a02ca37bc70d01651bce38880b280631bdc01846eb8de600c2007c6eb001d1bbe377800e94d30de45344b7d8ba22df253ac01f14e92e8e0248bb696f717445bd444f890a113a52ec4ef14b92bee1bf8ba2841b0f941064ab786e22bea3b7cab70edd2a1e0238a8697f713845f946f18d861bc23a1c6b70e85292628588848ceb0f9c33a467b80fa19ea131c04b04c504be024812e84c3012c13044a788fe129a1fcc3e107f118ee242863a8aab120c2aa4551890615421fbc3e107ed01c6023807080df011c037406d808e01b2206c04d0819102e026840a8813013420444a588fe1292099c049026504c602481308efb12343be440187ca1002040c04f010101fe027807e8963121c25844b3890e12ca0a2c0510289051e0288146828701440a1427780a609da13ac05304e909e6029827889bf137c524455989161562320c48d0c81156e245855a882b0f9c20a441187ce1042321c48d0c85104e1f3841282d7013c0b545fb891617ea558c05115612fe6318859e97ef135c4f94bf5881e16925f9c129098913c627880b297e304c437ac00f0dea1c92410c17903491b86370800e8f8b03d40d1479384b60a323c5c7a90f251d9e42a878a8ea3038c3a846e5827e0d7a1dcc181001e1b9439d43b7877203041db444f889e18ec3e2884f104118f6157844f0c7a1d9a23ac541099900260c08009055d0b4e23a847705a52fbe09e84ce97b326145ec446b88d611d43314bed8a9e15345734beb8c5616ba5f4c0b9016e0ef209dc13b0aae133a5f3c48b090e15f2389c251069d135620784d48dbf1b7c3d544f1904e1c4a26fc4f109be286a5f2c98b132a151c4c4440387ca100a09bc13709a12cc61af835d02722cc25f1c62b0d4d2f861da83b3018d2f7e193831897bb00d40b74bdb8bda162a5ecc87d018d2f5e08f8bd58a82134204cc09903e6069a3d6c83d0f592f4e08f8405098d2f462ed85a48e0b20f43824bcf8b7a101c20f8bcd89861f743db47df8252076426284458ad211143ef4bcb863e0f620b5c0dd006605ac03f4bc98a0e13425e3ca7d0ea92c1e2fc8b068f9b1f342274bc5893e108a3a4c36106be0bbc3a44bc3873626525e0c7fb0ad9)) (q (ReplayFast.packedGroup 6 0x188c3464bb78a8215a21dec9e90a3a01ac2bd85d117fa0a443af885e851b106c146837911ba1b341de428d8836136414686cd0dda23742988c13135e1f7e28587df13450a3620d84d9077a0a34288850b176e30323efc5470fbd2ede60785310fbe27462a383d2877b235c1de88dc883725ec4a38940851b136460380fd09b20a344e8841b02522eda4e8c129133601ac5db428d89b230342838c0f18260a3420dc06b077a2522146c1d90a6203f40af872d0e5e1ccc3988767160a297c37d87fb033612e42b4856d010e02341f08483051a2524439841a851b0e2434283db0b621cdc1cc828d13a23052609c1d90a6203f443f8997133a266c0358b690e5a1cbc39987310ece2c1452f86fb0ff6066c25c856d010e106e20d828d14d20e961d28882981f26941de8952981b268c4a883bd87120ef2446c4d9139a0bfc2aa89d3140a264c47a839b01fa075c1e2879d0f421cc43f7c15f138205622aac2ff139a13642aa85110a161fbc46d88ed11d607945de47ef85fe03f40eb83cd0f3a1e84398815f02b204a44c489bf13e20e6c4e0455585fe273426c89c911b6219c47288df11c60e6c03583c50f3a1e843d28a770ece2b0439887590ffe2eb444188eb0a0e23b40f289c502ba03dc0808125095222340928ba314ca127c3f7856d0ad614a42aa44a986ce0da435482a90a460ee20d5c6c500c2303c6068c13035625dc2a48960835706ac27a84f3184626b44f48a2d0da612a4614c021003e209a611c6870ddb1b343764c139202152448c4c0d9276152449141ab981a06aa607c8b70a92233a606cc0d13260de447a4c0d981a0de460741ab9826308c4c988f501fa06aa612c72d0e5e29dc3b38b05069e220c0cd8253010e29a20d5ca05114a274c39b83a9184a305402c805f00ca1e043c3878d168a0da41b38159035605f41548c27854e299a612c11f0252288c26888850a8228ec3548a9d15a9308e60686870d9a1b2c4cb899d11ba26bc4d280fd0a62076460d8c1f184317c460c4c1b982a306c09489a2983f0ea402b843d14ee270402c443d8fae1fdc25c856d07d2123c21e49c180ca017c53b8767138130761298ba298370ea460a815f023e1cb453b8ad5149226a260cc66f134d305e30486110d3e269c1c4895493fb16c4147825b13f9304e608899311ea03f44f4806b140a274c39b8c150252304c5114c1582b62bac02c4c13875203f4035811f09a21504354885f10ae1e243c586ff14be0d3c441836902be094c0c781d517460fc425c4c119812303e2a488dc981b15244bd4c0b8f0e1ef42634c098d0e301e07e86cd0d961b244cd89a5135614c40ec8b69178312743988bc0976f056c3968a77176d0a36129822305192a162408a8507c5018636289cd00c2247c4bb88fd1166236460384f509e6259c4b786cb1809301e17f81d7079a1e943ff87a10e6203f40ac815f00d6259c6038c050d9625bc4bc85311559301e08f896d180a1b2c4b7853117aa15a2602c6e7180719bc4b84061939a018460188d511b623d445588d305fe0e6c27a84f3078a238c476879d0d9629dc3418ad50bca23c2601cb7d11f223fc456891907362dfc27a84f30f46241c48887210d961a0c373857f0b6217dc489848f122e1844600c3070cad2df65be893b124222bc1cd8b7f09ea13cc3ce8929126629dc3658bff95aa1a0c2f2893696fb0bfc5be88b5119e0e6c1e2879d0f4629dc3908ad51196266446384ef09b622f446288e111a12df617f81d709ea13cc1e687a10eb225944c9898113161b2c34186e70bca26344c7822b14fd259617f81d7079a1e8c39087a10eb21e745608a7709e6138427a839b156e25945be8a231476103c5fe84cf023e01645214bfd8a821aa45214b7d89c213cc5be8bb780b20f4a5bec11f02a227f434186cb1436221451449fd8b6217942f88291045628c24b2c9e913c22794365857f13661a0c57e848f13ce16c44b289e2939b273446a837111b5018603089fd11aa236c47a88ab11a60bfc1cd83c50f3a29dc5d68ad511d623c447088f693fb27f447c88ff1212240c456891907362dfc07e81d70f3a1e7c3d087a30ece2c14398872102b2057c5be89d7011a066c29889110d961b9c2804b7d860a021c069819b0a622444365857f0d061b9c25685b11226259448b49fd93fa22bc45a88b910c622fc46782ff07360f143ce87a30f4a29dc3b38ac10e421ffc56a8883119626644d988c7119a14c40ef8a4d11a215b42b483670a96151435384a30c0a2b9a4fec0fd03ae27f4490839b16fe1e743d08a770e622eb456a815912622d4c49b49fd83ae03f417f83cd0f421cc40ac811f025226e44c98a23156e221451d49b993720e6c37c49b981fa075c17f83cd0f421cc40ac815f00ca017c3ce8a77109e26e44c1897d1746095c1a7484f83ae03f417f83cd0f421cc40af806500be05643d287ff0f3e297c3ce876714ee2adc44189b9024a04845be884f0d961a0c2f289fd13962e8a5bec0fd0a6215b425c847f07c22e8a030c06111aa236c47a88ab11a6238c17f8371073601ac1e2879d0f4229dc3ac8ad511e226cc47985d10522088411588ef1637176453ac58f0b1a11c4200406180c227361b9837f124101864e688f911fe24244818907115a0e6c5bf80fd03ae1e743d087670e6205640af806100ce275e4e889d58552) (ReplayFast.packedGroup 6 0x62445788b505fe0dc41cd83c50f3a1e8c53b8ac10e422b5446589991177231c46880590d521d140d985470a8a03b40c0877b02610ace34386cb0d9222ec1cd82b310d224744a7895312ba25643ce87a10f4a0bfc1b881e514ee1cc43dd87ff177a29ec02c84b512a2255c08f8c379492252245dc921130e262c4ca899105fe07941cf820787961e743d087a514ee29f439887bb0ffe081c4c784b511762602619c62b17e922ee5d683511176262225ac4f300d6174424e8b6b084a12d42b642b387260d2c1cd88690f3a1e843d18a770ece2b043988bad15aa0acc5618a19144a28bc51e81e509e6103c61b80f503462ac42fd84ce95870e6c56a8bad00b22b1c1a786a70d52047c090812504ae1ec44988a49126d1ec6242818905fe0dc43a2836702f2148c15581a50302020c39e87390f6213c43f6863b00ca078438a84a30aa10ace1cd88690f3a29dc1c9884f05660f4a55fc5d10c12195a434c1ab126624e43e2c1e5157d0ace1cd839300b22eb41a7811f04a20acc4ef8931143613d41b8874503ca05e43e289c485670e4c26885410bf6156435481a3034a030405b885f01ea043415980a714c6114c10f8221035621a252dc2ff06e21d141e281790f3e06943508083058921a64948933108a24e23a2c2ff06e21d141e2484f873624bc50789dd05fe0dc40f284f9078a27143ce80f50ece2b0c0d147c994ee2b52362c22114b506ae17f87c880c30d2c362884f0356018446085551259213e4e6887110fa21a4432839b111a259442789c88fbf1b344d786ed0a6213643ef8c069783076429884f3178229725dbc69f0c4e30a2442cad515de0a223b0c3a91866016231ec76109b218f450b88cf132623d44ad839b01fa075c1c88b1f16fe209c3ce87a10f4a29dc39887ff068a2eb456a8b6b01de288c51d89e90a0a103c51684d70a622eda31ec4d90c7a22d445888c31172218c45f88ab07360e441b98c430d961b2458f88c711a22334419853103be0c3452b80e90f3a1e7c3d2834514ee1d9c5828a5f0ffe03d41a78369033612e42b6825704a605ec066802f14cd18f626c863d09b2221446d894101fa075c1c88c3f0d961b244c58995132214c41cf830d079612fc3d282210ffe21142b489810a162f92442c4d90736221436586c91876235c47688f30722079418683cb0f3a1e841a28a770e6203d45d68b6b11d6311628588e298770e6c0eb8b7f18731e743cf87a10f4a29dc52f87310ffe30d2442c88511ae0e4461d4885873603f40eb8b7f0f3a1e7c3d087a514ee297c39887ff175a2dac4428391186325242858950910b03f45b584d90d3e189c61a8021003e14443cd463d856e261c4a789bb13da23a41cd839106e6075c5bf89d70f3a1e9436586c914ee1d9c56087ff141e286450a8a4d06ce0d3c1b486a705be1814129817f0c791d866188761119e264c47a895b073603f40eb8391163e2dfc413879d0f4229dc3988345175a2b545b580ef144628ec44289e88ec30adc61c88b5116222ac1cd839106e6310c36586c9118e2344466830d14ae1e7453b8767158201641a7836906ce1a9c354825704a605f40bd8605055e151c3b0813098871a7c3138c418042007c4194c399872236c4a080fd03ae0e4461f86cb0d92262c4ca899109e614c41cf830d07961e743cf87a10f4a29f452f87310ffe081c25c8b6902be15b42b4898f07d2260402b848f17ca103c21a4c3f8d3e189c61ec021003e210261cc39b1872235c1c88c3b0d961b2447688f711e60794279830d07961e743d08a7715821eec5d68ad500b21aa447588f1023e150452484cf11c610140358b0c98771a7c3138021003e1fd261cc8e10d0d30de5a9815891c303f40eb839b16fe1e843988b6b0f3a29dc5d68ad50f4a1ffc3cf8a5f0d962f5c61a84f3143628a44708a2e986b03f40af815900be019461a85310ada12e423f83e1186530d64e189f5186730741a74bd783ae03f44ef89e109e614c40dd8bd70ad130c64c3894f1186285c474839b07222dfc3ce87a114ee2b043dd8bad15aa283450989b3142a275c3658a0f14320164354811f0a82292426789dd080a30be03584f91619275e34f8627014b008405241ab8d8a06ac4eb88fb11fe23f44698919185a251c4804c2d915a03f426c839b03ae2dfc3ce879f0f421e9453b8a5f0e621ffc5d6815f121e142c2838907122214c42b6841d0971275e0d586c513ae24ec48e88af123e308c4a389229847235407e892109b227341cd89c916fe144428587a1126624c439881290375275e0d586c513ae24fc4bb88b312be23644e8894712c127461bc80fd09b20bfc0eb83cd0f421e9439887ff02be01ac4b385110a1625bc4b6853113a215a24ebc1ab0d8a275c45a88b11156233c6098947116d304e1cd837905fe0f143d287ff09b2304c288850b118e231429881df0ad2151c4684c1387360de417f83c50f3a29dc56a88cb0ece220c3d287ff1582136445e8c13118e141c208834f04a2308c1e94c2b820a02341f8806304521baa611cac117d61a9a609c39b06f222e429881df0ada15a4248849d11a20d9c35385450556113a4ebc4d90d8a223414689ad13a62294502899311ea256c07e83790712304c3698a43145a0ea429881d9184a057c0ac805f00ca30741a787810f1a275a60ec2571839304e34f8c29181f)))) (q (q (q (ReplayFast.packedGroup 6 0x152c2a283cb06160bec18689591442228405984f10eca1cf4075836b0c0a0abc1078023021a068c55884d081d70604075812102b10016242839b112e270c515830d0c6618c431783cb039e078437b80b309e21c5c3d587650fe21ed400285510f9a138409484c7081601ac2e883eb09261092002c4430a3e148c1b582af000a094c1098287051201ac0aa81530b920fe425c4845941e1f1450a427f8e6e0e6c56a8bad0d921b2c02c834f158e047c092825104ae211442a889103ca13cc1e5830b061a0a0413f8a851402273c5108a39183a292408089e702be0fc445dc7330e3a1082448c39b069e095c02c8125023e2b1c56a8bad138627d450d8a291456292418689e1079601ac27a85d103c2052c3b084f1150a0fc43f884210f6e1ee45608a5f0d5212e428f855090ab1b243ce87a10f4a2b0439887bb0ffe1a9c354862b0a8221540f284d11442287c25a85a70bca277a441c49715cd215636584d1143521165078a15141a284c0f2830d14920f2c4ee879d0f4201ac27c8ac10f761aa45868541080a133a37cc69f0e6e182431386210c4a211405386f90d0d21161cd848b090e1224501857b061a27dc0f283cb0f3a29dc02c8bad023e2fda37cc39b003e008401187f3061a172437c83e700b22eb456a834f023e204c40082510a0e135c2d785590182190237cc78514ee1e0c390879d10b2195c1e586a9091e07942a0857b106906b603081ad11b626144c388b51282075c31e8391014e1b2c364898b132a2644279839f061a30e41e541ad80c20e6c0d688b11172218c46088ab072218f41b98025014e1b2c36488c711a223341868a570f3a29dc3b38ac100b20d3c1b486a9036603b4129854717e106b603082b7035a1b2c37c84d9108a18f401280ab1876235c427c391048a0d0a422c9ef1876239a37cc6c90d960e6c15b86f90c7a009405588e111da23dc47981e5061a0f2c3ce87a10f4a29dc39887bb0ffe2eb456a8059096a23ac478811f1492238a055c39b111e26ec4f688e914320dcc5bf879d14ee1d9c56080590ec20d3c1b386a7024202ac1298605001e1d9415746f993de238447341ad8736018434384d9035a18f40538391129e235c07e81d716fe1e743d08a770e622eb45b58c308aab142c4a441ad8916121c4f788e70af630ea053c69f0c4e005a030c061014e06b42aa8940835b06b42aa88b0835b06b448e8555872604540d3803906910ace3dd87ff096906b61cd8025069606ac3ce87a10f4a29dc39887bb0ffe2eb456a81ad0d961b24159855512ba28945178a3d14820e4c08a81e5096a068c4f58ab10bf6103c62484ce8aab0e6c0d5879d15821d9c53b87a306e206243d88059158e0e4c0908125128a12a2159c39b03561e74560876714ee1e8c4a78a1907261ec20d6c39b03561e7453b8ad5035a0e4c4ab8adb165d06b61cd81ab0f3a2b043b38a770f461ec439b40a7939a029c46d8921130e22d40eb888d01fa2df44dc89c4814f2734030802500220e6c0d686cb0d92029c45788c31172218c45f88ab118e233460981ab16fa077c3ce87a50e8a29dc3b387ff02fa05fc1a78367149a094c15587c6814f1b2c4e680a711aa24bc61d8c2316f9029e2aa80a711ee238450c40a787361b2436588690f3a29dc56a8bad15821d9c4e6836700b22b1c154811f0242049415988e1014e28345248a12835b0e6c4e68061004a00440d688af118622ac60981ab16fa26dc3ce8a7715aa2e7446541ad873627340d688d5125e075c5bf8c2301fa2df43ce89c514ee2ffa2aac555120a23a20d6c737073606ac3ce8ac10ece29dc4e6836700b22b1c35386a90552048409284850a820acc0d68555120906b61cd81ab0f3a29dc56a87a10eb20bfc4e685790d06029c2f289fd13962702053c1d7073606ac3ce8767139a220c3d087310f4a029c0d684f313910ace46f84a8835b0bfc47489dd11222152053c9cd141e23b44b289c880c301840d684510176030c4a680a70726069c0d2810d030d06b615981ad1242261c45a89410df20bfc42286cb0d92262c4ca899103ca081a422c39305fe1a7c39b8c3d0c3e188c2368479132226340d381a5045603d40868187037e15ec4c581e5108a0f2c4c0879d0a162b045f286a8835b06241cd884f115e22c445c886303560e4c3ce8a77158206b436588ba835b0e6c0d5879d15821d9c53b837103121a7c39b86090e8a016452d80ed035a08a4254484f87360acc4278393123a253c0d5879d0f421e9453b87310f761ffc5d68ad512a2255c28585071292254c0f284b512b22b0e36488718bbe1a12427c39b10e21b2c36488690f3a1e843d187a514ee1d9c56087310f761ffc5d68c4915861ec4494884f126624e4625c1e50969312650c8a25145e290428581e5096a27aa3d8c39b06e2220c56a8bad00b22b1c35386a9024204943d8487187361a7c39b887114ee1e0c3ce885903561aa42a089990c3e11b42bd88689333007c01087ce90e30e6c5d68ad500b22b1c1a78121024a094412b8871125e24c449b850712660794623850b10d226644944c478bbe187c2d5801f00420f9a4ccc79d0f421e9456087310f761ffc35384b50c5624e42ef85a690e306ac3ce87a30ece2b0435387b10d510ace4cc82b300a20154438887d05fe0dc41cd83c50f3a29dc5d684d3112929ee11083429333) (ReplayFast.packedGroup 6 0x13cc2aa89590c7a0db41c688d7051a304407e81d90a6217dc6128c1f02bd18f64a6869f0c3e1ba22aac34b128e253c279891d1296251443982bf0606073c2aa8bad15aa01641a78c0d12ae047c090812504a629244a4806b1782174424e88d7071a1a7c304865710621c843dd863d161a078c54245558696251c4a787850f0e1e0c38e8b450ffe216435486a70a9615142a3862f181a1be425a85550d0d1be64a6894b128a21cc0f1870f0052115c374c021003e005c40d4061801226bc03089a513420afc37489ab0df22eb456a89a309fe26a237cc94312460d2c3c188590d5215042bc828d07261a7c30c8c188dd3248c4d083030df22eb456a89a30dd226a428385d115fa15fc2bc8c17091e150438cc657154a1aa237cc9230606250c1a587850f061c8442c86a90a8215e42bd828d0a22123c1c9899b029f2afc34f4061935e0afc4918943134213cc0a7899f069601844d586f915aa0d3c4d4825113660a341c9869f0c3e005c62346f99286267c4d087870f062d1442c86a90a8e1ba452e8b6b11ba03d41c981a70d3e11e430c83490042005c12646e993461a1c285899a80c326744cb887f0606073c030414f933e076446e83930d3e1cdc0a789ab0c3e12a6010801f002e207215fc6cd0dda1b244d0887f132e267449189ab09e626bc18181cf029e01862548bad15aa01641a789a31352047c09082531492266c03585d1093a018431e86fb0e421c5414882bf0cad18f624e84f30ffa1ccc42d856d16d61a9c294852f020218bc3e344a98f0a1e1c3c1871d168a1ffc42c84b50d521a9c4cd85470c5618c44d189a903a3103c2f285a4829f073c181899d132e21fc0e881e30e2e12a45d68ad500b21d844d18a851352047c0a782291492266c2e88b0d05221d7c3e044a9860626744cb87850f061c8442c86a90d4e15142a385630c5618c431789a313521f3430986570b6217445fa899a8013110c16580090d9a1f6a221c943161e25341c58b650707029c3138021003e206a004c2b707220b2c366800913410b2e1c8869f01d60f7c16584be81d71a7c313899f014e008442640098d9a1bb43648997133a13cc4d789ab0706002437481cf133a265c43f88dd01d62eb456a8059134626a408f8a49133601ac24e8061061e110c5b580f50346069c0bc808306d21e3438c44438e5a1ccc3b3871506d2020c410406180d6016409284f30ec22a14080806081d713cc3c087870f0612a43c68b4510b21cf41b486a90362148c0754009839e267443f81d903a2078c27880b30e2e1cf43b287b500122eb456a805913460f8c4d4811f0242053c524899b161a1edc3b38ac106d21aa4291818080131e043c1878d10b20da41b386a90d4e148c302800887071b344d786c91356073c37684f3133a265c43f84430c7a0e0c374cc0701fa1f7c2988c1b00ae017c032876114ee1e0c21e88590bca1a9c31889a88c7b073c279899d132e21fc3cb87990f5212a45d68ad500b20d3c4d183e31352047c090825314ca292402f8101133601860af8061161912a63c387830ffe216435486a70a96151431784f10dd2128c297856c888707640e881e307061e5438741cf84ae18cc1a78a9d0d4d001e1a588b70d9a073c4a38006806f0e3434f836902f2068c0d2803708f2007c08d41cf91820e2c0e74005800a285c339800513260e6c4678a1712b6110c49d837103561e743d08a7715821cc45d68ad5144628ec254888d11ea075c07e8965138a0564207811f17fa133a254c39b03561e74560876714ee1e8c1c987b11485110e002895b140e093c427863c849f2c7c1c8822d868a02a608a810d104d001600280a901ff19cc4c340ab930a110a054c36f073602ac127822d0ce6223c4dd89ed125e06ac113879d067a29dc3b38ac101f603fc0548a18845b0e6c3bb877314ee1e7c5d68ad503560f1c1e28931126e0794186893309fe24e2055c36f056e093c25486f90ce623a407d833d045a02aa37cc39b0eee1dcc53b879f175a2b545bf83c7078a23ac47881e5061a23b447984ff8a0e26ca254c24f056e0e6c1b78189072a1be436586c90ce62864422879d14ee1d9c5608059069e0d9c1b486a90d4e0484092825704a61814291818109fe0aba054c059024212a405487608f8b17943d5c50b0d05147e035830d0ba22e1a16fc6a706d60b7c30280b3105218ea103c235068506b645d815e80c31c74399400580c206b41ca8005130a261c45a82070887029c61f42078d961b244c58995132207941cf830d040d00161ca80051162110c04f8115034d110e1ca8b1f169e20ca1f8c5d1093a018c1f88424839f029c621400587360e5437c86cb0d920014012809f034e03d408a89451296253c4a9895d12b20794279830d07961e743d08a770e621d84032815e800b1b24365839b000a1a040aa81e504fe0c341e5879d14ee05540f2839b04fe0c341e587a50ffe1e843dd873102a62eb456a8c49069e09440e7427f872a256458f8b4f0045073e3ce87a10f4a2b0439887bb0ffe1a9c31581cf096a2a8c28585a7143d073e2d38a3882ab0e544a98b1f169e20d20a9c395129e2c7c5a78616800b1b243658395056e09fc1cd87810f0a1e1c53b87830f1a297c37d871d168a1ef43ce8859108a001451787c5148100161cd818906961a9c35484850a8200140f284f30a8e)) (q (ReplayFast.packedGroup 6 0x1a241e587a10eb20a24128836106ba050426583bb05e616a238cc30d0d9617643eb89b909ea1c64110858f0b1a0fa434c834312a625741ce851e9373176436589db129227844f587f103ca13cc1ce868909960f2c1b0879f04e21a3c5c48a5f0b1603d401f83e909721e6c298810d11c51c662ec830d0d921b2c03584f50ba20a443ae86fb0eb21d2c3d188310e3212744a98a2f073a21a44ccc247097d12d618686cb12de25e40f2839d07961e743d087a515821cc43dd87ff0f7212d44b98967133226de290896c93331794364840f120b169448285aa92cb103c56b85a5120b0bc4320470d8ce61c32473c48f0af623862a088d18d4a22ee54a84c2914314a429787cc911b0e74422c3c510432a343dc459b8bb2166a386c8b310ca22d4458870d0d0a208442288b705960e2456c869f068621fe01e8587049a00745b148458d0a21fc343888d118e144445e88c50d0a16c426c88450cde232456d88cb080e23441ce86310f72217442d87bd0e42130c32a88918a82123c2bd488d8d0a1a1c2ae851b0be21ec2410c8b10d0a208443fc8cd0bd61ec242ac49f0922023a410c6850cde232441088b707122bcc34f48218d0e141c33788c915b6232c322882107a5213641b87ff0ad920861df839d10412116181830d059622ba386c8b30e1a22d2414c3470726045a410c8b7119a0c3446888c70b2a18c42df87b910b61c8432a864f093a22f428586890be2232430888af072212fc11a8345048a20f441947f18bb225fa3f7c405083e0fa43efc68f0b151f6e38e87210e33195c32a86090c56162c2d283e9080a107a386c6cd116e1b24466830d11a20e7436588c70e1a1e743d087a30f4a2b043ac87210ffe1ee446587190a42231238cc6c9119a1b2c46386cd116e1f5c45e849d09de1c641108343072622ac29881df0ad91c663eb871911791f5e28585e50d111ee631886a68e331b3445b86c9119a0c3446886cb118e174424e82890caa0944315863106c2232c38c87b18cde232238cc5af0bb2132c344470d83560f14457836d06e612fc11a8245068a22ac08688328dcf1bcc3d4840a88371eec41840098a161b9a003c52f011d0016002834b000e25ec4c989870d9a0024339841a88cf005c61e40378bca169a004c38b0155001e002800700120ea45214009935a00dc5218009147e0ef41c48b1c877b281c34f861f0509060e1c58b2280132c7450b88cf030624ec1818009145a281c1c4869f050a188c2368a350af615fc1158541077a1aa4282885914461e0c5d64285802e30a20c1c38b00c3281c0c14009940a22944e9828500c223d41c680090c121a7a142ca0712760e2c0c1c0a7176d00de50b8673006d052e05984f10eca1cf4157818106d500de50b88cf135a1b4c51684f314861b4451f8a05114a274c4ad8389006e0c0c03088f5001218443068613146a052c53b8ac1175a2b5402c834f0d52288c51d811f04a2150456b851d09a1052e39687b7029601940f184a301161c3407a8083034d052e0e78a05114a274c04786a910be1e245d68ad500b20d3c3b08a2314760494128805f150a2b5c58689e8811f15142a58ae6811701940f1815e80c313cc1bc80fd03b214c40308c250fdd002618181cf09e6281445289d3001229dc5608059069e1aa4353812104a61514317808b01ea04040a5814d034e1d84377808309461f3438a852f0ffa15b2045c059024213cc04587610452023a045c30300ca078c251815f0e661c5404580850f8d023e02c81250ec21c5c02f87cd092e14bc04783f50062119a004c303039e281445289d3001203d407b8101034e068c0418179050a1e043c6836b05520aac3778a6503050a1602c876102960534251870c83071e143c188590d5215142a587cd0de6125c03281e30e290026416872d0606073c2798a0513a6060c11482230012078c3b08ba30f06305442c82850d52158c32b41838eaa073c279866f146a060c42f8789175a2b541a78a231476094456b89e9051b01ac2e88290830720b43aa872d140a274c35486a70a8e18ac3188a231476060c14482910cae094c02f85630011060e2d885d10b4a103c4f44037935a256c52186d1147e1b4c5168a05114a274c49d824f11ea2f044f4803700c314c40ec81cf09e61cb43eb87f70e3229342b4856d0f06151442c86a70c5e152c2518ae6806f29dc5608bad15aa01643548a231476047c2a081828013057c0ac80651745001e002800700120184146814f006e1cda180c301010e0b123ccc9b3145100de3398797125e089c01b87810f72215c5d68ad500b20d3c35486a7141a284c08f82510a8218ac52489dd00d629244ee8bc909ae13442d38a0f080a13642ef8b0d142900de3cb892f06ea27bc19d87730f1a0cf401b80fb11d11e5e4f7838b0f2b029c4eb4777925a24e430f86f88e3313cc2ae81d918691be600b89988aab27ec0538021057f007c3f9428d8d9a053e33989a080130024030c3a90e6d0026004834b00c2251c4ae834b128e24744a782bf0aaa254c0a789590c7a0e3446b828d0afe12b44a484f51811053e1a58947123a0c0c0a78bad15aa30344ab850715fa15fc2bc8683182e123c2a085b10e31053e1a58947123a0c0c3c287830e42216435485410af215ec1468511091e0e340a789488aab0d2c4a3891d129e252c4a28873057e) (ReplayFast.packedGroup 6 0x2e7628d85e5143e14845144ac7958e0f122aac30d0d3e182439b839d0aaa25441c1891d03561e743d18ac10e42148435489530a8215e42bd8511091e25242e886568aab1a7c18683430d0a0d1411085870b6215543d08759051209445bbc35d06c207040a2c0ef0289155639b839d0d3e06ac33789350c4e15523e2c92911c62c7c086879a82ab0c340aa836d16ee2df43d087bb12ba0c341ce888d12ae1f144a4806b09ea174442789530a0e15fc57e848f12aa0fbc2124b7d878a0e744ae4b7786da0c341c986870a0e142c43483cd0f421cc45bb8b7c970f22341e94b7d93c223b407e8b6a96ef272456e486983ca075c4764155861a191434f86090e6e0e740aa8383123a0dc40d5888d0f46255c39087c512921744427865712a6123c283857e870725341c1869e82ab0d0c3438685068a0884283850b0b6203d401e81550f421cc43ac8291051201ac12889e106c2047c0dd415587962dfc43481e502aa23b25b8c93f061a2dc41b683910726247c46c89d193a2075c07e83cd0f421cc46028b6b12cd2dc634f89b90c46300a4dcc9690042005c00f8824909f0c340f289c90795109e002870d0d9a1b2c3648427132226ac4ac8a4114560e7452d8a210a42217c5318869109e26e252dc9ab14820e7452d89e715462d8e3378a32961b0a24558c2511681296e51581e512b2296c1b68393078e23cc3d0873114b9296e51581e512b20d0c1a280f5007a2dac5a287a513732dfc43484b584fe23ca213c6cb0d9a0014386842712be25ec4a0898b061a079427984b513122f94337898d1372263c2df8a5b06da0e4c1e688db0f4a14c43ff856894b707941a18345044203d452d811f06be0d841cc825114d70f2c535828894b713cc0dd84c513af1f7439649b98d96262c27986cd12f607942ec86890a3626e41b6869907260f342c588db0f3e0fa407e85311383297c25c49b98d9a25ec365898b03ca0d0c1a28b630472091c1248b4510821e9408689cd079912d6366897b0d96262c0f2830d132a12d44c785bf0c620acc4c08aa3109b19bc4c6482986c20bbc376c21904ed0ace24e8655107220c441b86ff056512d64bd898b03ca0c343eb898113920f2c1e6839906da0d7c1ae8343068a04fc138803d1081109e36680050e1a12d44b086ed16e22c3c2798427135218c442689a30a8e1a9442e87bd098a047c1af836105de09dc00e8015043220a41a1484d8d9a213460c414182821564266484d96e21b344d486310b7e1bb42798aa31336127438c8343097e0e4c49188dd0606076429887ef909a19523efc7ff106d1c6611c8249103a04fc55f44278d9a1c6460c8b710dda1b344d185470d961764344851b0fde1a9431585a5084e1f7a3f7c5d916e21bb42a384f30d9a267c42e87bd098610144bf47198fde1bb427986cd0fae1c64035899a8fdf1b341108343097e1a6449189c50456269a38cc6cd18321bb436687d7133612742e8899f0bb21fc434484cb0fde0d843e082510d261d7c1a1828b048e0c0c49144b58e1a0c3436584b50e322c344dc8ab114b627041108343097e0d1c34c80f513ae17c42c64abf86be0d844fec2ef04ed27061868b0d0d9627041cc839d06be0d745178a3d023e09440f285bf16ed270618686cb13822afc3ce85bf158228a450f8521147926e61868719161a1b2c4dc8221068612fc1a3869901ea27144ebc9d703ca27f43ce87a115821cc40dd811f06be0e645be8521146e08ac49e4b7d943a08ac49849c58bb216324dcc30d0e322c3436589b9138a0e641ce835f06ba28bc51b811f04a207942e48b7785121d7437d8b450f4606ec1e680f515e70db41a249c5861a2c3436589c515e6179434484d913821e743d087dd15821d645be8b8711522ddc51b4b878a421a9c513862b0b920a24128836117a616a25bec895143a2dde2e4828904a22b941b08013003a03bc1a3834507220932579c6cb13be278457989ea93731b2c2ec89b9158e2c344e087a10e621a4c5b1c6cb0bb21a245bb89f716c52dde36685d90d120d1407a81bb023e0d7c1b082ef0776030c5b1c68f12fe109c2c54b0d8d96254c4ae895115e70e742a387a7138126e628d86888e330c34365871913722ac452d850b15461a24579822113ae0d0c1a381e509e60db41c980f513fa2d043d087310376047c1af82ef04ee007400a811695e716c455f8ac7873a0f4a55fc9b9061a1b2c4e0879d0f422b043988759051209441b0811f157e1ee451781bb01ea03f45bb8344957f28a40dd80f501fa0d141c988f0956326e436589c504420d0c1c98ab1073a28bc5e088f695630c3436589c10f3a27245608a2f0f7228a2551c5f10a161a224dcc30d12ba26e44ab4a5b861a27944f589b98c620e743538a8d13811c6618686cb0e3226e411089d703ca27f44e487d7098127f64e083cd073a0db41a1895c93af08844a98a27045612fc49949c98f4a1ffc3d087bb0e62312a260c2211292278c11584c093731c6425d830d0d961b344e289b90b621a042f2894913c227ac0f2839d07961e843d287310eb21ffc1448bd704a2238c1b08393023e0d1407a81ba93731f5c4dc49c5861a1b2c03585d105221d7437d8b450e961ffc3d189c1073a312c51749c18d921b2c43483c507962dfc1b681e512a623b40aa8115068926e618689e113d6278c0f2839d0b92))) (q (q (ReplayFast.packedGroup 6 0x281c50b834901ea1a3c1e98591050a22341f483fb147627a403584f508420a3c0ad840504a2047c1b185af07ef0bcc320439780ae057a1bac6990b190b8e50b88cf04fe088417142b5856a28ea171c68f0b1909fe186837103421e843ac828d13d209fc2ed8b8714750ad64468a4284ff0c340d087a10eb20a344f48a070d1e162c1fd8284834306ac1ce8a42830f281c1c882470c4a0d242c88285007e11cc16a82d705c60ad419b801d016e061c0d28116815700140558987118625ac1fb894f0e1a06844d086850f2e24bc1ba839704fe28521cbc94f165e1e5c4978303044e16c42ec85f11426277414687570eb21dcc418833d096a03ec1c688e88343261c46186df142a068459740a5802e029211bc39d16fd06861df898713de17ac30c869f0e6e16342c5839d008208dc497839704961d1400e802102f2046c23981a0846f01044f782c7046e199c30b8469003d1b7e4a78b2f061a0dbc36f8afd10e91b7e186877f125e089c1b786df051a27740048511141a283c0f283cd0f3a2b045ce87368dbf0dbc36f477f86de27bc3ca839511d203ec0eb877f1012088431289c510eb1cdc4468a128e1b1b3436586c91342283c50c8a1506de0c340f2888d079a284c3ce87a115821d645ce8a0d0e1a0884113822f125e166e2cd8a108e1b28544d0830d051a19663eb89dc87ef230c4c386590d0a16c4386892f07ee28542fb85eb13ba2844035822b10ea26840d6c389035921d6386892f05fe0dc414886df8df61e8c1e2839d0e6d0fde4c388c30cb21c34497868709b21a142d889ed137619142aa836d07120e4c18189a111d2075c1e6879f0f421e9435081930e621d643ff8b0d00be01ac4ee85f10a1614445088a0d141e18441158a4b149a0b0c2c282ab0dbe0fda386c9ef07221e5232cc6cd0d961b244d08a0f143228540f2839d061a0f2c3ce87a115821cc43ac8b9d0f72283450987d713ba01ac2e884f9161902ae33980aa8c53094408f83608c030f7c1ed83b5175112d634f8609155e1cda254c99f095105060a084d288cb1e7456086aa884f2b043dc42cb8b6217c42ec8981131e18c4159426387420e8c37940ab800a109c0aa80ab12822564131894304ff294c597426392b2098c2f58b2e84c72564597863d06da186439b858b0dd20e74234865f0cce18ac17b8ac4815702ac1318685035a0e244d585eb183106b634282cb0d3e0d0c1a285550cb2187c2c3803d07be09344cf802081571c3423286870d0a13642d8860101560db41c8839304fe144425a85eb0bbe18a417f8935125224c446a893707de01ac0eb80fd080e06b2314c4b50bd618a40eb84c18cde23ba25ac93911e60bfc0eb862884ff146c2fb85f116c502ae30086850b621a1c26c869f068602ac1a287370442161c01e839d10ea144425a84c105fe1ddc310827f0c4e280c00f811689830f143d0875905220a2403582510982221c0868ae4896b0dc41b987770c4212d243ac51b0bee2d8a300c68709b21a14283850b0c020db41c8839310d218a417f8933127224a446a85eb14ba03f429889350e5e297c5b946298b620f343d087310eb22c3403589e70bd61302300c6870a0e1364342869f06860d142c380f5007a18044c289910c3e119a300c3bf14b6188430f8777049a0bfc1b8821900422d040f289f688cb257c4ba846506da0e441c9891f11b20bfc4e844658d3e110e30f89b882ab109c002870d02aa18044a18941088624743438685060613642d8862906da0e3446b846512a221fc288894900d621d44ab85d9165d21d6203887511221954247857b11c21cda448c63112b921fe28d887d8be22cba232c0fd09b2252c4a284bb0a0e142c4a98465129118a634f8bd7165d18060aa82630c8a1c3416586870d0a16c42aa836d07120e4c49188dd060618a4300897a8c530e24165892306061a1c34286290a22266c0358c1907121a1c288899b13461a142d884d915b626a420387370c6221d4473865490eb101c41688310fba1eec2618891084521363188407102e16723fec75f0dfe2c32314cc210a35180607e899d132e136425d85070a1626944cd846583b214c4035849d0ada200c3fe80030dfe1c840cc819b02ae195c32a80ed02f605fc23281330c0219f22aac6850d3e0d0c1a28587007a18a41268479003a086408b836101e20692131c93f12c20846165894682ab1c34186815512be2504343868509b216c410887a10e621d64586806b130217c44264211861a0844055836d07260f340eb88da81571a1443e80ab0d3e0d0c43f834484231a14343830d0a0e142c4c5898103ca213c1e6839906da0d74055869f06860d142c38219007a09320aac70d061a2dc40aa855506da2b1c43a895116fa1e743d087a315821d643908bb712a62f4c2888949082201ac2e88291051e0844131895c97af188c374426384a2252c4a2839d111a255c35386a90c560b8431785410a9a16b4131857b0bb21d3424789550052183c32b4bd38af2150439b839d0d512ede5be879d158205544a8895d173b0e742904b7d86da0c345be46e9929a1ba2563c1550aaa0db418683930d0e1a1426c85b1158e1e743d08ac10e621d64586806b07a61a142d8868709b20c341ce888d173a14444f28adb09812c36148828f044209441a3836101ea047c0ad44c191c613040eb80fd1619) (ReplayFast.packedGroup 6 0x13b450a805b0da213ec4d0867f073a079453744ed953e19141b68a1907120e441c989a1158e24bc474839d111a22442bb81d714261e7430884631582284427e84ed0d4e2774506862b0df9054e0a98a9f8cda253a424c39d061a0dbc1e24153930e286419d8b41014a212450a805b0da213ec4d0867f073a07944258a63112208dc1e5892f11d20bdc5a8824502a521260528a1913da26ec4478987153e24bc1818b7113421b4c50784fb0cd219fc508883f10962124560875f0e9606fc1088b730b22162c110824904720a24148828d0c2e017c03289dd01d21bcc2ed8a6504aa284a5b9c3e907f62ed44ee4b718606191450c889106e215dc3d0888d0c222ad45098a1116122dc254fc669153e28425b8c18713b92d063348a110c4602922bbc3030cee0efc1ce88910dba1e743d087a315822ad439086a90cfe195c2a084d9091e15da580c627014b27bc05249d19182005c4e842bf92460afa0eac06503aa057a568c6210c4e239a491c6190c46239e5018021002e239a15fca3313f6187c0108017057d03ae0758922958f0c0c1868922955f19ac00243b187620ebc3874a61821a04544204a5b80ca07840af49d1918231024e4c21906b9265e1b98ad092cb08d45a88020928f043408a883291cf007c01148e19266091c5134891873a06aa43fc221069121d6294856890630124023815c8fe30e241c988dc8fdf11fc242865488b3116c22c84b88f2f0e441c988d488c7173c18684630cfd1e5623f84830ad51dfe56a82de8e23043401146fd881e2f4237ac5db12c90e6e0f1839a8a4b14a42a285248aab1bd4099409b8366026a1d5c48509061a921cdc065061e128c38842118a96026a0dfc3ab000f18cc3534005800a23fc4868919000e084448d88fd07361554456872b037e1bf46168b7f0f3a29dc5608059175a1aa408f8bd5121d1bf646983930d3e12d430f8627122e23e41b881ac837f07940eb891111a60e4c34f84b50dfa11e42bf857b034a141c0df855a896b242c25a421191fe243400388fd0aaa2404108890d0e5719cc47d4555915a240c43589090d9a1b2c36489011222246c48b81e50ce623ec2aa88d3035a0e4c1b888f9153e1402386c62b0b4d1b7e42d871f0b391a3e02c8aeb0375180e353825117d515560f284f307360dcc07e853116fe1e743cf87a514ee1d9c5608b050ffe0d3c1b386a90d4e066c526856d05c21814066808e8a4709141a041ad87360f1c3ce8a770ece2b0402c834f06ce0da41e886a90d4e048409282e1042a148c0c0826116021cf2003c90d000e245c36486850bd61402003c8ff107623ec48688ad0c8a001c34281ad0e8a155446981d70cde244c34783d28aab242c1c98555068a2c7c05386de835b06b448040078c06240c435890911fe1b3436589011222246c3a281e509e60e74386890f0e56241c24e866f12261a3c00386888d1f0e742ec891507a2217c53183c9060e266447c460381ea03f41a2839311a5001e30189150b7a0f44318885f10ba216c531878b0ffe1c841e483670ad615b4003864c8c071a0436589110d9a2404485886d0fe2132c1b086930d1e0d0c5c482710b16092412383e907ca23e4086830711a60f242988a60800f0c4417e8603000d1d161b6837106e60d0c1a288f911a600f40868b1f0fc51cae4878aa30a011c365ce854710ba1ef43ff84c50ad2047c298836111a60e4c1a18345043200f436fc10d0fc512d600b8021003e1f8a1e8c39d0f710eb61da87c286c70c340f289c9079902ae0ec8531093a1fba01cc7df0ca9001600280ab00722c72127c6310d4906862b586490d5503c6317860b0c9d026e1d686a88073281c4678a170072026c51f83bd06da0e241c88393135a24ec47a82ff03ae03f41e687a10e622dac4f48695050a1a3404ec3fb17b5026e4c98a07119e285c39b828501360db41c483930d2a26b447a830d073a22340eb80fd16fe28ec3d0873116d627a40c3868c8137285c01c8a07050a303c34f403992ee281c4678a17007226b41c486d30da20d141a18a2d147e088401e84f3013a24ec181868f050a026c47a811703b214c400e80ef107a09341b0825101e2061c4f4806b093a0a2c2b687ff0eb9061e1fd85db0b1503c62d885d10b160fec4f4409b914e281c054821906ba0d845f080f1013502761c48345068600f44538a07163e209c077868f107a0d841af828504e60f445f08083813a086a01cc9771326281c50288a5119e285c4e98187147e1b3c5168a43073a020c49d82ff03421e743cf87a10f4a2b0458287310eb21ffc5ce8a23049e23d41c9868f050a115c1b18a35045600e425a8a3b0b721a9c35482910c6a18e4032808e896b09c419b85b10bc20a4403589e8807302a41a481a7007209321b1c8a706c6175c2f684130a3a05021b1c58d0b1608e423980a9034d093e1b884f303ca03f42988a5d0376022c0cc819b0ada05ec0be8091094e04cc39587d4810713cc0f28993140e1884142824f11ea0dcc07e853116fe1e7c3d28b0514be1ffc0cd84b90ada020c1f4848f08f5061e4bb8a17030e1a3219bcbe30b4d0b8e06080b7066d0ad631887b904ff2a943274187861a191446783bf1326285c0c3893b06e206843d0873104fe08841718363072623d40eb80fd16d627a42ed82b486c716c4467830d0f421eec3ac87310c8a)) (q (ReplayFast.packedGroup 6 0x264c4c188b512fa264455088ff131613cc16581550ae61a1456d8995124216c42f8898f0d6e0c0c4c08631015505564c586a501fe261c337898d187a046c53088db067625f44c88983116a312c4c98aa111fe25ec06886c302aa2f0429f898108de26262f8858a8597260c45a8c3d023603fc53088db1316076435289870cde263419d897d1322312c4c98aa111fe1abc366897b01a22654186815505962be429f46a5930e19bc352498381fe046c61e8113021621024becc4b1326261c337898d10f71b241bac5eb0d09046e628898706ea1b244c88aa111fe1b344bd830d132a1b2c4c5811b0d5e16c461e80f50ce619bc4a0898d047217642f88343131e26041c986990c62127427788db0b22195429883e9138220ba1bac9870ce619bc4a0898d04720d0c08d89870cde26342f889810bb2263c339894104720dd44c885b1002a007455088ff187a0e441c9838911b6045c4bd8ac710f6164430487df16ce262a3efc531093a13bc36181df0fbd21ee4c083e90d0e2d9c26c850f131626245f28bce8d4b30944c64375823617ac621411b823622d46258993002a261c339866f1282263411c858f0b1a0d0c23883750a6e1002091c2390685046e628884313223154091821d12f61a9434486cb131607940a48015003a2a8447f8c3d01ea142c08d811713020e4c53d8b7a8d4b2a8447f830d187a03d43418bfd0a16262c4c389810d860794337849d188e17445b5898d131e1f6c39941239312210c4c88c55041e2a8447f8c3d01ea21ec4be89831772257c4ca86850d5e1b2c366898b17ca25ec0f2830d13ae2aac352885f14c61bfc1e5815f14b60e8402f8122955718ac3188aab131d275e26289d702b12ee64c4812918aa26545dc878706a20e7c10e897a977326240948aa111fe30f407a8b450f7a056c5f9806b0d962ee44c04c559896264c26c868895432a84628c993189719ac4c34aa1954217cc6214aa19542310e4c6866f130d2a865508684987f07640ac4aa1954203fe07f8940987b261c33586730cde264c4a0898d187a261c33589930ce62504337898d15b225ec61f898b1886312c34286af0d9226544c88c5112be0d1c3448345049208e426c85170a1e0e4c420898113122f9446d8135093a077c1af856b07321fdc629cac10a4131464c3866b132619cc4a0866f131a2b644bd8c3f1886312c34286c913220c344ca86af13160e7c5b8898f0d12136428b850f1302262424e85d10a421f6c42d4c0f880e303a625cc43130e19ac4c98c4b10862642106c619041a162a625cc43130e19ac4c9867312822b644bd8c3f13161b0c6254c4f95aa313653c83ca989709ec34283450d360e4c068805a98931ef440a4c478b7e0c3436181e5056618c44ca4c43930e19ac4c98673128219bc4c68ad912f630fc4c585eb1322310c45a86c3061a079416589949887261c339894118862b644bd4c43930e19bc4c6866b1326176413d86731282310c4af8347049208e44208abf826a2afa4fec9fd06bd310e4c3866b132630fc4c5866f131a17644c785eb13221b0c4ca8c41873e2dc261fc9870cd6264c33989410cde263436584670726236c1c88921071225ec1b683d316da26045b388b5187630f647f8b898be62e2261dc1d705fe2fdc39887a1079a1a1435c85eb132130e63d083c288cf26146128467186b14e434f47df8ada1f7c32b451f89f2147a618c30d051930b64c28466984b26146124aa995520f325e7c49d179d30a627b87ea984b188c2334bf393122f945f94c238bde0b3a610c7210f452fc65d68bf117f50c6e195831a95031aec5404c1f873e0d4260ec03d022d1c2e1af8361073209441e5859f0e3e1e8a0d7c12902b102560cc819b035e0254385870e905320a41af4c1b836a050a60bc25b15aa168c38f878481f3017c07c815e8247049c0918a66982708ac608ca7f0f921d52607c5c504b6168440b878915a9303639887fa98170e3c1a28343046a0e9a604c5470d49301e0ae815f023e03d41b0834704a208841434c05864a0e141ef4bff8b561694178827497fb141c3414bf781fa075c5b54a4f8be2293a1a9cc0b06a52fc63de878697d72a9432a4be3848e092411c88d497b728a45d98a1e97ab20f408b48d591aa2d3c3e74afb91e2045457d4bd391b204544124bd1871e04341a441cb82f6072c0cc4bb787522ed62908a9d17592e1e5f083da96fb25242f289568e230d0c1a28245046a1c425b9c3a916e32b545a8ca9d0f7114960bf8524968327842078a1a95f723c4086880087c70f8c21143a7822a043430b4125824a0e9a1d8c86711be2b9a003c0290762001c5734aaf85f60e841e24aab84e2169a2b9c2470ae518de31b86a683c30c2c0f083cc94df23b4086811510691c8e4fc89c711362b9a002c05b0b32001237ec06702bd0eb61ef83ad07b515e60c0836889fb0d3c60e835089f717b420043a7874e0d420a9c0f70f8d016e0028aaf130e230c02d8153118613f42bc8a1509f6212c5318a9f06da0e241c88393134224bc55588e889f719fc58484d909f627743918a0e8af32a7c39b838907220e4c4d0892f11d20e744488afb03ae118c3ce8a0f09b22b042bc85410d5115de30f80a489fb2d0434f44ed8cd2284202dc05b02a7172c2e985c30b9e28444ee8a13142a18640c380a480b7261c0a9836d1432) (ReplayFast.packedGroup 6 0x2f164ac87b912ad26de4db896e97472e8c2e485d113c52e8e51985cd13cd2e2e1b7898a969b143c28b8410961301a45e2491b922e33f448d484787520d3a2e7c5cf1612211c14641e383c601940ae44fb8b22163423784fa937314f44dc42d78c420b5a4afc39f073a257a3d7ca1519a22d32175cced06ba087c17583ba87c71744186806b09ea0f2c5c587a104b6095c12987310f76057c0ae810118f604a45d187af09420f8a61cc7591871222e2e6888a95d70574575835497172e2c147470d84a21c32612c6b91879275e26d8c24909b16f442643278d6e0c9a38cc6b918c50c3e1878c648c37186c4eb446384821c6219cc6bf08c50cc619880b90671310e35b8c42800f0eac0034c258d6e30920d6c6b903590ace2e882b283431adc0d04c658ba23192055c4f5015532161f08cee90ab120c42a4c71890a31c2441c47f1105311e0258c8497db1adc623496589062fb21c7c38f12c9147e361851e811f120c0474077848601da647c01514e9213e361884e86c71b0c1b143b191ca0ec2424c6b91091016e13d805a90a321ac4284749866a1d22640c5dd195131562d98c5497e713746404be58d722f925c3c6b9170d1c461c78710907b004c41e4b9d8bea338a04ec61b01392a1635d8b9c87a31ae41e8404d809a2a123bbcad10eed251e30c8c8e925b04444a341838da2060a37cc92d0df10a16503828488e701545f9403b88e600ea33ac0550ce9105602a8414882701542094d198712083268bc073137a0a8c17282789a2b08fc1a34c3f8252139c61f4d13966605621a9c25b06a5299e0318a669a2302dc03c814702e9343e4a48cfd12a134364f18cfd1439342e1b780fe9a131e841e54bf18a8e2fc2670c4d909f2138c4678b751445260635c839f1301164e20387dd098d01de2fa83fd00ee33842c9442b89ae10ac2684d078a7a12d2682c05100aa134a681c5f304392b9619a8ae4882301542084d018732109a1c6c38d0a7a1a7a67fc5f104392f2e1c58bca99fb16f431886b706c933ee2db85a099f31f7426141bd837a0eea67bc13f09ad33d611f834700660a8a679c49f03ce15b2678c49f0ad52eae2db8baa99df0fb41f987c699b71aec66d4ced86c207041ae480f838a135a316c6610cca11b407284b08c0f01fc59a425d91de045466c421784ba0aa411285a1042e203a21bc62d0556181a19ac05100a60d8214ec29d01be0cd203bc07707fa10da675c62b195533a61368ce78b4e0d741b08c6b838231aa672c3a10c721a9a671c07704860a8a670c46d0965334e08a8cd299bf0ea42904cdd90420f2266dc36d01fe2e741ce8afe99b31fcc08688ee99af0e646414cd5873a03fa5e9c8d907262f4a669c23f06812f4e46c8b4f06860d141188bd2859f09041674cd18d922852667c6c9145533364d18307126130962a383270c6209446124ccb93420c1c4974cc9870e0d12663c9a7060e24d2662c6cd0d9226aa661c6cd1341330659a8278997f151c65ec53119050c9e318832719750d5e1d48356997716cc2cf4cb9997232ec50784e7141932ee27984e1143532e646188c709b6231265bc6bb0a4115e639e857893270e244c9839d135932d60f28ca0996709c41b04cb1810205d2657c171006605d214fc90d1222136c48740df853a037c14f4107820e03ec4614cad8bce09b42d3826d13061b241fb835c995709b42f385a69953090c11983e70b55329e2f385aa994b179c3444ca3861a0f121b2c40706c9223635c888c994301ac27c815e993f0de41b44c9d95aa2eb44654c9b8a5615142b44c99826a0d822b2c49d0ac9325e30485270d3d325609c8174992705dc0da817299230b7416d859e991f175c2c54c8d8bae1872644c1f71911322e1208c22991307a40634c878c6a2b9a642c25704a6299a1a9c12909d6101c1a94c838d522bdc2b44c81825231fe20384c697fb1b545fe4c7d823e134213fc27f0d4d31ee07b81010dc1109632b841b8836109263cc5f30d1131de2ec868898eb17cc3424c738a9a18c420388d098e318cc3178ae698df0f1c599815c98db12742de811c8b5b179c2d64c6b85e60eea634c50b04bd319e1f5841e98cb01a42508c5f08361952631c63107420964630c7b91572168a62fc5bd080e108a62ec2ef038a0eea62dc5b318b318c42ce4bf98b662fe262bc2ef077531563188ba098a709144204c5198921322625c49d0ad5311e3558aa50d79310e32486a6987b21642904c3b957a15aa612c35d06c20e6408f8a970d552fce20a850b08251c26136836081271bdc384809297d70eec1af4be5874218cc17e8beb0d552f3e1cf834e9773107c2ce8a7d0f6d2e1e1d082fd07952be624e86310caa2b8e213882c9557204442c87b89543101c45d48838946220a530c2ff0785275e2f5858b08d2190e333865f05d2190a4e0c5f70f552656629879c932316ac10c8bfe9307179c342498195c60f2a4becabd07951af624e85d10ca91a96277856c86cb1674193c81110b2302208ec6b706c9046608c801302390c661938b8717c207a418c83d8864f07dc19383de88cf17645fe42cb8d7a0a320aac75f0519046e365868481ff30f455088ff0236312c4c98983116a03fc53088db130e19bc4c681550d962db4233898106da0e241c8897b124230ec1e9415581fe261c337898d187a046c53088db1896))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec47449b58d862e0a13ac21904e9267e18381e50d860f324c0c1e518760f1a03fc07f1a4125fe03f8bde92d301fc68c490b80fe30f218cc07f0631230603f8c888c0301fc300420d80fe083218dc07f06350e3e03f838e875b01fc1d6401780fe005a00fc07f003d029e03f80a6909b01fc5d4402180fe00823e1c07f17c11d4603f87508ef701fc598474980fe25fa340c07f0e91196603f87c283ff01fc0ff40c780fe031a0f5c07f03d5038607080e70541181e2f385d9122512362f385e5120d122e50684898cde28721e7c3cf1465116e29c8284889b03b40c0877b026510362f58bfc879f19bc50a42b394261964506427980aa2c0a0abca3b144627a456b8a34823715a422d856a818b142c26a40c3873a0dbc1e3407f940e27bc03f89f70236055c2f98d4a80ff055c244848d121627bc03f8a0b136a21344cf407f9406282c4da899f00fe33f44ed827911820acc4b484db0a8e0314061874310ba1ef4262811f17d50ace2a3839f17f62a543a1427982ae17f428b844c80ff122424589f300fe050628784cc81771b2c5d8407f93e627fc5058a03136a267c0ab8c6913b629142ca86310b7a01fc50186cb13ee055c63489db093a23040f28a0b0d7202ec17b83cf028502ee245848919ee055c63486cb13de02ec0a0868104f2181c206427982ae33d4159414398420f2a03fc9b512d2055c63488c1133e1b2c4fb81e51416280c24480c5018602ec24584d7099a047c0a186810026007403f827905420bdc4c04a458912055c246890a93ff27bc0ab8c751a9526d66948d0302ad26163658686929b0c4417e860b0c1e023a485c9ff0bce1692444c02d150d21361ce89848ffb0dec52247df80562a1a376c23f0409055e0ab890a8d47101c26144878a1e133a23ec25b17f111465538858879f1144616415782ae281a159c6731299055e0ab8d411299055e0ab86af14061144159899f061a0f3c1b68d4513fe0e4c36587d913ee282c4c281df073a33721e7c27b018a34a4693847d0686048c1a28249079d11f65018d291a4e27fc0ab8a0b0d5e34e44b443e3950a03fa1e7c2771a450ace3668156840b044c1a0415782ae267c243896914160e7c50186b9061a08144fb82b313e6213446087fd0d0d08160ab899f090e25a4505839f14061ae422883cf0fb226d4444847d018602ec5b388c1040a075c5f3851113b60f8c4f74487879e280c0ab899f061a030c05d848709161a8c10287df13ee2ec42bd86970dd91f7e0ab899f08a20f3c3ec8d41129a280c18686a31182075c34384d90d0a16c436182b30dda0db41e687a10e621d64586806b13b617c469446ed82ae267c22883cf0fb235044a68a03061a1a8c46081d70d0e1364342827b018a030c1a1834516f605144ed83610bca1bb2351c68709b21a142d884510fb2280c5b3851713ee27bc29f89db0d86077c298849d0fbe15b4304880314c634bc1e643cf8d0e0f3c4fb82b313e6280c0ab899f0d860c34351896914160e7c3fe88c1109b2eec54747fd856627cc501851713b6351c4f746a39a8225341328685079e27dc351884d14151a8e1e789f70a360ace5018157133e1b0c1868d41129a27bc69684d90a16143c4ed88c10ba201ac42781e50566282c1cf86a312d21ff462543cf82ae267c6a0894d176227cc1e781f511822e645cd89da9733072450184eb07262dee1a18345044203d45bd43cf890e122c68f4157879e23045cc8bb113e627bc0ab89691a9227bc5cc89db16da352a5ccc3cf1182055c4b48a0313ee282c35b8b9913f627ca5ccca0314161adc5cc89db079e23040ab8d41129a1224061848b08a227bc5e087d9070e2d3c0a184d697330f3c460815712d21a1c28589f31416280c35b89fb976e03fa1e7cd2b173227da0abc68702ae2304695851713ee353c4ed415794161a1c342815713ee0f3c426ca030a1617944f989ef13fe275c2f889fa879f114413d8d41129a1a143438149079e1f645058a0302ae27dc35b89db178227ba3fec7fd10050f3e5018645091212341c38b4f19920d0c08a840d0432048c57285af0a1617fa0abca0b1a822534343827b0a2227bc4ed806b1a9a1a144ed8bb113e613ac5018645018a02ec4ff85ff109a15cc37f8333079e07240ab43cf87120f7a0abc9ef018a11440fd87d901fa055c08f835f06c20f3c09182769733353c5cc89da9a9f27bc5b789f31416280c6a3ccfd1a8d35366938d4b8cde27ea6a4c3531a8f19bc4ff8d2713f535166938d289a872b5454e87429a8319cc4f74d3f861a34f644680fe9843308432a4d278bb2349a69dc6b91a732dcc07f4d37951a32da696c48909161332695c5151a59280e5018d299a5227ea501ca03140e12342438d2b0bd61b2432f4a07940e19ac4f74d35844e0cf2616ca0b073a30b2699c1e70e2d34c612d83549a5f0db434f4c1d87120d0c60e83449a5b08045f34d2b857e34a633789ee889b01f42264d27891212342d24d2583ae2ef2691c36101de1032690c53d0041347e29d857a9a3b347433889529a3b19c46874d0d94623434513429d846617cc14e4d1b8a22141c208464d893a1932081ca1102062322174c2e90c8133be26c817699c7256418688fa995324441868a2a98cb19145d185c71225318e4d289ab133626bc67e89a8987b189c010491b9222241c487891b1229) (ReplayFast.packedGroup 6 0x8e441a813506be0d841778d4c952f0d0c1a2810b022605946b088349083083c488807514522ea426c8a2d0d6a170c33f884b14c62a5c0858113106a2c7c420420f80ea136410789151a5a328c48c4d2d8b32083e5d48075041e143c6968a0d1ac609941c888e9125e077c17f8cda888b101c0ef8531088a3552696c5170d76136413280ff073a34b42a38a8510ba1ef46aa8ad7197b077c65e4d2d81fe0e7413285170a1e1aec26c8d2d112626fc50f89df11d6077c2988c831abe0e4449882ff07921e743d28ac10ffe3394353856d0c6a21526afc50f068a0d0c085811302ca3584409420f975201d41078a1704ca357c26c8d651ad60d141c887ea9adb20fc17f8ac1124135ae08581130c2e2c7c3f54d6584ca2d223f5ca13125e170c3f54d63868a0d0c085811302ca185c6b0c21906c1357e1b683450216044c30b88e9163e0dfc4974a6985fe24ba107cba900ea099433588f503be14c41078d51068a0d0c6a482390d19083e13288f503be28ec45289d3140a1aec26c8a23161634b409e89e906c20d7c07f82ef07320eec13b8d63041e2c7c07a893b05fe0f243ce879f0f4a2b0458287ff19ca33cc5344d2d86da0d141a1816510512ea65d48d2b829e250a5d4cba91a4134665158ca91119342e1ca86c90c421a7c54ac53d15292ea659d80751752256c4ae89570a1e145c6878959199321ec5974ba98e6e2cec03a84d91752246448a8ca38a1e145c4878907187b151c2038d2a97531aec59d8d0b175219cc50680ff073a2a1442f8a631946346461e8cc89a332a2428c4c3d99a20dd44044ba9967630f21e0c3c10ad12b5e478840711c51fae17f87ea94ab013c5d445cb8cfe19ac2e18a128b4b18642f6858c8913077c4cb83c708672b5c4a043f786f60bfc1e24075866a01d4136836106ba33b409e816914aa0fdc33a443184da0d8409e8ced06ba0eec216c2f30ce901d668c84890b9619a44d38075026a05941a382390492207203ac36106be32cc13983bb1a5a0d7c0db836104e632cc1a283471ac605bc1c8842d086601d4218824d128e19042d24d2d8216044c40e45cb8912172c579c66b141d2a5e1a283911083357c49945cb891235942448d2d1ac2346457984d91ad6047c0b283470b96243c47f8547152e2a122e5c6c109b22d2433f85cb01fe0e744cb88410f3a08e45608cb7143935ae1af8cb3073221026b3c1df190614c448648418d822d240ef866b10821e745608cb714192bce2448d2d1ac234644258a63107e2b043608d6702ca0d141b683911242236c0ef8af31ad30bfc1e64d679096298c41f8ac10d820d7c659839911b6077c4204af3921e2a1447f484190822bcc1e34d2d891234b46b2c66b143134b668c813d06c209cc659850d1ac212246b28d2d1a99359635a813d1aca359c6a6cd4d06bd359e08581130f362c5c3f14d658d6a04f44258a6306be0e641dd88411ac7352c1a348418216044c3fa8997108135861328d189abf22444c54cf18cda250a0eec1dd19e1357633689529ab70c2c1314d59839a076c3794d57873a262a6aac54709851b9e24086e69a9f0e744a048db91d62a1446d4d418de6098c17d83ca924324c454289209a3334644a7866d09113466335848896732ce44a083711239329e0e9856889133464244826d194e0d8409a8165148730b41a344899a3213642448a2d135a290c35d8d4111ea077c6a78b0b1512151c2988d5387c615a26a7cd190912353a6a8c36d0d76264c1c8893b01fe0bfc57f8a849a9f146409e836106be09cc1388d491a9b0d1c1dd8d4b816e06dc0b78035010135260858113104d351e5168531135a077c52186bb147e0c344da88031a8b298c1e4837301fd35061328d1889132b0c5a68cf5091230644d04489969a33d413284891a7327bc5074d2d8216044c0b28cb3106912265a68cf509122d5450c44898a2e2b7435d850f09b212245068a1511d2151c6964bdd868a042c30b4489969a33d428784d91a721aec07f839d17ba047c2448547152e14825eec34507220d1c1b0835f04e609c41dd824d036e2f7269cc10b022605941b082711a5f19bc3f94d2d83be312c1f1c7f715820f8a695c4c31a532a4c42c83e2994f09b45a68ca69a33346458e45658d6e1592693cadb0d9233d2691c673143134864a98d1f8ce6283a68ccb4d19ef2b0c5978cf58bb22412664ca8510be298c42486731429059e0b38c3a9913265c5468a84987b143c58e4c3b83e61a022fdc13f01e617ec67b4c2d846208fc4134bfd8ed60d145fe8342940700745014b178ba62c5a610c26d06b52ff601e882697f7156426b41fd83fa07b40634beb802e007c01087f297cf17642d54b998c562e625f0c10f0212209a52ac31b14a92f7e13885aa965b099c5964bbb8486025c0214209817208225cdcb9b09b613bc4ef4b9b941a138c4ee407b80f62e6a5d4c07b018d2e6e0f9817697330c3435e4b8380e632bc0b98751007a0a6a142c5e70bfa104a050c1a701420a125bdc39501fe224449d4b379832330a372c6e5104d19d62d786750b4d2b5e56b837d166d2cc64d0836f130d2b5e4bd837711b9159e2988566954f14f41424a95803e005c0108834948b005c1254a0b803e008400b8800940f02741424a0384e22b924ffc0210f3527de20984cc93e70144029835a93df19bc51349db941e)) (q (ReplayFast.packedGroup 6 0x284c58f826b027a134c65983e685270094149829d01ba243c27280dd121e151c35d826511fe234c1ce8d66853b2c9c149c025167603743358345072209ae35d8987141a24bc5428a8d1121098e4a08a8512a101d603a824395e628b2107caaf1ab20f1c6ad83cc80eb01d411e411b8236292c573416986e610ca03ac1690d7601d450b80ff041e288c2a384db150a21743ff8acb11ea0444555420f82d201d407f839d142e246435d8595004a04f4269841315563524132836106be2c7c47a82510432082449d89cd03be05d417f8057085e10a41e4858f0f4228d43ac85b904560a2a03ac20f0cd601d2107c595004a04f426984130cd62a7c132810b02260d841af8617043208240ba842f085219a42c78a1080eb243450689870b8601d20b4c02502ce05a448c895b04ca03741a288f51446077c6a841698b2a00940b4826501ba0d1426f836d0722083c48687eb11d1083e35d820f11fe234c487839d03be32fa107c6bb0b2a170c2e58b491ada2e5a0b4c02511f625042e1807501ba25420b3c33b0cda2c7206ec13d02e605c406e868080eb1aec2728451150901b61bf8d688087151443a4025841e0094691895d00da042c0898165008501b6691895d14320d1c1208b5480871b8c3f44025841e01d40b380251452283c02186e300da05a45ce834682d309044f7406d804a3482021c50f1436145c4f084071132136408f8135027205a426387e10e3e010c036831b1456025e2de8c5880db2cd415082a3106a09441218bab144d010e2f985f9144e3154515402582ce145c1078075004a010c03689a91336318c67e8cc514e101b62a384d90d76025c1a3806d046208fc509880104ca04d4478835f03be14c466b40978d7613640858111022605941af86e30732185c65e87f480db145c1a382411a52145c2878b910cde17ea021c50f0086042c08981650dc6204a021c50f068e0f8c09a835f06c20a4c0b78533041100960b3820f00ea00940b286e31a56321c28b850f09b2010c03684451a5a19cc4ee8cfd10862852036c10f02121e6c67e8b910045010e2878a0d007319cc4a8402582ce145c287820f00ea1364135811f00a204d409c8169004a26a44d1899b18c6151c20385f90636131459a82a105461f8440e825104861c7c67d89a6804b09ac0b3820f00ea0094643811f0a2e143c26c8445007219cc4ee89ed111e26ec1d088e880731aec0b48139026a014428b850f09b228344ef88eb03be14c4696829d16ae204c1ac82a305ee0c6c51085bd093a18c401c89b4804b09ac08f81670a1e01d426c80251946287a012c26b02ce083c0128547023e13645d4402582d204e409a80510a2e143c26c8c3b053a2d5c409802513be224c4f886bb04f605243bd80c9012e0d64151804305ee0c6c19083e91442098c2de849d0c621c1432a806d08350d6612188430a310c8617b831b144216f457c429d80a20d6415082e70636031c1908519053a26f44094c3b8be617e428c426b82ce145c287820f00ea136413589a91346266c67e84071aaa1f8438f836104a233ec4d38cc518e909ae0b3850f041e01d426c8c3b06be0e641358d151426287c64888f09a2b1364287851704d63454222c6bb12a225244a788d70a8e1112696c5f3165d345628b850f1a2a19cc694c9dd19fa347650a8cd114e134563398a0c84d70d8413580191a52031c0c280f29a1b343c4ac4c3b841e1b8c68680731875343640d86730c2d30ee61d816f06be08260db820907750dbe1b9836f11ad32462a3880e987701d461d8c8792ae19cc5094c3b82ce083c07f86e30a2e143c26c853300e6204c604879a961733f401145fb9a1a28ca28cca1d1a3a28820b3c20f02ce2c2c28c813502ca17ec1a3451982ce01d41078b0b0a32167c51645fb846208fc41a4519882617ec28c4bbb8cd2289a2fdc6e30bf62e760858113106917ee2fd8d1510692c2e0b38a439aba28b203bc3fd177601dc18d8b9c82cf059c11ec23d1359059e64d820f02ce04d40b28a430cd20d1c118823f04821fca544c3e3068d1d6e118823f0c2d0f8e118823f1025059e64d820f00ea059c35d84d90eb62a24585854704ca23d41f18aca8eb7104c28c86e31a9217ec52141679936083c0b3859f80fa19ac3348a110bea090459683470216044c30b4533987605ba0b3cc9b02ce1462295c6691461059e10780750a1a0d841af841304a20bbc0b3875b07321aec26c866b142627b444789bb13ba23a42e081df0d52320c6b1885f10ba216c299852b06da298c3ff871f07920eec0ee859f192206a464341678222059a678ccf11359326e55584c99a9a285a1d0c4070a8e13245498859074130262a38d2c8743077c2a384070d7613243ee87f71936077408d86a907460e845738635181135365558a9e9a5b101c45d8a849a5301e40f9816e9947151c5d4cd2909892aae3358b1c90831aec3538ce50c6a023a407c53103be1aec6414167827a0cd41af836102ce0bbc0b78079101e031a107c73700ea083c4d289a9108226b428785171346266c4d08c6319fa19bc4d38a97998a0dd2420c23d041f083c4208a0f152e1abc35c8a2b06ea27ba54bc841175203fc1ce820f152e01d4514850f1436145c4f0840712221714507866f144e328c085811302ca0cfc41a8361191e09442f585a1155628aa651c3470492) (ReplayFast.packedGroup 6 0x285c47a853103be122c51184e98a8e320a245c039021e23d40ef8a17193601d41cf86bb09b214344f48d47065213a449d839109162a42274c39f05fe0dfc1e58c4f158a1e7451d862b14ee175c38985a68963265c07f448b963e3522087c03900ea0e7c35d84d9021e19ac47481df196e217c42c8a630f122ad41e5834f050219fa087c039021e326c03a839f0d761364286866b0cd227744748a11162e077c03b884b0672298c50a83cb191a29a221cc04900960d5220dc67312b501d6012807486a3162c23484b080f308e403c4039804a00e44d28351083510ce00a8a2886a3145c4f0850f143625bc488839f06a210be35c8a2b1586303c51443518a2e143c50d8b4d06a209944a9435193c225bc4888351145200542194039807220ec214c26511f500e620d80250072053c1328942825b091430b40158bb2005201cc429169a145c2878265073e136401c894f137627b450689dd181e284c5618cf5142a2e8c508830d184a08bc3ac878315260a44096806900c609e201cc39f007219cc4a48c0f085b33dc4ab442984ca0a8c4b5441b84ca326a1feca6303550fde35d86b313590d6629e86e880ef285c03b8a1286a30e7c20385c515aa305c53b86310f3a28ac1fb8d0b12650cae423870d0d4d0c863358a2c802b2ffc2d5801504322c6a18dc67312910a8e339893e852f0ea44bd4279869e0d440958c4684d724ec0eec37101fd058e51d866b1425043e3358a0c80e70e7c03940798492209203bc0730b9501d64bb866b12d501ce3e4883e804b009450c83d3004b009403a807304be31e4652868908261a1c2fc8b750bf634e403b807901cb19bc50940798cde277467e8cd080ef19bc5064073847a01dc03a802501ca013c03c807306b209b43bd8ced021d01ce03a80e500f201dc0128073021604d413c4073804a01d4072807d08262dd403b81dd054601f45cd807307fa19a42178a3a80e701cc40986e302c62a220eec07d00e609041a3816306c20a5c53a40e580ee01d401280e502e6077413582a3977628b2135c17303ba201c19040e58546009403a807702e61fac135841501ca0c6c337859f142d0c6e2cf8a3484d704f406e8b750dc609aa151c243004a01d42098b750fd601dc0b982a3063617ec216832b074319a451d432b865627744eb89e6865733f43348a3e863709041a381130742099e13382ea854705cc20d831b05462cd411f8241185a19a43f94173821604d40b9431b86360cac09c86811929106e2f7841b0a5628ea20dc5ef07fa10b42a3841b0cd227a220dc41b0916042c274811f027210a418d843889d31b8c33786168917324c0b9831b023e04d4214843984a20a6c337875a8837044c11f8c9302e60c6c08f841b053510b63348a2287fb1f2c51a43a398f230621d0c8130f362c2c4004365850a1a2213cc68102e101de012807500ee082663c8b2e80ef290c03b8cf083bb09b42ee8c811641043e21680c680ef009403a80770fd6043c1368b3b06c2288c08f8a170a8e136c5d4410f84da04f45ba8b8118421b8c5c183e680ef01dc338876c80ef01d43f5802500ee043c0ee84150ad6039603e85f5165a10ec21c83fd160604d40ba80e50d010776012807d027a05d41048b60821f00942098b750742043c2a386bb12b621cc4a2894b12ae252446b84e90b82101c55081df06ca33e431a86390fee1aa40ee83a30235043e209866d147627a407f8ce1181101de03a87eb004a122c2b5807d0ef217d45968b0304f2043c20a8c9300ed1fae05e80bf077627ca3bcc135021205ca13cc0dd16ea043c08482788ad728d43368954891700942098b75190e0e845cd8b3b085f30f44f443a19676288a12cc591002e100203ac3a1134a244403a80250d0e1a243578ccf085e09944768a0f1316096463b89ee84b30dcc1ce830d0b62225c4fa8a290c620f4415a885f10b6298c38f8721079219540ed81cd08ba122c20b85f1094a289c3e88cbb04b21bda245ca290c6227842098b751742286a217c3a1134a254c03a8025085e31dc219c671144d10be4888687199e28a45c583e31315106e1288428874301d401283a10d0e1a2413286c9083633144d084330bca17c421789a9134e275c4d144338866114663b8c18883701d401283a10d0e1b2413286af0d1203fc1ce848b0bca17c421784510a8e32dc42f885d14c61ffc20d81df06e60f24299890d061a3342299c4db1595106e47488f1083623ca228c451121d10be344813d16ea0d7c217820902e9122e03a8025074203fc1ce86870d920994357856b18ee0d645cd848b0a8e32dc42e87ff0a6609942ccc4c111d115ae1ce86af08262dd448d8b9b08a2151c65b885d0f7a1ffc28c853383be2b2c2b58cd1093a277228ccad71aa9137e1b6837306e22f8c1a14451873a287c51088eb07a20c340ef837315fd10ce2098c6316ea268a214cbab09c6101c62843a1804a01d41d08c77165d0e861d08c870d0e1b243448b2f0be22a64686867319a233f4506441b93ae23ba1f1c30d11190e863448b7510fa104a03ac24300ea08f21acc13d01ba134c659829d821609ae08983e680eb01d4012826b14760a74190c2a11446151c35d8a1704ca23d40ef853109b6354a150c13d01ba32cc6a4429d84d62c72149c37b044e1de41fb426b8b320a4c03a80251676042c089866b0c2e))) (q (q (ReplayFast.packedGroup 6 0x269a078c4ef0ac901de00388dd00ee250c3f8831480ef053c003c06d0072009403b88fd01e2243429881df073e21ac48186bb0916245c09b85410a8a152c2a3890f0d1216c407f8373000e241c2468aa3122a244c3dc885b0e3e316c20284cc800f0e7c35d84ef093a172c3fb88030ff61d9c5608a630f760d9c3dc86a7037e0f243028311000e013463341d38d7620844cb4137921a122c48b839f0d76203c14f84ef120e1f5c48a86310d56217c53184b0825b31c435340f180ee234c214883b00ef01b401c81d308ca0e7c35d85610a82151c03b84b1141a1e8c09b872101e2253c2458689142a158c2d8830d1426179463b89dd1422127432b8611125e2c7c09684be81e31aec1cf84b10f461c843ce8a77183e2b545e78671023e284c1288a1109aa26cc2ec89dd142a2e642d340778ac2151c2a081df0a6219cc245856300ee03c451c8c7716c503c62a386890d76077c1cf8531061a0f2c3d287ff0b9603c44ef85e5143d03c60ef86bb073e0c341e587a50ffe1e8c390879d15821d9c53b85470d1216c42a58545090615040a48137087231dc2f289e3136203c41f880ff0abe0dcc02c83690cae05f4307867d026110e64e589e5154628c407883f10abe195c3088937163e1c3425f43f18872152c2a28a4d0ada128c0034077873e1aec4ab895107e2338c1e5879d0f4a01dc3ff89490b9713bc4da4563873e1aec12d80ff0bde265a2b0c39f0d761e9c258446583a601b401c802512d611942a2854b0a8e25b429881df0d0e1b244ba830d01fe0dcc4af852b92c621dc35d83c90f3a1e9456087ff0f721a9c0df89730c5e1f5c44186a512cd148e318830d0d760f2c0a1879d0946125c560884088cb009401c895f0a62077c35d846512e61a242f2896709de320a232c46512ea122e364868688cb077c35d830d0c621aac6a2885e85470c3431884650795074e03680390546074c474839f0d761a1c36488f316e2122a272c1130a45122e4788c770981074e151839f0d7601b401c81d301fe122c42f86a9150a15045068265129e14ac50a87af13661394509452b8ef22122245c39f14c61e2456a8a13136628544248265129d074e03682a30d7600e40e9867301fe122c1cf852b14ee1e744488279062a14ce13c895906b31b241ac863c8a572b5413283f08917151c245826512a1122e2458265165d122e07f86bb16e60c342a0839f154614ac3c28a770f3a22441e582790ac2158c245811117c60d02245c95712921764245452b8eda03fa272c5410b2a27da245c5d10fb5074e03682a3073e1aec01c80ff0d52217c531878911222b540e9867304f20c541f844098bca20321f8c9571366256213cc393072a24720e9c39f0d761aa442f878900b2047c56a8b4b087221743de874b14c60c3442483cb0392074c0f3848b128a252c204895109b6355413c83f10dcd10264ab8409149213bc4a4448b822205c2204c30d128a252c4ab8409186d102e208801488130e7c35d85d1085e12745f681d303ce2f9431787171142159442987f6854700944b588d9004a099415143398d9214aa140c66b135901b6036823c84d7096c423406d80da1d1a059c0d50166310c3ba831280db01b419483f704d601d41cf806d142e1604258879d0f4a29dc56087ff00e61a9c1a78ad50c56094451d815709de351c2eb85a680e7151c299406d967609ac03a802507ee19ac039806d09d901ce4f6888f073e0a04506406d873e077c25d80730b3e277427b8b170672212c50a8a63191a01b4497426b84d623a41fec66b11e909ae3a383fd00ea0e7c1fb826b111e27b45068a17050314842728547073e217c42e885914c61e243de8ab50b962c5c33f859509860d3c205825705021ed424583ca84d70ff464d811100ea19ac511832907260e7c204885f14c60d241fb824712760bfc13583c488130fdc29043fd8e8e01d41fe8c9b06520e7c1c9811107ee00e4204854101fe2a4449d81ab0ef31e7453b876d98fa0162204c39f07260fdc204471384b6211c07f45a184720924413440982222a4407f893b0f4e06aa1fecc9b00ea19ac1fb84bb004a01cc1cf83fd09d901de5608a770e2501ce4f6888f073e284c12d85c300e601dc58b834f0f0a29dc3c1871f0f3a21642d086a90812152c2b087a907960c2c6a043fd872604442cf89dd1522261c58b892f07fa212a389c40f09aa047c2fd470d848a200237ac23904922002301c40f16a617ee30183548beb034c2b6459f881e176c37a89910b49143633589768867096c5d5442f861a25f46254039804a00e44b78911134a283c286850f0a2e2d3450d89e11a3e254c217866f144e167c219442f873e10ba2cfc25b0bea167c4f745f5873e0e444c58933035617be53c88468b3f15ac5b9898a8ad728ac667852b8bd60832286c039048513a62ed8b2880731364012803912c224044d0823d0a1e145c5a689a3133619bc4d380151352096c20385c51aaa043e62485a0807300e426c80250d76043c47e890d11a60e7c29881df0e8e143c274890e821f00e4012810f169a143c26c850d12be1aec295856b03be1aec298866f1906151c50e8d27143e2dc443d8a208ad7283469b84b08a57077c35d896b197e25b2286cb4d0a2e143c46c88e911d6238c1cf8c0f11e20054260448b83a634ca087c6bb0072136403a839f021e) (ReplayFast.packedGroup 6 0xe74061879d158214843538a0d0c5620242f586190012197c33080e706a1040e3398a0f0d760004461833b02ce040c47480fb06fa03fc1ce899703a601b4597879d0f3e284c5068ac10ee61a9c19e862b044207444e28b1b0c46005a117c2970545040e66a8103031219cc50786bb0002230c0f2816701fe2cc4061879d15820f443538a130c5608bc48681ad195625aa117ca0f03ca1aec061879d15820f445098293044208bc2cd4293941e079435d80c30f3a2b041e887a10eb20a4a14bc5bf0a45040e66a80010ce6230c497837b141e267c3d087590f3a2b0466581890d7607940b380ff111a14843538a0d0c560a5c4b5810304f606b214bca0f06f6267c3ce8ac114261e843ac8cab121a089c149cc31052d040e4b588c3121a089c1498c31189e19c44ee8a130b3e040a14bca0f196e0aca104c5c70b922a1a0fcc1f90625068629784970ad9050635d83cb025a152c0d041318a9631c203ec9c51195009635d854507821aa2003c2490681000639b8001134a00944b7839f000e0be40988b0706ca28ac65286b9145201f44f085bd0412254c14b81410722289c15a893285f300045078025000e04c428b8b4d0412254c4f781418be609046938c8f028220d4167c10b068d0a5e3b586ed04872c4c41a42098002347a0b4c307111905062f98d1682630004121411b8bba163a070c1b90ab101ee0c4816880eb178c1674001800e01d4000807b13421aec1cf80e109b22c1c50a8ca51426046c102839307220db4104411b81c213640a040e180ea01ec4d0839f0d76001c00080e106da046c5838a15194a284c1b28131129e0e4c1c8820991d2332c0ef8cdc826318c44d0839f0d7604c44748ad30f3a29dc5608c1f0d561d0c08f8541099e2832098c36d13420e5407f8ccb1119046e1b6839f0d7627b44dd888f0a1e145c50689dd0a8e04c44a78393072223a407f892f03be2a1466d885f10ba0c1417c878b0ffe0d9c1b482ab02f6046a098c39f0d7604c42a386bb072a03fc4978a8510be217453187bd0ffa285456186a31425038603d8007000203841028141800e08240004131852e23a2070c51713ba143c5068b4d040a347467e8cf7142501ee098807a80fb01f42fe8bbf087611a425980b901ce3304070407b80f6001c1d18000826301ec00380010a1e145c5a689a3172204c4631407b8002001c03a80250d760e7c0a0836d0636136426d84ef160e329403d81df0ce60c541c884151442287c6668cdc882b31a43448c7913ce279449485b1056a278a1fbc61104fd01ee27784db05020e4c03d431b82820db403a839f0d76001c000831b03be19cc1fb8b07194a1054216880f0722151c4988a21143e0c1c66e442d8d7625444ac842d12ad10561cf8c69082611d440742b5860e184415a43f78d760e7c0ef86730a620db4287851707ee203c1c885471262277c2288b9114410c6e003800102820c6c63c84c10726082218dc6bb0a1e145c5a68673082a0e4c3cb88e311d6236c42e885b0f7a1c8428c8d27158623bc18d88f2882b1aec46b8951129209e4131885d10b61ef43908d55080e255c6938ac312aa256418dc5c70c22127460041418002001c0a084db09de19cc18a876b16261bb44098c690f350c564a88c6912910a064718c6911d501ee26c8b0709de01ec634831a80f713645cd841500f5050603a839f0002001c140876b16261bb41f383150fea203c2a085470282204a216c74315ee01ca1fbc1890a1e145c5a6844508590a0603a800700020a04104407b80fa17f45df843b08d201ec2594281873e143c28b8b4d0ce625444a48cb710ba1ef46aa840712ae04c62f38748800301d400383f70002268450b839f026213dc4ee8281040a0e4c4748987132e1e7453b884704a219ec276428180021322098c00700ea0fdc00089a1142e0e7c59d8205072623a44c389970f3a1e8453b8ac1156a211c353867f04a218ac2cb866914262acc5084001850201d4555839f07ee001c0a4848906da0e4c1c8866b140a274c45288f501fe24ec0ef806d132e1e743d18a770ece2b042928059193e0d9c108817d054e0aa415581310e4a1ca401486e109e2024424c8001060a1c52244c66b08f902ce05986a683cf152c65340b3879615b416e80b281ab079c1e580d50ad908163b58b130c2e1d6c102447d8ed611966a4834488a30c1c4da8abd079110e664583288853247409b88d683e7121424186aa821319b450b4075800e00944b0896b00ea042449f8bd301fe257c0f98b0712ea10e4183842888730dcc29881df0d760f243ce8ac10a4a084429589b683e71364287880f0a8e25b2084c0250ce625aa03dc1f300f6042468842698bce09a42d54429962a247a09bc1df00730dfc1e34007885200e409b8007141e27bc2148007134a2444012896f073e00e421c8c7716e228a221cca2b199e2b82214c00704850fc642e829f8f7a138c3514297932a2b4a03bc48911ad01b635d8c88800f00940038961052e01b401c8077026f1abc34340f18ce6250a03bc06d000e2684480802512c200e403b813701e2151c4d186870d1216c44bd829f135231dc59b429f8a82096c3188b510f720d5c42d811f0e3e133c20285a2826f331434340f18a6200944b080f1134611446a189a881e31a24354885d10b61ffc38f80f11336179455189a908fa)) (q (ReplayFast.packedGroup 6 0xa1c0a6835481a719bc4e340cb86fe0f3415d819880c333540304085883a039c1a8406180c219ac47a8531004e03f450281e509e61aec0428a3f0196217c42b885d14c61bfc52f87ff07962e1c0af84b903ce03542e5830d1111032e3358085147e018447a8531004e03f445289d303ca13cc35d80cb0f421e9439887ff02be010c0f3856d03421a9c0698c708197032c47a408580c219ac47a8531004e03f44528a0503ca13cc35d8645010a217c42b885d14c61bfc52f87ff0796057c25c81e70ada03540168459083a129c09887d105f61bda042c64500c219ac47a8531004e03f445289d3140a079427986bb045a1e7c3d087a514be1cc43ff84b902be010c0f3856d01a61164042422d8cd6018447a802701971aec11b80fe810b10741a84061804e032c36e866b140a274c4528a3f00c2021449d41dd969e2ff448c4085860e079427986bb07961e743cf87a10f4a2b0435087310ffe010c0d081dd0a4e1a7c07f860901ce0dc404241dd8d7613cc0f287a50ffe0684021879d1582079c2b684a302590186553806082a72d3c5fe40cb800607743358438810b0b14161808501960aac154815302bd01d603a832883bb077440f40b38d76079c05941dd804e079435d81dd0fee200c5608a63079619ac17f822d0d76000c00086a90a82151c12a422d804e07940ee88030cd61fdc56086ff0635077601386bb00e608b43ce87a115821cc43ac866b067a27a40ee852f140e28d4182830b00ca0a4414385b10b72094419b8a3a860b27a435d86a90a8e288c4e986bb0d4e2104315831283bb009c001822d0f3a2b043d087310cd60cf40f286bb09e600042b485410a8e077417f8255860a0ca20eec66b0652009c11687a10cd613cc35d81e50ad2151c2a0856d03ce000c3ce8a7715821cc43ac833d13a61e7c35080430f2a01cc32280010b020c140ee8351011601940f1810101ee0a1c12881570e2609542aa41dd88be11740ee82c486a3129c3e987d1005218dc37b433d83ca0c6e35d84f30002105c035851d02ba047c35485410a8e1344511422d804e079435d800307960bdc17f866b127618841c7822c862728ec2f08bf4860b0c142f6809d0c3a1be2182c51d1252277c64689f6856b19ac4f440738cd62292001c0270186254c0018c9b056a3354017c36d11f6079435d830511ae00bc4ac8073157a0f1a017c53101fa07942798645078e1e7c3d087a5160a297c39887ff033600bc25c430586da23ec0f286bb031209e407f8b9112b20c1c4cf81ad111a1e7449f8957158233ac35342b599aa030c4a98027000623ec64d82f912b213cc35d82b511ae03f4298807310061fe45318a5f085212e41f48b2f0be61972039c53101fa079427986bb008601cc0f3856d034226d44a884a31292142c2fe820f0e5a0e5c21e42b58186009c0018c9b05f22cbc117c9530312256447d81e50be603fc567891d16720c1c0d6888d127e33a44ab420f8d7625144398ac1025900be017813082831aec1e583110281000e01380c312a6079435d827b193608bc1b6800319c625641e6836303c31e7456080959292256435d80ff04c60e743dc86a7178a2df4619400386da079427986bb129621cc36482b511ae03f4298809517ee03e44a489c112a201cc40187f90cde298c0018a5f041e066c25c87ad08c20fe204ac0fd0e5e1cc45828a5f0f42066c25c83cd078e2abc0f0802f08c20bfc04a42b58d921aec13c80ff05fe0e740d5879d0f422b043ac86a704c618ac4e0894900d60a4414385b10b8a0944588422f9936009c0618953045e235c29882f919aa030c15a895285f30ce4597422f9936009c061895306b233544ac827b19c6079427986bb128a21cc547884f0f3a25243ee822f12ae2df44828405081e35544a8422f8d7608ba15ac95904f6338c0f284f30d7625144398a8f0f3a1e9456087ff008615b424b84a301cd0ace07789fd17010a4e5c08116804f000406188b1004e233414982b3172222b2159c6c905f2231c15988ab0a620ad217cc8c7197213bc4e088bc85670e4c15942b58d92335446386bb10c622e415a8393052e034445580ff00b61e743d281df00da1a7456087ff19062314353856d138218ac24788bd0cbe33cc24885df1082232a15ac3390f610ace36489d10a7a0a8e30f869e852f0db41c883c505fe22ba03ec393052e0d12013c001018622c44638cd500fa14c44558393004e24b409187b0804f000406188b1118e335403e8531004e22aa03ec2930002231c03e8cb909de22f455187b080fb030c1498001118e1aec458886311720a8c07a807d115a0a5c45581df101e15142a58547118a31a445e89b50fee200c3fc8ac114c6297c1e584b906220fac096429787261dac496407d85460a4c00087b104f6000446386bb018622c414b834306da0e4c06880ff000a0f8c34e807c852f000446386bb10c622e41238239115e24b445581df06fe203c2288547052e22f446287d711950a8e00087b101860a4c00088b105462e2445642a381860a4c00088c70d7622c413d834506da0e4c1c880d1115622bc07f800503be01b434d8451118a002445e42938002150a0e8c39d116904c627984b90ada057c0698459083a129c03881038e0e1f52061c0c3029d039e35381310d51030e0b380010ce6230c50781e50d76040c6688a1501fe) (ReplayFast.packedGroup 6 0x1e7456088971386001435385270d36032c0e5819b0d0a05fc04380910bee31c45154115868a0d0c01e8117003a09342b585f10d721a14348800481ab24444998391097e2c7c1a288e1007a045c077835f06c20bbc1288277158628ac65486b90b9229aa062c00b018a000a067c4d907862ef43d08a1b0e621d6428580cf00d62782069c9e10f3a1e843ac80d3023e0544143825b149228a2069cac114ee34c45148b410bf5033e0ae8291050e047c094825b143628a452489e1051a17342b58a26818b23b41c98345068629bc11c89ee8127344c1e540858d72310451483cb0f421d6414689e109d227ba030c3210017000c013800100160e4c068806101fe0194016c53101fa0e740f284f30d7600b45bf40658726219c46f88e50f2e03fc1ce836d03ca13cc35d83c70f3a1e9453b876715821ffc10888db0d4e010c03288d900b2211c090836706d20b8410a82ab03021cec39e873f14ca13c445081010265019607f839d06da0f1c3d087590e621e5c1c98065172232b4479816911e101963cb839311a6001417f8c070d3601ac622868680c3000c005804b004d017e1a3823f046230b4372813f170203cc17781bc80970e4c1fe839105823354006c53101fa079427986bb0095002e03080270006003466a81e509e61aec00580fd0a62012e09b802d82660122005c1e509e61aec07f8371078e1e743d087a50ece2b0439887ff04221484021800b06960d1407a8159089a0da2005c1e50d7613cc1b883c70f4a1ffc02187a10e6220c43ce8ac10d4e148410881f30ece29dc005804b00b2211c1b3836905c20aac01681210302057c39e873f09e204cc03f806700be2282016c1e50d760dc41e3879d0ece002c025836714ee211c10a8ac10d4e0b841b484f30f4a1ffc02187a10e6220c4290821103e6040407b8181096e1cec39e856d005a2994278849f00bf240c4df8c691361012e4ba844304ad002e0f286bb09e60dc41e387a50ffe010c3d0873110621e7456086a7042207cc3b381bf0342012c005807f035a2f4c47e400b98e213c40058578809713cc0f28371078e1e943ff81a1060e1e8439888310f3e1a8408084b7008a15b40498647058901263d287ff03ca13cc35d81990091011e0f984fc805b079435d84f305fe0f2c3d287ff0f421d6439880470cee00b403281e3050e33cc08f812904b605344df89b11492272a016c4f3045a079408086bb05fe0f2c3ce87a10f4a29dc56087590ffe07cc098804309fa110422589cf067219bc391400d99aa018401384f30d76000c000802d0a62003407f805f068a03d403f804b162a2e4449c407f83ca022c18587311a11017e29881e509e61aec18883cb0f3a1e8456087310a420f443548541096e057c0ac808b00ce047c0698907122a0314487400d8002009c0018061005a14a429785310a4e13cc07f800d010a017c0f286bb00020014068810d022a01fc3ce87a115821cc441880cf01c6082c06082e3065e1b24591407f8002034403f8a80819f033c568869f071e1b2401140cf8d761a9c31586a9124a24e449088410d9224dc4e085df0c5901fe1a184df0eee1a7c03f86c90e2102161a28002801b079427986bb001a079435d8a8107960c3402f8744801b1e743d0876715821cc40f982110d4e06fc418812d0c5e002c006402d83ca13cc35d802d150604cc067808501a904ce3d087a50e621ffc2fa815e8097234c47c89170d921884683869e808b0c442518735079500b607f81e50d760aec11b802d10de219c1a28b1f169e0454022402d81fe1aec0f282bb046e0f2c54084f31906151c2a5854509062a0c02587f710061fe453b8ac10dfe297c353815f02b212e416e802d07c21bcc3828727026601c40fc87610eee095a038c3e1005a0c3463883eb00e104ce08f834b068a0d0c26f813306c200f407482191a5d012e07f86bb03ca0aec11b805f0095034e1a2876b0502334c5a783e70f8a204c28584ce80bf0d143b58343162a00f446a404b89e6079435d856d150603fc15d83cb1906152c24181bb046a012c47e81f905ba0b6c3538a9d108d012e35d81e5057608dc1e584f31906152c2a2848305f613c439e877704ae1a3c09081810096017c069404b80960d0a069c4f30d76079464180d305f9017e02f815f0e5a29dc3b38ac10efd08d635d81e5079613cc6418483061a23f4059868f10be215c09086ff14be0ab40af802d097106ee35d81e5057608dc1e58a8109e6320c2a3854b09060d2c3a284df05f60c346a084f10e4e1cf43bb8235026606ec3978a5f09720f8416f4235868a0d0c01e80e9022e01fc11a866f19b101fe126893900fe095216fc7270a8e152c2a2848309e61aec099818103761cb439787671582297c16f845910810bf62a584830d761d843c087830f1a216416f884108ae19bc5f542ad8d7615b41e58c830a96151424182fd061a0684324864b0e2e214448180b30f9a215c156871a857713cc641854b0f4a1ffc541804884af23644ba89b904ab1b2434f414b8d4e320c2a58545090618cc0d0862f01ce0036006814a810b30340af404b8672091c49c404989e615b4021879d0f3e1e845608a5f0e620212023c049008e012c575422d83ca066635d854b19050536148828704b6094c63d88190cde1752042c4f3106207cc0af84b908b20f84042413184ae)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc02b8081051602e405b825107760d6a02ec40709ba0d2c3ee8ac119f2131c3538ce50a9a153c09786350e4a1ca4393802909e23564044849507d601a402e87bb01ad019630c86cf0226042c0b2816d0b42164427d840109560d841af8c5d0af5012e024893b04ca23d448c80450b2a105c2098003077e01940258a23027a2fbc1b0835f0aae315a025c63106fe0bfc50288a513a6137402540658c620dfc17f8a05114a274c26c85091446012e203830f18e6109c3ce882d0792193c0e686130c1a1c64573404987222c7c23240458b82171448c404384720924011403989ba1a8a017c5e7194a346c54d40278006009c01688cc804f000c3658bb1118a261428888bd080e1a142d884d9005e0d8408f84c70fc21c7c013402f8c62101c1288c60805b1b541ba87b0804f101c04b400d8a2a2612001c00b001a244400186af0d6a1ae45168a711455000e0058027077e030c4a9898b0002231c1c9886911da000c00689111aae0e44499836d138627d4016879d0f3e29dc3b38ac1160a1aa4017896f019e0c82017c0fd024a327c5d6836702fe154415582b90fda066c29a8028805b23b44348038801b002c190800b077e000446380c312a60034013839112660bfc1b6827b072623b4068886901fa032a015ca7715820caa013c00b077e030c0628952804b08e42c6400d9aae002e0068c9b077e0004061800d116213cc0f2894510e6002c11086bb1a9e009447d802f05f22564013802d0f3a1e843d28ac10e621ffc02181a1008a00ac0af804900ce0252024c6bb01cd01163048611159a2552015c3bf0002030c00688b1020203dc0f284f30016353c012802f05f22564013802d0f3a1e943ff802b0f461c84183804911ae252c4a288730d76011425186530c5e08bc4508955044a1bba022c3bf0002030c00688b103ca13cc0058d4f004a00bc17c8959004e00b43ce87a50ffe1aec0d080431582251443980e680571aec0d08043008a012a013c00d077e030c00088b1004a23ec0058d4f005e0be44ac84f303ca252c4a288730d76247403280270a5214bc567895500561e743d08ac10e62025437e80e6805723ec0f2894b128a21cc35d83cb170e0c44073885f10ba216c37f87ff0e4205640af802b00da152c0938c4b062901b65738c71150e0824305864c804f13cc0f2802680cb00341df80c3001600044588d4f004a00bc17c89590092252c4a2887301fe12dc07b84f303ca1aec02280650f3a1e943b38ac10ffe052a032c4f30d76079464185450a96011407b8b870e1e1ce463d818104260dac3c8878d0ffe215c059404b83ce083a024c4f303ca252c4a2887301fa14c4013c19900d900961df80010186002c0068d4f116213cc0f2894510e61aec01288d7004e09e41b682290456088c01680ff12aa1e743d087a50ece2b0439887ff04c6084402180491942252404a86c90011012607b83b906d1009e00683bf018600044588d4f004a235c13d86bb06b22564671884f03c22a3a012c4f30d760efc0c480fd0a6201dc03f8048801b33540328071001a009443f800a804b0194038866b0096009c0328025123223d43b580a8805b079435d8a81057a0f2a013c071005a03fa012c07100ca3354012800d87220e4c335893b001a0ff2012c3bf00163354032807100021aec0f2807309e608841a480f500fe009429385290a5e016c068819d004e1e743d08ac10e62328433589d3060a039c51f402784421aec5408a8f05ee0af4186866b12760b5c51f40258d7613cc03f81e500e6009c0cc804902be2a04547872d0e5e1cc415e830d1582297c3fd81f3004a12e42b685690cd60f8422c8351127628fc42083ef1476323451a4071877e0004032854280db1aec27981e5008a01245c386f70e060f2c641854500da1fdc40187f915821bfc52f86a702be01c425c406d83ca1aec279804500922e1c2e581a10282217c37f87df02bd019600582210686335407f8085077e0004036802d00c901b635d88ad00fa22ac4cb806d03be14c43d288c50ffe31a45c888bd0b962332042c0ff077e0004042802d018a01961c980d100c9031653d800a810b0efc00088b910c603fc66a800b04421aec1a18347097e0db41c9829701ea22bc45580d10f3a1e7c11581df0a62016c5608525160a232434d819b06ea021c04880e71199018605488f4804f13cc35d807f05060124547400b877e000e00080270006002c03080c50312034466a808501a603e435c813081f303e41838131972228aa07cc0cf12de2e44515837f03ae0f1c3ce8ac10ece29dc13d898b108e04941b38d2507a206fc1b486a9055205fc13080d58aa21efc3a940d3962a24ca067cb15195a2e444998a2914560dfc1838d3c810b244407e81d701aa25bc042893306fe0bfc1e187a10e622dac4f080cf0d5e1ae451589c1197206bc50d40cf83ae03f43d0873116d61e7453b89c313ea034c52d80f909f9021648880fd03ae06241c88131010a1ae4515856b144e262c1b980cf18221e62098c2f719521b24310869f0a7e0456169847708d60bb410d408587961e843988b6b13c2034c0498085025228ac66789c11435034e65c84e101a5035648880fd03ae062406a837f05fe032e1e187a10e622dac4f080cb0d5e1ae434285f71455032e0c482b7022a262c0eb891105fe0dfc1e1879f160a) (ReplayFast.packedGroup 6 0xc337803a80cf009c555403b831228d4033893b0722091c312859105aa0b4406d803a80cf1e7456086a70c561aa42a0809b023e094c128879f14be09ec50289d3114e229432282b700ce0cc40ab82f5097a07fc0e380c70192311c4b2807b07ea12e203dc52d0a6a04b2017c919119e11f44ad402d8cd600b40a5802711ea0994555402d8296009c016807b0f3a2b0433580ff07a200bc555407b8cd601ea03fc5dd159101ee35c814b00ca33541e28307005a009c49d8b15155500b6335802c80cb06241b68373139a02a403d402d804e246433980ff06e6335435c80650296000c2ae8027077e256c03b804900fe00b451a414b804e150a0a0c23304cd04fe306843682771b444b4407b877e01ea09cc3af039d02263678088826f0dcc69241338d822c5a098c509027504be20b8c648207176c2084049927601244ad40a9963e12fc5898c52805f000c1df8077005d027e0d3809f104d009e01380a90202000a065c0ff01960f42080c6cb18e902a601380030d9619bc0808a31015229c4519410180061b2c4c1802681ef19cc4aa40a9965e19bc01383bf162a24d466380ff06e22232039c1d701fa024a013c00300e6039c039802700061cac52786cb01fe245c06b80a9122a223418388f9072203da069c7b915723152039c501004f000c013806f8a222612016c22b05fe0e7435c85c90c2206ac3cf87a10f461a843ac872106020b141488657011a117c03781030949009e339802700061b2c03980a7005a02a44ac8ce312ae034c69e40a78d96035c07380a9014e279469f89e681cf1b2c1ba40d78d960db407b80ff139a0dc429d869f0c461be2053c6cb0152039c07f80f7014e035c29d869f0c46248c00f801700420c34446880081ef189412380df04b1039e1c9839101fe029c06bc8f307c623c2053c39d03ae2fdc05c87310d721e84530893880e7009c00186cb00e6035c4a480ff073a039c1b680a681cf1b2c07f89e301ce03dc471853b0d3e187c08040f78d9604bc0a480ff031203dc07c8966825f24a406f8101803e005c4ff40f783ae0bfc55b8d2501ed03e65618345068600f45ea40e78d960e4c1c888e31252075c07e82ff04560f0c3ce87a114ee1d6407389671a4a2b5407bc9df09fe2792073c6850b621a1c14484d91561035e0018b2f0c8a1b2c07f80d706e60dc41b680e70a761ddc34f40d78d9603fc1ce86450cde035c15f8c3517d5035e1c9839111de24d40eb8bf705fe2cfa039c07315ba2522053c37306e2238c494853b01be029c34f890b003e1e6a039c0270006035c03980030d9619bc51980f706da03fc1b8893501be2faa07bc30d0d720e7c0018a570f3a29dc56080ff00b21aa408f81290a822f2450e40e786da27343ec80df8a722d6a05ccbf7166608da039c06b09ea2e8c0a486cb0cde28cc4aa897114621ae41868bb10172280c3d08cd5079603140eb836d00e5031635c830d018a0f1206bc0030d9616542ff8684805b1b2c19c85eb0c321034208858d0b16010420084ab0c36199c20582c717be092a013c0f7004e00b400140a981522bf2013c0030d96009c06b80df01ce03de006800280cf1e7456086a70c5e1e7c2e880671856184c3e340e7919a22cc69d88ca81bf119c20540d780061b2c5b387b081a70db4069891d12820dbc29d838281a70adc59c402780061b2c5b388cd0d72074434380271a36232c67a87b0819f27c4240848509062342065ca9d00b103163d080b98e621d6458640b386ce085413040a99a3633d204ac06b051d01f61d58aa50fdd01ce12e834480cb0c34422403386ba0d8467680ef185a2ff41c983bb022e0b9c019829a806b01941a38035015201ca01ac08900ca0d1c02488a700fa27a428985e1095a021401a863f06ba0b9c332407d809202240328347114e105c03e82a10822025401ac27304e207fc126803502ed01f620b808900ca1424208807d012b0d7467683bb0c7e16ba03ec50900920d1c04488a704e609c40ff824d006a05bc09c80c7095e1a5c2ad857a80cb352419f807c80bb01741a385a100e204d41a382490472186464c827700ca02e4040817280cb09dc05c82e505e20204331857102dd017630c808902260cfc2d284fb0b22104c032840116ea12ac02e806c8097022419f804a8113116c1de404b9a92144c256806d011204f42ab836100960d7a044c3431a92144c256806d011233b42ad4089914e09bc0ff86971679019e13f879d0f461d9c5608721193e1aa432b817f036212842498c70805f019c044826d0fd60d741b08ced026a19d417980c7005e27a461685e901bd022651d89e50a2a097a03fc0890fd602544f4807f01530254042834704e632642d040958a2a31da044ca3b149e2792042c51303fe05c40bb813914a901de0018077077e00342188a3a80ef105c00183bf00ee003451d807f068e01ce2d0813506c201cc1af407f821635242d0807d84e20baa03bc003001a0ca2039cd4b04e60eea038c6cf0c3212b42f6864280cf142409e80dd00ce1b8c14e406d8d9e116c2ba40678a122dd2025c26f07750116001804b147e18643678417077e288c0228113021601942d0859109f61004255857500bb15fc0f7855a808b099447a804912760dfc48c82ff140a22944e98045082e0d1c11085a1049203a409a805d077e1d543ce83c90392)) (q (ReplayFast.packedGroup 6 0x9c4868a1100d601c4497837100da075c47489db0726019a038c6cb0722037c052406d85fe30e4445405f804e2852018c6cb0062009c4868a11141a01ac2e684eb00be0e4c29d80678aee1a7a02fc90d1422052447481d706e60104637892f02520e4407c896a80631b2c2ae8149004e24345088a0d142a2e8c186806b09d6017c47489db0726016c34f81c9014a0f2c3138031125d017e1868373026e03144b5405d81f62a2a02bc6bb0d7228aa025c54703ca10ba024c1010185011647d89550b9a01ac020c22b008100be01789e1005e139c4ef404185fe2aa201dc30d185e2e14547402f89f213ac50d402980820f92001c003193600bc01440358ce22842000c515000100ce35c80d28053009c46140038676000c0148a1680631844115879f0f421e8c0c987590e421614148841d0cad00a6014802f877e0036006800080530cec00188c2804b044c124834680073354013895b0052009c0178a3b001e28fc3578049004e28ec001800f147e02241c8893b01fe0e4c47a836d140a274c45288cf077e09ec17f803512ee00cc2eb8619128e00942c683e91a9208842d080e900620d9c1b482a7055205e401d878114ee297c3ce83c3039235640c5818f031a299437584b900ae33ba01dcadf00b100c617f878f0ece1e0c3ce8059108e0f0c08f81c9039a076c0b78c4700ae04140468030806b02244538034805f009c001800f147e233c01789770076003c51f808901fe16541c8893b072623d41b68a0513a6229417f8ad5156e1e043c2878d0df60d9c1b482a7055205f46ac8a65045230ac53f89e900e228d2017c0270d5e003c51f803b0b2a003c0138a3f00060efc13d805d065100a6013895b19aa00a44bb802f004e000c0078a3f011203fc1c8893b072623d41b68a0513a6229451d8045009301d448c4045801e22443ce879f14ee1d9c5608b0500b2211c1d2836706d21a9c35481b304a618140be817f0c76113c411882b0a6a02445328717020a076c0cd402f804e000c0078a3f011203fc1c8893b005e00ee21c8918805f2e7c4484029804e233c4ad800f147e000c66a83bf01fe00a43678049005e04f45b0850901ba0d84177804b0776104c098402f804e28ec0078a3f005e322c019c0270d1900be01388cf001e28fc001891903561e7456086a90a8200bc4f484ad0a2601b2017c027119e01143464029801e009c51f8003077e165403b89e90bc2339c453827104e63524042400f8ce619ac007802712b5003e3358027005e019c02f8595007612ec019802712ee000c2ae839f001e00bc35c80ff16fe0dcc3ce8a770ece2b040928369037e1aa40bf80d50051017e017802700be019e47a839303b9017e0198027147625dc1cf800f0d7203fc1e88a8d16fd00ee019802712ee003c01789190d7219145118129007603fc02c8a770f3a291c03f8328807700cc0138977001e288c09480cb147500ce0078027005e246403388f503ae335458a893b060e052435c83bf00760f2c511879d158201cc136803300bd01ce3dc8a3a80cf0e4c0a9403b801e1384013802f1232335458a893b060e1ae40eb80fd06fe0f2c3ce8ac10f722e5451d402f8cd6000c017800f061a052435c802712ee0e7c69d8a3b0076288c03388f5072614ec07f805b03920f2c3ce87a114ee2b043988759108e1a9c128807a80cf009c69d8a3b073e003c18686b903ae0f2c3ce87a114ee2b043988bf713d21414301403b805e009c4bb839f001e0c340a486b909c204a403988f50a7603fc02d805903923132017c66b19aa000c013800f061a052435c88a7005e00ec03388f5072614ec02d81c903d60f2c139879d0f422b0439887590d4e01ee315807b13d22dac362828c80f7103c2d74067804e3354017803b01fe000c00786b916fe02e43ce89e91582103c28284750d5100ee07f89d3114e2294001800f061a052435c8a23007623d429d805b039207ac1e582730f3a2b04353862b0d1a16bc08185a68077003c270830d0d72075c5bf837301fa024c3ce879f0f42049c5608b0514be1cc435486a703aa153403d8c71097211840cd402f99aa000c013800f061a052435c8a3b01fe0f44446885f06e6298c47a83cb0a76072402d402d8a62077c1e48abd0b95003e007802d0cd6009c46788f512322d0c20d402d8cd600ec1df802d076e003c66a802700061ae407f88cf114e23d40fa853b01361e7453b87671582211c35382510c56019c1c98111034e068c0bc836906d60dc4152893b01322cac0178bd1030a0b2417a80c6813703fc35c8645148e2dec424895b0222028201dc02d004e1432017cbe1013d003e335800e805302cc423400f805a335401386b912ee03fc45289d3140a0dcc007802f0f3a1e7c53b876715822c14423805906ce0da40df83d10d4e0854076860502fe09843a6874f0cf21b840148d59055e023429a8105033500be0078027005a25dc32286b9148e19cc4ad8391005d003e07f8373004e00b44bb8a0513a6229466a86b9061a04e41e2879d0f3e1e8c53b876715821a84423805906ce0da43538253013603b4302817f007604140c8818b188e1bbc00787cd0eca126c15787150c2609f4180403b804e00b44bb80ff19aa1ae41b9830d078a1e7456086a700ce1d9c1b4817f02f20d9c30282a514ee01640768847027234ec46783bf076e) (ReplayFast.packedGroup 6 0x28ec05389e515460282053cb6b16f20a3204dc55d01ca024c5188085029201cc1cc807f12e6284c07e80a7122a19ac51d86d916da2f6c04d89e5025201ac0ad872d14ee3272053c0e50f6628c2050ca1f147a1adc5da409f8a161a1a042c8cb01421b344658b13013e02840428581014e02a634386850a2e17fa053c073119602841cc864500ea19bc04240a18742021204fc76b0dda2002042ca311626021204dc4e109e62f6a049ca3111e20d0c5a786f4810b1bd4091808480e701cc04d83da80e70d141a1807315f608e40494073813e0f541a1807305321a140b140738312027c4c780a114160f5439b8343068a00f4039853901be1a7c3118a73022d01ce465807f12e60ea40398a2901c2284c5f88a1f09ae1344239809881430d141ea816d14261a1c04c409f87b2026e50986cd013319ac51d409587be0f6c1da897e81270394518407f80fe058a048c9a90056284a044c01d157d01fe33b807f0d9a02441a18345007a1a1434380890126062408b80ef06c20a54414409381221a1c0448685068a0d0c44f88f115f60c645a789c9024608643e18ae503ee142c1d685fe812319dc1c4807f80fe26a2044c343068a2c4c01e816510021dac41440858682044c400407f801628f202ec1d900b901de1b4836702f605f4613407580ee285403a8a53142101d636b8671129e21c450980750d0e1b5c1c4876280eb19c44a78389065a0c7443081ed035202f4192892f05ee243450c86d700fe27741d683db12d607044c3807500f732bc658407584b608ac2e6888f137627b426c85150a1e283c506807b0a8e101c219835700ea085c40b8815025618e43af874b05162c24533407f8bee14da03dc547053e1e1a03bcbaf142901d636f86ac80e705840778c1a80df185416284610b0901b62e2809480bf017c4d38a971355017e33789a080af0e9c474404b8056230a01fc03f16ed01260058041143100ce17f8032808b135c2158412807f00fc13b404180560f4a01dc00b005613b2017c019002220ca015c66b0015009e2738aac8017002c0018a17001e28fc5038329000700ec0018c690015000e0178027000625ac506839f005601cc35d8bb4805f00ec656802e80632d3c572402f801600ec00185fd005e0efc0138a1310862d1c02b805f00e600c431881e506860d143d98b150eb6284466580ef0b661c2a01dc02b077e0104024803a808300ac005804500ce015c28580030096009c0208a0f12d61ebc1cf830d151e1e7453b8ac10c05019e36489c08093002c022850b009600bc00181490d0e0d0c66a83450d121abc55187d7007a16c40248117004e1ebc5088a1318160c3431883f7125d012600e82b2808b000c015802f00e600c435d8045004e28344fd896a808b1aec0258149068633541a28b77007e086413b8ac300be009c1868a0d132a2a3a01fcb7701820bbc0a2835e805f002c017803f0bfa1a4c3d5403f80560efc01f803a8083009c022403f807e1aec1df802b000605241c980d1001600bc28586870d36001201fc02b01fe002c017850b06da1a242fb85e51a3228a2019c307122d00c61df803a805f00ac039800306da03fc5748027141900ae037800b8056326c015800b005600cc01589e900060db44c98391072624ec47a81d7007e1ae451f8031005d00fe0158a17005e00ac1c988f501fe27a4001800f017228fc64589188067022451f800f142d00c6645891905fe0f0c3d0873117ee285a005ca2d0016285a017c329005700ac01783bf004e253c0248b2e805700bc66a802b020231d412086c901fe009c5078a150062284c08d89c516361a6401f8340806301d40e988e8805700bc66a8003077e00cc5c8803100ae03fc0138a11111e27b44dd8a0f142a079427c8067142601044b5802b080a01d403688e880eb0e4c038ccd3169e1dac30b406d8b8e127427c8b7f06e61e743d0898114ee1d9c56087bb0a8a211c02c83670d4e107c09082150c5e3212015c269005623a41c983a7068900ae2f38b7f00561e72033c5c7093a18c43dc885d10b61ffc3908c4b18da253432a404199562e4c6358708806700bc66a86cb1762260c0338027141a2844509803314e2017a017c02f009500ee0138076805f010443d8003005e010405d8cd500ae00c40138a15141e0c342e8849d007607940a184050c6233d450940459426285469d896a8083012c020807100f6191400183bf00ce34e40f286bb01fe01dc05c867300890106038807b19aa000c07f807500ce01ac36480271422283c2e681e5008201b44978b25014a14f447489970f421cc45418cb480db0dc4036404186da0e44020892e80f7000c66a807100ae2e8c01883cf00d6003c1868a11111e26ec5078a8f03ca13e424e851f0f462e34217814307da160c390854b0a8a1bc46384071817600ba018c9dd001e279a017ccd5000600c407f802f0097009c486402f877e00bc0138077005e039c0138411077e253c02f8cf5166201c2017c87b00f6015c017804b00cd01ee07380a70822017c67a80d700e30f8c509403199aa000c01880fe808b01c41b8804480ef030c4a740718a66235a018cb2f0292019c018802f0a3601c403ac6bb00e7009c5074071809626cc0138a0d141e284c2a383f11509012e02f8027121a28340258a0e80cf009c4ee40318d96157401886b900be))) (q (q (ReplayFast.packedGroup 6 0x4c60a680d18cd627b203ec07d1411031635f830d0b9d01f603e866f13d901f622480ad016210fc22380af0e4605144a5807d12120344120858f020611c40ab407d889202b4058843f088e02bc3918131133a05444ec81451296031450085d102b601f418185731255056e35786b1010a28120a8c9ed0cd605440ad8a05019608720d0c15703020a8a0adc15702b619a44fc40bf86f202fa016c6c3005902ee2e280ba833b157429f419b8aba146a0ccc55d0ab1001e2be8006832315ec003418f8aea001a0c6c203000d062e0f88006830f15bc00341858402001a0c0c539000d05fe29d800682fb1b6c00341738a2a001a0b8c6cf000d05be36c800682d3141c003416383f6001a0b0c6cb000d0576369800682b7188c06f41578042007c00b845482a714440034151933a05360058a0882971214240847f0b6e0fbc5dc41458ce627b20a1c483090211fc03585c5179a108a09ec3ab141104de241824f141104d63598a08826300ac4f6412d890212142ce412b99962852093c66d0091046e1c28344822713ac62f40e782022d3407340e185ca09d2022c1350235001e5798007134a002c5174007808a001c69c404595e628b4366868715e628b40228cff1a71011668f895307120d0c5798a2d1a3e254c28d81270226283c01e811701de27bc36686850712021402280e10ab207141ed41279a3e2b644a9412587120d0c5398c1c8227347c4a98af3145a0e243668343152a1a7c10e85871a71031e06d8c1c8127024c0f6802e818b026c09d40079a3e254c1c48b13024620d40038d1f12a6044c12140bf93aa006205ec3d70d360f72049c07707b20ecc04940b587f6262204cc9431766254a04ac3db05ca06d4071801a8047044c58980228013002404a4029801200a2049c00903f90246004897e81170024460407f8012180203bc009075901ce004884c80ab0024229405380121f0a028c0090ea1013e004877c805f002432c401b8012031a00cc37900ed00561c08d34802300ac30b4009801201cc00d8019002200542f980c4802b024410e80728013004400d8019059a002404986cd00e5002600d80110032002441980150f3601cc01787f300a22dbc409801b0022006404c883500e6013c2f580530045013e3428072805f02d405f80bd02550056039802f0022145c29b804f0be2100a004c0b5017e02f44308011003600640928011003600643f18015102601cc02a80090f3601ac04285c500fe096c04c8375004602d405f80bd10c2010440e88350ae61f3c1998303051e1d745a28a5d0fea0e1c1ef81c915062daa02ac01b0032004406240158036004400c80150f3601cc02a85f10d09015600d8011003200543cd87e300e61fcc34280730032004400d8099106a01fc2fb80cb0046096c193808a809f0264039802f016a0154027868b086a17dc25940158036006400880b5017e02f400a8860813301cc05f80bd016a006c0088019024e141c2888515102621843cd8833013200563f180151a5d04ae3378860824f01cc5d28090824b19cc40d4073859a229a028c89d00a201ca054c595015102262ca8088824321c4039411b8b2a20a2082c40900e5040e5af8072807f165401f40458b2a0112080ccf500e503f6561807281f732cc03940f9940601ca076c60700e500de01b807281d3260c03940e798ee01ca072c59508c5037e0c3807281bb271403940db8b2a20f206bc27300e503562ca85fe81a7176403940d18bba01ca065c5e500e5030e2ed80728173165413b40b38b5e01ca050c5950825026e2eb8072810b2b6c039402f817e02f405a802f10c1014e67e87e880a30b34453805500a62f9a017c0850c4600ba00ac417059a229c03f834b00aa09ec1a98015113d00be00d80110032026c41a805110da030c45182cd114e01fc05f80bd016a015402780a1112a02e444385fd0ede145c01788a90d6e02ca05cc09b01422254028886d0036004400c88350186228c16688a7017e015402988a90c8233f42d6889e814302e404dc05110da026616688a70036004400c86170082220436c82cd114e31d40424051859a006c008801900a2024a048c01b0032004440e82cd0121014606188a3017e0154029864101a2026403f88a9059a229c05f80bd016a0154027801b0022014400c825b0142219428180d3106a156444386b70be2145c44e84cf17f22254408854710b2026a050c8a9059a229c03f80bd00aa0144065889d0be2221c1a9889501aa01fc1a980a081a3030c45180bf0c8201fc02a8053003601442d4807301a2221c069802f06a6225426982cd114e01fc1a98895017a015402880d58a0e2fea069c8a9059a229c05e8055009e006c00880510032140c41a855919fa121c44a40d1817e030c320805500a616a403988a911462d7444e80cb80fe096c5fc88170f1202fc05e80b5108e2f62062c0850c2d030e05f80bd016a218416688a71152002c4408a53010902ee0358792817302f402a805117f502ce5db8bd88143341444a409b95da2f6204cc5af113d024e40e809180161fa2045c01b002200643f440858cde227203fc33510f10136092808b169601346174073990e28f4048838900e603945188a1306720262039ca39010a03940498a31142603f4039839900fe25cc04d8a2903b20d0c1108247048224dc48a83030cd6) (ReplayFast.packedGroup 6 0x7c014401d8ce6005c00e838b0672003c5b286cd0e6e1ba447d895900560e3423781811292235c2c586b701a634345b78bc11161007600b80ff0cee1cdc001800f00b2088400e80c7005619cc5878943123a23ec1c688d7043a25242d885eb01a62564181806311622dbc3438d0d02e5018e3188677000605240358097127e018c04c86b70155018e4a88ae5080e09442d18bc70515012e35b86bc8057005c00780b4802f016401580170472326a015c0590492326a00bc017047a1cdc00b801100aa0164110800b0d6a049c034827b00c6170c64d82470056261c49782ff06e22244446879d0f42285453b8759013a09ac14889dd12d601ac044804a80d301a4015894e80d30904015890c80c7003c39b80170022037c00586b500b2088464d824701360e4c01588e9111e26ec4c389dd125e0e742e982ff11221e743d087670eb20a44034806300cd026e02c800f01be088439b80b9013602bc10640b9801600ac4ee8a15018a2c4c02540af80b2091c39b800b001e037c35a81710056261c4ee892f026629b4448406780ce02fa00cc067003101860338ae6802f005c64d405d843202e200ec013003a092a010c15d015d005e010866b00ba008400b85b10712016412382390482088439b80ff0b42246449d8b13119e01ac064897700c202ec148809b060628fa030c3891626233c07f83a9068a019c3ae8b450eaa1d9c3ab84f5114a274c07a806103aa030a064c06712322c4c467806b114a274c2d8834501de036c030835f06c2026c1cc805304a228fc064830305161d543ab8767018730ac05f405d8042005c2d8838900b2091c12082210e6e19ac07f85a1123224ec4f480c30bda28fc181809700ba25da04bc3a904b62212010c0170712016411c824904821cdc4c3890d142e185c01089dd018617b450a86b116e625ac02ec0db0689008602c8241121a0e2412482390c2e2c4c4618247125e261c052800f04421cdc0108a150da2026c1c680ad12d609ac57780ba80430c0c02e40178712016412382390482003c110858b027600a400f8b1308de0fec34f86af000a07241a280f5002e243450a8a17125e230c06789dc802f0ad43358919127628fc4678303014d003e2c082bf0e6e01642c38623003e005c01080a5001e207404b8bd70cd608742d040978c4619cc052405980b219cc04b81030e6e03cc00580a519862bc204bc103012e016439b80f300161a542c680dd020e00544d041078ce60162081c16700b1025e02c833b012e340c64d40978e6e03cc005809680b31cdc079800b00b201b43f38097935a12a42f98b5880db2c3c63a895a80b303cc07f87370016040c0838b0f17ae1ba44a1895b11f60e342c8858d01ba0fa41fd846f07fe16c42f5894916ca1a7c4ac891d06da0c0c02c8b6f0d0e343c04b4059927e23ec12d88b1023201b402c8754820f0d3407980ff0e6e002c4d684a91202258402f800d0c4622dc2c8858d01ba0fec23785b104b609ac5b9899b0f0a1abc03586fb0d3e0a3c1c88ac682071cdc079800b02060d344d68343020e1a4c04241078e6e03cc0058343068e1a541c4839301b6164400684a907fe045a081c73701e6002c587894f17ae1ba44a1895b11f60e342c8858d0bd617c4069868711ae0fa423785b112b225245b28631123a0c0c04b86b71a1a02ac28788b0812f13640b9809911622544035840708421edc53e809681e7040c59d40598ece29dc02c83a9108e047c1b4836704a205e4152821f01e60152060c0c1124d040e08481070c461cdc1a184bf06da0e243358987121a26846118103142a04ac4464109820e188c2c8846f0e6e11a41fd858d0b620d0c25f836d0d260e241c9866b130e27744d0892f11d21ad41ce82ff112230a43ce87a115822ad4354867f0a8213640c741078cd60292067c3030b9d017635885ce802312a400f8021002e004200ac0cf029202944c3890d0c4604242f586cd0be228541c689dd11d201ac0838377002a24bc5b2846f0302164427c822100b90056181822705960052067c8c302121cdc2f586cd0be22dbc50a89dd0d0e283467e8172818f008452240b196e625aa056c0c70689024e049807680fb19bc49a406780ce04c44ce406780fa019c0ae80b11402282405680d1140a1ac40ab8483019e093a068c1690d0d02c6033815d028a252c1c481a0815f060434f406780fa019c098899d015a034450286cd18d231d434380af13b1019e05881351212019c09e80cf80fa216c38f812c816324240568481140a02c4500814d133a1b345b7809f117e276461787b71582033c35b8a08819f04dc03e40b1940a01f405686c9138227641ba8687015f27e426c814b13d9019e056807d0b8617142df8a0513b2019c50040ad815a050c03e89f1025a20543de89ed0906120426d84c2815b27b4056866f13f102b60678a0113e2120c240814313da136c26187dd0fee16c40688a05028a252c2248447087e02c405780ad08fe0ce409d8393133a0ec40ef8566819f27c40a189ed09b6282435b80ce82af01f42dd8a0100fa05144a58449088e10fc05880af015a055a0a1c14301a228120abc5b10b6a04ec391414393e204c44ce815d028622fc0a8c1730d0d050e4ce815d00fa1124223843f016202bc056815109b2054c4ec89ed0286052c4848c750e4505464ce815d0d0d)) (q (ReplayFast.packedGroup 6 0x275400c4031801a2632016c00d12a900ae0be818507b900260ae8009008a062c04883d880431b5c0904017801a005a00fc3890125005e01580170cee008200bca11002e28542768a17003e26841c4802d121a261c01b839906862b6453980f5007a093410c86870d0a136402388c3022e00c406589dd009625ac07c80fb00a6132c0fb80b305d20f7a025c017125e0c0c115828d0eaa1d7453b8b450e962eb4506804d01a100c60168017003e26841c484ed142e0d0c5398ad9007a011c08b80370d0a093410c8399125e285448683031422035404f8031182625aa023c4ed142e00b405484ed142e007c4d08b6f07120d0c00b802d15b200f41268219006e0e645088a15121a172449783030c220414343841102e602cc50c862b0d6e09fa01bc4ed142e007c4d0838907b2005c01680c107b6013c50c80e306660b940e489871422285448685c9125e0c0c115834315b229cc07a803d0d0e0d7426c816d12d6230c08b80970096058c05980370e6610144ee871d185d00b64c38a19003e2684016838909da285c50a8a11008e03a42d98017125e184402a82f707b20e640318059093a1a142fe89dc80c7015417b83d90732005c497830900e223a407485b30c22223c4dd80d1008a28344b58063100a161402e89dd07e63154033878b102d018e38088c280b31adc571811c80ab03a43188017125e01c447483790b66184444789bb00aa19444168839105e2b043b8819305860b1403782ab054e021c02c405581d218c42d98017125e184402a880b102e20e42c28c5b0c9e106435b89dd00bb17f40a9868a80ab03a43188017125e01c447483790c22223c4dd878b0ee20b0c16282ab054e117c066808d00aa2b0402cc0590d6e023c1274059911e26ec068803b141a0e644b286ac80ab18c42d98611105a193c35b806700a30e6401d4047803e26841c48a7a808b014c0c6800880770f641ed818b0121007e01d8a18802f007c00b8a16803f19dc00f8021804a015a00fca190cee002c4d08385040e0d141d388e9008a230c07a8021142a007c30489870d3e149c05283430d0e060412281d900aa185c4b580ef00fe017419186808043285433b801f0c12286400589a1070a008200fc33b1602016450b804700a226841c2801f142a2864010c6b70041014602c805080af2684028c00b1431011e02c8a17130e0cec44789bb1432002c4d08385003e081c50a80451186018c17b8317063e01cc486804700fe0f6c4b5839902722dcc34286870b62032c26c827f13ba18bc035834501ea30540948a0d01a201445b4805680a31cb43998ac10e422bb442a8656808f0bdc19d801f142a26ec0e480510116062c0da88e906be25ac1d48bb716e62834042809f0d0e28444ee8ba309b201ac24e8657084a20b441c883707e629dc56086ff0ffe011c0258ba7032a0e6a031c0591432002c4d08a17070a081c02288c30676007c50a8b01130e0f7c0e4834501ea1a7c2938687014a061c02e805512d501761ec83b30106014a02cc677002f005c276405589b20ea46418547141a142c4ee8ba70fee200c56086ff0f72012c074890c809705640af812900d6283404f89dc808b0e142728bdc8067062c0c6801a805b0e24102402b89da285a010c0210149009600f8a530069007e4a7838914a217dc4ee85f9121a253c36b81210c8a007c1ec83df073201d4461802912d629ec01240298766014c1a183450d0e022c0c6803d00ba0a4c0cd402584b602ec577834e803f261c52885eb142217e448685b10dae048450c82f7064a00bc497822b004a01dc00f402585ee01440da835f003f025c4b540038cee05cc345816f1432000c4d0401d82a605a42084015801a00ea008c1810021003e00789eb003a005400f80250472090402287e8803f266449e826511ee0194012801d143227ac1df82cf068e1fa40b28c8f02820d7c2f58033073200b45204015804a1a2463c85eb011200543f48b1f127900760b98b8f0d0d00565208307143213bc13288f706fe077c298802d0b960e643fb87dd002a2f0c4bc401586be2d8408f8c7f1449003e04286c901cd003639b8059002e19dc001800d0482340c0a7806c801b005c33b87370006003c02c8015049208e41238029001a240425a86cd15b20e24343808514a61a7c050802a801b016400a82390052091c00b86770e6e000c0078221003a007c02f800d1336191456385d1116e01ac27a804b01a604042c5840507d210840aa87c08097007400b86770e6e000c02c8015047200a400f899b001a22dc27a806b00be17441238ac70492207400880ff001e0884318809712c2036c072834513461a4c34b839319fa1a142c4804b0eaa1edc145811304a2123c676847b0ab6028c06c81908097101c53e85930c52168a00fc059002a08e401482470492005c00787370d9a2b641c4808514a61a1c34f80a10056007c47386f90f360c0c025819d02e6045a025c63102fe067c35b804b07b63404416402b871201540108b1301de066c26b8199038a03040dc80bc803b016400a82390492005c07f86770e6e000c00780a51342330c30b838d07122c4c0428a53004202b450a86b70161005600b86770e6e000c00e894f134200ac00a80d28057005c33b8737000608744d0401d802e19dc39b8003003a03c2014c017001e01642f8802b0b16) (ReplayFast.packedGroup 6 0x68807065200043378b2f00d2005a000ca1101ee002c0038a33001e269c00883890d9a0014000800305ee0c0c1ec83df122606dc1a1803715b203bc10e8549005e066414284d70335000e00789a70d9a004c0748001119200240028003000e28cc00b8737043a00bc31885b10156278a009c0010012003c4d38389005a0042004c009003a2faa004c0071466004400789a707120d0c56c8025006e244c18186cd002e008c464822101ea000c39b8031043a016c0e4802b0052006c004897107660052004c5b1000e28cc04b80cb014e278a002c003001e269c366838900020024013802100b2087400282990685002600789a7003e287436680110712005c00088c90006001c5198013073200b4074805d0012278c4b88bf3152621643dc8736802700441c486cd000200ec0164003801e269c3668389002200d400080390d3e2b645f5846d08f2004c01680510005004e0108025032229640094003806a003c4d383890d9a00e42a4815313c62fac22b834304422b6407a869f0c1208740188737003e287400b8001119213840038a330022271c44d802d06f203a40048299008a25c41ef854d02522fcc0e480330b261f9454982d90e821da43c5813f0032000a01cc043006b001c01a8a32806f08fc11887f2804f008401383de805b0d0c56c8093007a00b201ac6b70e6d00be2fe8684805b062408b4013834a004a015c1e9002500a60fb8012804f0e1c0094025821a004a011c1110025007629e801280330de400c4003832e0b140bd8002802b0d74025835e801f005439b400b900e0ca2001c30900c10006000866f0005000600581730e6e001c000800f00461adc008850f0a2e13643668389001a278c50e849d006e151c0748913025e0c0c07f801d0fee20b42b28c970cad00762a386b706761f7456084c519be148408f8b1900a5003e0168002801719dc2a4800d00c9000e39b86770016330c4d0807300061b1c2f8803480071cdc33b800b1986005c003801d0006039c5974003800e27745b78a0d142a09ec67e800f0005007639b86770016001c00e8cc3121a2dbc07482b1141a277467e817300e62bd401a402182c6004a00fc16f01a1004e0068598801f003406a40078c8a012402f80250cde1914024805f0dae0dd4322804900be1b5c00788ef002609ec0038b2e80272e44489400f857e0e345f540078312004404c800f000e17ac36480010d05003e52980079722001c2fb880c800f1b24007801301fa2dbc0038645004a007c51b89e3122628742e2825b0a8e101c0878038803f191403e8012800f001c009c6450092017a003c173001e0d2c345800700562fa40b9868b000e00ac0c2801f001e0d2c03d801316de051a009c013010201d200fc0b7038201ea003c185005e196c02a8006801f1b2466480170c8a003c02f866f003e25c200ec04d122d004602b80170cde00440368079012a0074020808d010a232408587f2802301b403c809500ae00740a48021013e00a40088041011a020c4b8803f01961a12008c047005201b402b8021013e1cdc03c8095002e007407a8011011a097450e8531004d011e03680570e6e004400b801d0d6e01dc047808b008e067c0ce4021804200a602b804e8043004402b801709e605240368079012a007407a868500de09740ec806714e20084031808f07b200a4035406780ae005c03789e3002200740368079012a097429880f51466076439b86b7174e1fdc560868500e2019c076407181aa1ee41cc809080df0234036406b93c6244c4b880d500d6018c0af83d90e5a0e643e4406d8092015c00b800d1831015e33b86cd00ae01bc1a1806d0cde0192007c6770016003c4bc406980d20efc66140698cee015a00ec09b00922684034806d0cde0072034c06f0691019e5d38c0d1941009e0ec8027181a30fa020c0790685007602089a68023058400b866f02c201240088079068a058400e81530d0d00760b080d100ce003450e891313c6054400e868680cf01e4041803b010e0f7c019816b05de0a6a00ec06902d209ec033808d02c2005c00e8353180500760b08079068609ec00e812100e20f7c07082e9016501c60b08079003a00cc04483d905de0bcc059406780f202540b0807f007e019c5bb40498cee0122008c9af00de0044075404780e2011a04dc11b008d026615b8124812b081c0234093856e29ca048cbcb008d01fe03f8046811f3014023408d8ae6011a045c183008d022618b8046810f0c7c0234085848a011a041c23b008d01e61c2804680cf035c019404d80ce28fc006804c80cf19dc03380250cee01e403e8c75146501f6337802480ef19bc03b4079947e01046624023804628ca03bc00d146501d60ba80ef02ed01ce00b894e80e3189c1c586d1064a04540c1406f8722011a034cabb00d101b6123804680d30034464404383022faa011c3891626048c0218023068100960128a1480cf2904005805e80cb28dc00589a6805b19cc0164059830205fc3ec402d80b200b2031c325008d0166337894e80ab02dc0f681c300f5014e49f838916260d0c4b580791805013e3378016809b19a4519404b812a0f62023c92f001a01f200cc08d010e0062022c4070c6222ec356400f94322d542a9800e806f28dc67e8a328033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h92 h106 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z803,Z4124,Z803,Z803⟩,(R Z1760 u106 106),(R u37 Z2703 37)⟩,⟨⟨Z190,Z3910,Z190,Z190⟩,Z977,(R u37 (R u7 Z1971 7) 37),Z3095⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,Z1194,Z2248,Z3341⟩,⟨⟨(R Z621 u5 5),(R Z4053 u93 93),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1517,Z2541,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4143,Z864,Z864⟩,Z1842,(R u126 Z2794 126)⟩,⟨⟨Z293,Z3931,Z293,Z293⟩,(R Z1021 u92 92),Z2030,Z3219⟩,⟨⟨Z496,(R Z4001 u93 93),Z496,Z496⟩,Z1220,(R u37 Z2285 37),Z3397⟩,⟨⟨Z700,(R Z4070 u106 106),Z700,Z700⟩,Z1562,(R (R Z2618 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,(R Z4164 u127 127),Z905,Z905⟩,(R u37 Z1874 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1097,Z2188,Z3283⟩,⟨⟨Z538,(R Z4018 u93 93),Z538,Z538⟩,(R (R Z1335 u89 89) u92 92),Z2382,Z3451⟩,⟨⟨(R u71 Z748 71),Z4088,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1609,Z2655,Z3660⟩⟩,⟨⟨⟨Z156,Z3887,Z156,Z156⟩,Z940,(R u37 Z1912 37),Z2907⟩,⟨⟨(R u71 Z367 71),Z3967,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),Z2227,Z3319⟩,⟨⟨Z573,Z4035,Z573,Z573⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2442,Z3519⟩,⟨⟨Z775,Z4107,Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),Z2679,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z4130 u127 127),Z808,Z808⟩,Z1787,Z2753⟩,⟨⟨Z262,Z3918,Z262,Z262⟩,(R Z992 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z467,Z3988,Z467,Z467⟩,Z1198,Z2256,Z3372⟩,⟨⟨Z652,(R Z4057 u93 93),Z652,Z652⟩,(R u126 Z1539 126),Z2583,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z876,Z4148,Z876,Z876⟩,Z1848,(R Z2802 u117 117)⟩,⟨⟨(R u7 Z304 7),(R Z3938 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,Z2048,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,Z1226,Z2330,Z3427⟩,⟨⟨Z705,Z4074,Z705,Z705⟩,Z1566,(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,(R u37 Z1880 37),Z2869⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,Z1114,(R Z2195 u59 59),(R u126 Z3301 126)⟩,⟨⟨Z546,Z4022,Z546,Z546⟩,(R (R Z1339 u89 89) u122 122),Z2389,Z3458⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,Z1630,Z2660,Z3666⟩⟩,⟨⟨⟨Z160,Z3898,Z160,Z160⟩,Z947,(R u101 Z1932 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z387,(R Z3971 u106 106),Z387,Z387⟩,(R u71 Z1165 71),Z2231,Z3324⟩,⟨⟨Z581,Z4040,Z581,Z581⟩,(R (R Z1470 u25 25) u61 61),Z2458,Z3527⟩,⟨⟨Z787,Z4111,Z787,Z787⟩,Z1712,Z2683,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4134 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1813,Z2766⟩,⟨⟨Z267,(R Z3922 u106 106),Z267,Z267⟩,(R Z996 u28 28),Z2022,(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,Z1202,Z2266,Z3385⟩,⟨⟨Z657,(R Z4061 u93 93),Z657,Z657⟩,(R u126 Z1544 126),(R (R Z2592 u113 113) u122 122),Z3595⟩⟩,⟨⟨⟨Z61,Z3828,Z61,Z61⟩,⟨Z892,Z4153,Z892,Z892⟩,Z1859,Z2811⟩,⟨⟨(R u7 Z316 7),Z3942,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1049 u5 5),Z2059,Z3269⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,Z1230,Z2342,Z3434⟩,⟨⟨(R u7 Z720 7),Z4079,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1572,Z2647,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u101 Z1889 101),Z2882⟩,⟨⟨(R u7 Z340 7),(R Z3959 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1124,(R (R Z2219 u105 105) u123 123),(R u126 Z3305 126)⟩,⟨⟨Z555,Z4026,Z555,Z555⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2404,Z3503⟩,⟨⟨Z765,Z4096,Z765,Z765⟩,Z1641,Z2666,Z3689⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,Z958,(R u101 Z1937 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z424 65),Z3975,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),Z2235,Z3328⟩,⟨⟨(R Z595 u92 92),Z4044,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1502,Z2479,Z3534⟩,⟨⟨Z794,Z4116,Z794,Z794⟩,Z1727,Z2687,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4139 u106 106) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1819,(R u126 Z2790 126)⟩,⟨⟨Z287,Z3926,Z287,Z287⟩,Z1009,Z2026,(R u126 Z3199 126)⟩,⟨⟨(R Z489 u106 106),Z3996,(R Z489 u106 106),(R Z489 u106 106)⟩,Z1213,(R Z2270 u106 106),Z3392⟩,⟨⟨Z675,Z4066,Z675,Z675⟩,Z1553,Z2604,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z4158,Z899,Z899⟩,Z1868,Z2824⟩,⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1082,(R Z2139 u41 41),Z3273⟩,⟨⟨Z525,Z4013,Z525,Z525⟩,Z1234,(R u126 Z2369 126),Z3443⟩,⟨⟨(R u71 Z740 71),Z4084,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1602 u93 93) u127 127),Z2651,Z3653⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,Z924,(R u37 Z1906 37),Z2898⟩,⟨⟨(R u71 Z362 71),Z3963,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,Z2223,Z3309⟩,⟨⟨(R Z569 u28 28),Z4030,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1384,(R (R Z2432 u109 109) u127 127),Z3510⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,(R Z1654 u92 92),Z2675,Z3708⟩⟩,⟨⟨⟨Z184,Z3906,Z184,Z184⟩,Z969,(R u101 Z1941 101),(R u58 Z3063 58)⟩,⟨⟨Z451,Z3980,Z451,Z451⟩,Z1184,Z2241,Z3333⟩,⟨⟨Z599,(R Z4049 u127 127),Z599,Z599⟩,Z1508,Z2484,Z3564⟩,⟨⟨Z799,Z4120,Z799,Z799⟩,Z1735,Z2691,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z4125,Z804,Z804⟩,(R Z1763 u106 106),(R u37 Z2710 37)⟩,⟨⟨Z247,Z3912,Z247,Z247⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z456,Z3985,Z456,Z456⟩,Z1195,Z2249,Z3351⟩,⟨⟨(R Z625 u5 5),(R Z4054 u93 93),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1526 u62 62),Z2560,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z865,Z4144,Z865,Z865⟩,Z1843,(R u126 Z2796 126)⟩,⟨⟨(R Z294 u69 69),Z3932,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1022 u92 92),Z2031,Z3231⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1222,(R u37 Z2291 37),Z3422⟩,⟨⟨Z701,Z4071,Z701,Z701⟩,Z1563,(R Z2619 u59 59),Z3617⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨Z906,(R Z4166 u127 127),Z906,Z906⟩,(R u37 Z1875 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z3951 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1098,(R (R Z2191 u41 41) u59 59),Z3284⟩,⟨⟨Z540,Z4019,Z540,Z540⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2383,Z3452⟩,⟨⟨(R u71 Z749 71),Z4089,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1627 u28 28),Z2656,Z3661⟩⟩,⟨⟨⟨Z157,Z3895,Z157,Z157⟩,Z943,(R u37 Z1913 37),Z2909⟩,⟨⟨(R u71 Z368 71),Z3968,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),Z2228,Z3320⟩,⟨⟨Z574,Z4036,Z574,Z574⟩,(R (R Z1393 u89 89) u123 123),Z2444,Z3522⟩,⟨⟨Z776,Z4108,Z776,Z776⟩,(R u37 (R u1 Z1672 1) 37),Z2680,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,(R Z4131 u127 127),Z809,Z809⟩,Z1788,Z2754⟩,⟨⟨Z263,Z3919,Z263,Z263⟩,Z993,(R u101 (R u71 Z1999 71) 101),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z469,Z3989,Z469,Z469⟩,Z1199,Z2257,Z3373⟩,⟨⟨Z653,(R Z4058 u93 93),Z653,Z653⟩,(R u126 Z1541 126),(R (R Z2588 u113 113) u122 122),Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,Z4149,Z877,Z877⟩,Z1852,Z2806⟩,⟨⟨(R u7 Z305 7),Z3939,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1032,Z2051,(R Z3235 u61 61)⟩,⟨⟨Z509,Z4006,Z509,Z509⟩,Z1227,Z2333,Z3430⟩,⟨⟨(R u7 Z707 7),Z4075,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1568,(R (R Z2644 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z911,(R u37 Z1883 37),Z2875⟩,⟨⟨(R u7 Z335 7),Z3955,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1115,Z2205,(R u126 Z3302 126)⟩,⟨⟨Z547,Z4023,Z547,Z547⟩,Z1341,Z2392,Z3479⟩,⟨⟨Z759,Z4093,Z759,Z759⟩,(R Z1631 u28 28),Z2662,Z3668⟩⟩,⟨⟨⟨Z161,Z3899,Z161,Z161⟩,Z948,(R u101 Z1933 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2232,Z3325⟩,⟨⟨Z583,(R Z4041 u106 106),Z583,Z583⟩,(R (R Z1473 u25 25) u61 61),Z2460,Z3528⟩,⟨⟨Z788,(R Z4113 u127 127),Z788,Z788⟩,Z1723,Z2684,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4135 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1814,Z2769⟩,⟨⟨(R Z269 u5 5),Z3923,(R Z269 u5 5),(R Z269 u5 5)⟩,Z999,Z2023,(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z480,Z3993,Z480,Z480⟩,Z1205,Z2267,Z3386⟩,⟨⟨Z662,(R Z4062 u93 93),Z662,Z662⟩,(R u126 Z1545 126),(R Z2593 u122 122),Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4154,Z894,Z894⟩,Z1864,Z2815⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3943,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2061,Z3270⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,Z1231,Z2344,Z3436⟩,⟨⟨(R u7 Z723 7),Z4080,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1584,Z2648,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u101 Z1890 101),Z2883⟩,⟨⟨(R u7 Z341 7),Z3960,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R (R Z2220 u105 105) u123 123),(R u126 Z3306 126)⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2406,Z3505⟩,⟨⟨Z768,Z4097,Z768,Z768⟩,Z1646,Z2667,Z3690⟩⟩,⟨⟨⟨Z181,Z3903,Z181,Z181⟩,Z961,(R u101 Z1938 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3976,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1175 71),Z2236,Z3330⟩,⟨⟨(R Z596 u92 92),Z4045,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1503,Z2481,Z3545⟩,⟨⟨Z795,Z4117,Z795,Z795⟩,Z1728,Z2688,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4140,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1830,Z2791⟩,⟨⟨Z288,Z3927,Z288,Z288⟩,(R Z1017 u92 92),Z2027,(R u126 Z3200 126)⟩,⟨⟨(R Z490 u106 106),(R Z3998 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1215,(R Z2271 u106 106),Z3393⟩,⟨⟨Z678,Z4067,Z678,Z678⟩,Z1554,Z2613,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z901,Z4159,Z901,Z901⟩,Z1869,Z2829⟩,⟨⟨(R u71 Z322 71),Z3947,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1085,Z2170,Z3274⟩,⟨⟨Z526,Z4014,Z526,Z526⟩,Z1288,(R u126 Z2371 126),Z3445⟩,⟨⟨(R u71 Z742 71),(R Z4085 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1603 u93 93) u127 127),Z2652,Z3654⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,Z926,(R u37 Z1907 37),Z2904⟩,⟨⟨(R u71 Z363 71),(R Z3964 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1135 7),Z2224,Z3310⟩,⟨⟨(R Z570 u28 28),Z4031,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2434 u109 109) u127 127),Z3512⟩,⟨⟨Z772,Z4104,Z772,Z772⟩,(R Z1655 u92 92),Z2676,Z3710⟩⟩,⟨⟨⟨Z185,(R Z3907 u93 93),Z185,Z185⟩,Z970,Z1957,(R u58 Z3064 58)⟩,⟨⟨Z452,Z3981,Z452,Z452⟩,Z1187,Z2242,Z3335⟩,⟨⟨Z602,(R Z4050 u93 93),Z602,Z602⟩,Z1511,Z2485,Z3566⟩,⟨⟨Z800,Z4121,Z800,Z800⟩,Z1750,Z2692,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,Z4126,Z805,Z805⟩,Z1765,(R u37 Z2716 37)⟩,⟨⟨Z259,Z3914,Z259,Z259⟩,Z986,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z458,Z3986,Z458,Z458⟩,Z1196,Z2254,Z3353⟩,⟨⟨Z626,(R Z4055 u93 93),Z626,Z626⟩,Z1537,(R Z2564 u49 49),Z3577⟩⟩,⟨⟨⟨Z35,Z3822,Z35,Z35⟩,⟨Z871,(R Z4146 u127 127),Z871,Z871⟩,Z1844,(R u126 Z2797 126)⟩,⟨⟨(R Z295 u69 69),Z3933,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,Z2033,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,Z1223,(R (R Z2299 u41 41) u61 61),Z3424⟩,⟨⟨Z702,Z4072,Z702,Z702⟩,Z1564,(R (R Z2641 u113 113) u123 123),Z3618⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z907,(R u37 Z1876 37),Z2859⟩,⟨⟨(R u71 Z332 71),Z3952,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1102,(R (R Z2193 u41 41) u59 59),(R Z3288 u62 62)⟩,⟨⟨Z541,Z4020,Z541,Z541⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2385,Z3454⟩,⟨⟨(R u71 Z751 71),Z4090,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1628 u28 28),Z2657,Z3663⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,Z944,(R u37 Z1915 37),Z2910⟩,⟨⟨(R u71 Z369 71),Z3969,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2229,Z3321⟩,⟨⟨Z576,Z4037,Z576,Z576⟩,Z1461,Z2456,Z3524⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),Z2681,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z810,(R Z4132 u106 106),Z810,Z810⟩,Z1791,Z2757⟩,⟨⟨Z264,Z3920,Z264,Z264⟩,(R Z994 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z472,(R Z3990 u106 106),Z472,Z472⟩,Z1200,Z2258,Z3382⟩,⟨⟨Z654,(R Z4059 u93 93),Z654,Z654⟩,(R u126 Z1542 126),(R (R Z2589 u113 113) u122 122),Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z878,Z4150,Z878,Z878⟩,Z1853,Z2807⟩,⟨⟨(R u7 Z306 7),Z3940,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1041,Z2054,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1228,Z2336,Z3432⟩,⟨⟨(R u7 Z716 7),Z4076,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1569,(R Z2645 u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z913,(R u37 Z1885 37),Z2880⟩,⟨⟨(R u7 Z338 7),Z3956,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1117,(R (R Z2217 u105 105) u123 123),(R u126 Z3303 126)⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,Z1358,Z2394,Z3500⟩,⟨⟨Z761,Z4094,Z761,Z761⟩,(R Z1632 u28 28),Z2663,Z3670⟩⟩,⟨⟨⟨Z162,Z3900,Z162,Z162⟩,Z952,(R u101 Z1934 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u1 Z398 1),Z3973,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),Z2233,Z3326⟩,⟨⟨Z585,Z4042,Z585,Z585⟩,Z1500,Z2461,Z3530⟩,⟨⟨Z790,(R Z4114 u106 106),Z790,Z790⟩,Z1724,Z2685,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4136 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1817,Z2772⟩,⟨⟨(R Z270 u5 5),Z3924,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1000,Z2024,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z483,Z3994,Z483,Z483⟩,Z1209,Z2268,Z3388⟩,⟨⟨Z670,(R (R Z4064 u93 93) u127 127),Z670,Z670⟩,(R u126 Z1546 126),Z2594,Z3599⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,Z4155,Z895,Z895⟩,Z1866,Z2817⟩,⟨⟨(R u71 Z319 71),(R Z3944 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2135,Z3271⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,Z1232,Z2347,Z3437⟩,⟨⟨(R u71 Z736 71),Z4082,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1585,Z2649,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2884⟩,⟨⟨(R u7 Z344 7),Z3961,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1127,(R Z2221 u123 123),Z3307⟩,⟨⟨Z564,Z4028,Z564,Z564⟩,(R (R Z1366 u28 28) u59 59),Z2408,Z3508⟩,⟨⟨Z769,Z4098,Z769,Z769⟩,Z1652,Z2668,Z3696⟩⟩,⟨⟨⟨Z182,Z3904,Z182,Z182⟩,Z964,(R u101 Z1939 101),(R (R u58 Z2972 58) u62 62)⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,Z1177,Z2238,Z3331⟩,⟨⟨(R Z597 u92 92),Z4046,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1505,Z2482,Z3550⟩,⟨⟨Z797,Z4118,Z797,Z797⟩,Z1730,Z2689,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4141,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1831,Z2792⟩,⟨⟨Z289,Z3928,Z289,Z289⟩,(R Z1018 u92 92),Z2028,(R u126 Z3204 126)⟩,⟨⟨(R Z492 u106 106),Z3999,(R Z492 u106 106),(R Z492 u106 106)⟩,Z1217,(R Z2275 u106 106),Z3394⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,Z1557,(R (R Z2615 u49 49) u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z903,(R Z4161 u127 127),Z903,Z903⟩,Z1870,Z2830⟩,⟨⟨(R u71 Z327 71),Z3948,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1087,Z2177,Z3281⟩,⟨⟨Z529,(R Z4016 u127 127),Z529,Z529⟩,(R (R Z1309 u25 25) u28 28),(R u126 Z2375 126),Z3446⟩,⟨⟨(R u71 Z745 71),(R Z4086 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1605 u93 93) u127 127),Z2653,Z3656⟩⟩,⟨⟨⟨Z154,Z3885,Z154,Z154⟩,Z932,(R u37 Z1908 37),Z2905⟩,⟨⟨(R u71 Z365 71),Z3965,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),Z2225,(R Z3315 u127 127)⟩,⟨⟨(R Z571 u28 28),(R Z4033 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2435,Z3514⟩,⟨⟨Z773,(R Z4105 u106 106),Z773,Z773⟩,(R Z1657 u92 92),Z2677,Z3716⟩⟩,⟨⟨⟨Z187,(R Z3908 u93 93),Z187,Z187⟩,Z973,Z1958,(R u58 Z3066 58)⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,Z1191,Z2243,Z3337⟩,⟨⟨Z605,(R Z4051 u93 93),Z605,Z605⟩,Z1512,Z2486,Z3568⟩,⟨⟨Z801,Z4122,Z801,Z801⟩,Z1754,Z2693,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z807,Z4127,Z807,Z807⟩,Z1773,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z261,Z3916,Z261,Z261⟩,(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,Z1197,Z2255,Z3359⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z4056 u93 93) u106 106),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1538,Z2580,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,Z4147,Z875,Z875⟩,Z1846,(R u126 Z2799 126)⟩,⟨⟨(R Z296 u69 69),Z3934,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,Z2034,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,Z1225,Z2329,Z3425⟩,⟨⟨Z704,Z4073,Z704,Z704⟩,Z1565,(R (R Z2642 u113 113) u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,(R u37 Z1879 37),Z2862⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3953,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1113,(R (R Z2194 u41 41) u59 59),(R Z3290 u62 62)⟩,⟨⟨Z545,Z4021,Z545,Z545⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2388,Z3455⟩,⟨⟨Z754,Z4091,Z754,Z754⟩,(R Z1629 u28 28),Z2659,Z3665⟩⟩,⟨⟨⟨Z159,Z3897,Z159,Z159⟩,Z945,Z1931,Z2911⟩,⟨⟨(R u71 Z370 71),Z3970,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2230,Z3322⟩,⟨⟨Z579,Z4038,Z579,Z579⟩,(R (R Z1469 u25 25) u61 61),Z2457,Z3525⟩,⟨⟨Z778,Z4110,Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),Z2682,Z3725⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,(R Z4133 u106 106),Z811,Z811⟩,Z1799,Z2765⟩,⟨⟨Z266,(R Z3921 u106 106),Z266,Z266⟩,(R Z995 u28 28),Z2011,(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z477,Z3991,Z477,Z477⟩,Z1201,Z2259,Z3384⟩,⟨⟨Z656,(R Z4060 u93 93),Z656,Z656⟩,Z1543,(R (R Z2591 u113 113) u122 122),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z879,(R Z4152 u127 127),Z879,Z879⟩,Z1854,Z2808⟩,⟨⟨(R u7 Z315 7),Z3941,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),Z2057,Z3264⟩,⟨⟨Z514,(R Z4008 u106 106),Z514,Z514⟩,Z1229,Z2340,Z3433⟩,⟨⟨(R u7 Z719 7),(R Z4078 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1571,(R (R Z2646 u113 113) u123 123),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z915,(R u37 (R Z1888 u5 5) 37),Z2881⟩,⟨⟨(R u7 Z339 7),Z3957,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1123,(R Z2218 u105 105),(R u126 Z3304 126)⟩,⟨⟨Z551,(R Z4025 u106 106),Z551,Z551⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2401,Z3501⟩,⟨⟨Z764,Z4095,Z764,Z764⟩,Z1635,Z2665,Z3674⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,Z954,(R u101 Z1936 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z415 65),Z3974,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),Z2234,Z3327⟩,⟨⟨(R Z593 u92 92),Z4043,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1501,Z2474,Z3531⟩,⟨⟨Z791,(R Z4115 u106 106),Z791,Z791⟩,Z1726,Z2686,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z833 u25 25) u49 49),(R Z4137 u106 106),(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1818,(R Z2774 u62 62)⟩,⟨⟨Z284,Z3925,Z284,Z284⟩,Z1006,Z2025,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R Z488 u106 106),Z3995,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1210,Z2269,Z3390⟩,⟨⟨Z673,Z4065,Z673,Z673⟩,(R Z1547 u93 93),Z2601,Z3601⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z4157 u127 127),Z897,Z897⟩,Z1867,Z2821⟩,⟨⟨(R u71 Z320 71),Z3945,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u58 Z2136 58),Z3272⟩,⟨⟨Z523,Z4012,Z523,Z523⟩,Z1233,(R Z2350 u62 62),Z3439⟩,⟨⟨(R u71 Z739 71),Z4083,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1601 u93 93) u127 127),Z2650,Z3652⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,Z922,Z1905,Z2885⟩,⟨⟨Z360,Z3962,Z360,Z360⟩,Z1128,(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨⟨Z568,Z4029,Z568,Z568⟩,(R (R Z1367 u25 25) u59 59),Z2415,Z3509⟩,⟨⟨Z770,(R Z4102 u127 127),Z770,Z770⟩,(R Z1653 u92 92),Z2674,Z3707⟩⟩,⟨⟨⟨Z183,Z3905,Z183,Z183⟩,Z966,(R u101 Z1940 101),Z3052⟩,⟨⟨Z444,(R Z3979 u127 127),Z444,Z444⟩,Z1182,Z2240,Z3332⟩,⟨⟨(R Z598 u92 92),Z4047,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1506,Z2483,Z3563⟩,⟨⟨Z798,Z4119,Z798,Z798⟩,Z1734,Z2690,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4142,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1839,(R u126 Z2793 126)⟩,⟨⟨Z290,Z3930,Z290,Z290⟩,(R Z1020 u92 92),Z2029,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,Z1219,(R u37 Z2278 37),Z3395⟩,⟨⟨Z691,Z4069,Z691,Z691⟩,Z1560,(R (R Z2616 u49 49) u59 59),Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,Z4162,Z904,Z904⟩,(R u37 Z1873 37),Z2839⟩,⟨⟨(R u71 Z328 71),Z3949,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1095,Z2179,Z3282⟩,⟨⟨Z535,Z4017,Z535,Z535⟩,Z1331,(R (R Z2377 u106 106) u109 109),Z3449⟩,⟨⟨(R u71 Z746 71),Z4087,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,Z2654,Z3658⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,Z938,(R u37 Z1909 37),Z2906⟩,⟨⟨(R u71 Z366 71),Z3966,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),Z2226,Z3318⟩,⟨⟨(R Z572 u28 28),(R Z4034 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2440,Z3515⟩,⟨⟨Z774,Z4106,Z774,Z774⟩,(R Z1658 u92 92),Z2678,Z3719⟩⟩,⟨⟨⟨Z189,Z3909,Z189,Z189⟩,Z976,(R u37 (R u7 Z1962 7) 37),(R (R Z3077 u28 28) u59 59)⟩,⟨⟨Z454,(R Z3983 u93 93),Z454,Z454⟩,Z1193,Z2245,Z3339⟩,⟨⟨Z609,(R Z4052 u93 93),Z609,Z609⟩,Z1514,Z2487,Z3572⟩,⟨⟨Z802,Z4123,Z802,Z802⟩,Z1757,Z2696,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
