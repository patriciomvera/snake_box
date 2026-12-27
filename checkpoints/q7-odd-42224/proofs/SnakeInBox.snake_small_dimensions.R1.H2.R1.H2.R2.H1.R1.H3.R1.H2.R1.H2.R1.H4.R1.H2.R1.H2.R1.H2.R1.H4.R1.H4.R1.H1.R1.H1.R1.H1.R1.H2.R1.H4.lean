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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 62127843418129) (lf 827477)) (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715651750) (lf 123709622509769) (lf 3195149)) (node (node (lf 47832447000599) (lf 14362001487) (lf 47832447000599) (lf 47832447000599)) (lf 33539064438813) (lf 106390194929469984315408416) (lf 3506497)) (node (lf 14966579355) (lf 1630279) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 12544200349672429617172) (lf 140753327849660)) (node (node (lf 927837191354318982) (lf 15435874362) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494582086001678942224) (lf 8265118743802991411352) (lf 3424537)) (node (node (lf 48930482233353) (lf 125358553464916) (lf 48930482233353) (lf 48930482233353)) (lf 69823350956079) (lf 129757943210148) (lf 3260747)) (node (lf 35736342700049) (lf 128107668906181) (lf 1941613) (lf 10200743943))) (node (node (node (lf 319495) (lf 117659019165736) (lf 319495) (lf 319495)) (lf 10994736881380318601250) (lf 12617996333166656798742) (lf 70926620958785)) (node (node (lf 1204243) (lf 12885934144) (lf 1204243) (lf 1204243)) (lf 12684927125) (lf 15101305045) (lf 3326247)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11806492703664705601568) (lf 1071984270166769830) (lf 3211615)) (node (lf 8265006124671624773784) (lf 13826097346) (lf 62129856929895) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 117659287601196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 48934106505241) (lf 3252619)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 1581209) (lf 69825364451415) (lf 3424567)) (node (lf 8117414157133615939732) (lf 46734143692805) (lf 66527500738633) (lf 3506535)) (node (lf 55528088969221) (lf 14832738445) (lf 62129722499121) (lf 1106046)))) (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 62128917192721) (lf 17249018073)) (node (node (lf 647199) (lf 136351656640566) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 136903762043033) (lf 3260687)) (node (node (lf 118209782161559) (lf 15301640271) (lf 118209782161559) (lf 118209782161559)) (lf 12953559197) (lf 8302034753247350751392) (lf 3211591)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 136904835899593) (lf 3506553))) (node (node (node (lf 78582687194285503361908741) (lf 136349911810076) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940888539839889416) (lf 121510330671253) (lf 1720445434923302974)) (node (node (lf 2214731785) (lf 12885450816) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 6376087579) (lf 3195163)) (node (node (lf 10330573015638421438472) (lf 14228111444) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 69823216705591) (lf 1892455) (lf 3211601)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 62129722466349) (lf 11274616839))) (node (node (node (lf 1368199) (lf 131952670539816) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 122060287959190) (lf 17249018049)) (node (node (lf 10134659219) (lf 1695939) (lf 10134659219) (lf 10134659219)) (lf 170428463505446) (lf 14832804045) (lf 3457321)) (node (node (lf 18143888236565) (lf 131956831289446) (lf 18143888236565) (lf 18143888236565)) (lf 17248559281) (lf 66527500755045) (lf 3318163)) (node (lf 1335331) (lf 7315529805) (lf 62129856897071) (lf 14228185172))) (node (node (node (lf 24740957921293) (lf 131952938975276) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 53332287332377) (lf 3350935)) (node (node (lf 10537345173) (lf 13422420040) (lf 10537345173) (lf 10537345173)) (lf 2039961) (lf 123710025162911) (lf 3359035)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 66528037642281) (lf 3211631)) (node (lf 125905692565667) (lf 647239) (lf 111225898279994892218925104) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 132506252353741) (lf 2105565)) (node (node (lf 1302673) (lf 1597498) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 136903762026697) (lf 3408145)) (node (node (lf 6715326495144419672198) (lf 16107044943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953559197) (lf 9445746396616225063072) (lf 3408201)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 11074117765) (lf 11274764328) (lf 11074117765) (lf 11074117765)) (lf 15637749925) (lf 118761551593620) (lf 70927023808625)) (node (node (lf 82209907429036952849055752) (lf 13893107776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7084346957107568115856) (lf 53332555816989) (lf 3375389)) (node (node (lf 14563877013) (lf 131955757547606) (lf 14563877013) (lf 14563877013)) (lf 69823216672799) (lf 1612349146718330950) (lf 3359063)) (node (lf 106113677893785) (lf 630851) (lf 16175177933) (lf 12214919222))) (node (node (node (lf 22541129293829) (lf 11543199788) (lf 22541129293829) (lf 22541129293829)) (lf 90673421238059478307651596) (lf 1777753) (lf 141303956250849)) (node (node (lf 15944596496403) (lf 14362894422) (lf 15944596496403) (lf 15944596496403)) (lf 104465886920854) (lf 1008927826794610844) (lf 3309867)) (node (node (lf 33537319477269) (lf 16107159664) (lf 33537319477269) (lf 33537319477269)) (lf 565315) (lf 62129454243913) (lf 3473761)) (node (lf 11208532131) (lf 100344827939109294114897932) (lf 69826438291503) (lf 15301640199))) (node (node (node (lf 42334217805837) (lf 105565330604086) (lf 42334217805837) (lf 42334217805837)) (lf 11879702699) (lf 66526963769417) (lf 3482023)) (node (node (lf 10537312389) (lf 123158724870216) (lf 10537312389) (lf 10537312389)) (lf 16711491737) (lf 53332690051153) (lf 3195197)) (node (lf 6375858207) (lf 117111478853765) (lf 132506789404901) (lf 3342703)) (node (lf 15369314469) (lf 1695943) (lf 9445818464107210014928) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 10469629980) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 8855446076609906966672) (lf 1810621)) (node (node (lf 1433735) (lf 14227767354) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 123709622395033) (lf 3277079)) (node (node (lf 13745439023113) (lf 1032271) (lf 13745439023113) (lf 13745439023113)) (lf 12684992669) (lf 130307766132901) (lf 3539273)) (node (lf 53328528777241) (lf 99135754527527676485877828) (lf 7449976939) (lf 3441023))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 52232775720983) (lf 70927023743041)) (node (node (lf 11879456905) (lf 125357211287616) (lf 11879456905) (lf 11879456905)) (lf 8855301943827363070096) (lf 53332555702301) (lf 3211559)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 130857454854342) (lf 3490135)) (node (lf 123705863905425) (lf 876611) (lf 15906676909) (lf 12886007872))) (node (node (node (lf 22541666230281) (lf 109962706092076) (lf 22541666230281) (lf 22541666230281)) (lf 6936768500368374268044) (lf 53332287348809) (lf 3162371)) (node (node (lf 46730922074117) (lf 15302418532) (lf 46730922074117) (lf 46730922074117)) (lf 2039991) (lf 53332690034719) (lf 3178801)) (node (lf 85837127663781805736230924) (lf 1613893) (lf 57731273269289) (lf 3391845)) (node (lf 1351717) (lf 14832738501) (lf 131407076245678) (lf 16107044871))) (node (node (node (lf 112710479093893) (lf 12214460470) (lf 112710479093893) (lf 112710479093893)) (lf 12819226795) (lf 123709622509781) (lf 3178761)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 1414164371814563866) (lf 53332555735073) (lf 3375425)) (node (lf 12819112095) (lf 7822338331541218279556) (lf 136905372803303) (lf 3482023)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 9445818464106941382832) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 62128917192777) (lf 2039929)) (node (node (lf 139271) (lf 125356540198966) (lf 139271) (lf 139271)) (lf 1450033) (lf 136904298930391) (lf 3162383)) (node (node (lf 47832446984211) (lf 14362992726) (lf 47832446984211) (lf 47832446984211)) (lf 35738221912093) (lf 141302345490593) (lf 3522881)) (node (lf 14966579351) (lf 56630687899719) (lf 136905372803301) (lf 3424633))) (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (lf 57727112224777) (lf 121510599237829) (lf 69826438225983)) (node (node (lf 1187857) (lf 16107044922) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 9150593986187843141784) (lf 3473689)) (node (node (lf 10330573015638421454868) (lf 126458065109076) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 69823350956063) (lf 127558718357668) (lf 3342667)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 62129722712165) (lf 10201653272))) (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (lf 96218878664867) (lf 122610110881991) (lf 70926084087873)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 12617810068) (lf 123709890928797) (lf 3375401)) (node (node (lf 87421711769747) (lf 131956697071716) (lf 87421711769747) (lf 87421711769747)) (lf 96718788228421268288176160) (lf 130857387475110) (lf 3244383)) (node (lf 8265006124671624773776) (lf 1679437) (lf 69826572574827) (lf 1105999))) (node (node (node (lf 6198790635083801870468) (lf 123156845821996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 66526426882073) (lf 3285391)) (node (node (lf 10537312403) (lf 16643981379) (lf 10537312403) (lf 10537312403)) (lf 2040001) (lf 69825364418591) (lf 3473719)) (node (lf 8117414157133615939724) (lf 55530236715013) (lf 66527500738601) (lf 3539303)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 111225898279995991999184976) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 94568469331996) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 16712016089)) (node (node (lf 647215) (lf 12214845494) (lf 647215) (lf 647215)) (lf 62126769446959) (lf 123709622493385) (lf 3293455)) (node (node (lf 100615985488019) (lf 15302516836) (lf 100615985488019) (lf 100615985488019)) (lf 1581245) (lf 9445746397716005191840) (lf 3227975)) (node (lf 18144022470681) (lf 127008023060679) (lf 136904835899561) (lf 3539321))) (node (node (node (lf 11074084997) (lf 10470015004) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 120960776315076) (lf 14093889002892771967038)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 132504104607913) (lf 1558297154291458074) (lf 3244315)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 69823216705583) (lf 61029942616103) (lf 3342673)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 16175177957) (lf 11275395112))) (node (node (node (lf 1630343) (lf 136350717116456) (lf 1630343) (lf 1630343)) (lf 33538393350181) (lf 118761685827734) (lf 17248952545)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 170428463505430) (lf 121510330736797) (lf 3506473)) (node (node (lf 51129505521691) (lf 136354877866086) (lf 51129505521691) (lf 51129505521691)) (lf 17248559265) (lf 57731273498697) (lf 3375457)) (node (lf 2617548835) (lf 5436448781) (lf 69826572574767) (lf 14362402902))) (node (node (node (lf 42334217707533) (lf 136350985551916) (lf 42334217707533) (lf 42334217707533)) (lf 3154468903) (lf 66526426865737) (lf 3391749)) (node (node (lf 117108525703317) (lf 13893173320) (lf 117108525703317) (lf 117108525703317)) (lf 12953395353) (lf 123160269275294) (lf 3391803)) (node (lf 2080595991) (lf 117111747322053) (lf 62129453998121) (lf 3260783)) (node (lf 15369281699) (lf 778319) (lf 141303419363565) (lf 10201022488)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 132506252353737) (lf 2105533)) (node (node (lf 1433745) (lf 13422362682) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 119311307448473) (lf 3457297)) (node (node (lf 7896026205551489900678) (lf 16107823216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12684992669) (lf 1876069) (lf 3424585)) (node (lf 53330676293663) (lf 1646665) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 15637815465) (lf 120960574849172) (lf 70927023808609)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (lf 8855301943827497320616) (lf 51133398294557) (lf 3391773)) (node (node (lf 10805780617) (lf 136353804124246) (lf 10805780617) (lf 10805780617)) (lf 105565935550638) (lf 1612349146718330918) (lf 3408215)) (node (lf 123705863938201) (lf 745549) (lf 16175177901) (lf 475143))) (node (node (node (lf 22541666164741) (lf 105564659515436) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307602444) (lf 53332287348821) (lf 141303956119745)) (node (node (lf 46730922074131) (lf 15033172035) (lf 46730922074131) (lf 46730922074131)) (lf 1581239) (lf 1826911) (lf 3326251)) (node (node (lf 51129237020685) (lf 16644030584) (lf 51129237020685) (lf 51129237020685)) (lf 581699) (lf 62129454243881) (lf 3490145)) (node (lf 11476967587) (lf 14027432133) (lf 110620845065368920025317422) (lf 15301927012))) (node (node (node (lf 9887797112474236461060) (lf 12214362166) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819243183) (lf 53332287234073) (lf 3522821)) (node (node (lf 14295474325) (lf 125357748158536) (lf 14295474325) (lf 14295474325)) (lf 1116998272919339160) (lf 53332690051105) (lf 3244349)) (node (lf 86441664369572614550798358) (lf 125908377247941) (lf 136904835916005) (lf 3375473)) (node (lf 11611185285) (lf 1827023) (lf 9445818464107210014896) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 57727112241189) (lf 1744981) (lf 17248919773)) (node (node (lf 1433759) (lf 14362001466) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 136904298930329) (lf 3326231)) (node (node (lf 18143619768329) (lf 1695870) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244535) (lf 128108474179749) (lf 3162443)) (node (lf 35736342732817) (lf 99135754527523827993837576) (lf 7315742763) (lf 3473791))) (node (node (node (lf 1105927) (lf 11274936360) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1540282755513507910) (lf 70927023611969)) (node (node (lf 14026940553) (lf 126456722931776) (lf 14026940553) (lf 14026940553)) (lf 1548453) (lf 51132995575837) (lf 3227943)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 35738356260897) (lf 130857454854310) (lf 3539287)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 15906480301) (lf 1597447))) (node (node (node (lf 40133852274697) (lf 11543371820) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486564) (lf 66526963769431) (lf 3187075)) (node (node (lf 46731190509573) (lf 15435874371) (lf 46731190509573) (lf 46731190509573)) (lf 12953510057) (lf 69825498701911) (lf 3309873)) (node (lf 88521223348365) (lf 46734412161093) (lf 66528037642341) (lf 3359079)) (node (lf 24741763391523) (lf 15906480325) (lf 1974385) (lf 16107233392))) (node (node (node (lf 112711552966797) (lf 13893025846) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 119311441764553) (lf 3227913)) (node (node (lf 30238247673875) (lf 13422805064) (lf 30238247673875) (lf 30238247673875)) (lf 1548349) (lf 106390194929471084095537184) (lf 3408193)) (node (lf 14966595743) (lf 8412634141899923931268) (lf 132506789404873) (lf 3506545)) (node (lf 1368103) (lf 62127843418185) (lf 9445818463007429755056) (lf 117657945423896))))) (node (node (node (node (node (lf 548883) (lf 136349643374616) (lf 548883) (lf 548883)) (lf 56628540153895) (lf 53331750363153) (lf 1693423836756508760)) (node (node (lf 385041) (lf 126456051843126) (lf 385041) (lf 385041)) (lf 26941189365801) (lf 136903762043081) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 15033172047) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1423172670715281436) (lf 141302345441441) (lf 3547567)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 132506789388489) (lf 3449251))) (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 121510599237781) (lf 1720445434923434078)) (node (node (lf 1140957193) (lf 16643981370) (lf 1140957193) (lf 1140957193)) (lf 132504104607919) (lf 9150593986187708924056) (lf 3490073)) (node (node (lf 10330573011789929414664) (lf 131955623329876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638576148527) (lf 129757741613220) (lf 3440973)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 62129722712109) (lf 10469212167))) (node (node (node (lf 1122439) (lf 125355600674856) (lf 1122439) (lf 1122439)) (lf 11678351531) (lf 122060287959238) (lf 17249018097)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 15101305037) (lf 3408169)) (node (node (lf 10604470418) (lf 136354743648356) (lf 10604470418) (lf 10604470418)) (lf 11806492703664705503264) (lf 1908841) (lf 3277151)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 62129856929839) (lf 1695879))) (node (node (node (lf 1155085) (lf 125355869110316) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 53332287332425) (lf 3293443)) (node (node (lf 14295408787) (lf 16644595832) (lf 14295408787) (lf 14295408787)) (lf 1384601) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 57731139051561) (lf 3211625)) (node (lf 11342749859) (lf 8707854109071898083468) (lf 111225898279995991999184944) (lf 92369177608216)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 123709085556937) (lf 140754200363224)) (node (node (lf 9961593105864873607174) (lf 12885426234) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 136904298930389) (lf 3326223)) (node (node (lf 118209782145171) (lf 15435874383) (lf 118209782145171) (lf 118209782145171)) (lf 106115557073053) (lf 9445746397716005126304) (lf 3342663)) (node (lf 35736342749213) (lf 7896134315035445444742) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 1810525) (lf 3277083)) (node (node (lf 14563877015) (lf 125358687682646) (lf 14563877015) (lf 14563877015)) (lf 69823216705567) (lf 57731273252903) (lf 3375445)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 132507057823949) (lf 11543830572))) (node (node (node (lf 1122313) (lf 11275321384) (lf 1122313) (lf 1122313)) (lf 59926403915789) (lf 999917878962077846) (lf 17248952513)) (node (node (lf 84672462880915) (lf 14228676692) (lf 84672462880915) (lf 84672462880915)) (lf 170427993604118) (lf 14832803997) (lf 3522857)) (node (node (lf 15944730714125) (lf 15436071014) (lf 15944730714125) (lf 15944730714125)) (lf 9445602264933595480224) (lf 57731273498665) (lf 3408225)) (node (lf 2885984291) (lf 5167947789) (lf 69826438324327) (lf 15033171975))) (node (node (node (lf 24740957888517) (lf 11543756844) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 48933972287513) (lf 3424517)) (node (node (lf 117108257235077) (lf 116561655005256) (lf 117108257235077) (lf 117108257235077)) (lf 16711688361) (lf 122609909481630) (lf 3440955)) (node (lf 6375596059) (lf 125907840344261) (lf 66527500509225) (lf 3285391)) (node (lf 11611218085) (lf 909391) (lf 132507192074417) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 1941725)) (node (node (lf 1695889) (lf 647226) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 136903762026649) (lf 3490065)) (node (node (lf 1253401) (lf 16643981391) (lf 1253401) (lf 1253401)) (lf 1548461) (lf 59930162274341) (lf 3457353)) (node (lf 18143888220177) (lf 57729796874309) (lf 9150634525732254580904) (lf 3383707))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 990910679573102740) (lf 70927023808577)) (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (lf 8855234388183685070992) (lf 53332555767885) (lf 3522847)) (node (node (lf 14563942553) (lf 14362329174) (lf 14563942553) (lf 14563942553)) (lf 105565935550622) (lf 1612345848116068390) (lf 3424599)) (node (lf 123705863938193) (lf 745551) (lf 132507057627309) (lf 1105978))) (node (node (node (lf 40133852209157) (lf 11543273516) (lf 40133852209157) (lf 40133852209157)) (lf 97318390243469) (lf 66526426882133) (lf 141303419248833)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (lf 1499305) (lf 53332690034775) (lf 3391789)) (node (lf 51131384569877) (lf 1614019) (lf 66527500755017) (lf 3514795)) (node (lf 11476983971) (lf 14832771277) (lf 132507192058031) (lf 15435874311))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 66526963769369) (lf 3547567)) (node (node (lf 14295408773) (lf 126457259802696) (lf 14295408773) (lf 14295408773)) (lf 1414164371881812010) (lf 53332690018337) (lf 3277117)) (node (lf 10805829787) (lf 117111747289221) (lf 128108608659657) (lf 3441009)) (node (lf 15369347237) (lf 1958095) (lf 8892402629997261095088) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 51132995510293) (lf 17248788669)) (node (node (lf 1695903) (lf 15033172026) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 136903761928345) (lf 3375385)) (node (node (lf 48929945346057) (lf 117661971955796) (lf 48929945346057) (lf 48929945346057)) (lf 69823350956091) (lf 130307497435301) (lf 3195211)) (node (lf 53328528777233) (lf 99135754527527676485877768) (lf 7449960491) (lf 3506559))) (node (node (node (lf 73735) (lf 13892911144) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 1540282755513507862) (lf 70926621089889)) (node (node (lf 11879587985) (lf 131954281152576) (lf 11879587985) (lf 11879587985)) (lf 1548437) (lf 12839352759550854397980) (lf 3260711)) (node (node (lf 32437539397651) (lf 136354475212896) (lf 32437539397651) (lf 32437539397651)) (lf 11806208975238779502624) (lf 1071984270166769830) (lf 3359067)) (node (lf 123708011454609) (lf 1695949) (lf 1080994217999302828) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 13892943916) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488486540) (lf 53332287348761) (lf 3195139)) (node (node (lf 86321931657363) (lf 15436636262) (lf 86321931657363) (lf 86321931657363)) (lf 12282306713) (lf 53332690001951) (lf 3359031)) (node (lf 103914654638229) (lf 55530505183301) (lf 62129454227529) (lf 3424615)) (node (lf 24741763391493) (lf 13758931085) (lf 62129856946257) (lf 16643981319))) (node (node (node (lf 774704907479523460) (lf 116560447045686) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452263) (lf 136903762043093) (lf 3326217)) (node (node (lf 30238650343447) (lf 14227767375) (lf 30238650343447) (lf 30238650343447)) (lf 35738222026797) (lf 106390194929471084095471648) (lf 3440961)) (node (lf 10671579287) (lf 8412670170696942895236) (lf 132506789404841) (lf 3539313)) (node (lf 30239321546787) (lf 62128917192781) (lf 991333) (lf 123155503644696))))) (node (node (node (node (node (lf 548899) (lf 10201579544) (lf 548899) (lf 548899)) (lf 56628540137507) (lf 62127843385361) (lf 17249018089)) (node (node (lf 647185) (lf 131953610063926) (lf 647185) (lf 647185)) (lf 35737416622125) (lf 119311441666201) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 15034081376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1423172670715166748) (lf 9445746397716005191888) (lf 3178821)) (node (lf 8191210140627843104918) (lf 98531217785703672605851654) (lf 132506789388457) (lf 3473785))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 119311307415701) (lf 1720445434923434046)) (node (node (lf 5435957261) (lf 1032250) (lf 5435957261) (lf 5435957261)) (lf 132503030833321) (lf 6376104027) (lf 3522841)) (node (node (lf 10330573015638421454856) (lf 136353669906516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638576148511) (lf 1062977070777794724) (lf 3178833)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 62129722662957) (lf 10470088732))) (node (node (node (lf 1237127) (lf 126455112319016) (lf 1237127) (lf 1237127)) (lf 11678343330) (lf 999917878962077846) (lf 17249018081)) (node (node (lf 1812127763) (lf 1597519) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 15101304989) (lf 3424553)) (node (node (lf 1286173) (lf 15301853284) (lf 1286173) (lf 1286173)) (lf 11806492703664571285536) (lf 62129454243941) (lf 3293535)) (node (lf 8265006124671490523280) (lf 6241787981) (lf 69826572574823) (lf 14227767303))) (node (node (node (lf 24740152582149) (lf 126455380754476) (lf 24740152582149) (lf 24740152582149)) (lf 4228259887) (lf 66526963769429) (lf 3326211)) (node (node (lf 86321931657349) (lf 1597566) (lf 86321931657349) (lf 86321931657349)) (lf 2039977) (lf 105785658223678075989245982) (lf 3522871)) (node (lf 8117414157133615890572) (lf 46734412128261) (lf 66528037642313) (lf 3391851)) (node (lf 11611185315) (lf 663631) (lf 111225898279995991730552880) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 10469457948) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 132505178579145) (lf 2105581)) (node (node (lf 1187975) (lf 548922) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 123709622493337) (lf 3375377)) (node (node (lf 118209782210711) (lf 15436734566) (lf 118209782210711) (lf 118209782210711)) (lf 12953559213) (lf 9445746397715736690848) (lf 3375433)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 10000375941) (lf 100066832859176) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 120960776315028) (lf 2105473)) (node (node (lf 5436219409) (lf 12885549120) (lf 5436219409) (lf 5436219409)) (lf 132504104607889) (lf 53332555817045) (lf 3326235)) (node (node (lf 10805780629) (lf 126458199326806) (lf 10805780629) (lf 10805780629)) (lf 69823216672815) (lf 61029808136231) (lf 3391829)) (node (lf 88521223381137) (lf 647245) (lf 132507057823917) (lf 12214255623))) (node (node (node (lf 13745036271621) (lf 100067101294636) (lf 13745036271621) (lf 13745036271621)) (lf 90673421238059478307651620) (lf 122060220711062) (lf 17248821441)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 14832738461) (lf 3195179)) (node (node (lf 51129237069845) (lf 136355548954736) (lf 51129237069845) (lf 51129237069845)) (lf 1597507) (lf 66528037642343) (lf 3440993)) (node (lf 2886000675) (lf 7315628109) (lf 69826438324271) (lf 15033491552))) (node (node (node (lf 42334217674757) (lf 12214288438) (lf 42334217674757) (lf 42334217674757)) (lf 7449468967) (lf 66526426865689) (lf 3449251)) (node (node (lf 14295441557) (lf 117661166649416) (lf 14295441557) (lf 14295441557)) (lf 16711688345) (lf 1843297) (lf 3522875)) (node (lf 6375596055) (lf 125908377215173) (lf 108807751488355205487820872) (lf 3309935)) (node (lf 125905692598437) (lf 1712335) (lf 141303419314353) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 8855378520966094717072) (lf 1941693)) (node (node (lf 1302663) (lf 1695802) (lf 1302663) (lf 1302663)) (lf 62125695672337) (lf 136904298930377) (lf 3211543)) (node (node (lf 18143619768341) (lf 16644694136) (lf 18143619768341) (lf 18143619768341)) (lf 1548445) (lf 13134568226422339960868) (lf 3490121)) (node (lf 35736342732825) (lf 44535120437257) (lf 9150666052578913616040) (lf 3408255))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 1761367) (lf 70927023743073)) (node (node (lf 10805715081) (lf 123158187999296) (lf 10805715081) (lf 10805715081)) (lf 8855301943827497287824) (lf 53332555767837) (lf 3178789)) (node (node (lf 7969714099905612644488) (lf 125359358771296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105565935485086) (lf 13208364209916567142438) (lf 3473751)) (node (lf 123708011454621) (lf 876623) (lf 15906676941) (lf 12885426183))) (node (node (node (lf 40134925950981) (lf 13087637548) (lf 40134925950981) (lf 40134925950981)) (lf 103915728511117) (lf 48934106603545) (lf 1157561459784024256)) (node (node (lf 46731190542357) (lf 15301640259) (lf 46731190542357) (lf 46731190542357)) (lf 1499289) (lf 69825498701915) (lf 3522861)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 66527500754985) (lf 3539297)) (node (lf 93469629776035) (lf 15906513101) (lf 131957436039342) (lf 15436144742))) (node (node (node (lf 95118293049477) (lf 109963377180726) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 66526426767385) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 131954818023496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1414164371881811994) (lf 53332689952801) (lf 3350935)) (node (lf 10805829783) (lf 125908377182341) (lf 128108608659625) (lf 3457393)) (node (lf 15369281669) (lf 1712209) (lf 9445818464107209818288) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 57727649128487) (lf 6241820693) (lf 15906611389)) (node (node (lf 1695919) (lf 15301640250) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 9150593986187843240136) (lf 3408153)) (node (node (lf 18143619751945) (lf 123159530176596) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956087) (lf 129757943210180) (lf 3244363)) (node (lf 53330676293661) (lf 99135754527527676485861384) (lf 1630363545496281130) (lf 3539327))) (node (node (node (lf 188423) (lf 116559507521576) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 1540279456911376406) (lf 70926621089857)) (node (node (lf 14027071633) (lf 136352327729216) (lf 14027071633) (lf 14027071633)) (lf 1351829) (lf 123709890928845) (lf 3309863)) (node (node (lf 50031738724379) (lf 15033417824) (lf 50031738724379) (lf 50031738724379)) (lf 11806492703664705601584) (lf 127558852591782) (lf 3178845)) (node (lf 7084274890716363292816) (lf 1679555) (lf 1957999) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (lf 8707709974640019669132) (lf 66526426882121) (lf 3227907)) (node (node (lf 10268876947) (lf 16107044931) (lf 10268876947) (lf 10268876947)) (lf 1581225) (lf 69825498701855) (lf 3408183)) (node (lf 121506572181645) (lf 55531042054213) (lf 62129454227497) (lf 3457383)) (node (lf 55528357437477) (lf 15906611405) (lf 62129856716849) (lf 16644104312))) (node (node (node (lf 918820095555379332) (lf 117659958689846) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 119311441764505) (lf 3178765)) (node (node (lf 47830836387863) (lf 14228774996) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026781) (lf 106390194929471083827036192) (lf 3473729)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 136904835915977) (lf 3252619)) (node (lf 56627600613411) (lf 53331750395921) (lf 991317) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f452a85bb07b610ac219818501e620aa0c2c1891236065c0cc88c1127e11e428684ed0122026c0c282b506991b660c081448cef19dc08086d8957f1bf43708a66957b15fc3064a2380f6097a364ca230d9119c633886c8957718fc14a8a1e957309c41224ab78c82067c50fca1f0c0927864f08601128d2ace04981d294fb0f5c1ea862093c3278447d88e712360f042db836d0a3e162453e49e193c218bc473891b078218044a385b7114e17fc4a986490c8a23044a88ab503ea07c4436884d051a2aca55ac6070a412ace2b581d903ea21b417e82d905d2222c403831b00be0cfc4b5c96b04592ac63c286c6955f07d41614aad87ba1492555c5710a4127864f08a7c94cb035c54949e18c02251c473891b0782229c53289e09553270c2804aa7863608145538a6694cb160c4a88573129a162c426854505b20ba4171860b1116201c460831b040a017c14d8a65154f277c11549e18b6e148428f82bb13c12a96116834512d725ac3634aa3880606941cf8345154325ac3894a9f8806140254ec2ff15391c7e38f83ba953b065c1a04a9b834a2a6614d805f045a04a436487790d452a5e23481a5024505f6065817c952b11941af8420952706645454a91892e2a3e2c4860c951b11b4545c05f02512a2618786490c412a1e2bb8520950b16ec31042af91ce246c15783c0950716dc2904a8186e6149253fc1dd045929f62ff89528e430bf419f46638776198c3904a7b81f2288253cc07b04c129de1008325059105f60be814494eb181409187890d4b1d543524a73867a29c64b586a0930b06ac4c24a6f88e21812536c56b08060e72535c4770c0929a61c585750a7d299e10282c894cb279c4a682c9040a21342c5860c94c700fc02082cc94c31534102822694bf08142ac822893b729541ec83c0932b0c7c31c833e886b130424684348e631e54398498d86e610aa28ec5fd104617fc40e881b102a1e9c4c6899f01ca14744b184328a3b17fc40e87a70bfa208c40a899f01ca07c4404836f0a3a205c2b689950c0a1144238842f098220824cac5ff103a206c40a862f14160c2c4ed498d8bfa208c2ff881d103620544ca85fd1046206c40a898d0a4929762ba89fc93b7276c4084a5b903620541e042a385460282295c2c90a56189a38dc0ed08610abe4b1836b08550a9615782a50141196e32d871b077529663c7865c94af0a7c20485e894ab18842d883c0838f171c2a9895c8383070404881c681570fbc1fa85f4815302ac054834494a706042754a51924a192c48f4a4f86520b2a526c5c70bc5292e1c5844e94931c741dd4a3581e628d2523c8b90b5622f2522c3291181290e37c86770dd20bda520c31f114d19a63348722947f136c3144a3d8b1e183251dc36f086928e618b82c293b718d4415440d881a14423adc9db0eb528de0758a35899a10ba519c5ff109528c618a8a2f83ce0b0a4fcc1f513f128b62ff883e8d671e443594a2b83e20dbc2d5852694530c54513c5b30c412896283851102f606fa511c6710f0d28861c5844a943f25b41a34a1d8bfe248250dc601128928662d5852084e717f43ff417984e605e40504a178c8e22da50ac5ff10d51d663c88758942717fc4a24a1186de1492507c501141b19bc3a74a0b92c61882504c6011089281e4b68344940b0dbc29341ef83de27e2501c6970d531e3c35446d58f221b52500c0e5019927fe2ff88ec92f725ec3ac49fd86de148a4fdc6970d9f1e3c36749f98b7214824fbc5ff10092336466801c93eb0dbc28f49f38f9223fc05049f188261442448c8910f6a00724f7c0ef086927b617482e5109527ae24e848712651af63b686bc93d3262419f49e78ae618324f2c31b12ed278e4d9874a93c30f6431049df92e61b0a4eec28d10b1276e3ca877293b30ca431446dd8dba1e5434e49d7863a18ec26d86290f3e25944be49d5811a0eec342878f0e39274e16c887693a30d6421849cf898610ba4e6c5830c19272e1ed8620939312344e3c4c1085d271630c843293871c043a9c7550ea527062f28625137f26cc3b9499b87be0f024c4c6270f2726243c947038e06266c314475d8f0a1d724dec0ef0982123c21746e78cea1b9a4ddc19f068126e625b819f09f526de06689b582720bda4d9c7950f2526c614d8344935f1d743c28798935b1e143c149ab8aee14ea4d4c17d019604424d3c4db09f5269615f843293470a344d0c197068d267e0f581f70039267633787830c09266e33a879e93330c7c08086290596265e3cc86e18f0a1b824cac3730781264e3cc89918f0a1cd24c7c3730a3d26362db83c0931706941a249898f2a1be24c3c46311dd0386070842e930b06e40504983811a0184341878d0cf1260607982c292ff1c34346c08d0cd21a322d7c5af03ea14824bec1a50681074e130825d03a6091a4bdc7910df525e63ca875a92ef0a34102833d059225d637c89738f2a1b724b8c00d002e07e24b7c34112db1e0c4b5c7850df925a60ac815700da04f409d89678012023432e878f0d091986004865f8cc2197a4b2c6750e05258e26483c08e5f1e443974961819e0b0a4afc0090776197c3bf871e8db31b7416541b58d061e3436c41a9836a06a4050495d840a14ca4adc3fd0972140226ac4b109aa13ea4acc45b08ea1fea4abc36f08552556452886b129e0bf418d8295067d) (q (ReplayFast.packedGroup 6 0x1e363e7878c8f0b1e8c3c2477f8fbe1dfa3bcc7b10ef11dde3dc87768edb1f24466476b8f961db23b3c7d70ed51d7e3d387668eab1f4c3af47498fc21d523a3c7ab0e911cf63d687468e4b1f0439e43c18f8a0f0237bc7c30e4900ee01d86f686af012c1ab434f8f7a0d3a1c8c3f107210e361f8838c871f0fc41c747398f8a1ce21c4c3e907110e1e1f48386870b0fa41c2438986a60e221c3c353070d0e161a9838487831efc1e0401b80360f02008c0110781006600c83c0803b238400e478d91aa00723c2c7f100391dfe472801c8ef321d400e4777915600723b6c8d100391dae46e801c8ecf205400e475f91b200723aac8e700391d2641b801c8e8f215c00e473d918a007239cc8c900391c96463801c8def1eec00e435786ae00721a7c34f00390efe1df801c86ab0d5400e46678dee199a360c6f70d811abe37b86ae8d371bdc34d467d8dee19f2046c749011900263a480088e2f1d243a347158eda1daa35dc77f0d751c2e3bf870a8e0b1e3c524465d8f1e1972378c78f0de11a063c786808ce71e3433941738e0a05ca014c70500511b3638286cc8daf1c1436b466b8f0a19aa389c7850e25167e3c8859e8ccb1e4433246eb8f221baa343c7550d0d1ad63aa87388d2b1d5438b468b8ef21a2a349c7790eed1a463bc875e8d1f1de438a44ab8f2a12aa2cfc7670b3d12ae39e84aa87a31c941e841738d6a05ca058c69101611a2e34980b08d0f1a5405846838d1e02c2046c68b011919ce341808c8cdb1a1c04640298ce600a2335c66d0051199633580288013199400446678cce00224b4c30112d1266e570899a953715ac54d4a93807e2a4a1ddc3ed077529962328a648f07159c3c14ac586062b124edc35513b5279617e89e4930700f44c14b0788ae2bf252bc64314ad2c162428a2084170104105440b87ce102a1b4c35106d1174e1f685d289cf0fac27344e587d61392030c03d00c10e260218388870f010c1c3438580860e12083c03f020d041601f810486f30d541bc4063808a018a20bc3ef082d10561f7841488330fbc20c4111808e0442089c04702250856024821489d70fcc275437b86aa0dea1bec35506f9175e1fa85d689db0fcc276439186ae0e421c6c357071917661fa85d8871f0d5c1c74a5387e6294a4d4c04713511da61f983ef0ed12c0e2e385329603113c4814aff871614e257ec10108791a26344808c94b3041434bc00914b21a5a57dc13902c5197632e800895f3033c0b047698a12241a38ec20504511bbe2b1856912851ba62f185e90b860a744ea46d38e0a1bba32fc7950dd105e605e8178866b0504004865f0d550cce19a809b06650eee1dd85d30e3a1e3c3b44669847e0eec33486d295ef134c22240038282000c11f4af587be0f8412e41098212111a56ec89715b90f561ea83df0bed138e27184e113a92bce2df854295e30fcc1f7850e95df07ec164444d87161132344c76d0d112b9e44e88a709b6226a4cdcae713350dfe1aa837e8a830fd41f885409337266c2fd4aed8a9e159c47a4aeb8b7e189a574c3d907aa0e8a572cae50ada15544234ae786aa0d5c1d14ae59072155c47a4ae38f5615b43e04ae187ea0fbc2fc4adf8b0a147a56ec7b501412b6e07c8ad989a611220d7c075035e059a32cc78d0cb20022506c5750a7119ee3bf867a8e6b04040cc843d09f6283439a4ad78dba049a56ac48308912b4e4bc86c295a310bc4944acf85fe229a391c72307752b360938a71068d2b2e4f08928959311ec217402b80560b0a507c3410636229a3c1c63d080618145078782958f1d3c2804ac386360cf454cc975131d2a4e07e80fb12cd282e02f8403073d267e269844e931f040416541b5836a02324b1c47315250abe06789e1125203cc077882b100e1a9c4a988a7030a192446082ff0c8e24fc0cc89e1125218bc16c82e70c12222c42682af063623ec1a0847314e22a4a350c7850d411a9e52a8685830a183c48d88e713c224a44b183c10fc20dcc292843301ca267a33ac6750d4d19be15e89c8830b2b0c4a9818505ce2132178c685011906164c78ac312a60bc440381851236239c4f0892912c60f0433785b10b6e16ec1ed8951128e21b4215843303be114424880cf11f62a64363c2e3118119be4c78ac312a60bc4403818513c224a4473891b0782229c50582fb158e0dac1b988fb128e017c1858315118221b414681df045a1b1c33786fd067a0c6c16c888a958f239c48d89e11252282c4b182bd0865263e561895313c224a4473891b07821514306849111f62b1c4268565128e16dc4c74ac795860b9c4a94ac588ea0a5455b4ac394aa246c47389e11252258c1e085b706e6282c21982c10a490d361c1853085e3246c47389e11252258c1e080ef085e10cc24a8373056b29544a941858312246c47389e11252258c1e08185109a0ad44a982f105da201c46081a5069a24fa15ac8e712360f044f08929056a0dcc52ac5fd128d0ad60c2884d1236239c4f0892912c610cc560880701e60b7c41581971181061610b81891236239c4f0892912c60f040c28807056a24fc56083db14162b0c415819f14a92b0e473891b13c224a41e0896315820f6c18b8a0a958310ac0988432856b123c15a4185830a0c5c415819714ab0c2c460434d891a0ad628883d30855061648d88e713c224a44b183c11416) (ReplayFast.packedGroup 6 0x2c8c0148b2b85c62042591c2e311192c5e37286b5087d00a606b8ac700520a1608082850d3a049402f8b36850b04041424ac781ae19243238645115a22dc45e82c7896e06644b1818b88061a84563402981ae183459b805f058e06640c581951676144401481250d3a0a164b98b2a80530fdc2a2828500520ca44f043538bd22ac43ba428580be1b0c3878b39073a0e7c1a983e906c22a4c1008285045500a601f805f01ae25cc32f88c914ce2c541ce87190d9a2ce458b806d06c207740144b1785c622a44578b16858f2cdc02f860d0a8a035c094869d0d3e1a8c35089730cbe1acc39786710e9e0b1c59d84b70a0213ec54a842102ae1014201816d06a20d8409e813f16722c8c52784e70e8619843e885830fb12c8e06b84b708420d4428083e716460c9458b4b3983fa076c11442c781ae017c09486a30d1e1a7432f89730a8a14441fb839f06c22cac347805f073a0fa41a98671007e03f459c8325058e08ac114828f03b62a4a59cc8c914ce2ce259dc2e3116d2ce6347839d162a0a3c034868a966f0b8c4564b1587d225fc1c449a791a22c9458a884f111220bc3f4880d134e11b423488771102191c59a49a7851a065c1a387010ea61bf435080d7024604a402f8877166e2cd43238881111612dc4d34b3781f221fc59a8647110212dc56c84fa966b2a3c599c60111052c565928b151666202c40788290fc62024146831b08da11a419f881710421be432389730c1a299c2bf882496672ca441688310fca212c18d8a9d08da11a437f883910861a4c323860d151e14442a2858f108a0fdc42485a716630a542f44b29965221ac42887e706362a7423684690df2216443189730c8e2cbe533860d0afe219a594c28d16521fac402831b067e1be437f89730d26299c4008a490ffa119422987f30ff623944034b29851a065c2368469068e1bf45588987114a224c44e86470c1a2a3c2bf889f1142077c5304987851a065c1a386ff0d261bf455886f9136625cc234845708da0c6c4f28987165224cc4a5838b165a111c07c8a4f12a52cb6269862912a52ca622b846916522cae52789e0965303e408e8b270c1a191c4958a2112712c9e2a2857f0b1208b40ef8940930f23e447888f50c8e1444584860d13ce0fdc47b8545130e23ca592cb1d10160bf44074b15962a2c94405880f10521f8c404828d06360cfc37c8973131e299c40f882511ca20aa592cb25105a20c441d88350fca212c18d8a9d01ae065c37c86fb0dfa1bfc32f86b30d421a4c0918129164e2c6c0368159096e210c3238a8f14112c9e1498069015a056425b88430c8e14443068a8f08261514422898710912c9659287e70fd61fbc3d087f5100a0a3418d833f0df21bfc38089730cbe26cc349875314ce23244008a4916121ff440184b7033e256c403850109f60bd426f84d70c4e10242ce89d4964b035c0cb8b2510a20c6c54e86f90dfa25cc350898f14ce048c4308a7b10cd2c960cb80d7051a0d1c37e86a1024603e40808b0d114a24cc4f28a2112952c36586831b14812c3606b8197051a0d1c37e86a1024604a402c80530df225cc43a8b0d112a223c5498201059121d60cb80d7051a0d1c37e86a10252016402981230e021d4c37d872f0df2197c4b989e511922c3407e80fb164621d4323860d0afe243446d8a929647035c25b850108420f9c1a88a92962b2c54405880f10521f8c4048817051a0bf418d805f067e1be437e89731562299c4128b09104e15ac11681d903be208c590c5730a462c7e29083db06f12c5658a8b1d85fe0c0c4284b15962a20b4418883b106a20e43f2831b153a035c0cb86f90dfa197c35081230252015402d8b1b962e2c6611c82f4962f23245494b1596262c2c4024b1381ae065c588cb1106362144449828d00be0d1c538812896230d0437c86fd12e6197c35081230252014c02f8059118623a442c8893161f23245498b0d83fa0b22585c7e70fd61fcc146831b067e1be437f870112e61a4c3a98a67100229243fe84b71612067c280840310052c263228a9b8af21832524c6470a2218344f383f70a8a15e43ff8803130f169c2f448d191321fe441f892710fa207442f88d111aa2566228830111fa232c18d8a9d032e0a3437c86fd0e022b0c32f86a1156224744648485090623b448f805f12c6049c06a88e7119a2a4a473c069080a1a1a468c85f103a20fc3fc88d111aa2376180831b153a065c14686f90dfa25dc56189731562248c48e88dd11da24a4472ca4f11c303e458248dd80be11cc48f86470c1a279c2a2892111b3077c11648d190be207441f87f911a2235617188b291a30c0418d8a9d032e0a3437c86fd0e0225dc56189730cbe1a845588923123a232446888ed144203e4527892891a3017c46388cd83fa076c11248c791fa232c02f8129024e231c06a8a92919308dc17a48c780d21a1c1fb8407080a247c5288510918b24dc2b18842915720ec41a896690eb234c48287cd12cd215e48384750fed1f263e48906906f23ac2388906902b1e14231876a8fe31e3423a87848f9f256449584630ff91f2622d89028f8b1f144c387f28f8b117c23b87fa8f871f0c3fe847711e11f0e23a84710fe51efe1ee84328f7b0f7c1ed84328f7700643b6479586aa10ca03fc03300fd1e4600c87768f1f11cc54d478388e21e0a00ec7db0039))) (q (q (ReplayFast.packedGroup 6 0x2b1a0c5c199096e11a40c58a6496b318842dd8b5296a3299c4ef822693f70ca45ac8a4e8cd30ce44fd82f30cd20c543048b668cd311443348b51062a18245b14b518c122d425afc31b032e2a745aec6f90df61bf438089730e5e1a843a98b5a96a32d4418a8b5e96a30c6c0cb8a9d0df21bec37e870112e61cbc3508753062a035c54684510c4216ec5ad801b0032125c39246698492226446588fd103a0c6c18a82ff032e2a743dd86f90e02191c32289730cbe26cc3a9891f125224944ad82f505920bdc313826d0b3a07f409f866893f70ce45a882f304922d743f587e306360c5417f8b670c8e19143fe880710060a6c4ca86f912e6197c4d98a4f05920bdc17a86270c5208040fe813d0276167411f84db13f604125b3c6210b762d9600d80190f092d765ae880f01ae065c18a8b630c8e191444e88a7114611a425b831f05360d1437c86fb0dfa1c044bc872f0d421d4c0e3842112c604a428084fb11420d64449804d07ee2b9c1c583a496c718842dd8b61803600644484b5d86362d7418a8b5f0c8e1914410882b104e0694234829b068a1be437e897313661c4c4c78a67149e18a440f882501f2134c5828447102e0e0402f8a6c96bf18842dd801b00321d7a5aec31b153a1be44b9898f11ca2d525abca7b0245239606b819706362a7437e86a1151a1be44b9898f14ce1c043a986fb0e5e191c5ab8b5b08d224ac49c88e5127d2d6e06b81290246014c02c8b5b096e140421083e706a22d625adc8d3120a2d6659682c896af065c06b88ef11e211a425b8a9715b613ea5aac3150c4206142dd8a4f0036006407c876b06ae112a5a8c8990ff2249c40e831b062a2a7437c86fd12e626cc389898f14ce24744918b09124a1eec323891f1252293c31480f909a62c1422388ed07022d2e02f847314d91eee31085bb0d63006c3dd402991a200a43588831105e2024425896916930b8c41949698fca035c228831b032e2a7437c86fb0dfa1c044b9872f0d421d4c4c78129108212142418839108612dc280839708411ac601488d112d221ac3f3884f0d622d1640580d710a21144592831b16262a7424b84850dfa218c43086a102022a5a4b4c02911a225a444487e910de20345a083258602035c228828d032e0d1c37e87010d421d4c094805f10ee125c242888110fe12dc19284fa92d300a446889690fd61f8c4028b1b16770b8c3f64b1b86360c04146833f0e021d4c2288b1b092e12143fe87fb096e067c27d84db100d2c6e18d8301051a0cfc37c897314ce200432f88c90e021d4c4d984510fe62c6c3fe8483071a0b240fd8b3b13c1199606d806d06c2015c0ee8664967726cc579862696370c6c18087ef096e067c28084fb07f2100c40382f50c4e135c11d83ba92d3114446888cd02d222fc47187dd122a229441480d706020c2c4b4864f12a624f419484b703322d34094812300a6016459682c90dbe1bac58d4b2d84022d124b4c62116a61cd62db8a1a850b23e4252805f0a1a15ac596822d0d9a1e7a0b4cb2302d20a121cac4850e6a22d2142cb2308a22cac1428497090a0e545a4473589b61cd21cacb3b096e1cd4192c4db13c10a1606b8451050a11445a4848316760b8c0cc84b701ae1edc45488af115a017c4b1869d0d3e1a8c350865f0d661cbc338874f02b210842808069072a2ce44b4832511912d2617188b4919b1144592828d09ce238c48a88a510520c6c06b8197067e1be437e86a10e8704a4587812289cf0a34592845109ce125c2428743101e208440f81a515851d0e14680d7032e0d1c37c86fd0d4204a409181011136233c480831b161d139e1468b2508a22c4c40787a51032204c40b831b00be0cfc37c86fd0e0225cc32f89b30d422ac43a9898f1192207c2418821034a2c4409380d301b203f419a88cd01fa2a4c33084050e86140427f84af09cd0cd617a82f70c5208e42548334805323444d38b4916962d44014888916830b8c4384029805211b42348b41117e23e449e864f081a2d4e00d80190efd2d0659b8a178c92285a59bcb41166d2d4641982e310952d2e43586b185c6214a014c6b100512d263f682e310091ac635888a5060220a2358cb2302d30c04595402980522d2c45f88e30fba2454452882901ae05a4327864d12a624f44a78329096e06641488b4d024604a407c8101161e2d2449986b10d861d2c3b9854502b213ec26984470716252c10285c7044e09342f24b4d8d3a1a7c4b9865f0d660b24464815903fa01a44b44169922a1f74471818506522d3459f8a4f00a6016436f86e50dd61a9417b82f5024605a409e8239169f08dc4b34b4d81f2040449984491442134c4a58629132e299a5a5cb231682192432388a9115e204446088b701ae12dc0cc8b43169216245934b43967e2d0c08088b496930ca40268b4712e62c3c5274b478e5a1d2c210850106b20fdc1d64b0f80b2014c4b9865f161d2d160fe8a9296870ca459f812901f21a744b98a67160a22ea5a0ca8f05c62c9e30088b8858f16842d38621061622e20a5c545045608145934029805222fc47c88a51052035c0a5864f0c9a24f4163894e8297035c47c805f122a238c0c28b3f0202052c4994b3f824a1b74527414b8652035c02f80f90892134c314879f0f2e1b9c36986750e5e0b2446482f7025207f40a5819515262cf61b084208053) (ReplayFast.packedGroup 6 0x7414d814b07231b8c4b986e10d261be43cc85e9068a18a41fb81a509a614343c6414b931e2d52042c029058a0214407889711321fac0cb8669062a0cd43238645113a229c4518469063e0a6c5ae8344810b00a4162831b010a1fbc3d087f70fc60c5433482ff003e0cd432386450ffa201c401829b132a1be44b9865f1366293c16482f70c5205bc06381fd09b62962042c0290296182432286470636092416283910cd2007c04288e5104220ac41381a505360d1437c86fd0e0225cc35087130ea6263c5338a4f083a207c41280f9160a205a042c31b0f8e232c47e881d12520bfc54e86f912e6197c4d98a4f13f60b2417a862701f602140fe859d09cf0024368823e872323fc472881a829700a4162814b08a20e441f983ef11fe206c2868b5e829700a4162814b072319a418a83358c4216ec008414b91fe206c578890708d22d7a014c02902960c5c078816700620b0a122c7130ea610720a5cb250296203c42888990fd6065c46680d716522c34588414b964a00a400f800b0636052c3238645048a1f9c3fc87ef0f421fd43f187fd10062c6c3908b29033e1be438087a712e6197c3a9813d027e0b2417a895b03fa08ec4af42458c8e2c94122880b10be2d7c5a28b28848b0e44122882b11ca24a2122c31b0c8a191c4c486f912e6299c4c789b30cbe2c9417a8a4f14c608e407c80fb01fa0cd44728245123a2c14491414b86362c94014801f0016052c3f387f90fc62c6c3908b2916161be44b98a67157a20020a5c31b164a052c405885f032e2a745a280d716521be45888973165d0e4627389591039052e0c2831b0e421be44d9865f12e62c9417a8a4f14c6189c314823901f603f41f684d3066a052c273895882970c6c39086f912e6299c37e8ab1051a2c94285860d048a15fc0a588db161d09160cb831b0e421be432f8b2511921bf43508701048a0e442348b12866b204c19a4391851a207447688dd118d0916592891f1042261c5894029805209141de8095013a020418b816702c6038c0a24245848a0e4442888990fd6290414686a90c8e191444e88a7114606940e346a9862e0a34310818516c216c42db83d707c6228c44f816702c6077c06780e3028a0604286889d034a1e3c1a288930df212144d98ae70c510e460a3831b0d521f9c3f787a10e420c5c37c897313661c5432383908e2b0c6c39086f91366197c4b982fd028e18840c285a10f4e293c46880c702d6077419a46a9848a0c5c18d87ad0c8e19144c486f90dfa1bfc38089730cbe26cc35087130ea6263c49a87150d5221643d1886310d2280e0d2841c926b24a449a893f12a212140d2841d11f51aa618d82fd1192299c4c78a4f14c6189c31480fb01fa1aa23d6c31b0c4206143d689730dc21be43cc87210c52134c47085b107ae14344c448e18032006c39e47ad8636263c5338a4f14c60b2407d80fd03f608043d6885f10c2219c2418863034a26c4242898911c221624d8c5790b6214fc00c801b06ad238637c86fd0e0226cc35087130ea6189c20e85bf10d215e429d47ad8e421be437f865f1366189c3548628848b2384122804700961eb43da828d05fa0c6c19f86f912e6263c22587ca91c3051c3f387eb051a0bf418d833f0df21bfc4b989b30d26299c4008a4907231ff44038a4f0c521e9c0b784db09ae031c0a08a03020909161c886470c8a09144288899113a229c451828d034a0c7c0e3c3450df21bf4380897312f21a843898753038e228420e88930e83263c16588e111351076234805f0ad6100c546839f083a1402122c317058a0c6c4c486f90dfa1bfc4b9865f13661a844c78a67048a1c544948935127e25340d2846907162d5c06781611352294c22347158636299c4c78a4f14c60b24313862901f203ec07e82010d52218458288668d530fb40a3828d05fa1e9c17a8139095208ec0b1814100ca1ab435487150d121d042e9805903421a2c20484e4848b0c6c4c486f912e60c5c3d1824513c1269e2b585a10bd12626390886310d221d60d289b0848b0c6c18b8a4f131e0b2407c81fb048a23bc430892b08da0bf43d381a502722be45884245862e11242698a5309d618a40b08163013602443cf80cf01c609140408965077e075c0ec872110e9234614682fd0f4e0cfc09c86fb02c61b54032825290eb2164431878f10d11e9e14682fd14860cfa3d1c31b10be247c476828d05fa0694239833f16221be4067865f136a05821c8c3910f450e964b98a6687230b1418b8621030a183418f8545072221d44288893051a017c23683a5113604044c786e30dca19c4352822d024a10360ec8960874b0c5c3d388d11352060c0b080e302210e46547858f0afe16f41ed83d7081a0f8c0b3816301c605f40a28a53089202441c88063074921d618f82c510ea25cc37086f90f3218a4269850b11a2262426d88630e430a34390498990c224ac146898a91a31884224844513520e3c0b18b0913ce0f8c2de4875863e263c5338a4f059203e40fd87a710c20e34497828d05fa150c19f85bf13111e9e310844b08920e3c58489e70b7a0f5c1f1851114a6058a3d1c89910be0bf418d828d067e061437c89731366263c527862915b62472014c2c511a21e8c01489a70fee139c42e47a3964a1eb43da87a70f460c6c466898710ea2c4a1cac6491182285c25b8451072a)) (q (ReplayFast.packedGroup 6 0x2d6a058c01111c100a600c87548007000c19486c680070b8c00188c1005222dc459811b016222f40b4898f14ce22d40e388ba82d3214c37087990c52134c2858169062e18842d58b268163214c45982910162263c53388b5049a22ec241856b13ce144428582c707ee134c2f489bf0c5102c642982910dc61b8434987990c52134c285850d02d2125c1fb8317115a269c31040299182046c42988b308d202c44588029117a0da453382c9117607ec5848169062e18842d8801113610da645888b30dca1b8435287990c52136c1268a65151a2044067831702ce18841f185ab0586006c00881f8849b22d44598b37090a22b2014c8af11521edc1488361005102c6458819910220c5c3108185016222f42d8811f8036006400887768237192450b864511661edc45488af10a622f423488c105220d8405880298236263c5338a4f059222d445d80f901f607f458288ad00be15ac2018029023e19c4349868b045a09342f4411f880611a43a886a30f3614045468627095e12d406c85c312bd046e37186e50dc21a3c35287530f3210743148627115a136c2df85c7116a22ec1c5857f0a7102c61b08291115e22a43db819103461a34058898f14ce293c4fd88b5162a22ec07c811b03ba2c14456856b14da08b4366871881630a4445788a90dc61b8434987990c52189c26b84db09ee16fc2e385c3116a22ec39185a90bd215142b58aff1159000e05880030c922912001c249062a02c43248003116502c618a82e3009b18842dd88b1066a006c3c840038c92285c32288a9115e11a446088bd06d2000c0268361115e22a43db8811023e263c5338a4f116a22ec07c8b05115a017c2018029053a0e2454680cf02c2059c09c806505ee1bac05843898d3a1a8c32f868b05ee019457d402980be293c07e846913f62c5406c8028823f11a436f86e50dc20e4437586a50f321ab417b862902da12a408f400386c222bc3db81990322068c344808d0d1a1ab4368870d0006263c5338a4f116a0e2445d80f901f6046c58288ad14da1c3c32f89b305ee18a4254814080071b7c37086eb0f320bdc17a86290c4e12a42ce800286d319244608645117a0d8450b8469115e22a43db8369075a0c1c026cac701ae0e5425b8b43009a014c02c89fb12e61b845a387990afe189c2e388ba875b0d8423488af11521edc37986f50e160e444c78a67149e0b2445a8389117603e407d81fd0cc22c1402980d9115a00a6094802914d90e4637286e10ea61e64314862709be135c2e186890cc6102425a850086d306640c881a3060e1bc417843618402172c16489970c4d000600082c506720bca0e6c0f101c61dfa081c8970205071e2418b08829715fc090c4850c19041602f829b0ad62a8a042c4050d1501d631382f904da1674046876f0ba500a634786a2800300a404283190002225c44c87eb00ea040e19a8b6280eb191c322889d114e228c0d2831f0536071a000c31900021fe40e683190fee052c304864510060a6c40386470ffa1fd43d087ef06360c6416281030dbe25cc370872f0df21e641a286270c52069c0c985cb0b86134c26d84d709ea13cc34687230ff6048430383c302c2058c06780750842018c20c835906b60eb43f941038c8a200c14d88070c8e1ff43fa87a10fde0c6c1248a67149e0b2440080f9040207f41b4879f0f3a1e6c4b286d30d2a1ad43498345034e064c04686890d1a19b436886990e1a0414081845309b6198421d83870ad6100c02b8361073d041607c87fb020a2c1406387f305f215ac201823f0b3617a21b4c8070c8e1ff431484d309b611243fd414b866a2d9a000c319029600040e6c07701e2059a000c6090c8a191c18c824907220c6c36f86e30dca25cc37086eb0e5e19c434786a50d6a1be43cc8711000224fc43a895080030c6c0a382c50c4e18a41f684d30002069423484db09be135c1a2829905120a6c49887d9011a1a2436886ad023e0be42ce823f039200740718161024326a4224411f8282031407d812280030fb418d87cd11a624ec14d85cb0b8e170c1a2818f034219cc04686890d1a1c1c36887450e1a0004272872308ae040421f838700be15ac1ad83fb073d00061d984a709520be411f800103fa0734112822700be048408f855f06d21082388c91f10ea24921c8cacb0636299c4c786450c8e293c1648a6301f203f40fd820107221c5438881a508d20d1414c829b043e087458a891111be24c44a48b2d160a036447b812906c21a8c347839a8e230c6c1648201149e03f407c8a6314ce263c4698905125624e449d8b05053623c41a2805f08da15ac0d0811713f61a2458a83610e8a0e6c387871113661cbc3148421094e139238ac6450df21bf438089b30d421c4c3a986270c5216fc2698715034a1124498892f083a14ec2bf88ee8ed30ff44ea47158c8e11244954391923e249448e8923034a0a6c582834511da1be437e805f08e626cc389862914da134c1c08446829718840c285a10b7616cc2dc8715066a0e440a5471586360fcc1f783f11226143414d8907034a0d1437c8973149e263c354c0f916010e4618d8019003600743aa829b0abe0e441ab8a4f131e299c16480f90ed61d9c0fd8483089e150c275809b0bad052e18d860d0a8a052c1f983f10ed2244c22281a50536240c334ca990689052e18d80190036) (ReplayFast.packedGroup 6 0x1cd431040179112005c16988be80e30db42ba851e8063154c2e389c0802f22244528917122a1f74402892711c6005c4a7864b127a254c18e817f10d60a3407b86f90df61bf438089b30d661a845588753119a24cc0388829062e183c1d983c3021e25140ef803102ae252c2a686270c5208b42e685d100b2088a0abc21112b215142bd822d00be23e2018c1cd0586059c01881f8821f1f7c0ab85710b0a0e3c252810e82af148428f81eb07ba07340b3407185fa11a40d280d7096e299454b811b02ae0564280813b027a01c420581070d361caa0bfc469034a229448b85b3076605fc41482ff01ae12dc54e86fb0e021acc397875302b21084280806506b20fdc1f2417f862a245c1d9807b02ce058c15f81cd01c605f40a28a2302fe075416840179112249c00b8a1a92b32bac29d48c78136024415b427f8b8e13dc123c9bf0bc9005e14d85db100a0ce44528927002e21ac17e80f70dfa1a8412381d9118e09fc18b8829032e035c54688f90aea256213fc545100a0a6c37e871315621a842ed8917124e0b0c067860f13c214941d986f306b20db44a588f900be11b41cd822b024a0e040fd80f905a2150c13f85d6918f249c402824703b2231a4acc9591295231e3078520848f0a6c17e80f70dfa2ac41d688f9048e15d4463894a92b31bcc4a94247853603dc37e8ab1075a23e448b860f0a3e0db41d940f78e420c744a94017922e0c540fa85b9058614941d9803707ba097c1308271048e0adc00b8091028a058c07b432580020c9449ac2d910f91ac600886b091cb0c7454e411f9162047a087c10f089523862df853891a31be44d9862a883b26cc27b432386420c8c33643258002107440d83248cd7035c25b88e114c90c96468866b05b20c92470c69f0e5e2a52192c86f110e238417d8315062e213c406828d0649238631088dd8b621f6240dc41d0002206c468c2d91681206e3dd866b05b2206a466c31d147d231e37989e090eb06940cb882090370a6c40d82fb062a0c5c427880d064b0c940cb80d7068e1bf43508b35151a21da40dc6210fb216dc59947d990f6006c00880190ef11e3e14d81a50f1e0d1220ec0010c8a10743e6c2d9110d1076000841d0f770b64437477d8e621a723bac72f0841091620185e70efa1dd43bd8675048910763248001083a1ede16c8870821f043c2758444883b19ac16c841c8f5b162429047a7925a077c43047a38ae614823c7c7010ea61bf438986a11405107614d86471102222c0d2831d068a1be437e870113661a84389875309ee107444288770f1e1e4651f887e8f1f15fc322838b0e8b14e43a2853e8edf0e2c53485390e8b09f42eb47438622059a38ac6250e23264c21d4707895e12d439146f58b4216fc2f246f3863a0cfc341c79309ed19ae16c87e88cc710141fc82228b371a3c34985e90bce16842df851f0a720d641c0839889ef171c31344f38c021ffa253c7130ee9000e2428a8e800300040018b2311490e260088b6080d715fc29d40038002000c035832912a501ae45f838912a601ac4a7830b07a3245c31083958b620eca142c30f144d01ae4938805072a21ac148806b127a245c1858621076616dc1eb89450a1a14440ef84d3050a18a4240879912661b844c743b380222d4a1cac30f00df245c1ca406b922a1f7447183b300de20a4188806b0b4218821d9c91710d60c3c1cac33516b10e4604686890da21ab411f814105f10e264938805117e193c49e846912a619344a789150fba238c1858391052201bc414806b0b4e16942d48945071225cc4d9898f14ce293c16486291266252c07c81fb09a629a4252844887131a74387838900b2068c204811b0d06033c032816687130d8448a87dd11c6088c314879f0dce263c5338a4f059227ec499894b01fa07ec0298b1514d229b447c422389ae137c4ea411b80b2068c094406f88d20c0406b8199096e046c5a6874280d70a441b08469122a1f74471822312e626cc52782c90c52189c07d81fd09ae170c03580cf01b2045c08c816713f6199c03284090e461a2c25a87510a0101ae52780fb08d201ac4fd81dd00dd01ae14880590346102409486a30d1601ac033895e80df293c07e89fb0d1a014c39183fd096a01bc1b3866b07a1088e1488361122a1f744718223019e034c06c816702c2019409c83950dbe1bac17c82390476199c3308388872b293c4fd81170232102434143898dc61b843cc862909ae137c391866d07fa01640d1868a84471dcc34e829106c211a448a88e3072a07740ed8389034627ec54986e1167e1e64111862909ee17a21cac6c306c211a43008945072a1e7c373898f14ce0b24499894b03f629a447c83ad80be15ac11643958ee61b0c34e891511c618a431384db0b7e171c499894b072a089c11685e903fa014c27b8388872b15142b58539071623e21c8c8bf12a619344a7864f127a24543ee88e310d6183c1ca8829031623e41c8811b896e06641b084690d3a1cb43a5811b12b613ec28086e109ae1e6431385c309be10244ea43958616245c1a48395057e07cc0b3807b16a50e5648b82c314f2006c0e6439192e626cc4c78a67149e18a4499894b01f2134c52543898252048c02c8a92800700040018b3a86d30a3c0348252858f2c2449c424d91fe0c3c19a87ba82d3217443485b10161046e23484ef0332)))) (q (q (ReplayFast.packedGroup 6 0xe225a1c8970c9e130431087b38b6e0e22312c569113a18f423a86050f121d4c34a878113661cc40cc85fd113e1ecc4478895114e2bf43128b430f06224c1b7847b08612d0e25684f1085e10cc23d83591126017c1cf462592b613fc312862909f610242e1833109622d0a57ec89b15ce2bf25c1c58714312e0634986fe96ff25cc1644b7d88fa1112156c40f07c90a8e15682a296f7194430685790b1e0e3a4bec63b12f92de602a896696ef081418f83450a661a4437f4b758202048a4bfc5330a62080c4bf838496e705dc0884b718d221b8a5b7c42b085e00dc1bd4b6d897e10442884b6b88620f6421740d580a603540944b6983be2d9e53083a50d852d960808463059e1b9435a843c8ec714d43b186e714cd2ce6350874e94bf136c312427d80be15641028a5f16720b3411581dd051e2a4a10ac53f0a7209f410a4b63890618325b0c6510826125c2884b5f81ae065c5464b17962e0b325aec31301c60b0a253c3e707d2281c253839c93430a6c4d04b5b86522d6651f8b57932e263a5aac32916a7299c4cb84f6895704fc2554b4d91e20e2c4954b47819e2aba32cc0f101c61db2193c0fd064d078e116865903c52d163d2881313a92d0e3828af9014e27525a0c5cf0c4d2cee23b88ec966f208407180f10f192cd61f383ed0bc52bee48488d70fa22752000c349145a0002562c295105929fe0cb8aba9417014c53f49f182820bda0edc1db03fa089a35bc2c9165a0b2a0f1c6b703c5268e0d0866c83c3014c0f0822c839708b40e5822a84a3093c12881dd00e50c9e19382ca92df034c4af434980022bec44c87f9069225bc3fc8a0b158a24944f8878b12ca0bec1858315062e22cc42f89a3103927c63028a6b08a211d447689f1123d2b160c2830b062a0c5c459885f103a0c745318ac5032e280c37c891f08a226cc28584d30c512cce2d886b094172cd431049a78bfa24821a4c34912df158c2b685570ad224844768923124a16ac03886b0869322641a482fb1252269c4928a510c9a11d44598605063a06944b749a78bb60bec494830b062a0c5c4598b0110be207418e86f314c62ccc0cb89230df2169c50189b3124211dc231862711da24742df89a6869322644948b350d620d244928a510c9a11d44598605063a06943c5896514c623941a2885f103a0a0c03d8a79057e059a1a4c6b1125223f446587c711320d2442f8291166e22cc327891f08ea17f430289210f021e2c3c489b30d9a1a540c086bd1416149428f81d903ee07ac113822d075a1db4029805911da030433685750cc207fc4914a0b86b20db450588ec966f0a442ed892914c60bf459986fd0de6169c4d68923124229ac59d43498d622cdc45985fd124207d429283dd0692098259bc5db0d62226419c831d05362cdc40e82ff032e1bcc50185fd124611dc4908b3b80e223b259bc6b111fe01ec0b3816301c603c40a2876d0136024415b8aa2966b17f449085b70d612cce148860306720c7453186570df21bf437f89b3135a1a4c31486050bd2134c22883f70a111ac647f86b095b31fdc0088ad8965f0a340cb8a1e96531884014cb0f00512c6e08f85b11179065602c819502512c462d985bb15292c3e2d585b7152b244c00d8011152900a64a1890b0b62006c0088028961b1f642dd884e809b01344294b0b8ad20a6c0d28a1e96030a4414d885295f717fc0004af986620cbc1784af389be18a2575c0e301e2224256fc059034204a256cc7f716c92b1e2dc8524956b067428049bb85fe26ea551c1e714f2006a54bc0e301e21e122e2c65d0cc20bc42e2871e952b006400e4a6d90c607d449b4a63863a1c8252cc1d90585292e02f8228949312bc27d4a43807e00f40934a1786160c5c40844d989b213ea506c9510c9624fa503c3e707da179a1e3c3c7078a1082405c315062e202a501c5690536281c30249c187ce0fac27f49b18c9e193449d49a994ce01d24d3c38b14191dbe2ba876e93132414325891092d3068c4b444ab895e135c25546978d2e041a0abc16f02ad261e1f683eb0c4925a602c829d08121a1a35ec4df02ad060619580a78b96189a000c001106220fc42582d916922134417831b014e1f940c086bd12d22a7437c89731366293c4c7862901f22b6442046bd90120c5c31083250b6216ec424882d05fa12a20c0c1a5032e210c40483170c420c9453e83e30a2214340b18483030213b2192c83d0649029e3f288350f5220ec32486470c8a20cc421884d1092069405384a905fa20b435e8a088e6b16fc29d46bd83ea16e455a469b949e1b7454b45a38c4e07ec57940a7834a11a418d82ff01ae12dc54e86f90df61c044b9865f13661acc3a982c905ea18a4313815912b61404137859d014e088a254c31b06821be44b9865f1366293c16482f505ee005c314862701f603f413781cf0952050410586bd0d590c96008801b00321d1a00bc31d09ed00060008325002d0cb62e38624842313fc2ef862a82ff170c2d185e482af0cb431440f7922e16dc1d94017922e2014493801701ee253c1e882fb06160c5418b88bf10d620a4146819701ae0d1c37e86a1151a23e430b83b31436043e1b68ade81ef005c4528917100a249c0c283b301ee0bec18583170c2e22fc414829b063a1bcc0cb80d7153a252c37e86a1151a23e40388a1a81ef249c00b89170766) (q (ReplayFast.packedGroup 6 0xa3419e4a418b06147c1e989c98bf617c413a85d8938b163c090497795ce1be2453c7931315224629f81d10429206e4e18344901f100c2b585e68f77169c2f247b589222af23aec4650a011896298875d0f32297a311c6371499166e2b98b628b0314fc10a81d105850e2636683ac848b05ec276418b8c8e2a42092c581150220c40928389114a188c3f58aeb048a203c44c8601113e062c3238a910f6a224c17d830b062a223442889c513c1062e1c488a505c6227431282451132180444f8581024a2bac407859b1146188c3f58389114a2a04418888d0382190c40d818b09a2224c1ec877d8b12147a312c245113218043dd459b871222942cd88930b1e160444b82451132180444f86450c49166e31187eb071222942c08897048a166c44c862f0c02227c2c18625857a276a2cdc393071222940928a811062160444b824511321804236889f0c8a2bac2c1880f13b60b6417d830b062a21bc589888c848b04941228580871304942c085ff1132091607280f5112104962cd81250c0e049454088310c4a228c1c488990c02227c2b985891142224c3be87b5113a0ba417187eb048a22323ddc7b3113d0e2631288a3024a1df408187bb0712227a081c9c902051eee5918a81106221440ef82910b0203bc3f580f3101e065c58e82d910de1eec449857f114229044bb47bb950220c42c083ad15621bf44ca82ae8efb0af42c04625824a16042c1889f0c02226415e88970c4a16c400d462593921882092c1250fd6188e31182e91149188e2c085ff01de2262092c1250b3722942fe85ff113e22641c4c1eb0711049658588a3170a2a044188581019e0494171888d0b3618bc323889d114e0694311889305b218944374623834a0a6c02f84030ad604a435186a10d261bf43a785e7068a188c27f459b950220c414d8581019e18345b1847d090a227444c88930c8606943008403048a15ac546889f1142166c3514125824a1eea21ec43d0efa048a092c89b02022e1445381250dca0b2c18f8b22824b226c0808a811062160406786a50d6a049457e805f0c8e224c24b860c8a67154c10285c7059a2dc42994b0b8c8a160444b8b0b1132180415e89db113d2c2e5cc8b85150220c423e848d0922226c449805f0b020b6417180f310de223443a810116152e162288b8711262e5c4528b8511462e5c4528b998c8a18325cbc5fd0bfe227c5cc8898970b2e1444c8b87112611442c080f3172e203a5ccc1eb13f92e5e16c886f05c622340cb860d0c4b2a04418862f148218925c2c46908ae2e125c3c47708e611844528b85913a226c5bbc64716c52a0617388a50bfa227c2ff889903e20e2644b87b315020e224e4c89717091d060cc81228b03160444c85ff114a27242c088990bfe2294174874095cf26cc51f4741970e160444c85ff114a180444f88970e82228c3228ae713b716ac4ed851e95cf160444c85ff114a180444f8ae705c622343a088a316ee0b6443785ab113a1fac0d282fb062a0aec42887a312ee22825bbc2d9148221ba3a0c7eb0b0222642ff88a505c6223416c886f14822ddc4508581113217fc45282e3111a0a6c573889d0c8606943c7834511261be44b9874096ef160444c85ff114a0b8c4468ae7113a190c0d28b77114d2e56533897506892dde2a9829b0b8e2dda5c9c6b50ec109162a9829b0c86069412285c7114d2e1e2c088990bfe22945918581113217fc45287bb0b0222642ff88a515ce2274300889f0ae622842c188a30c86229c5a9c31f16a52b9e2c088990bfe2294300889f0c8e1ed418b880f062a2144185888d05f62784548889305d21fac4e289c985ce20c24e2c28d138a0c7c3dd49c596be065c53949998dfa0cf23dac8970f660e243a8c4c50c411cde1238a5e8b03225c5c388970b020dac1c4462585360d1437c89731366189445084f7114d18963a087ba8b030d6431288a5138a227c4e4889d11261cdc3da842f161212b4451855d05b221bc2c0862f0c92223445382e7063e0ba441887eb020b11cc0824581880618342c082e305d220c444687eb00be06943218473073e140434787508f6b189445289c913321894452847d113612543f5862f0c9222344538ae70f692e4614d83ac93331894452847d113612543f589c9113a06141718ae7111a18ec3dac9990f751cde44983590c4a22944e2889f1392227444b87b511420e3c2a58b91113611641c18ae7071210ec5b58737092a1a3c3f5839b05ce017c4184b9193922e3e23e844508962e360c184ea9713225c1c44b87970a10ca3d9c8970f652c2e093869d12e62904165496b92d60d1a4e2c897170a225c5c34625912e17f444f8625099a2e1a312c5fd113e203c312888d16160bec18a8851138a0dbc4498b89106207c45c881f1171a0a545c74b8d85ca2e325c8c8930ace2e3e5c188a297130dbc449828d0ada2e245c6c7eb032e11dc50f8b8b8c5e18d40c24b8986de224c2b68b43113a13045c4842e968711c455b4b0b911a203c44b82c303e207d44188851164a2c2c1468b89168610c25c4c4510926123c449889d0ada2ada585c7eb111a203c44b8aaf10a22c941468b0b113a13045c3c43316870dcc1c44b0b8c8211d455b8b0b0a8a15b445188930b5627d2312c5fd113e225c18582d310de2d0c16f883105c21fac31288a30c9a16ac3108b858992) (ReplayFast.packedGroup 6 0x243c18a885d077a0c5c52d82fb055622c404f8095107a0ac414685570f9202aa160c917062a0aac2fe890b0bfe23fc5b48913013e02541f783bd07ea0b040f882b1015617dc30e83a08f9316145a188ea813b245c2fe890b12262ec415589170bfa242c5b48913013e02541f783f5107a02742fa89f90561027648b85fd12161a1415588b1112e0c7431a89130a8a16142b888eb121e1f24325890714de1e043c58973136625945338a6310f6027442e47c9922e17f448589130b0a23ac2a282ab116217fc47f8b6907de0ef41fa85f70c420a0c26084cd120e296c17f8b428557245c2fe890b0bfe23fc5b4891307de0fd4326830b0be20aac310891b0a8a161441e84c1106e225c483863305a6181443d87810652305c5bf473987e20fcc22884450f91057e18d89ba813b246c483809d112e0c7416b897d0fed027618a89070c820ce45b483f1013e027404a83f3077a225c46682ff063a240c52d85f30e720b0c5dd82d705aa1fdc0e2898b00020a0c0af81d295e3246c18e8b8890af2bc442b451b834e1a321d0c433085e146c01c83a106f5306610282ce982f07ec102890f07e20fd42a14c1187e20fcc60882ca8e73079c0f98738980f0fc41f9845108c63052578c3f107e611446034ae18a0e2bc42608ae0982303e4227499989820fbc1f985070a1a11e424784510312240c4cc87f696d32da46084c0782121f22578c1bb15e12da60148c0712262c4460b82d90af2243c42e8b69051a0b8c4584b6990f6217417188b116d20c7c48d4c178c8a085c04f809507de0fd42fc82e3056130562228902980f301c41e4c138bfa242a608c917181f17f40144c0d87e20fd429c4c0b86de0e8a603c02905ce301a604c1971585301e2fe891695c323fc23787f68557161c1558ae0980b133c00d4c03892e120c1c64c0190921bbc4a74bff907e24842b1892697fb25e44d98b8d065a0e0457b45d795b618a213ac2750bad2fee421829b12752fe62ed8bf50aba21124ccc10113312fde2dd801a975f210c41c8841175e211a3c8c7911101151e2a38bf71282154c4a14bf78a9a157c4a44547908a21242a3884697eb2fd42af856b11e52fd64a1856511ed2f5e244849d07192ebe4248625109902060b08165016602025cdc32905912dee3178bae96e318bc1a580008d9315a453586c907592cd60d18059024d1f6626787d8963f16cc1304699863e0c7443741078d121a640834b0b928e0c7c4414a3d924a2f5c51e499980be049a46ccab113311d8e102854d0ec51b762b288d88223049c36e82ce801b11145c2818315020034088473583f61cd2501c63916150ae631f8a0285670acc04982b8963b18dc58e46e9966a1ba2254c639095117161f685c4842318dc108436386a20d8a331c3eb0cc5174631b85d086fb2c7c1be4b4587da2e6a3b4c3e70ed1259e0208966954718dc5b844e387d6138a53cc31315450416321810484470fac111478f8c861e3a473c81916890d2610b8348833b067447348ab8f5222aa1a6c547069916d62da8a7895fb18e457e40b78b1e02da2d6c04b16f5043e2d6810e919b18ec46640178c72005a58ac043162905a65888168976b16ac5da465981e6196254bc0e9152d0a1632682848163217405843b3922e0eca03fc3dd00fd0e3e025838e97e70c2c4ed475b8eb614da520c1f71482147a4e8c0cf13a12fc61b784308e83040422e874097df29c409140b9840a02e25f6c6fd06892fa61078be897d701ec0e94be98aee14fa5f3c4cf06492f964d98626849b093442f438d80960e325f1c31117c3133c31046258aa2171c31b862497bf083429d4bdd8e6210ea2f9c10d089d101620281a70a010d8e1ae836312bd1056529844e87af17cc2fc83d7017e105239bc75b0bc917462a385c70e6d0c8619085d10c4d10661eb841897b71a0c1a14bd9863a049250cc1f114312f5e322892497ab191449d4bd38c92191445e4bd18c9222ca57cc42f085603941aa4af395f22bcc1784bcf979e2f4448f845d12392f46234845712552f3e3fc87fd08a61fea5e6c2950fcd2f2e31d8a3e97931a244f8c6ad13e1229618588a5063a22fa5e3c1a5177d0dfe23c89c6805b00b41bf4bc58c121882312c3830c492f0e31e8631127d2f0623c84c116dd1bce31c86f2872b245c1ca4bbf80be11cc0944aad87c62ab25dec30105ed2eee1898980976f18bc5db4bb98962135c27d4bb78c660612081c10310a12ed62b8851e976715c42d74a79854e29e2117c22f074d2ec60f88b82975f18c40c24bad8932122c0004a4194820de25d5c47d085d2ea63c9897c92cf08040fe8966962f0d64215499b8702112a05cc10108c20e0c58b40b7892e194420983a3075600b403180b70172266c5b04ba7834a28fc09386750f3d2e9631489e309f52d8e3288b62974703e42244247848e189a5d0c0d301b219724e7c0f3139d2e7e2488a3c973b0d642194b9b8b96170c4ea4b99868229c40934623880615443114b9783b22e425c6c5470b8e14c2581c54716050d362e3834c970f033c21744ff880613fa5c2c44b088a060c064811096e318ac4df880e9647112c5c68b7c963b177c3134b138dc22c2e3cc8a3e8cff270c27f40738ce619fc0394afd86420a2c1a2471187061c42575c6b508752a06218842f09920dea52fc3710e351da62048768949b))) (q (q (ReplayFast.packedGroup 6 0xcee19d84fa981b1e044d98bca981718142ff85571245301e2d585850a410d1e1468346831b06340cd866c980b0c7444e4bf789b610ea5f9c9b31796233a191c66d06460a241a24bbb92da1812428c861119a214203cc4cd01d6059c03c8ac113b60f741bd40798022133c03c8166975b064c27d4b85927a12dc45f819f12a618ec4a7829b120e1d5c4b2834305fe04925c0c20f0afa14fa555c5730e89294e4dd8793119917ce2d58aaa821b04340668a530be52dfe0868857019929be4ed8bb4946f132456c471b8ada29ba1bbc3770e35203e23f8a36844f004400c801b0ea9039e14d856b0ce21a4c1138735101d037607380dd0efd203e14d880e96f7197c17a4b6982ce01ec1d94b6389822cee4ed842a96070c640928a6310d52bc62378b3a95c3133c1d9425985f208d412c4ad1899229e22b0cab51286158447b4ab58ace156c47949f593ea16dc54f40b382c205940bb80b303892a7e008801900361daa53cc0190022006c3c64a1f8ada158c47949db86ee0dcc4cec3c11333006400d8354930b006400d80110ecd260e08783b292af12042608956922f0a6c48b491b80361c9248bc569143d244e1c78444921f180449b490b923e131c40e49078c862a7a481c4c9023d19fe47a8461125d112e0d2867f06810036006844a91ff1824157c9e1055e18445684095812a3012475c09517e522c604a8bf6912f02544ed42a3812a0a8a43dc09514f1004604a80108033025400c4335812a0cd200dc095003505e604a8178854b0254152485d812a2612050c095014106a604a81a890af294c224483d885600dc21747f789920eca39cc38b17091426260845585b610aa226c47b12ad0fce03783f1898a0eca1f7c58316c50b6e1b583b28583252c49988f914d22512117c927099a20a2084c4850899027626684c914b5025604e89170582027448b822f012a23ac24584551825025611784c1013a245c04a83ef07e6159c16d845108ee117c28487f712060424095837e85b708bc39c862f013a245c16d8604845f08bc1f883f3182a08bc04e8917012a241c31e82db08b617f44858455107908be04e8917012a241c31e82db08a208bc3fb8493107b23ac2b38604845f027448b8095120e18f416d822f120611ec475856714d508be08a8451013a245c04a89070c7a0b6c21b84a3045e181239cc09d122e02541f783f30982141c247848b0fee23ac39c863112351ce604e8917012a159c16d8a6a87eb0fd41a2409d85ce027216dc2db11621ce443d88970f0225cc18d82cb01f202740848903131e0b943fb48378046260a39cc2d501391aa618d833e845f02542a7855b121e08bc485454188122ad2287c03906f50b6e16d889685d700844c142db85b621ec3c0897307e20fcc41b82eb0fee263c35482ca85d70bac04e42db85b6027222ac09d07e20fbc2c68c0a845f02742bb854107e20fbc1b7822f14b9027604e883c877b0e0c21d409d877a02745c4410987e20fcc227409d813a245c08488b10e72115443d80950ad2143c483863d0c0a1e044d98973106e30444818a3f123520de194891a8a1f20dc28788fe906f0424458864f013a245c39c845510f602542b483ef07e613042838b7b09161814475878b0cea266239cc3ef07e6114439c89070c9e2b8239cc4ef0e7105561028b0282a305540a884fa8f1f26743cc445582120b4c45842c18bfe23fa084c3bd15e20b0443d878f013a245c04a829b07e20fbc1f983bd112e20dc2288c070fee0424481845f08aa23ac47f84c10a1206cc2fe8a5b1236242c17f86f306de243c2ba83a282130fc41f98108906f225c160887b0f1e027448b80950c7e0a6c2b4821707de0fcc1de860505721e2c0c489650d9a0cfc39082ff10ba296c2638509175a23ac16b87f706922e440ec8bba8f1f0b5c04e8917012a18fc14d88570ad2241c3fb86050f1625944c583bd15e10b0604e8917012a18fc14d856912360c7c16089070f1e25cc37086f90f021e641a2860509ea18a23c7c31f182e0b22160c31f058a027448b80950c7e0a6c19c821707de0fcc160878b12ca0d140c4850f11fe1304284848f05e5143e04e85ff122d0b0618f809d122e025431f829b0ad20fbc1f986050bfe114447f84c10a1206241a286f912e626cc1658c110c5210e4481409d85b2027448d80950c5e21ec160809f121d0b0604e86071819027616c850f120e0274481809505c622c4321829b10f6246c18f82c101572a644c5409d812a0b8c45883f107e62df447f809d090a122447587f70f1e246c18f80aa8a1f0fc41f9850f1206120c222450f85d21fdc17182d9123621ec458850f092e182c4758c0d0172243a287c0950c720c7c14d83ef07e6143c0c486688f932d6c0924591865204922c3c29b0de604921facb810bcd0e8631c809f96aa049204ac095013e0b0617487f685571e4c5e5409f812a244c322809516d2244c1f783f50be216442bc858f107a243c475809f120602e4055c2d910f5027e04a860b013b0fc41f98444812b0aac48b85fd12162da4489809f012a0fbc1fa809d062a02ac2f885f70b0e0ac2055cb69122e17f44858913013a0b04555890f077a0c5c52d8897055622c42ff88ff0c5e192c48d8907063a26ec37e89ad0156161c293836f0e7223ac2aa860481572da448b85fd1216244c04e82c11556) (ReplayFast.packedGroup 6 0x139a24fc38d001d064e1748192891316943b443478c8a1222191c5ff117d064e0c98c50843f08145cd419383263112046c0af011a2c7436d82a08327064c6248735043e27fc18f8193124e144c59086f90e0225cc4d987530646189c1648a670b7e07ec4a582c108ca2e142b8853a8647136c4dc4193843e27fc16b87350bfe064c19189a6832723f43e3831f03262472191c31f033e10dc19182ab11da11c438d82b90f1624944b28bb3068e217a10fc21f103a0e1e2ff8828843f311424f89ff063e1cd427a87c711fa24744938193947e116c26d831f0f3e1e743cc89650dce1ad44d68c0b0e361814294843b05920e1c100821f0e1a064c1a244f5893e03a44ff85ff1266312418b831f09ea1e7c4b282c30e6a07d4435828d18b60cfa27ac735147d127e62289ff093e312418f831701d21cd409684f509a60494557886b0e421be44b98ba3149d13d618f83170e6a13d2381c205173604922ebc1eb03ee1dfa27ac0e9155e049443587030e41127e4ff85ff0e6a10dc16b8323063e1cf44d343a58bae293a191c8fd0f8e0c7c49182050aae0e9424f871b05921b8c4b986e10d221be43cc85350c520e1426f84f50e160d1414c83228e7b0c5c07482ab11da2abc44c871b10be1cf43c54a2d95b6293a3c7c1eb03ee1d9a2d1c38b14f6108e2d182ce882b02b428042ab871615d43b78891180d04c62ff8888825b0b5c0968131092a124c15588811086208449e88f10ada03bc45b893d0c6a1144302878b12ca0c7c1c18863184626d42dc81f508461492155c13108fe124c24a845105ae1cd41558871106622fc45a841511590aae09884950e6a124c23f841b025a114416b8a2d033e0aac417884b10820c7c26d80ef0bfa2e94577884485570b5c2288131092a11fc249812d08361cd4516878f063e067c07782ab11f223bc26d85fd174a23cc577c4ad13690aae5778735063e0aaa40dc29b103613fa577c31f0e6a24cc38d878b12ca26ec44d4a2d901a3044404881f102e0c7c606871a82630ba4098451b92762f54244c583112d04c60988c3883370a640cd8344890f15d44fc4383851a0c0c19f413188a20b5c0988871106622cc6288489093a2f5c45a88ad0c0222e400788bb040a0e0c2ac8bf7172614d2098c12d08a20b5c31d8131105e20fc404831f096e067c6228489090e2102098c2e902610aae1558b208327064c28d41318c7604b422889ff063e28b44938829096e067c0988933090f136c5d24131825a28b4414819f124e27fc18f863b08a2121c47c8b8518922bbc435831502622aba577c31f051a0c0c1a28b9513d21be44a585bf12e615c4577853a964326ec0924a2d825a27fc18f863b08a228b42ff881d033e2f2c3cf879912ca1b9c4d683450592087c3024a2d825a31344ff831f0c76114424385ff0bfa23b440e89210e36067c24f878b0572259449283451766306a4ffc2d7188d10562b686050f0226cc20a49eb83d63152096c079025926d64ed843280f3124c09a831700f100ce019837a8f1f222443f88770ada1e3c437400f8ae6003a39ec9650e411cd631d8633117d127e4938c4b124504b6174812d187108565cd87350c4d07462ff893c825b0ba4096400f842a14fc00781d1164104b60968c50882b28fc194888c825b311416b812d063e311a096c12d086e127c4f5813108a20b5c20a8c49062e222426d863b0aea2abc435828d18b60cfc37c89730e6226cc5fb862b07020b2429ec5bf03f614f220ac4370bfe17f44908c2d06262aba096c2d70d3218ec0968131082a0c5c6248aaf058621ac0fb81eb051a1dfc62d833f0df20334092865f136910564f58c3b062e310c0988aaf058607dc0f58c4d0c7604b409a8131090e105438d89fe882b18ec3c58965067e0a3439e8415088628b2621c13105f62abc2ff885f05fa2262516c44f06ae006426785b702ce18841ee8bb50cad27ae62182d708a227ac4388833117e08143198c4f181527ae4f58c45145a0b5c34c845118ba3122516c2d708a227ac6228131145a0b5c34c863b0262114462e8889062e30f455f833e945b0bec34c8aaf18b628b462ec63b181a302a62dc86b18b30bf409249eb93d6310e4a58c3f8bfe248a4f5cc3f1886121c4f58c4d8bfe24721d2c31f0749310e4ff88f8987f04b409884510726127c1c78c5105ae30fc6218c45946620fa621c5590c76310c3028889063e3132621cc45063e310a62bc1f703d61d1a62ac1f70ef1314e18a8aae987f0c5c61f4c51985222fa627c78112e62e6c4464c4d8ab218ec62286051891312e1d28c0a9893286c4934c47911217fc43e4c45874a310e6208888874b0e943c04c418bfa220a61fc2c3082a07dc0f5876d0bfe1dfa20ac415019930f61468aaf10d52b1e540803908610abe157818483d307a4563468f8d1e1e1a61dc5ff134d30e6615893c986f17f44a54c35983e252a1bcc52500220de24dcc453137130ce14d86f29863136c4974c2f8b7e18aa4fac57513e930b631d8899123a217c466879314c530ae2ff891e985317fc4594c278bfa22e23c7c63b08b61e3c466434786060d1a524c4d7149130960a180cc984717f449b4c218bfa24b260fc5fd128130761c7844e844718ec31383210b9a088a60dc28d10bd305e49d8bfb0de5305618c86450b661884609c4cf14f1304641484951039)) (q (ReplayFast.packedGroup 6 0x18ec2ed80a50f3e1e5c3ce89650cea1cbc3a98345025210840d38501015e008c1e38397081619f439382890ce502962ed80670bfe20a425b802b01ae1f744718915034a11a431d825d0df61bf4380872f0d421d4c21081291492069c28080ad078e029212ec5ff00ce20a4015824f8c76239409240a5872e09e2033c02b014a195c2ff891511c61f744a7817d10d60a540d284690c760d1437c86fb0dfa1c044d986d50d421d4c5248acf049e12b431081250b420a8417e8066849f18ec23481a50e021d4c5678a490df226cc0d3850108121cd20becae100dd02960be85ff14a5019e129824f00ce029411d823912de04a20ffc1ed0b6a0eca0bec17d1465023631d81a7011905f601581a50c7605f43a58757136625941a285ff051a07fc31d80790c52134c26d83c483ff00ac0d2817d0eae17fc3a589b30cea09720bec02b0c760df40be86f90dfa26cc3508ab10bfe09dc47c81ff096a260c4a283c90532016411682250a8a15340fd895912950f2647c863b0c52136c49988e30c76189c11185bf0b0107fe015817d0df226cc37e86a10bfe09dc0d2863b08d201e427d84d309b607fc14683c587f231220ffc5ff189200ac0be86fd0bfe11a431d81a509f6136c2698501034e1be44b989b30d422ac413b88e30df61b5452489c106fa176c03c851307f20f1413c811b00b22cd406c80d3044a07ec160870303fe1a5a1e2c3cb07923164129427988161ca43938705168219ca13bc1a504bb18ec23480790726017c252812701f218a426984db089224ca0bec02b034a18ec03c834505060a341e284ad0bfe21ac2d9887b0766073403d816503a609740be82f304ee09e41684581929615ec57f43f987f2161408785af01610fe6252885911de2ecc48943c58c7606941a28299051211a44e0837d0bb6069c27d85010ce60fdc39383f908160f1439582830c7616ac2c085850bea16fc31387970e5e187c21045818bfe23e21fcc3f700be0fe42c0872b8bfe31222c0c63b034a0d1414c82830b5616040d284690f3e19d4094861f8bfe033c61e45818c760df431385bf0bea15c42ff88e30446252a1bec5ff0fb9084631d8345053e0842155c611069100ae03c802b10062c84598864506fa1ff41b287e3096e0aaa1bec7fd179e11944e287f286cb0c5c07342ab8c8a2f643fe863b0f421fbc155831700c607043f1812506921be4380819f0ed2187c4d98753174a1fec3138501138a16fc1fb87f30be210141fc857904462002155c34709e5039e3228ad9099e02ee2d8862080c70bec18a833f051a1f9a015c0790ffa18ec5908bd905ce1f9405d8451179e11943f982ab00560b6403140bb80f21ff45908bd9017612dc3f180e7152e13cc31d81eb05b21fa45a988010f4616dc56c40e780f21ff45908bd9017612dc3f18317095e12d425680e70ffe0d943f982c317b218ec16c889086cb157c14d82170ffa18ec3d087ef080600040c4881b068a0fd426f86fd168a2ac402e822c81772c8403c87fd0c760df45e784650fe60b9c15584f280c71f943fe863b0fd22d4c39c880080571ffc17387e50ffa18ec3d087ef0b020d641b2802b05f60c5c18a872b0fc61f9c09286f90df6169c4d984ab0daa2642015c2e70fca1ff431d82d90fd22d4c400857f07160ea41d180bb0056018a2c0c2e70fca1ffc2af8581062a1cac3f386fb0b4e26e22c0c2e70fca0b643f48b53100215fc1c5858085571f9416c87e905562d4c400437d964201e45988a03164201e427980790ffa0afc1be472d8c3e283a1bec0cf0bb618ec16c87e916a620042b98aab0702148c1ac803708420df4396876f0e622fdc3fd4a0380f229ec279499186d20a82448c2170fd22d4c400857f11220e041c587fb17ee26445014a7b964201e453d8b3185ce1f9253dcb2100f21ff431d821701ce0bec18b831503821f8c3f381250002067c3b4861d14f61fec00187f281cf0b0c14d82170bb618ec0fa87e705b21fa45a988010ae62aac1c08c59067e1be437f873101ce2fdc3f982ab0ff52c8603c89f68e570bec18a8bcd067d19f623484210a0204a405683c7072e102c030867d0e552b2e58d8be1023d0a863138acb0c5106d60da82a0959f12d41fe8500842318ec1a2873509be0842565c4df1689283e3d18800911725cc4d982c90c4e1734105484d89ae18a219dc63b09ae0cec314407985d20b9459088c1127e254c16b888b109a2b2c56780791056067c3208b310f1625945074b3181de190438d88fb09262fc452a4acf918201e4567882a80f303bc2668079085d2b2e5908aca94bf124c52f4b238f0226cc00b4b2185ca04b258ec17b09d528662be8a1895df2214443887f0c4a21da557c55d0b4e100c598408d811a189a0d3c4df175902361a2850104d20232057c1a7068a02bc2804a7b852a241c4e1834294a72ec462449ff949e2232315c3ed07d618aa0c9c19f06060d02096c9ff032603bc0968ad1085d27fe174819318710ef63ce86b507791166218836f071e2c8a1dec459077926e63ac851691a30f6c2de419385d2064a3b4c63b14a50ffe3b485d307761dc41ff868c8327064c09689b90bfa2344077842f0992089a4dcc0ef0fee10ba468c0ef13b610c239ec4cd13691a0e31d868313751cd65a286268e1b1194483470b8536171c46883448db719144e644f5818e) (ReplayFast.packedGroup 6 0x34e18b87a5102620644058125063a0bec0d284690c760d0437c870112e6197c4d987530d7a189c52482d9101a293c5cd80fb05ea0bdc13781cf0476050435586ad0d5e1984344870701b20442056c0050056029618b8387062a28545ec8067896e035c0d284690c76029200ec0950176006a002c067005600745ec81a508d218ec00280d7096e02960c980238222020a002c12505b2069431d846905fa0d04380875314921bf43508a430df226cc31386bd0c56197c4b9800500e6293c5cd82f505ee09bc11d802301f6050435686af0d12044406580a50e0d008e0d2863b05fa0d0437c865f000a01cc17a89731736073c4d982f708d21c043a98a490dfa1a8452186bd01b2034c0a0841f0d56008c33080a585ce20d2039c88711ba0fe2002c1a50c7611a417e83410e021d4c52486fd0d42290c37c89b30c4e1af4315865f03022b3c0398005019612a4173882e800b2d14344800513e101ce23481a505fa0d043808753159e0a5437e86a114861bec36a80d9083e01d428080730bba094a041c7010ea60694234863b04ba029201ec62b0d6d008e0d2863b08d20a341a287010ea61bf455886a1007a180c0118059166a089420280f90202081412788cf11862c1446d402388d209dc0d280d90c760a341a286f90dfa1c044b989b315621d4c315820114921adc1d883b911be0d1c3008afa803b2f64033802b08d218ec03c8023095a12dc00e81250152020c06780cb05ce02b2065c1a502360a64057c6a117d902a60d284690c760a7c1a286f90dfa26cc3508a3f002e18a4269841f0252048c08d805b01f20b9c41c88470212210200ec0790056019c01184af096a12dc25684690152049400380af05ce069431d80790002070407180f101661be437e89b30d42290c00e80bd038a026c46382b10c8a289a059c079038202b40d2863b068a0a0c16c808d007a00743cf86750dce04a410e8b9a803b02cc588862110f6191400e40b38c76189c2df862910aa21a442882230c8a219c4e2857907ad02be03c802b00ce008c25684b7096a12bc0548125000e18ec041c2d905ce02340418000800f0694234863b015e001c0d2863b068a2bf4141829b05b20b9c31d80010f5220bc404882d106a20ec0ad869b01fa03ec07180f105421a243a3879f0d5a079c369814104b102be0d284690c760b6417380af000f1be437e865f13661a8431586bd0c4e060452187350b86001400340af834a11a431d834515fa0a6c3d4882f105a20d441d8b5b0d3603f407d8a310542210407c89d50d1219b43cf86ad0cea1b4c0a0812905f208f4330801f00aa1d1c41c80cd090a215a054c02b00ce107c011408396b607041618b1d02d21884322860910d224c42228a3103e611241ab80cb0165008e0d284690c76008c041811101520f1405741118dfa1c043508753082a04a2041c63b08d2069403a80830c06033c06b82d905ce02b402c8299068a1bf43808ab10ea6101404681a7049d02b6404882d109219142d98be70c4101d614f840915520d12011c1a508d2008c01e82d90f5d008e092863b034a0f2c472834508d22e9426f84d707d6098c03a874b0eae1d344b989b30cea1cbc3138129084209a401183510cda19ec16c8061036a27ec046c16907f101861a8802305362d141ad806080eb0b9c23481a50c76098c09283cb068a2e9426f83eb05b2023403a882f036a09a41328627132e2e6a03ac63b034a0f2c472834508d22e9426d84df09ae0fac26982890d121ab40b483f90d3603e407d8141015a0a2c03a40ad868e044429089310c16112203ac4690c7606945d280ad00e90a2e02981290d3a25cc32f89b31351023631d81a5068a11a45d283eb053620bc046869b0f3e1e5c07d86750e5e0a2c09480230841098e092863b034a0f2c472834508d22e9426f84d707d6033c06c80d305b20b9c131874b12e6197c4d9862704d2102c344829b0d5a20bc45581411736073c17c426388d2069431d80cf05b2034c06c812507960d1414188e5174a137c1f5828b058605a408883f9094a06d4404882d064a098c5f544a581a6036406784690c7606945d284df09ae0fac14486890d5a05040d3807589be0fac31d89fb0dbe1b84375879900ea088c1e18601044d0a2e31d8501068a2e9426f84d707d60a2c14d8acf0bbe178434688ab106a02343918797047a167a1e5c469174a137c1f586f90dfa1c044b9865f13661a843a98a43014a033c06b80d901a60f2c173840b85b2069c0b483f913f6202442483250c8a2f821fcc80d110e1f6432286208797189c5d284df09ae0fac2e58acf0b860a84003c00707210f1659c812882230d1c0fa8868814b11a42808a490df21bec37e89b30e5e1a84052403d807e00f4020811084ef069412ec63b09be2e92127c22d044a08140fe8ba10eca18042b740a588d2290c315812908420f1c1a880a4840308041128119059d069e42a8c53015b180446b406797b2019a052c397054209e2033c0670bfe20a425b802b01ae24540d284690c7602944a780ad0f3e1e5c3ce89650cea1cbc3a9834515fa04a421081a7015e1c3414d8836815b17fc052894f00ce20a425b802b01ae1f7447181a508d218ec12786fd0e021a843a981291492069c2808acf0c4e02b45a2424f849e20a2052c0670bfe20a425b802b01ae1f7448a81a508d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1482059c0b313cd041e002864708360b64083810905d2042a088c6f91366189c2e186fb0ad6018433285a912bd042e40187e907422002084c59b093d041e17484f2805b104c24b858f07460eac099802d15d22d8205bc4970b5a02da078c997149d039e0c789a281a71e8c37a853a81970bd40e7820a8167300c55540ad80be08aa052c987137e281a04ac31f157d020e0d0805b159901d631c831d05fe2f6a033c10b1849018e1f883d080c3091c37c86ff0cbe26cc3498bbd0c5217a409f816d080e0fec5a2402783e6079c3bf40218c9616ac2098585139100760f88c56800b001c002884305ce0742002c00703a2001c19c80790ffa0074002831510c60a3417d8317024a208443a833d0df21bf44b986a116be23c416c8881149e30244f280f9049e24aa002c00703a2001c002802103be24dc01386390a35009e00380050042077c49b81d905b2220428d8b5312721e8c2db8a78804725cc4d982148043001c19c841b000a076400e80790ffa085c43180210c5e18e449d8c150b66208443a82250c42049426882ff07c20cf412f86f9046a2dea010c00503b20b0c067800710c60ce420d82d91102007403c87fd042e04940118147182a2cdc49d8bfb16a624e404a834903120d1437c86fd12e61a84527898f151a03e4010892a8047085c20d882110ea089417f8a9d18122e5437c86fd125624e44b986a1149e2d7c07c8021960a23c200ecc05000f2f64003801d00c2008452c80048043001c00e85ff014a018c0678339000a2f64003801d004e18ec0d2837d08d2238c48a884b105207340e482d51112019c43580750df21bf401189b30d4212bc25a8123025203ec010865d0cc21ae438f86270b9e222a011c469034a18ec0114075834a18ec4be824b0689019e0be81ff0cad018e00e81090249009e00e800717b2009c030c315062e17fc4358067070d009e19c841b000a2f64003801d00f218ec0d2837d08d2076416180cf0196009c25684af096a0d240e0815b00c21be437e89b30d422efc2ff88e307920a844a7406183b218ec4be898b0506092c14d85ff10d62c7c4a740278c7611a406581a506fa041c12e8083025225f44c5869d0d3e1a84125829b13661cbc3a7862b0676108428084fb0bfe0d441e3827910d6253c111835f12962ecc4a2401d867201e44fb800785ce018c0138007062e04940848808800f00140ec82c3004e0b9c03181250212202431d82d9105e044441d88350f5206945ec8005067201e420d80cf01c603c43a3801d0952018417e8006803b202442486450039018631d8469034a01d40418afd0ce619e41a28ba509ae02b43a587570e9a26cc33a872f0c4e04a40308420815b069431d846900ea020c57e870d159e08443cf867505d604a2013c06301a600140ec82c300c604940848469034a0b641738bd9000a18ec19c80790836033c0568027095a12d41a481c101c603c405986f90dfa25cc3508b9b043204a2059c63b01960ce44c58721053602ca056c63b08d2032c3d7887300e60a6c4c586f9010626cc25784b50541009e23481a5020e009c09483510eea1a7a013c63b08d2032c0d28107010604a44c5869d0d3e25cc4d9872f015a009c210406385b20b9c5ec800503b218ec19c807908361f943f480e700c60c5418b86f90fce07044b981df0692299c39687fe81cf0ce403c82d90fd20b9c3f28bd9000a076410087e30586049431d80e710060a6c20d8a9704360d140c480950691086e31d836116a620043fa87ef0f421be437e897313661c4c5278b9b119a1af4313862901f207ec10d82190ff616fc2e184d7160a150c1ff87f3070211941ce4201867201e416c87e905ce1f943fa87ef0f422f6431d819f096e049417f89bb0ed21be438087fb12e6197c4d984ab0ea6293c53b8a6705ea1af431380f91002167458283ff0eba1fca054c9e309fd001e25680a9095e12d40034141839a20a2083c4690c76032c11080831315001619c841b000900fe01f810682230c9c4cb86bc815b18ec14c803c8057017c2b6822c800b01e40158005015a05045ec82e70221047627287170d7d044642180d7032e0b64440811110c60c0c146833d0dfa1a8454688f1023a18bc31c893b138a2f3c5ba892a823b065c06b86fd0d422a3437c897311a6241408e8adf01aa1ada088c84301ae065c0a38315044a044431c893b0a3624dc44e82ff04022d9c163422585062fec32285b30c4213440d3caf507c20f5413d81d282230d1437e86a1151a23c408e81b50222040449d8bd5138a24aa08ecbcf08ae04720a0c0ad17b20b9c0028821062e02b40158079034e0b640a086390a36243a100c451067a2b0c37e892b0d422ac4242823d00be23c20a0c88110860a340a08bcf08da115c08e87210249047647886f90dfa2ac410080f9023a0894102824f960a24e2100c9b312e6306449c8b4d084505064408843051a208418b820103120502100c3450dfa1a84558823d00b2014c100423d824e08b411280f9020208144958939160a23c41d685650a3624da100c6f912e6234c48289fb024906d65f78344834f210c4108863182a24ec31c82d911022fec0888189104205066098000822318e45a98939068a1bf455883ad11e2121c48740ad83a200160158005015a034e09280d3021312dc06b831d034a11a431d80231539) (q (ReplayFast.packedGroup 6 0x494294831510d60c5c41482fb122a238c3ee828d14ce279436f86e30dd619c417a82f7046e08e409e818d0cc207743328a6111f200844a240c792e6197c4d98b9b05ea189c137859d018e174c360877081972afc5314077805a286a00bc20f05a100262ff85db019600b403b884b1112005c06e88290c7200243cf896512aa039c2dd83b281cf07b418b82c301e2073413a887a80130024065802d00ee212c4448005002e03744148317024a14a418f86390302189c2df80e710d60fcc30780f183da0c5c16181cd01e22f7a073c125063e24543ee86390bb6092417e895509521be407389730cbe1aec06340dd802e14a406d8437019600b4444800509de0c7c00480770c72049454e82ff0df225cc32f89b3064e0bdc0c08629027e0474063401780ee032c01680dd105222244a5831f0012212c48a88e30c72176c20d8125002e1e7c4b286e7034225545278b9b03da2d7410382091526007c3bf8c4903da16e429080f1846621ea06ec0cb005a252c444831f001218e409280170f262a7206dc0cb005a22240048077109618e42ed841b1266040406d8125149e25cc37c895503de312206dc0cb005a22240048933020203c44a540cb805a01dc16a884a80ff13dc4a5407780ee002410b8115067200b417940778bfe2f64002802d00120a6c08a863908361f7c03b807f019620a418b84c7069206240d4834504261be437e89b30d422ac431385bf01b623e4546840d0759036e1c58542819700b45ec807700fe049400280090c722a740b686f911f226cc1c5848115ee18a203fc12511c61f7c3ee800500120a6c08a8639083624cc03f8829098e0d240c481a9068a084c37c89b30c4e16fc50d8543040214ea03fc00908ae0a6c31c8197153a0bfc06b81b50df21bec37e80ff13661acc39786a10c52189c0ca84e104f62d1421083cd02b101de5ec8005005a002414d81150c72106c4a58125002e1bcc3cf82ff12ca20a41a284c703120d22004c0090bfe01fa004c5ff01960ce413b833300122f6401680050c72049440287df105206cc26380db0df225cc32f89b31736189c0fd85bf062e03a40b3816102720bdc17c82fd046a21ac0d78a3100ee2d740a182550502028206dc6390bb6255458180e916d1032e13b802d026101de06e8076801317fc00440c781962e6a004c00900ff00b413c4009824a0bfc01682771112245447187dd17b218e414d823d067e1be437d86ff12e6197c4d986d51736293c17a82f70c4e07f40ab80c70b3a04fc03f80db029a05244b3866700121c8c3688401047e1a2c2d4821906d101fe0168277111204945ec863905fe0a6c19f86f91366189c32f82f7027e04e417a859d046a25cc52780c7173608f41d0880506720ccc0028601028e2514088886b062a07d42dc852504be096c05a807e82231be44d986270b7e18a4269815701f207f40fd86fb0e5e085c48a88e30fbe1f742ed824902220acc1608281087221740c380a10146259c271827b06ce1082053c9b3014d05ae4b9816b059509ee25984bb0e6909e642582e5100907be2bb81ee84ef0b5c01689f684bb18ec12e426988be1c42132c45317ed098e32688ea84bb11745d3425987da0ffa127cbd9127d092e10b8b70847b0cbc1b042258c7e245a031c64b00c505f618c817c84470c743b442218a9a257210dc2ff18110856320871a84231304568420b87262fe2019c3dd006508062ba838c8343068414f834480ef059c03b877e81e304940788016805b0b9c0164107968a03f4165402d800a106c083802d05d202dc099402d820e00b4002841b1092191c17487e5024a0c741008497157a000c16c8847108220bc5ab80168403191c092884903fe02cc42386f3052a20b418a820a82b713dc4d7834c820f2824016c0050c8e041c54880050c8e041c24b8abd005a045405b8547024a0c740ad82fb05fe0bf40e884c70c4216840b48639053609fc433818f066a22c400c876682b700143238497157a18044a08c33128500b60028647020e2a440028107092e106c0ad80b70b5a00b20adc005020e125c32382e90c1a15fc16c810a820f041c002815b038f191c20d81ff026602cc0e388f50b0e23da099c647026507fe32382fb0416049459282fd098e18842db80b0838f106c32380b30402049410581c703fe131c31085b7161e0064008801b05361bcc3b3420b8b7207d40c7837884030c5c18a8125038e07fe4138c331049071e18e819716be05b435086390dfa2934434415b820e0014323815b0402049418e81c705f607fa0e3c647024a082c0e38817098e18842d88210838f191c10a8125038e274a10ac859031e084600c80111235071e0cb828d13ca30240e3420b862e0c5440b8859032e0a3419e86f912e60b6443b8c0914ce071e47781c711e9080600285db0c8e049410082ff05fa0bec0e884c702d21882100c647024a0c742ed8601040200a43a8822684030c5c18a882310ca065c5af828d14e507fe17f82fd102e2164263818f066a188445880190e49056e083815b000a191c300894303fe0bec09282fd10ca063c11341ff853618e418f8005132a1be44b989b3024a293c31480f90202134c56a892c83a30bec5928a5b031f1314542416d96be29c4472415b8c020b64441410785d2041c0028647083613cc099c5830b560fbc16c849f1482) (ReplayFast.packedGroup 6 0x295c5a24075804a2f6401081250906191c16c802d0106249431c807481070dfc5e084c108560af44e54075805a191c5fa805310fa248449287c7119601cc17d82fd04ee217a039c23d0536017c4ca86f90dfa1bfc07889730cbe2ac43498a4f05ea0bdc0f081cb02fe13d2029c8ed001223da012cbd9004200940928053108200b441f8075068e0bec04a807280eb014c016883f00ea212431c88411072118442181a5015101d62468b6280a701d40a480830b0619142d5834705b20bec18a8317026618ec4be808d0df2017c02c805312e62fcc47489fb10ed04ce495882110c62204146821a811b21d41a08b990df21bf4380865f13661a843a986270f2204a42df81010be20bdc495881f07ee053c280408380ea04cc0a3808d010623ba0a3c237126224ec5ad87cc811b01d411b838d05b22aac0d7808c826708dc0a4821904b901d603a8133012b123404a4075838e0e340a382d9031e2aac03a887711ea0e8447b407580be074415086390536065c03a867f04f5051e1c68255155607fc61989228153210442184db10720e344248baf09fe15cc29c874b136630ba046caef110100965ec8021004a0492039c84317522332012c23f004a20e4477808311ee01cc478863b16b6274a039c645098201cc51489dc810718e414d807311e2229c466407385b2063c43b821b102d009611f80830292009432280731082210c0d2863b09b623345d2879f095a2594514882d05fa0d02039c64500be01cc43a808d0c7624dc41082ff04de218c1088a2880e719142ed8147099a0c5c31082d90b6201cc53c8143153d023602f814910ea0b64046815905fe088c5cc810111010236322881f05fe0acc51484c9153d00960418149046e009442088491086136c46681a5015100960418237029208fc02f8bf5004a051c18b82d902a607640468aa5045a0694361892b0cee2202046c237051a0a6c5fd808d16b624c20a9c0f3147102be304842e804b017c11b887505822a941a280af0df21bf438089b30d422ac43a9862b02520b64115802502ae07443c88b2d0202101c343892b103e054c28042c185362fec4988223104d020e11f864705b21234260818f010618e40e8811114520b042178325057a02ea160c05f0542065c17f82b3058202e4561828d10cd0b06441826f109d0ace496826f10c107464248931110e209c02f84610202065c56b8a4e810708fc0c782d9053e017c04181110542065c47281d10df2118433f897314ce21fa150c81f101a02e441241d18c8e0a841a08a9d03a10a86260848d0dfa1a845c38128853f2104404882f11ca040437c829992e6293a0c7c48d139d020e5fa805f05b2191c0418461103e24c40cb829b154a1e9c18a818f153d020e02f80831262221c4138101032e0bfc5cc408397ea017c323829b094e09ec0cb881f1046204c0e8880d0202020a13dc4c1091a191c1a286f90dfa26cc35086290252134c067850b0a0e10d41e980bf082d08fe08a825d047e0524250827b051718ec140c02d123d09ee10c8b09005a247448f892309b60ef4466421984aa00b441f891d0432247a12ec02d11d908fe32384ef047e18e412a802d107e248402f827910be0bf41378197103a242c18b825c84f3191c18a8277831e1ac2137c28d11b21b7212ac02d124908fe323823f005a20fc48e805f08c2095418b84c704bb2ccc3104255903a065c17f8b99020224d211fc64709de0454016883f124224744928bf5053608fc40e890b062e0d2431081890d620d142dd80f110bd08fe14d821b126908de31d86391275086626d81a5103506be0a48baf035e0e840d28c311035084e1c78b8e841f00844be8341127a065c414820988f2273a100c189032e20a418984c301e607340b3418783be061a0e6c033086506d607a80e50f1906ce18e88811086218c01186f914c505260a488f10292117447741af91e224ac44080b9127106a62a885531071034e14d857300be15ac5c8822b03b207ec06941a188e6017c3508713178e27441cd418d936625cc1d240af815e049a041c565067e020c37c86fd12e62ac40f086b6830f0a344b54161907a2be20adc29b16962a844c54159901a205c410805f0285055e46788730286234a088c48d0221053623e800c829311cc230892a82870c7c080825c826300e41aa411d93b61492088c6511535042e24d807881cf18e40ad40958ca22732010c33900420254493880501de0b9407389c700f103fe2af81df0b4e0e0c4bd8516812b0ba43fc82e902221ff431d82d90fd20c7c17387e501fe200c085811d16120254400410b86ca1f8c4dd87ea81ff0ba407f81110ffa042c51b842e82170ba416c82e70fca176c085829b0fd20c7c305847d09221fec3f9838d09b6238455140ff85d204443fe82e70fca0b6407982bd0fc604c44018645028628dc07f4143884a2f142d88ad88263067c31d87e9063e0a6c1a286f912e626cc08e863b063e1fac1118a4f0c522b6c3fd406b8b7e07ec035411d8df211f457387fa82230ba42468647098219bc07fc62115b20f6c21540f18b4e077c37d86fd0dfe1d6455886930a2e08b41cb85e881cf123c09640dd81ea03943c240778aaa152447940438086010429a402197b20024002802d129e018c010894b057617cc03b4021805a201400289ed05ae2224004894f00c6))) (q (q (ReplayFast.packedGroup 6 0x10dc47c891511c6212c0318027024a0c740338a9d05fe1bf403a86a110d62d1c5df406788360252013c0630836003447c80211096017c0308053127a18ec0d28115067225142b2807f10d6049418e8083105208bc079817d08660b0c307803303b2009c1798167154a019c0e282831565020e010800d00a6018449e81a50c76212c47c805f0aca01fc4358125063a11cc17f88e517321be437e80f90cbe1a845df80cf058626dc013407f98b2061a030c021001a23e4029893d0c76001c21b891511c60bec4528315062e0494435882900c2064c37c8973136601d442582d511122e6c52786290c4e07ec07c84d30b7e26ac60e40758c76064c37c865f00fe1bf435089730e0211cc0d2805f051a2efc06a819d159a03444fd807480ff04ec5de4075919200fa031c00d00a600144934061801a0c5c414831510d6049445282fb004223e4029893d08e618ec0d289150fba238c4a2819300ea1be437e86ff0e02212c38986930ea62ee455782d5111200964d9863b0c4e18a44b98473018e2e6c527854b064214bc2e6820701f60092029c007001a014c031894f0012249c260847916760084006805300c6253c0048927000e11e44e78829098210ac3ef81610c722f0401983db024a0c7454e86f9136613dc4a5806110d6079c12f826103aa09d429d82330b2d0186006800700a6018c4a78009124e11e44e78829024a0c7431c8021153a1be447c89450aba0a54078806080a7001c00688f900420bec4528315062e21ac414819700fe18e44a780531762212c146833d0dfa1a845af80da80a701fc317800700a611e4041407580be01d203fc00d000e01fc06d807f001a0c5c414812511f20084004816d129e2ec442540db924e130423c8b3a80ff003418b8829024a22940038021022a0ce44a28a9d0df226cc02984c108f22f0421583d306b20f6c03f894f0c962db45128507017a134c61785f680ff003418b8829024a22940108a9d0df20c54435800701fe018642582d5031a2222003c12500c20034499807f127a001c1118927012b20a411780f3136901fe030800d00fe018c4a780db124e130404a886b0b7207d4161852501a7109c59d4095801a01fc031894f01b6249c31c8125063a24cc47c802105fa0a5419f86f90dfa2ac4069882901e6039c33b809481cf212c5cb82c281a7003403f8063129e0a5409282fd0c7224cc01080d30436212c04ac2d5111101fe092831d00c2003447c80211266118417d8315062e21ac414819700fe18e44a78bb11096017c146833d0dfa1a8404a407f8042003418b8829032e0bec092831d00c20e3449983410df226cc069884b0cee2ec4444894f17d201fa069c125063a0034010819706821bf4350806111f224cc230805f012b2d7c0948927019e13044da4061812a00344998061127a18ec01082d51112031618f8b5880c3025400688f9004224cc23089150fba238c092831d00a61304030864b00c628a417d831710d620a40cb82d511120404561898f050e0a4c37086e50dda1a9417a82f7024e048c11c813b018a2de2030c053024a0c7404a800d126600844a7863900c20b54444898f12e61be454e8955105207b44c04061801a0c7447c89450aba18e43ee88e300420bec18a831710d620a414a85a7032e01841a140958042003404a893d022a128c029841b126604941118829045e02ce079842e81530a340ef8aa4812b003402988f90042212c4a284c1024a0c7404a864b00c60bec02f8a29062e21ac414819704dd0256092831d001a014c4a288f910961594010805f071a24cc4a785970c720a6c073894b012a1c841a2820110d5025637c86fd13662ac4313853d0455014e0068c48804b198c1b18398801b0b9c012800d00a600b441f847d0db6025411b8bd9004228d416c8809024a20bc54e818d0df1014e012800d00a611f436d802117b228d404a8237024a0b645c7838f0ae627e40d98b2512fa1be437e86ff00462ac4349887701a6221a04ac47d16c5014e010800d004a2f6404a80530b560d1c16c8315057604943d1802d123e21f442f89230c76032a029c021004a003404a8bd9046e014c0168925123e0a6c2b5840302b606941fa83810b8e2aac49140958c8e0fbc05981c7011b0b64020c923124a0e8443e400d808200845ec8025011a210c31d8115005a20fc23e8125012a2c241c782d90019025623e8a3510120bfc41c884308e60694424820b08062a7422586fd0e02134c3898753088a241c1c084ad162e0e62046c4830c8e020c039c02d107d01060398041004a023423e8b0904250236039804117b20084092828b04ba017c322802d124223f4465891f034a11cc03a885f145212b435884cf103a26ec37c86fd0e0225cc350875301aa10144fd893480eb0bf41374073804a2ddc2a2804109062c24322802101060b64016827911da248c43e885f00be04941468aa6808300840128bd900ea049411b8bf5011a11f451a804111e2205c4dd86f905b2063443b404188fa28d443a823700be010449d882708e60bfc4dd8b990dfa03e44cd81a0808311f451a804102b60e045c740418536017c43a83450dfa2ac41158041126e234c41082ff00e60b64440408d846e2fd4029825500be002414d89210f8e232c48f898b034a11cc20181050dfe2a9440d83f506ba145434984df09ae) (ReplayFast.packedGroup 6 0x27fa06bc4430719032e45e887117a6163c0ab84850922125c45a88b3116e032c39d8675024205fa042c2e90fda0b64438815701ae1cbc05688bb08a22f4c460805f117a22bc454888d02fe12dc53281990cd6036434e86a3117225cc5d989fb10a60a3c034808481af055c5e987330d3e0b6406588b5090a22b4532817e819705b443840ad82ae0b6443882e90fda05f445680b9116a120c45b810501ae21c417487ed115a22cc02f8559040a032c45788a90dbe1a7c3628a6714ca02b411482671022076413e885306260b0a06bc15717a60b6443882e90fda05f445680b9116a120c45b81051166114445e872f02fe12dc06b866b084222e41ac83470576053a0bfc811142e2b2a06cc0d9167905f65e98529117a047c58d840f139102b62ac80ac82b30a64446415797a61832065cbd3117a032c456858f0c1a032c4568485116a125c45b849d0fda114445e858f019e2f4c16c88710202055c45c8159087a066450b889682af032c456849102ad05b6583815989b62302065c8bd019622e415e834681970b640ac88b50c0222cc065815b85ce20ca065c2e90fda21c45e988bd017222ec54d8425057a032a0acc2e90a260e4c5e988bd02ae05360a6847d15360e3a0abc6011165053e45e88b9148e160c293414b971e22d20a4c451085d051e01087f882870c240798166826711442358b3b0ff1048606b8740820f00340338928820b125423e87ed017222d207fc32b05ea09b431340f191621882073c47d0719036e2fe88be81972c6c31040c7898210aa062c8b910a6077c41940b78636299a055c16702ea0512054c5570039028e23a8800812b29740f581f706ad020e3e7893301062012046c47b071d020e22e893c80ff267c27f4075973e11f44e68a9b071e0532039c2d5106101ae14d856917760cfa033c02113c101862c9812080a7153c2b485670ab6211c41c8845090e20b2001c003058501062fe800c807b003401089a6805b0bf444f40258026002c3c240218bfe0036006841b0002001c19c802d105208bc012802110d605f432b860f07660dac03d82ac804300040168829004a24f400680070042049417e89d7126611ec51a402d804a000449e800d000e00b43fb8454805b0034000800708f624cc1118124804b0004006800709161422006c0070002249c004894f13060004624400383da0bca000c2e7000e009401684910002018c16c8b8f0716000c421882f108e212418f8a3510121a0c0924003800e0004012802d171e0e2c248800d0006113422c82bf0c361eb2006c021004a00b400384910002018c16c8b8f071600341c082370d3200f414d898b024a1be44b989b3083a18a45168884807b250c443876312910036020893a8003001c0168491004a000401082d900ce018458482370d3201ac029800d126227d401e400d8202003201ec29b01560a6c4c586ff0d261bf455886f9136625cc380892d119e0a6c0d283390abe078401e80a300b225a452b80a9154a01942d0886103b2097c1308271056d014e010887f110e0a6c029406b8042001c016849105b2009403380610d322c2411b892b17f622040358345146a21d2035c1010df225cc5f2806b059d019e4218841105e18ec0624061800e00b40128061009e08da030c02d000e013c003802d092228d401082d9004a21d4030869900ce01cc498894902022c4c60c407385360e844c58a99125d019e43f8887110a136c38540619256093c5fd86691101010649c83a1110100b616c8025000e01840318237090a0084039802d0082247c43e8a3d063e0a6c4c586f912e626cc2d140638c8a2712030c021004a0a0431d82d9005a24743e4887c80a725dc4c54025800e009424b84c1004f20f4215836b1339009600384970c8e2af40168021022a02dc0468072801b2c4c1678143043a02aa000c007004a00042c98613024100060038025090a003417d8021024a0c74013863b05b225f437c8973136600045c7838b0c52189c269844901f2293c44285c7110e013e3228b9e80030b64013863b067200340108115062e0704012800700e6000430e89c5029601060168040804f0ce40068021022a0c5c0e08125000e009417d8843004e0484317861d057a2eac1a440278b1e15fc60b8938804b0b9c16c8007001a0bec0108315062e049434c80250c76275c4be829f10c221fc37c80cb125e15fc01140258266210a006c025000e191c3da84c10316125c17d8021022a0b9c16c818f062a00340928699004e25244248887104e21a40cb89e4804f18e401388671282211c4128b1701fd009e6198ac50de50096003849705f6008408a8125001a0c54323802d10be2af449282950de6248a006c2e7016d001e003800d0042014c49e863b00c2009c03182d511120c7c012894500ce07c409288e50df2063407b82c3084e1492012c00d004e018403182d51112085c029893d11f224543ee88e30042049403a886b03da00944c08828804b0c7c239863b034a0bfc47286f90dfa1c044b9865f13661c4c3a98a4f17360bd43148627177203ec0e7826b0b3a00941b1866309ce256c2ae8107009e0e7a03ac125001a009c03182d511120c7c003821700a624f431d88f9122a1f74471802105fa083c37c86fd0dfe26cc38986930c522abc26b8024804f00340308053127a18ec01081a5000e)) (q (ReplayFast.packedGroup 6 0x5e00b801e83d307bc00f41e79702007a0f0caab003d003e007801e83ab14a44e441d18e8a007a0e7c7b5003d072e5da801e80e301c400f41c78f46007a0e1cb09003d06ce3b7801e835f29a400f41a39442007a0d0c9e7003d0676106801e831f0e2c00f418b8baa007a0c3c573003d05b62be801e82af15dc00f41378a521652086c575003d02a62bd801e814f150c00f40998a76007a04bc53f003d023e29485d8809714a41c740498ae2007a012c3c1002a004c0058049004a13140864049804a18bc3f086310c6a1f6c3dc830b0c4216c41e0404780be1c72022c0fd032229d2012c099012e023c02280470bfe27cc024804b0c0a114401280ef014e04dc26684c105c2070a025c08f0132025c2ff89f30bfa1f4c0258045002615140ab836f074e0ea424580a90fb610642b4801d0a4102a62a285ab176a149c054801e82af17f43e987c115c6159c2aa87db14321f5a012c015004a023c04c80970bfe27cc2fe87d30016004c3f8881508ee255c3e040a788a2023c04c80970bfe27cc2fe87d301de019451d87cb08be1f02024c5fd0fa61a143c089b302ae1ee40c387d7014e189c2df8048814f029c04c8097011e05b20c3c973011e026404b80a705be1eac533816d86522b720abc1570f01012602580490a85055e4d980a7063e189c2df804b0092055c2a187d682af26cc05389730bfa1f4c0098a6709ee1eac00e8b830fb5029e05387b10132025c0248047066e0b420a1c00d0e9104363c686330e91034e00a800b00261d22053c2d30f61023619c807880cb11fc217401f80ca22ec0b688a1003e24e4046894d00ca043445d408d80ca22ec2fe8941171626f44008157011a18145b1848b15ca2bb45d88948811b1e2c4b2878112e6019445d808d110a0c6c4c78a9d125e0824412401f80ca22ec320808d110a228418d890d11b61f5405382ff137617fc37c892312e6197c16582c901f207ec2fe82f505ee250411a81cf027204f409f8a0101a61e3c18a88670476075c3b3801f12be0f0c4c240d39402034c16180f503ae1d9a069c2bf019a1e3a053c065117613bc0538923000a2782053c82500ca22ec266818b033901960c380650c9a2522032c18705c20b8c4a580d31272023444282df108e0194317880108ea15a43028781129a029c3c487530f161b3433a89b30cbe25cc48688db0faa22841938329149e2e6c4ec862701f607f426b85990bba063c28084ad079e092c4af865b0836035439f84bc80cb023444282df108e0b8c4a581870c5e0b8440080d3127211d42b486050f02253405387890ea61e2c36689b30cbe25cc48688db0faa019445083270652276431384d70b86063c12c850080cb12b4046888505be211c171894b030e18bc170880101a624e423a85690c0a1e044a680a70f0e1a4c3c487530f161b3436b89b312e60ce448688db0faa0684032819912b612c4450832713b213c43744065811a221416f884705c6252c0c3862f05c22004069893908ea15a43028781129a029c4d9865f12e61e241a5890d0faa2094450824b064e0ca45278b9b13b2050c31380fb03fa135c03285c312d20e420d0c29103b6282c2f485e508120ff427c85c313f62bcc34086cf0de21c141208bb9060a09420c7cb9b03fa293c07d83290332068c4fd83910522282a053c32f014d061e18582e3129626140c38621099230fa0c3c5b7183d034e069894105c630da069c64f0616034c31085b71309034e2628984814718bc155408d85a622ec0d080671246028c072818705aa211c16c894b129a18d404689390982314c2178867091623d457280d314d5061e16c8c348147253445d80a3021b008449140a385aa22ec16c894b030e03bc400818b104a253431a818f183e028c37e89ad021a055c302410d8a8a04320c3c18703430b5c400418f8f1e307a069c78b12ca034a0c3c2d9129622ec4a68635011a24e41bf892f08c6063c3c58965014620940c382d510ce034c423418f85b2252c45d86350c0a17f42a2894105aa1e3c086c9fd15c9028e16c894b0c6a063a046c8bb129a13bc0028923014603940d08825011a24bc11188a0811b04340468b7e834322ec27782d912962534002892301460394266819d936a307a069ca631141028e16c894b129a22ec27780a305aa00144918079100206940698c1e831f239445040d3908e0b644a5878f01a60b0c62982fb062e219c1128825051a252455b85ab0a8a281457240d38f1e03d40c58767104a063c43381e90852034a0c7c84706060a341128ab71292301c57241878626061c161418b81e6019c491418783e6079c3b3417f8f021812051c93900f2028a0bec0eb0e8505b6006894c82af11d42318477127224bc4ab88f4829f021445f414d8fee0f4209dc2f705ea04ec09e8b4e82972bac3b0412b825603245b9412186e20dac4cc41118782006c008801906aa10aa084c62108661ef4008837a820b1724101853681970a7411540ad96c602b205cc329031902b645b8085118202b44f38a8f11760e3c4568625029502b63088b3a810b2f4c45e82e710660ba416c87ed10e2032c456805f010a02b4459814d116a118405c88c11176044445b888d0202293c37286a502fe066409340ad964e021616c82e710660ba43f680cb115a22f42c180ad117629bc4598109010a22da06cc73b0dce) (ReplayFast.packedGroup 6 0x8441438a35085e239c07787f5014a0a6c41d82d510f2047418f879f12ca2a7444a4075800e01d4488891905c6245431880f107d6039c196407580c6094418580ba80cb09bc310406380c6019416f88ae80cb08a4320806300ca1e243a9821b05ca1fd2032c07500ca001c04183b7076a0ebc0458089010e18142ff85fd0aaa23f457d844d11d101d62ff88fd099208fa032c06301060edc1da83af0116022404383eb07ce119c23a88fd0fea203c07782dd11ce019443c819f095a225427e89c302bd018e03a82131076018c11280e7800e1e6c34880e680eb20ec0318007122a01d448883ed07d20f9c17182d9115e21e4321829b040a1d6c2f34075922a020c32282e305d20b64457806700ea23f2031c083000e155c2ac8553122a23a403189108107052c48a808312020b640bf845d039505fe43c8901000e05fc07387610d6a052c48a83eb07d2110408081cb85d21fd20bfc14b122a001c0bf89110aa6072a0bfc54502962454003817f121215340e5c2e7107505fe0a589150c8a0614131800d115d052e00383b7076a0ebc0458089010e17fc47e814b0a8a155c2aa854f0a9220ec474891114562bea0a5c083029622bc320890108b605fa0a5c9010106116c00383eb07d2052c078c0070a9e244400383b7076a0ebc0458089010e07a2041c90101e222bc0418915039608da0f4c5450a92098c57d41cb84a20c2c10881e90c42061411f86310b622442041c901010603c6114823701e207a20bfc1cb02fd08de2ff88fc83d3001c1f5820f11d209a411241cb87d60fa45ee4007800e24620abc63f05361b22003c007122a0034041c2e3115d001e2fe83b7010e022c1d783b501122bec003883b02ae07c4291801f07b608fa003c237076e021c04583af076a022457d88e907d20f9c00388af0106244417182e10ad624543fa86310495001e11b83b7010e022c1d783b501122bec47480070ada07a40e5891083d308dc003863503d1092e02f847714d61a3c1ce41e9814a0a6c14a883b03d2216a0e5c1cb13b6083211bc24b046d09f607780650532084211bc23704960b8c48a40bb847e09bc05d424b847e092c2fe8908828702840a1818b0bf106ee13e81bb05150a86137823e84130c0410440478ab2011a0bec1b102f904162a98104838b13bc0e2429f89de195a0e0c4ef03810a6627784ea800b143400242938a160012147c50700090a2e2888004837306e400241bd837a00120d5c1ab000906b60d68004837706ec002428788f20012140c505000909f624c800484f7104c002427989d2001213bc503000909d6208800484e312fc002426f898a0012136c655000909ae247800484cf192c002425f8ca6001212ec483000909662468004836f06dc00242558c8e0012128c64f0009093e2458004841f0014245820e849716dc03842418992006211fc01b0032004437b423d831e025a11dc68f073108e624b8004846f22bc114c00d1231052e0a580e6844b261c48c421d80ce23f210dc475034a19044e042138c662462106c02111f9047631a831f0c5503c631a891881cf0fa41f68530812b073c073860c80470ca4011408d812a03945f84005800a023445b800d127d023600282e31279020e0248262800b0014615407985c2092a002c005116e0c2c03c884314f208440468569010603c4307811d184503c600288b7061629e410886210b6e308a046c93b136202ea041c079000a22dc44e821114f224fc30185db1786020c15f82d3136a2dac219888108a20dac19486050b2e008c3c04083978601e44218005116e227449f8b5505a62202002c0791086001404188f1011a1ff43e1806700be247c10680cf01e621d409486a10dfa03c444e420d800a218c18a82c30bfa29b20dac00b086503c6431831501e606d4410820d042203c2106c2ff0c5e23944d08a0c825b0bfc354408380ce247c00288630bfa24dc53685b91421001603c88430672180c2fe8937127e18d409680050ffa247c44e82fd063a298c37e89ad0422054c478844d01061814035820d1275054e2b68a6a80f3054c16f807882a7308c10985db05be22dc3fe8067123e180c0f8821b0422113447887c30ace08944318153104221d410e4225862a16e432b8620843b0c0c55d421b83e20b7c45b8603043616342518067123e084459d421b80ce247c291837314f1086623d81a2842724ec2fe8bb1126d083e1088026841b210c2ab88c506de072a104cb190275081e1b6877c8407180c17688bd001a2542090c0ef00c9002e00581208263002c098416180160582100c00b15f107fe00582a283ef002c1aa41ef80160efa0bcc00b02f1050e00582a48143002c050413b860204ea088c311099a2ca2069c47b0889029e0058339018e1e1403c83bf014e00843b640c780160efc08a81110766004c3a480d3018d0446301814281a7002c033876d0c6a1e2c4b283bf02221e54069809c8223002c4b28067077e19643af80d391ca2e22063c6350039029e277848f0422044200ec01d0c09009614885e4803b002c2a283550bfa1d54291851f161e15a400e401586520d5c4b989b31736293c533898f03f603e4053876b089e16fc269862c8027002c3c2835508a211bc3f880c70ed9002e005801500260094069800d0eee0b8c01287de803f2a1c00f4095812a007a011c023003d)))) (q (q (ReplayFast.packedGroup 6 0x400481d90026006404282e9115a176c580856b0fda017c2368029030e078428f838106b20e6c1c487188053001c3018685000200540f58011003222b4042856b03ea2c0409281d900521eda00cc2e3000d004e00386030d0a000400988d48023001c00480150b12004428f8019026100460038009040d001e0088007117e004c61440218126023c2fb40078d0a0044044801503b2004c00686350092001c2ab81f50042226442f828d05fa298c37986f90dfa24944b98ab1021e087c11688ed10fa017c16b8146809307c4010883e800f00243428011011201c40068635002a076400981f500920c5c010881d0f8e232c44c88ed10be0c742b6828d14c61be437e865f156208b402e8057000d012600a81f5001201c40ec80130d0a02fc02480bb112d02fe006863500422264476885f124a0c740ab82fd14c601ac0a386f908a2117c48e82d7017221f205dc01503ea1a14006800900e218d4009826700422264476885f042a25b45314007800e0822058c00702750296003895e807f001c01f40a3800e2f22043c00712cd020e003897e80f3001c1784065800e2cb2023c0070cd900ee0038a92806f09d4145401d84a20192008c01d0bfe00dc00e80110a8a00540fa81eb03e200240ec80130d0a175c425886b05c2201402f82d3111200ec023822d00920a444a7403b85c22014092832907661b0c4b9865f059603e403c80cd02722ef4414803b17c501e600386cb0d4a1b0c32f86c508da1f7447180cf028206543328208806f00740088545002a07d40f881d90d0a17fc092884b10d623e40868585129e0a44014803585a62222014c329040a2d4200ec011002a07c40098685113220fc493801d11da04342c289250c622d54169887c803b00540f88013107e0b843fc81f510be22640ec86850036249402482d310fa087c4ef804680370a4400e4011861600540f581f10012004c28f813100320b841ec8b710c41002628980290d0a00542db80190022006c00986b100121ddc2ff82e30bad00563428015001a00d416f88bf023e162c5414035806a0054009803706160b8c17080f70766212c29283d90c4200ee1a580a2806f00540928685001a22fc08f883310e2021417485b70fda149429081c706da0f642a28205043e2d5445686e30c5e017c338862104560c5458040358d0a005400fc00d05a60b6445f401580261a1400a85b70a4a14841b68545003e0b0c62982fb06160c5c01a8b8305ca30a4010814710be20744928af114fd00d600f80150b6e14941ec82c30616184c62985210a8a0db41e98685002600d431a8c28806b0c5c18582fb006a0b5c01b85ff113220fc476885f1166207443e8a63051a1be45a189b3000a134c4ec4037826a17fc44c883f11da217c459881d10fa298c146831d0df22d0c0c681ab09da0a3a01ac31706160bec2ff803b107d007e2ff80150b6e14941ec82bd0c4218bc01a85210a8a0db40098685113220fc17288ed17060b7c00f87f9124a22cc5918a6a806b00542db85210a4a0f641b68013006a038c06f80c9006d00ee459881d0ff2217c31a8af1165d00de0678545057a18843178079014606240e08277050211243e286050f1619d42ff88ed15161fe201ac5ff002a16dc29283d90d0a004c1b685210a8a00dc0fb82bd0c4201e43178217155a2264459831d006a18143c589650e42217c13082830bde020c19f82ff103900d60098079116623b444c862f0d0a114457884710266117c52882d701d2247414d887d103a04b405c86f8802b004c2ff86b080271a1428989db010e00ec2a280130a4a16dc01487b30c2a006400d8011064a2cec21980a708a2047c17182e101ba0b4c07b87790c62181400a87808027276c01a8013099210cc0f580e503dd022e18586208027276c01a803b0a32076400980870d0a006400d8b89064a029c3bb81f506160b840588ad90116188410880a505c61fda052c63302a61e0400a82d313d5022e31786490c9a0ecc54a82910d9100ee4ed851f0a4618544d2401d8c621b22009c08713b6144c00e851f0a4616dc2d580290c2a00d40f58019064a2cec1ab872503a212441078553002500764ed808b0a4a00d401d80a50e4a0064264801c814b022c4ed81eb0a4900ee4ed8525006a07ac01d4035806a004426484328077083c2c48585021a276c2928545002613240f7801d81ca10ca009c685010e00645c48325152a0ecc01d834f014e171c31b877705c207d400980b1052200743c0878713661a4c19681810d7a17942f384d70911022e04386850a2616842db80290b72185400c801b00220c940588b3b0e4a0a440868589041e11ec07b86330ed6136c0184089823e006400d8011014d021e4ed808703e2148a043c9db0d0a08c429285b70032006c00880a705be1dda041c8c7028a006c5568a2302c6231c05e8243014101d613d824f031e002c1d1406384ea09c4147404b831e034a003c075115e08a40448075115e24641068075115e018c041804b123218d413c808b000e10ac13e83590fea083c474855507d20f9c53584770475012e03180871312244404580750106001c149828f017e09ec025844702ee08dc51a842f01de06fa045c075115e018c04182870439022603182a0810f2464003854f00ea22bc31f806301060edc1da83af01160224043800911fa) (q (ReplayFast.packedGroup 6 0x3861ed83df085502c607080b081ef03dc05841438492050a008c249002106be51780b0818b09240624003800602c20d6c249160106ae19a80b0834f0a14058406f80de02c20d1c2491571068654480b0832b28c4058419184ae02c20c7c2490b79063612481f880fb092403e418984920ac20c3c1d3016101ee03d80b082ff16ec058417d84b602c20afc2610161054e2d980b0827f07cc058413b854e02c2099c1ed0161032618680b08157080c4a78009015502de2ff8081027e04ec2fe80b701c202c4064813281c303bc18a8a3101c20b0a05bc557030e1814238813f027611442fe80ef016e22e45f888ac816f04fc0778557030e181422d85fd0bfe02dc4b986f902be147439e817e827f00642ab81870c0a11d40a9813f0bfa17fc0be413b8aae061c2fe85ff0c0a0b8409f87ff124211d40a9813a830f08143c0897317361a9a0c1c31b14890286050803683030024496417f924224b44078822823f047c2ab8bb70c0905f6490813b841e23ca08fc557023e1e02012c63d004903de2dd830f0c9a0aa40d3828481b30c54058409985221eea00cc01901322012069c0570fd9006617180190fd9013e0fa80b08033006402740998c06001c139408d945202c202bc041009f00243ff40198082201a009c5b10111003e10282170a8a003c2b18013009e1bbc50f894701ce09ec02b88b9003202341378226811b039c136827b0c0604ec07b80050ffe2ffc2698101160e1cec3738a4f113d015e00780130ac6013c4a380e7143e083c01e404f827e003a009c00f040a07ec00485630a8a004a00ac13d0029004e50f823d1259003e04c82e3040a02642a281fb001e02140bf800d020e004c2b2804f11f5004e0428107001a05fc02b80d3012e02542f58012801f003c102809903f6176c2af856b00ae07841c0817d001a22b40d788b502020234459845701b210fa0bec8c111f6041c046c4910119003e007817c82ff2544006808480af251c00688b8801f02640078057040a0bbc401856b0fe6042e32481ce801f015c04c810b001a003c40182ef0109003e0858057040a02640fd82c50abe15ac0be800f02fe0bbc3ff417f81a616fc17781e1070218dc3fc87f303661fec26d84530e29003e12f82ef0ffe003c0d0417d821600340b5809882170264174880680af081404c85db00ae021400688070216070a02bc2e30131003e10b80570472096400787f30aca1ffa09dc27b037502664a98125065200244a2856511f2157c4a7800d117e151410281fb0c9a0c2c0a6892702760ecc11e80970132007449983810b7e136c13289930c5904ee00489450abe0e544a7401392a6251c09d89db002504762af811c82e7077c2b282910c6e100c0b9416b85d21fb20aec32905e9047e4bc895c823b1cdc1104111861e02c2084c8b912862484411864d022102fe044818481670a1c05c401b86022ef458c80be8023006c00880b30012036e2fe88f281670204107801b010213340798009159202cc06d8a5501ce308206dc2d3188102ce08f808106d613340b540278922009a01cc13d116a2d6c446401b810213340088039003602ca01cc081099a004447c80f305b610ca00dc491115a0c4401c4011802201c446a8011862e0e4c0088039003600241c980eb099a07340be40398c9200e200dc01102ba02c406d80090035036e23984711009006e06d82df056a082c20183930212047426682d301e6006c09c8805128a0a440ef81738b4e03f61a983ac803709cc10586050f161e0462080e701fa05cc2d382c3108a076400d41738f0e1a4c3c486950806188c2f185e90b960a5c58a8b9d0731036e1c980db0213193401cc0f30071036e4a780ab8bfa250a01cc4cd00120422008c4cd01e610cc07980db130200e4266811f001200441ee89710155036e4c081f105ce036c45c416b81e610ca0aec4cd07260024079842f00b605140b382810c41021e04382cc81fb064419880fc82af06643c1414b86e203d42184147850e10ba07ec0fd02d6137c0b9405b841e00240e640558322136201dc05500b600ea0a2c4330f7a143c16141438c42234421541418ada292a09fc603000d04f623d813c816302c400485fd10c904f60c781a3088a060c14c413b830e147a058c0b105c621aa058c86d001a214a036c06d00d202c209cc2df109504c6004894481e304e445f40e184d60384078406b8c7e01aa078c13101e104e600689528267002445c40b1963202c2096c9450c62251a08ec11d0c7a18dc4a9411d929e18cc4a840a1837206ac050410f82ba06fa086c4ed000903de127827b051503c6108842c81c309ac10880e081cf164407340e98012227a073c63301ce1e0451f879f0dce0b2426d879d0d6a116c302843b0a5a0e040fd8545012d039e3198ae681bf096415740d3830e0262065c0590195014614e80510459032618d80b712ea1c8203ac075116502ee4d389270176235205fc13d027e029205dc03d12510206040807180e2249a040c9290c06003446a407580ea0202054c8b30103003449440758c0601c600389a680bb09bc3584057847209741c64049801200f2014c26f0111006613681bd035a050a00ac0a900e9004e4a981070d8d004604087bf02c9000617988330c060002004c01503e2001c301868500022d2400a81eb002207d400386030d0a) (ReplayFast.packedGroup 6 0x37c03a88ad01560b6401c88708157018412a862f1172009c0728085025e02ac0ad85a7035a1742055c0850b8e037c03a8491004e22d4173883301da023a030c8b9004e0ba407280df00ea021409780ab115a073c16c8871015a22d40308001018a06b40aa8ad314c102b616c887102d6040406f807505b221c40e782e901ca02142998000815722e40b5802701ca037c03a8085025e0b9c41980ab116a11f40b9821101220af45d540ab82d60b9c419805f004e04bc0d680e505b21b7443886c302020562051c16301ed02860b280f6813706c407b4099862203da04bc0e301ed01ee03d80f6812b132c07b4083899e03da014c4730051010e02180828007009c00140918012050a012c5690049011623a8044811f157c04c408d88ee2a2a045c04911c90226126807480fb04bc0a6400185ce0002036c0ab180100f6013803c804311dc01040498c6a003201fc26b13dd00b602480e48053017c5df8127018600fa00ec00900c500461e18088800f003c45c830b0c06004407b800700c5003e301828d005a003c00b89430c7e227c354831b0df201ac4b989b308a2018c165801d125a02cc157401d88722764072400f851a227c32080b70d520c6c37c86fd12e626b416582c9042a17fc07c800f11e62484302845b00370864496401184a2005c37789430c061f4446b818501d204b41138329078600742d0817f0522091c2e180110c0a018c22880e080230ca43c0878b0cbe1b5c036801b03ba094a003c0e5000e106c1628011002e0a345858635128601f437c86fd12e626cc4d686050c520b2c0148439125901f60088995005a0042038c0ff0145018e61d8c48807b0b84078401582ce03da003c009002a001c01e8c48802b04bc1718009002a22f42af88b8807b018c003803d129e157c098403d802a001c03188bf007a1514326814d02220c440a686170c320ecc00580b480c700f424880150a8a18345e98545007a124430680150abe192424880ad117100f6003803d17ea04bc47c8565128900f60e3803d042e15640d488f6807b071c00380150a8a018c2b5894f17a600f2031c8f9015e00f604a81d0800f180c00385690ac6250c00b80150ac622e42b688f30aae17fc49082d301ca00de44180e7005f04f4496401581ca00342b685630ad2005400488f301ca004e4a183390026005c01e800d0c6a022400584c9055a227c46682230f3e03dc4b28a6300f50056072800d0ac60604072800d0aae15a42b1856d06720024072803d11e600544a1402180422bc423a8451042200245b7402195e211d4228802101b500a60798146804309c44c6401781ca099c0458021002600a410880bf0c4209d401b8063017a005c047807101220c5c05e8621037e026c0ba802f086603341ba81f7011a068c0c481e5033a075a017c42707ca0644017807c81230a3c217817b021d023e014821104d603bc2174017806e018c072808b002600a410882670c42008400b808f026a041a00bc17903fe05dc00b408f817a019c18b8189013606fa031c03701ca022c00982670052084405f8275041e0084145800504d60a1c26980d709da006404d809100c6079c04740638c420bec03185f102da023e0c4808c80c70a0c072812f038216fc2f6809703f6018c31a869913d1018e44688b510e2060c5b240378042099c072808b002600a405f82750bf605b409781c1042217dc0c5803700321514310820f038e019c18b81b700c603da038c1770256051c089406385f60af40a387c5184e18d4597403784d60282014c0e5025e022c0e081c70051008609780070042083c072812f01160704014c5fd0079008604580e5011216c4133812f006e01c413a81d5026e00a43108317046617dc04780930136018c09082870041018e045826700c609ac0df810c806f022c072812f0bfe0702010c2750b6203940148267006e0a3c0bd81ff004206fa01ec03d1171071e0978006838715242ab8844811704bc045839503860eca02ec21100b9070e185801c8117070c133808b042217fc02e41c38bb6303a0d6c28d035a22f20e0c00d117d06f607980f683730ba4000c2d905c6000407241b7836e0c2c0dc8832836f17f40db41bb862e03da0dcc00d01c906de0048844816b103c15684330bf600bc05a807c82bf0394301800d022a057a083c211017e10bc56083d3020d057e177816a81d703ac07b40c9819203da0aec17f0039039600489470bfa039207ac1b701ed03960dc895281bb08d40ae40c781de039407a80c701b903de004882301ee17f441440f78c0620ac0068b2a81db2ff43b940bb81da0ddc52f8431158e00cc0af4067801206ec05d8067025e0c8c07b85ff076506ee06c8009011a04bc264814d02c317f4113413381a2048a097c6030bb60b8c042800d0c8a0612031c42b107a0dec13a8063048a0a2a083c12f051501360558848804f0b8c02680270102037e0048b26815302a419c8bd08153180c05440af8c9222b2027c04f02662112026c603020e009e17181bb01b206f4026860902c2037c0dd82e302d603640de804d015e20440cc860705b221c436382e905ce00040ca80cf010a18dc0138125115a2d54011869d177d06f617189030377180c00681b991fe0612057c0f3015d06ce0808b3e81bf180c0d9800d01be041a0d9c2e304aa230406c80290099))) (q (q (ReplayFast.packedGroup 6 0x24ca012c0e5001a00041718021037a106c11781b48043020400ec6010005006e00b801b01ca00340a782e3129d006e072800d003a053a00bc5fd000500564a789270c9a01f2009c0f9022e01fa008c805002223e2003c1b910950016013803d1009000600088be8007000c00280371089000e00188b900360c2c0ae8226800b008444180031172006c12880170616004c4a28025000e1884074818f060229f41f180f5000a0052012c01300360844031402180060b4c45c401b800622e40178013003600840de80628043008401b8845004a1e2c3668013128a250c00188b9061600a40ca82c30522287400d802a8053008400d8037108a00943c586cd0f0226cc32f89730026251437789430c7a000c45c830b11ae1f4417087ff00761d5406082c303b2063444f8a77064e00a403c86f1060e0394194884d00e100a602c8051005100ee00188b906160b0c00989450042006c01b8845004a1e2c3668943027e0a442ff89210057027401540218036000c2ed803b0211006e00188b90042006c01cc64d00cd00be16988828037000c45c82d31106227c3e888d7002625144a1863d004200dc029803f0ffe17fc4908845004a1e2c33a8475033203543c486950d9a1e044b980b7064e29dc00d80d1005e049c01480f902022c544968b4b007100be08c802e803717fc490819908ea023453a874111e603e400d403f80060b8445c403780060b7c45c4025802625144a1863d000622e4012803e8043000c45c801d0026251400188b90042009623a8036804300940098945128618f4010403f8dde1812010c013128a000c45c82df0042181201dc01314250096009802500c500de17087fe804b00ec3c386930f121d4c3c586cd0cea1e044bc89430026251400188b905c20b4c16f87ff1106211423a819902ae1bbc14880d503b6009407d8132804b11d431e819909f6134c479895b0a82235c3e886610cba1c24012805509aa011c4968385020a012a012c4d311ae1f4405285a5004a17142e084dd006d00ee3c586cd0cea250c00188b90616004c4a284ad096e12e4258892105c20b4c16f87ff11062114377829103b600ac4b084750332035431e88d70fa2023408d81230e82011447980f901f624b42e2811f043100ae00188b905be211417087ff002625140ec82bf005606d44794039843223ca01bc04b125900ce04a807b002900be02c80868053032c14e81fd03c5008637788448027000c17188b88023100c07e400581ea025c00286d90145000e00180e4801f158403689450aba23e2005c2870071000e016800b005e000c04e81bd029200b40068011001e036a008c1bd037602740a2809d0c4210bc02d82810029003e01681bd0376027419c80130022003c069842f086604d40424011801a012437c86fd135a181410a85fd0a8a01dc42282d50046220a007c1a5022a00b40de81bb013a00343018049067225f41a282fd050610cc0198015014205d40e28093030e1ef40a9837b053e06aa001c02f001600b4024800d0672000c50f800f01b20044302878b0f12259433a86cd0ea6066c01080370076067c4dd82b906820d1444788a305060a240a9802901a60b5c43780e7113611fc05d8a808053067c006804901aa017c5df82c3024e05440ec816f09b6050403280288077003400b8211085e09ac02b819701160ae44514021912626ec17f801700d623da008c00d005a0ce4228802101a603bc217821108e2036a007c00d143e012419c83830dfa26b42fe8605001e008416b80d2800700b4024800d0672000c01f86fd135a004400b82110ac21814020802111e6034c22f8121125900460248003007e1bf44d686f91366197c006833900221144010847108b6034c449883911de0b7405c887680230034024884d06060ce430285fd024a2ad403b862711ae0bd407f859d00220eea001c00d00920364001801702a617f4422889f009e0b5409d89bb05fe220c0be80ab0df1000e06c800d0c0600b402483390ac2000c14f810313761bf44d685fd0c0a11c44794003809a00342b080d9005a012419c80b100ae00840cb86050f16259433a808b15fa224c447807310de00ec001403f8606064c19f8017052a013201bc00d01de026402b402f863a004e01f800c8017002c16a800b001a17f400980a7001a00b444180e7125a11ec0a582e5110600b4006805708ea018418f800d00921be437e8973136626b429586048027029c016800d05aa010401b400b801a17f40058057005a004c3c58965014e00bc496847b02960186074831d0116018404e8200805f004c3c089b3014e23340744013805a083c422800b00ae0034016804908ea18142b481c3002600ba053c20f0059002e005800d05ae310201fc5fd113d002e01680a70422002c01f40a7863e029c016800d0092039c0568121027a02740c986f912e617f45338844815b308400640a7805a124c0778195029610bc12080a68157197c06e4099819e06f40cb808c810b00cc00a403b819e031c0948123039200ea007c883001e22e200ec01d010a176c607864d003a0c2c04280090c4213240b040858c9a0c2c03e401d825e007203ac09901061882030c02d00922a744be81bd05f60bf40d7403981c22dba000c00905d2000401c806104aa22e40b5802701ca05cc042403980c20954317816b01ca) (ReplayFast.packedGroup 4 0x4a005c017024a000c01380e5001a00e409c82170b2e0004088801d002a18dc011400781ca00441698003002e001c04e800f01ca000400b800b0c6e049400c8b5b000e027400180c9004e06f4037893308660d2c56480848017000c003809d034e032400e80150c92002a00cc0170032001c00180c9013603ac0af80330765001e00e8003124e02a40038088801705a403a8a948003000c005802d002e000400e892704be0174044400b81ca002c008c0170019002e00b8003004e0444128800a801f222458681a0801b0034000400b842201ba003c0830d61000e00b80e5001a00041718063000e23e4072800d0002006c2ed802b00060944108830b0c420244092800b028a11441358933019e201402f81b30069000e072800d0002000c003801b0bb6003c01581df0b4e0a4431b82e10021001e014802102be00941c98007006200bc1074031804200a4072800d02160002017c0e5003618dc001855f0522169c2e3808f0ee61dec2e8803104fe25e42698171171a010c1c0806916fa25a43fd400781ca0034000802905da001a014c0e5001a000401a8125005e039400d8063041e18dc01b880516b600a201bc0e5001a0b84000402f81ca006c006800100c6083c31b802b0522000c2d385c7023a00d2015c0e5001a04e40004029827a)) (q (ReplayFast.packedGroup 2 0x40728017003d000601080e5002e003400e80010006009c09c81111112001400a8637013d001600b8003004e222400280e5001a044400e8001002a18dc00387c91265001e0728001002e00340018111004e007400a86371112001409c8007033204f447c847300be002c34e870f0e96258c0938b4b0702) (ReplayFast.packedGroup 0 0x12))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  intro h28 h58 h90 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,Z2027,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1177,Z2254,Z3373⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,Z1508,Z2461,Z3618⟩,⟨(R u71 Z746 71),Z1765,Z2682,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R Z2139 u41 41),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4060 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1205,Z2271,Z3434⟩,⟨⟨Z564,Z4134,Z564,Z564⟩,Z1562,(R (R Z2589 u113 113) u122 122),Z3666⟩,⟨Z775,Z1858,Z2753,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1049 u5 5),(R Z2195 u59 59),Z3283⟩,⟨⟨Z387,(R Z4078 u127 127),Z387,Z387⟩,(R u90 Z1331 90),(R u126 Z2367 126),Z3506⟩,⟨⟨(R Z621 u5 5),Z4153,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1629 u28 28),(R Z2645 u123 123),Z3752⟩,⟨Z807,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2807,Z3916⟩⟩,⟨⟨⟨Z164,Z4009,Z164,Z164⟩,Z1128,Z2232,Z3322⟩,⟨⟨Z470,Z4096,Z470,Z470⟩,(R u92 (R u90 Z1432 90) 92),Z2394,Z3575⟩,⟨Z701,Z1727,Z2661,Z3791⟩,⟨Z880,(R u101 Z1940 101),Z2875,(R Z3938 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,Z2031,(R u92 Z3097 92)⟩,⟨⟨(R u7 Z315 7),Z4047,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,Z2259,Z3386⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R u90 Z1538 90),Z2483,Z3644⟩,⟨Z758,Z1791,Z2687,Z3863⟩⟩,⟨⟨⟨Z61,Z3977,Z61,Z61⟩,(R Z994 u28 28),Z2161,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z339 7),Z4065,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,(R u37 Z2291 37),Z3443⟩,⟨⟨(R Z572 u28 28),(R Z4139 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1566,Z2594,Z3690⟩,⟨Z788,Z1868,Z2769,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R (R Z2219 u105 105) u123 123),(R u126 Z3303 126)⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u126 Z2372 126),Z3512⟩,⟨⟨Z653,Z4158,Z653,Z653⟩,(R u92 Z1650 92),Z2649,Z3756⟩,⟨Z811,(R u37 Z1908 37),Z2813,Z3922⟩⟩,⟨⟨⟨Z261,Z4013,Z261,Z261⟩,(R u7 Z1139 7),Z2236,Z3328⟩,⟨⟨(R u90 Z478 90),Z4103,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u92 (R u90 Z1436 90) 92),Z2415,Z3589⟩,⟨(R u7 Z707 7),Z1735,Z2665,Z3820⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),Z2885,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,Z2051,(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨(R u71 Z320 71),(R Z4052 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,Z2263,Z3393⟩,⟨⟨Z540,Z4124,Z540,Z540⟩,(R u126 Z1542 126),Z2487,Z3653⟩,⟨Z765,Z1817,Z2691,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1011 92),(R (R Z2167 u105 105) u122 122),Z3269⟩,⟨⟨Z360,Z4069,Z360,Z360⟩,Z1229,Z2333,Z3451⟩,⟨⟨(R u92 Z588 92),Z4143,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1572,(R (R Z2615 u49 49) u59 59),Z3716⟩,⟨Z796,(R u37 Z1874 37),(R u126 Z2793 126),Z3906⟩⟩,⟨⟨⟨Z153,(R Z4001 u93 93),Z153,Z153⟩,Z1100,Z2223,Z3307⟩,⟨⟨Z441,Z4088,Z441,Z441⟩,(R (R Z1393 u89 89) u123 123),(R Z2377 u109 109),Z3524⟩,⟨⟨Z664,(R Z4164 u127 127),Z664,Z664⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3761⟩,⟨(R u65 Z840 65),Z1931,Z2824,Z3927⟩⟩,⟨⟨⟨Z267,Z4035,Z267,Z267⟩,(R u71 Z1158 71),Z2240,Z3335⟩,⟨⟨(R u90 Z483 90),Z4107,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u92 Z1440 92),Z2437,Z3599⟩,⟨(R u7 Z725 7),Z1753,Z2674,Z3825⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1997 71) 101),Z2906,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z2061,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u71 Z328 71),(R Z4056 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2267,Z3427⟩,⟨⟨Z548,(R Z4130 u127 127),Z548,Z548⟩,(R u126 Z1546 126),Z2580,Z3660⟩,⟨Z771,Z1839,(R u37 Z2703 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,Z2177,Z3273⟩,⟨⟨(R u71 Z366 71),Z4073,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1234,Z2344,Z3500⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,Z1606,(R (R Z2641 u113 113) u123 123),Z3722⟩,⟨Z802,(R u37 Z1883 37),(R u126 Z2797 126),Z3910⟩⟩,⟨⟨⟨Z158,Z4005,Z158,Z158⟩,Z1123,Z2228,Z3317⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R u92 (R u90 Z1424 90) 92),Z2386,Z3545⟩,⟨Z678,Z1712,Z2657,Z3776⟩,⟨Z864,(R u101 Z1936 101),(R (R Z2858 u117 117) u127 127),Z3931⟩⟩,⟨⟨⟨Z291,Z4039,Z291,Z291⟩,(R u71 Z1169 71),Z2250,Z3351⟩,⟨⟨Z493,Z4111,Z493,Z493⟩,(R (R Z1473 u25 25) u61 61),Z2450,Z3614⟩,⟨(R u71 Z739 71),Z1760,Z2678,Z3830⟩,⟨Z913,Z2022,Z2910,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,Z2028,Z3052⟩,⟨⟨(R u7 Z303 7),Z4044,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1182,Z2255,Z3382⟩,⟨⟨Z509,Z4117,Z509,Z509⟩,Z1514,Z2471,Z3619⟩,⟨(R u71 Z749 71),Z1773,Z2684,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3974,(R u1 Z39 1),(R u1 Z39 1)⟩,Z986,Z2154,Z3231⟩,⟨⟨Z334,(R Z4061 u93 93),Z334,Z334⟩,Z1215,Z2274,Z3436⟩,⟨⟨(R Z569 u28 28),Z4135,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1563,(R (R Z2591 u113 113) u122 122),Z3670⟩,⟨Z776,Z1865,Z2754,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1050,Z2201,Z3284⟩,⟨⟨(R u1 Z389 1),Z4079,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2368,Z3508⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,Z1630,(R (R Z2646 u113 113) u123 123),Z3753⟩,⟨Z808,Z1905,Z2808,Z3919⟩⟩,⟨⟨⟨Z188,Z4010,Z188,Z188⟩,Z1129,Z2233,Z3324⟩,⟨⟨(R u90 Z472 90),Z4097,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u92 (R u90 Z1433 90) 92),Z2401,Z3577⟩,⟨Z702,Z1728,Z2662,Z3792⟩,⟨(R Z889 u26 26),(R u101 Z1941 101),Z2880,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,Z2034,(R u92 Z3098 92)⟩,⟨⟨(R u7 Z316 7),(R Z4049 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1191,Z2260,Z3388⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,(R u126 (R u90 Z1539 90) 126),Z2484,Z3645⟩,⟨Z759,Z1799,Z2688,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3979 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z995 u28 28),(R (R Z2164 u105 105) u122 122),(R Z3235 u61 61)⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1226,(R (R Z2299 u41 41) u61 61),Z3445⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,Z1568,Z2601,Z3696⟩,⟨Z791,Z1869,(R u126 Z2790 126),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3996,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1087,(R (R Z2220 u105 105) u123 123),(R u126 Z3304 126)⟩,⟨⟨(R u65 Z424 65),Z4085,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2373,Z3514⟩,⟨⟨Z656,Z4159,Z656,Z656⟩,(R u92 Z1651 92),Z2650,Z3758⟩,⟨(R u1 Z814 1),(R u37 Z1909 37),Z2815,Z3924⟩⟩,⟨⟨⟨Z263,Z4014,Z263,Z263⟩,(R u7 Z1141 7),Z2237,Z3330⟩,⟨⟨Z479,Z4104,Z479,Z479⟩,(R u92 Z1437 92),(R (R Z2432 u109 109) u127 127),Z3591⟩,⟨(R u7 Z716 7),Z1749,Z2666,Z3822⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1973 7) 37),Z2887,(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z2054,(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨(R u71 Z321 71),(R Z4053 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,Z2264,Z3395⟩,⟨⟨Z544,Z4125,Z544,Z544⟩,(R u90 Z1543 90),Z2541,Z3654⟩,⟨Z768,Z1818,Z2693,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1014 92),(R (R Z2168 u105 105) u122 122),Z3270⟩,⟨⟨(R u71 Z362 71),Z4070,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1230,Z2336,Z3452⟩,⟨⟨(R u92 Z589 92),Z4144,(R u92 Z589 92),(R u92 Z589 92)⟩,(R (R Z1601 u93 93) u127 127),(R (R Z2616 u49 49) u59 59),Z3718⟩,⟨Z797,(R u37 Z1875 37),(R u126 Z2794 126),(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z155,Z4002,Z155,Z155⟩,Z1102,Z2224,Z3309⟩,⟨⟨Z444,Z4089,Z444,Z444⟩,(R u92 (R u90 Z1421 90) 92),Z2382,Z3525⟩,⟨⟨Z670,(R Z4166 u127 127),Z670,Z670⟩,(R u37 (R u1 Z1672 1) 37),Z2654,Z3762⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),Z2829,Z3928⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4036,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1163 71),Z2241,Z3338⟩,⟨⟨(R u90 Z485 90),Z4108,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u92 Z1445 92),Z2439,Z3601⟩,⟨Z728,Z1755,Z2675,Z3826⟩,⟨(R u90 Z907 90),(R u101 (R u71 Z1999 71) 101),Z2907,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,Z974,Z2117,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z330 71),(R Z4057 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2268,Z3430⟩,⟨⟨Z551,(R Z4131 u127 127),Z551,Z551⟩,Z1554,Z2583,Z3661⟩,⟨Z772,Z1842,(R u37 Z2710 37),Z3884⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,Z1032,(R (R Z2191 u41 41) u59 59),Z3274⟩,⟨⟨(R u71 Z367 71),Z4074,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 (R u90 Z1325 90) 92),Z2347,Z3501⟩,⟨⟨Z602,Z4149,Z602,Z602⟩,Z1609,(R (R Z2642 u113 113) u123 123),Z3724⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),(R u126 Z2799 126),Z3912⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,Z1124,Z2229,Z3318⟩,⟨⟨Z458,Z4093,Z458,Z458⟩,(R u92 Z1425 92),Z2388,Z3550⟩,⟨Z689,Z1723,Z2658,Z3784⟩,⟨Z865,(R u101 Z1937 101),Z2859,Z3932⟩⟩,⟨⟨⟨Z293,Z4040,Z293,Z293⟩,(R u71 Z1171 71),Z2251,Z3353⟩,⟨⟨Z496,(R Z4113 u127 127),Z496,Z496⟩,Z1500,Z2458,Z3615⟩,⟨(R u71 Z740 71),Z1761,Z2679,Z3831⟩,⟨Z917,Z2023,Z2911,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3957,(R u1 Z16 1),(R u1 Z16 1)⟩,Z926,Z2029,(R (R Z3077 u28 28) u59 59)⟩,⟨⟨(R u7 Z305 7),Z4045,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1183,Z2257,Z3384⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,(R (R Z1523 u26 26) u62 62),Z2480,Z3620⟩,⟨(R u71 Z751 71),Z1787,Z2685,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3975,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z991 u28 28),Z2156,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u7 Z335 7),(R Z4062 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1217,Z2275,Z3437⟩,⟨⟨(R Z570 u28 28),Z4136,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1564,(R (R Z2592 u113 113) u122 122),Z3674⟩,⟨Z777,Z1866,Z2757,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2217 u105 105) u123 123),(R u126 Z3301 126)⟩,⟨⟨(R u1 Z392 1),Z4080,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1341,(R u126 Z2369 126),Z3509⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4155,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R Z1631 u28 28),Z2647,Z3754⟩,⟨Z809,(R u37 Z1906 37),Z2810,Z3920⟩⟩,⟨⟨⟨Z247,Z4011,Z247,Z247⟩,(R u7 Z1135 7),Z2234,Z3325⟩,⟨⟨(R u90 Z476 90),Z4098,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u92 (R u90 Z1434 90) 92),Z2404,Z3578⟩,⟨Z703,Z1729,Z2663,Z3794⟩,⟨(R u90 Z892 90),Z1957,Z2881,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,Z2048,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4050 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,Z2261,Z3390⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,Z1540,Z2485,Z3651⟩,⟨Z761,Z1813,Z2689,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z996 u28 28),(R Z2165 u105 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z341 7),Z4067,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,Z2329,Z3446⟩,⟨⟨(R u92 Z582 92),Z4141,(R u92 Z582 92),(R u92 Z582 92)⟩,Z1569,Z2604,Z3707⟩,⟨Z794,Z1870,Z2791,Z3902⟩⟩,⟨⟨⟨Z141,(R Z3998 u127 127),Z141,Z141⟩,Z1095,(R Z2221 u123 123),(R u126 Z3305 126)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4086,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u126 Z2374 126),Z3515⟩,⟨⟨Z657,(R Z4161 u127 127),Z657,Z657⟩,Z1656,Z2651,Z3759⟩,⟨(R u1 Z817 1),(R u37 Z1912 37),Z2817,Z3925⟩⟩,⟨⟨⟨Z264,(R Z4016 u127 127),Z264,Z264⟩,(R u7 Z1145 7),Z2238,Z3332⟩,⟨⟨Z481,Z4105,Z481,Z481⟩,(R u92 Z1438 92),(R (R Z2434 u109 109) u127 127),Z3593⟩,⟨(R u7 Z720 7),Z1750,Z2667,Z3823⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1974 7) 37),Z2892,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,Z2059,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u71 Z322 71),(R Z4054 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1197,Z2265,Z3397⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,(R u126 (R u90 Z1544 90) 126),Z2560,Z3656⟩,⟨Z769,Z1830,Z2697,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R Z2169 u122 122),Z3271⟩,⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1231,Z2340,Z3467⟩,⟨⟨(R u92 Z591 92),(R Z4146 u127 127),(R u92 Z591 92),(R u92 Z591 92)⟩,(R (R Z1602 u93 93) u127 127),(R (R Z2618 u49 49) u59 59),Z3719⟩,⟨Z799,(R u37 Z1879 37),Z2795,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z156,Z4003,Z156,Z156⟩,Z1114,Z2226,Z3310⟩,⟨⟨Z451,Z4090,Z451,Z451⟩,(R u92 (R u90 Z1422 90) 92),Z2383,Z3528⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),Z2655,Z3763⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z2839,Z3929⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,(R u71 Z1165 71),Z2242,Z3339⟩,⟨⟨(R u90 Z486 90),Z4109,(R u90 Z486 90),(R u90 Z486 90)⟩,(R (R Z1469 u25 25) u61 61),Z2442,Z3602⟩,⟨(R u71 Z733 71),Z1756,Z2676,Z3828⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z2000 71) 101),Z2908,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3971,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z976,Z2135,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z331 71),(R Z4058 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,Z2269,Z3432⟩,⟨⟨Z555,Z4132,Z555,Z555⟩,Z1557,Z2586,Z3663⟩,⟨Z773,Z1843,(R u37 Z2716 37),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,(R (R Z2193 u41 41) u59 59),Z3281⟩,⟨⟨(R u71 Z368 71),Z4075,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u90 Z1326 90) 92),(R Z2354 u62 62),Z3503⟩,⟨⟨Z605,Z4150,Z605,Z605⟩,(R Z1627 u28 28),(R Z2643 u113 113),Z3733⟩,⟨Z804,(R u101 Z1889 101),(R Z2802 u117 117),Z3913⟩⟩,⟨⟨⟨Z160,Z4007,Z160,Z160⟩,Z1126,Z2230,Z3319⟩,⟨⟨Z467,Z4094,Z467,Z467⟩,(R u92 Z1428 92),Z2389,Z3572⟩,⟨Z690,Z1724,Z2659,Z3787⟩,⟨Z876,(R u101 Z1938 101),Z2862,Z3933⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4041,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1174 71),Z2252,Z3359⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,Z1502,Z2459,Z3616⟩,⟨(R u71 Z742 71),Z1762,Z2680,Z3832⟩,⟨Z919,Z2025,(R u58 (R u57 Z2948 57) 58),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3959 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,Z932,Z2030,(R u92 Z3096 92)⟩,⟨⟨(R u7 Z306 7),Z4046,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,Z2258,Z3385⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R (R Z1526 u26 26) u62 62),Z2482,Z3632⟩,⟨Z754,Z1788,Z2686,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z992 u28 28),Z2158,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z338 7),(R (R Z4064 u93 93) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1221,(R u37 Z2278 37),Z3439⟩,⟨⟨(R Z571 u28 28),Z4137,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1565,(R Z2593 u122 122),Z3689⟩,⟨Z778,Z1867,Z2766,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2218 u105 105),(R u126 Z3302 126)⟩,⟨⟨(R u1 Z398 1),Z4083,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1358,(R u126 Z2371 126),Z3510⟩,⟨⟨Z652,(R Z4157 u127 127),Z652,Z652⟩,(R Z1632 u28 28),Z2648,Z3755⟩,⟨Z810,(R u37 Z1907 37),Z2811,Z3921⟩⟩,⟨⟨⟨Z259,Z4012,Z259,Z259⟩,(R u7 Z1137 7),Z2235,Z3327⟩,⟨⟨Z477,(R Z4102 u127 127),Z477,Z477⟩,(R u92 (R u90 Z1435 90) 92),Z2408,Z3579⟩,⟨Z704,Z1730,Z2664,Z3803⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1962 7) 37),Z2884,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3964 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z2049,(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R u71 Z319 71),(R Z4051 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,Z2262,Z3392⟩,⟨⟨Z538,Z4123,Z538,Z538⟩,(R u126 Z1541 126),Z2486,Z3652⟩,⟨Z764,Z1814,Z2690,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,(R (R Z2166 u105 105) u122 122),Z3264⟩,⟨⟨(R u7 Z344 7),Z4068,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1228,Z2330,Z3449⟩,⟨⟨(R u92 Z584 92),Z4142,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1571,Z2613,Z3708⟩,⟨Z795,(R u37 Z1873 37),Z2792,Z3905⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,Z1098,(R (R Z2222 u105 105) u123 123),(R u126 Z3306 126)⟩,⟨⟨Z440,Z4087,Z440,Z440⟩,(R (R Z1366 u28 28) u59 59),(R u126 Z2375 126),Z3519⟩,⟨⟨Z659,Z4162,Z659,Z659⟩,Z1659,Z2652,Z3760⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),Z2821,Z3926⟩⟩,⟨⟨⟨Z266,(R Z4034 u93 93),Z266,Z266⟩,(R u7 Z1148 7),Z2239,Z3333⟩,⟨⟨(R u90 Z482 90),Z4106,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u92 Z1439 92),Z2435,Z3596⟩,⟨(R u7 Z723 7),Z1752,Z2668,Z3824⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),Z2903,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2060,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R u71 Z327 71),(R Z4055 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1198,Z2266,Z3424⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,(R u126 (R u90 Z1545 90) 126),(R Z2564 u49 49),Z3658⟩,⟨Z770,Z1831,Z2699,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,Z2170,Z3272⟩,⟨⟨(R u71 Z365 71),Z4072,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1233,Z2342,Z3488⟩,⟨⟨Z594,Z4147,Z594,Z594⟩,(R (R Z1603 u93 93) u127 127),(R Z2619 u59 59),Z3721⟩,⟨Z800,(R u37 Z1880 37),(R u126 Z2796 126),Z3909⟩⟩,⟨⟨⟨Z157,Z4004,Z157,Z157⟩,Z1116,Z2227,(R Z3315 u127 127)⟩,⟨⟨Z453,Z4091,Z453,Z453⟩,(R u92 (R u90 Z1423 90) 92),Z2385,Z3534⟩,⟨Z675,(R u101 (R u65 Z1698 65) 101),Z2656,Z3764⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1934 101),(R (R Z2856 u117 117) u127 127),Z3930⟩⟩,⟨⟨⟨Z290,Z4038,Z290,Z290⟩,(R u71 Z1167 71),Z2243,Z3341⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,(R (R Z1470 u25 25) u61 61),Z2444,Z3613⟩,⟨(R u71 Z736 71),Z1758,Z2677,Z3829⟩,⟨(R u90 Z910 90),Z2011,Z2909,Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3972,Z35,Z35⟩,Z977,(R u58 Z2136 58),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z332 71),(R Z4059 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,Z2270,Z3433⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,Z1560,(R (R Z2588 u113 113) u122 122),Z3665⟩,⟨Z774,Z1844,(R (R Z2722 u49 49) u61 61),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),(R (R Z2194 u41 41) u59 59),Z3282⟩,⟨⟨(R u71 Z369 71),Z4076,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2366,Z3505⟩,⟨⟨Z609,(R Z4152 u127 127),Z609,Z609⟩,(R Z1628 u28 28),(R (R Z2644 u113 113) u123 123),Z3742⟩,⟨Z805,(R u101 Z1890 101),Z2806,Z3914⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,Z1127,Z2231,Z3321⟩,⟨⟨(R u90 Z469 90),Z4095,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u92 (R u90 Z1431 90) 92),Z2392,Z3574⟩,⟨Z696,Z1726,Z2660,Z3789⟩,⟨Z877,(R u101 Z1939 101),Z2869,Z3934⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4042,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),Z2253,Z3372⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,Z1503,Z2460,Z3617⟩,⟨(R u71 Z745 71),Z1763,Z2681,Z3854⟩,⟨Z921,Z2026,(R u58 (R u57 Z2949 57) 58),Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
