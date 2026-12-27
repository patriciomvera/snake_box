import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2460461 : Store4 := (node (node (node (node (node (lf 286725) (lf 4362469408) (lf 15772459235) (lf 3277119)) (node (lf 10256777044239291965446) (lf 128657491869900) (lf 15772442795) (lf 548888)) (node (lf 6644097059) (lf 119311307530437) (lf 1974385) (lf 116560715481146)) (node (lf 11216124826914795126800) (lf 139103322218715) (lf 2089087) (lf 126458065109076))) (node (node (lf 40133852274697) (lf 117111747322053) (lf 1892455) (lf 3342673)) (node (lf 1286173) (lf 1695823) (lf 68726792429613) (lf 10469507100)) (node (lf 1908913) (lf 8191327264458147414166) (lf 1007715) (lf 15301640256)) (node (lf 1531963) (lf 1826911) (lf 9445881521099197104318) (lf 138553498501216))) (node (node (lf 1433745) (lf 1646665) (lf 57731273498697) (lf 3162479)) (node (lf 10805829783) (lf 62127843385361) (lf 132507057627309) (lf 11543248940)) (node (lf 486415151055323172) (lf 6241869851) (lf 16577781975) (lf 17046683715)) (node (lf 2072733) (lf 140202833862871) (lf 3285391) (lf 2072733))) (node (node (lf 10805715081) (lf 8560262142083443769480) (lf 15638241481) (lf 13422362631)) (node (lf 53328528777241) (lf 6107603027) (lf 69826438324327) (lf 647222)) (node (lf 16040468655) (lf 68725718605853) (lf 17114816747) (lf 15034081376)) (node (lf 69823216705583) (lf 123709890961617) (lf 3277079) (lf 69823216705583)))) (node (node (node (lf 4630585349) (lf 811075) (lf 55531981545509) (lf 3227973)) (node (lf 13745371906056) (lf 7315529805) (lf 68727060930667) (lf 14227767320)) (node (lf 1315075282931302404) (lf 118761551708356) (lf 508967238281003056) (lf 126456320278586)) (node (lf 132503030833297) (lf 123709890928845) (lf 69827176546366) (lf 139652204838996))) (node (node (lf 24740957921293) (lf 116561924391109) (lf 468430992672604198) (lf 3293523)) (node (lf 2214846491) (lf 909391) (lf 110016824868412175078228012) (lf 13892812828)) (node (lf 10994736874783114616866) (lf 9076798001593970114710) (lf 811059) (lf 16912449600)) (node (lf 549473243359494170) (lf 69825498701911) (lf 141304359002337) (lf 138553766936676))) (node (node (lf 113261375897744) (lf 44535120437257) (lf 66528037642341) (lf 3309935)) (node (lf 12819095707) (lf 101553901350691461298487312) (lf 139104127393965) (lf 116559775957036)) (node (lf 11879686315) (lf 14967087323) (lf 8389615723) (lf 117661166649416)) (node (lf 35738356244535) (lf 8265145767599913156766) (lf 3178761) (lf 35738356244535))) (node (node (lf 1269911) (lf 745549) (lf 7315742819) (lf 15033171975)) (node (lf 35736342700049) (lf 14698586323) (lf 110621361574202983892762670) (lf 15033172022)) (node (lf 12819226791) (lf 68725987057741) (lf 16846119099) (lf 15436734566)) (node (lf 96111964126363120197550110) (lf 9445746397716005191888) (lf 3178785) (lf 96111964126363120197550110)))) (node (node (node (lf 4630814725) (lf 55531042054213) (lf 486445941139210276) (lf 3162443)) (node (lf 32437673631771) (lf 6241755149) (lf 68726792478765) (lf 15435874328)) (node (lf 10846928735012479320070) (lf 52232641470487) (lf 141303419363565) (lf 139650460008506)) (node (lf 3959840803) (lf 123709890863261) (lf 141304358887647) (lf 131955757547606))) (node (node (lf 253969) (lf 56630687899719) (lf 9076870068535266394278) (lf 3277149)) (node (lf 2080595991) (lf 1958095) (lf 139104127639781) (lf 125354795368476)) (node (lf 1417261) (lf 123709622493385) (lf 2023651) (lf 14227767363)) (node (lf 1126004372998013082) (lf 52232909938719) (lf 141304291885280) (lf 139653412798566))) (node (node (lf 2214731785) (lf 468414498119122952) (lf 132506789404901) (lf 3219847)) (node (lf 1318945) (lf 132505178579089) (lf 9298226494919463764140) (lf 131952938975276)) (node (lf 7449485359) (lf 14967070931) (lf 8523833435) (lf 13422755912)) (node (lf 35738356211759) (lf 53332555735073) (lf 3326221) (lf 35738356211759))) (node (node (lf 46730922074117) (lf 876635) (lf 8255299691) (lf 983047)) (node (lf 87046200935750735069642768) (lf 1794259) (lf 140203907735783) (lf 983094)) (node (lf 35737416622125) (lf 51132995575837) (lf 8389607516) (lf 1695864)) (node (lf 140200551866527) (lf 9445746396616225063072) (lf 3309863) (lf 140200551866527)))) (node (node (node (lf 319495) (lf 55530505150469) (lf 129757943210210) (lf 3293515)) (node (lf 14698127515) (lf 14832738501) (lf 68727060930637) (lf 17046683672)) (node (lf 15436464295) (lf 51682885550102) (lf 8892402629997261095088) (lf 1695808)) (node (lf 34088551858214) (lf 139103053717661) (lf 140203773386943) (lf 125359358771296))) (node (node (lf 647199) (lf 127008023060679) (lf 9076870067985174806694) (lf 3318163)) (node (lf 6375596055) (lf 62128917192781) (lf 132507057823949) (lf 138548935098396)) (node (lf 26941055082509) (lf 1794139) (lf 1859795) (lf 15435874371)) (node (lf 12550774941) (lf 105785658223678075989245982) (lf 3195139) (lf 16912449656))) (node (node (lf 5436088337) (lf 119310502125765) (lf 16175145191) (lf 442375)) (node (lf 53328528793625) (lf 132506252353681) (lf 69826572574827) (lf 12482723894)) (node (lf 7449468967) (lf 68725987057755) (lf 17114833147) (lf 14228774996)) (node (lf 69823350956063) (lf 53332622835744) (lf 3260687) (lf 69823350956063))) (node (node (lf 30238650343447) (lf 1925325) (lf 15906726115) (lf 11543085080)) (node (lf 2617548835) (lf 50583239802948) (lf 140203773485231) (lf 12482797626)) (node (lf 62126769446957) (lf 105181121531399715726917660) (lf 17249050861) (lf 17047347326)) (node (lf 4362584112) (lf 6778806307) (lf 3309867) (lf 4362584112))))) (node (node (node (node (lf 286727) (lf 565315) (lf 15772475619) (lf 3350935)) (node (lf 14362591383) (lf 1679437) (lf 9224444023324234498218) (lf 13422362648)) (node (lf 3615787041520735256611) (lf 121510599237829) (lf 62129856946257) (lf 117660227125306)) (node (lf 132503030849709) (lf 123709890977949) (lf 69827243663423) (lf 131955623329876))) (node (node (lf 9739988966106397196292) (lf 125907840344261) (lf 61029808136231) (lf 3195219)) (node (lf 414348759850500116) (lf 663631) (lf 59930162339885) (lf 10469531676)) (node (lf 127555161342088) (lf 9076798002144061571222) (lf 1007699) (lf 15435874368)) (node (lf 34638576050203) (lf 53332690034775) (lf 9445881518900173848766) (lf 139653010145376))) (node (node (lf 1433759) (lf 44535120453701) (lf 66528037642343) (lf 3211631)) (node (lf 12819112095) (lf 62128917192721) (lf 139104127590605) (lf 11543273516)) (node (lf 486415151055323148) (lf 6376087635) (lf 139654554501334) (lf 13422420040)) (node (lf 16979959965) (lf 140202833862815) (lf 3293443) (lf 16979959965))) (node (node (lf 11879587985) (lf 8560262142083443753096) (lf 16175145161) (lf 1695751)) (node (lf 35736342732817) (lf 6107619411) (lf 69826438291503) (lf 1695798)) (node (lf 11745452199) (lf 53332555767885) (lf 17114816731) (lf 15301640271)) (node (lf 69823216705567) (lf 123709890961569) (lf 3195163) (lf 69823216705567)))) (node (node (node (lf 2483134469) (lf 1613893) (lf 486445941139456068) (lf 3211591)) (node (lf 17593863946248) (lf 6241755205) (lf 62129722712109) (lf 14362001432)) (node (lf 1368103) (lf 120960574963908) (lf 508967238280806448) (lf 131953878499386)) (node (lf 16174686353) (lf 139103322218709) (lf 69827176415294) (lf 123159664394326))) (node (node (lf 24740957888517) (lf 125358017413317) (lf 131407143526599) (lf 3178845)) (node (lf 2214846487) (lf 1712335) (lf 132507057873125) (lf 116558702215196)) (node (lf 10994736881380318601250) (lf 123709622509781) (lf 679987) (lf 17046683712)) (node (lf 549473243359428634) (lf 53332690001951) (lf 141304358904033) (lf 139653278580836))) (node (node (lf 1187857) (lf 57729259970569) (lf 62129454227529) (lf 3342703)) (node (lf 12819095703) (lf 123709085556937) (lf 9298240007368016167084) (lf 117659287601196)) (node (lf 3288719403) (lf 14832853203) (lf 8389615707) (lf 123158724870216)) (node (lf 35738356244527) (lf 9371950412022486253726) (lf 3211529) (lf 35738356244527))) (node (node (lf 14094123158) (lf 745551) (lf 8255283307) (lf 15301640199)) (node (lf 53328528744465) (lf 1745107) (lf 132507192090855) (lf 15301640246)) (node (lf 16040452263) (lf 53332555702301) (lf 2072701) (lf 16107044943)) (node (lf 96114251527134608856825886) (lf 9445746397716005191840) (lf 3309861) (lf 96114251527134608856825886)))) (node (node (node (lf 2508919334607006007301) (lf 46734143692805) (lf 130307497681093) (lf 3195211)) (node (lf 50031738724379) (lf 3984911095072614285324) (lf 68727060930661) (lf 16107044888)) (node (lf 10847144907794593103878) (lf 51682885648454) (lf 132507192107217) (lf 548928)) (node (lf 34638307680279) (lf 139103322218653) (lf 140204578824415) (lf 14362280022))) (node (node (lf 385041) (lf 98530627489893313900199942) (lf 8781695141208057757862) (lf 3211615)) (node (lf 4228112411) (lf 1712209) (lf 130307900350637) (lf 126454307012636)) (node (lf 26941055131685) (lf 119311374647496) (lf 2023635) (lf 14362001475)) (node (lf 1532077) (lf 69825364418591) (lf 141304157569248) (lf 16107110512))) (node (node (lf 3288473609) (lf 468418346611163144) (lf 128108608659657) (lf 196615)) (node (lf 18144022470681) (lf 132506252353737) (lf 9298240007367613317292) (lf 11543707692)) (node (lf 4228243499) (lf 9224371956933029675162) (lf 8523833403) (lf 138551887888456)) (node (lf 35738356211743) (lf 53332622934096) (lf 3162383) (lf 35738356211743))) (node (node (lf 46731190509573) (lf 12175328519692063703106) (lf 7449960491) (lf 16912449543)) (node (lf 123705863954589) (lf 1744981) (lf 132507192058031) (lf 16912449590)) (node (lf 62125695688749) (lf 68725718556701) (lf 68727664902236) (lf 16912449615)) (node (lf 105015844126878) (lf 1859683) (lf 3326247) (lf 105015844126878)))) (node (node (node (lf 581639) (lf 55531042021381) (lf 127558718603460) (lf 3342667)) (node (lf 120409073901723) (lf 15906480325) (lf 68727060930605) (lf 94568469331996)) (node (lf 1450151) (lf 122610110881991) (lf 9445818464107209818288) (lf 14227767360)) (node (lf 34088551858198) (lf 8265136760400524181660) (lf 9445881521099734106334) (lf 126458870415456))) (node (node (lf 647215) (lf 117661570236615) (lf 1908841) (lf 3342687)) (node (lf 6375858207) (lf 53331750395921) (lf 132507057823917) (lf 139648446742556)) (node (lf 59926672416805) (lf 6376104027) (lf 137455464104146) (lf 16107044931)) (node (lf 16980074653) (lf 123710025195735) (lf 3227907) (lf 17046683768))) (node (node (lf 5436219409) (lf 119311039013063) (lf 15638257865) (lf 12482723847)) (node (lf 53330676293663) (lf 8265082710607389065360) (lf 69826572574823) (lf 524342)) (node (lf 7449600047) (lf 53332555816989) (lf 16980599019) (lf 14362001487)) (node (lf 34638576148527) (lf 53332488618016) (lf 3293455) (lf 34638576148527))) (node (node (lf 47830836387863) (lf 1794255) (lf 16846266603) (lf 442392)) (node (lf 2885984291) (lf 50583239802900) (lf 8855513644349823500462) (lf 109963645616186)) (node (lf 62125695672337) (lf 105181121517887267174711324) (lf 17249050845) (lf 117661971955796)) (node (lf 4362584096) (lf 7181492323) (lf 3178801) (lf 4362584096))))) (node (node (node (node (lf 1161964990027055108) (lf 581699) (lf 128658297356515) (lf 3178821)) (node (lf 18143619768341) (lf 5436448837) (lf 1941613) (lf 647192)) (node (lf 55528357404707) (lf 990910679573217476) (lf 62129856946225) (lf 123157785346106)) (node (lf 16174686383) (lf 139103053766869) (lf 69826438225983) (lf 14228062292))) (node (node (lf 9740205138888510980100) (lf 125908377215173) (lf 495453140528414790) (lf 3227987)) (node (lf 414348759850500108) (lf 647239) (lf 68726792233005) (lf 109961632350236)) (node (lf 32438613270563) (lf 9076770979996205891734) (lf 1007667) (lf 16107044928)) (node (lf 279255615845777434) (lf 69825498701915) (lf 9408965512754617893054) (lf 131956697071716))) (node (node (lf 1695903) (lf 40136939708425) (lf 62129454243913) (lf 3244399)) (node (lf 14966595743) (lf 101553310987325458780586000) (lf 139104127590573) (lf 11543371820)) (node (lf 486413501586505740) (lf 8255168603) (lf 2056315) (lf 13893173320)) (node (lf 138550948757660) (lf 140202699612375) (lf 3326211) (lf 138550948757660))) (node (node (lf 14027071633) (lf 647245) (lf 1925227) (lf 14227767303)) (node (lf 53328528777233) (lf 12470404365078758056002) (lf 110620845065368920025317422) (lf 14227767350)) (node (lf 12819226795) (lf 68725987057749) (lf 17114816699) (lf 15302516836)) (node (lf 69823216672815) (lf 141302345441489) (lf 3277083) (lf 69823216672815)))) (node (node (node (lf 2483200005) (lf 46734412161093) (lf 486445941139456036) (lf 3227975)) (node (lf 17593863929864) (lf 7315497029) (lf 68726792478821) (lf 15033171992)) (node (lf 56628540137507) (lf 120960776315076) (lf 508966138500743216) (lf 12483231802)) (node (lf 3959873587) (lf 123709890928797) (lf 69826371108926) (lf 125358687682646))) (node (node (lf 42334217805837) (lf 125358554316997) (lf 127008828350631) (lf 3195229)) (node (lf 4228128799) (lf 1695943) (lf 139104396091627) (lf 117658213859356)) (node (lf 102266259734699) (lf 119311441764553) (lf 67076786634802) (lf 13422362691)) (node (lf 12819325099) (lf 69825498701855) (lf 141304224686305) (lf 15436021862))) (node (node (lf 2214731789) (lf 57729796874249) (lf 66527500738633) (lf 3252619)) (node (lf 14966579351) (lf 132505178579145) (lf 8855504637150434525356) (lf 123156845821996)) (node (lf 3288719399) (lf 16846135515) (lf 8389615675) (lf 125357748158536)) (node (lf 35738356244511) (lf 1843297) (lf 3227913) (lf 35738356244511))) (node (node (lf 15944596496389) (lf 876623) (lf 7315742763) (lf 15435874311)) (node (lf 53330676293657) (lf 14698602707) (lf 140203907735787) (lf 15435874358)) (node (lf 16040583343) (lf 68725987057693) (lf 68727664902236) (lf 16107823216)) (node (lf 96114251522628260181950494) (lf 9445746397716005126304) (lf 3211559) (lf 96114251522628260181950494)))) (node (node (node (lf 73735) (lf 55530236715013) (lf 130307766132933) (lf 3244363)) (node (lf 1270064574955225115) (lf 14027432133) (lf 62129722662989) (lf 983064)) (node (lf 10847144912193109417990) (lf 51682885648406) (lf 9445818464107210014928) (lf 13422362688)) (node (lf 30239992635415) (lf 139103053717709) (lf 140204578824383) (lf 138552827412566))) (node (node (lf 647185) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 3244383)) (node (lf 6375596059) (lf 53331750395977) (lf 139104127639725) (lf 131951865233436)) (node (lf 59926672416811) (lf 123159866687688) (lf 2056419) (lf 15033172035)) (node (lf 1532061) (lf 105784551419033653416149022) (lf 3162371) (lf 138554572243056))) (node (node (lf 5435957257) (lf 468418346611146760) (lf 15638257893) (lf 10469212167)) (node (lf 35736342749213) (lf 123709085524113) (lf 1957999) (lf 138550008840236)) (node (lf 7449468971) (lf 1810525) (lf 8255266875) (lf 139651399532616)) (node (lf 69823350956087) (lf 436900847076114464) (lf 3211535) (lf 69823350956087))) (node (node (lf 1243039678521843716) (lf 1695949) (lf 4501501009324950700074) (lf 17046683655)) (node (lf 123705863938193) (lf 51132995625029) (lf 140203907735727) (lf 17046683702)) (node (lf 62126769446959) (lf 68725718491165) (lf 8389492828) (lf 16913129596)) (node (lf 35738356162593) (lf 6913040483) (lf 3195179) (lf 35738356162593)))) (node (node (node (lf 1122313) (lf 97926090784102505085681668) (lf 129757741859012) (lf 3178833)) (node (lf 14698373275) (lf 15906611405) (lf 62129722466349) (lf 10469425180)) (node (lf 1908903) (lf 122610110881943) (lf 9445818464106941382832) (lf 14362001472)) (node (lf 30239925518358) (lf 9298167940976811278492) (lf 9445881521099734106302) (lf 131956428636256))) (node (node (lf 9961593105864873607174) (lf 126457663258823) (lf 62129454243941) (lf 3178861)) (node (lf 3468267126628559306774) (lf 62128917192777) (lf 139104396091597) (lf 11543167020)) (node (lf 59926403915789) (lf 6241869907) (lf 17114783975) (lf 983107)) (node (lf 1417373) (lf 140202833862875) (lf 3252619) (lf 139654889193596))) (node (node (lf 2951695242168969035784) (lf 8560262142083443769540) (lf 132506789388489) (lf 524295)) (node (lf 18143888220177) (lf 1728595) (lf 62129856897071) (lf 548918)) (node (lf 11879702699) (lf 68725718605909) (lf 16980599003) (lf 14362992726)) (node (lf 34638576148511) (lf 123710025212121) (lf 3326223) (lf 34638576148511))) (node (node (lf 47832447000599) (lf 1925327) (lf 16040943843) (lf 12482723864)) (node (lf 2886000675) (lf 46734747664404) (lf 9372026984762365821102) (lf 12482895930)) (node (lf 62126769446929) (lf 105181121531399715324264476) (lf 16980484317) (lf 123159530176596)) (node (lf 35738289045536) (lf 6913024035) (lf 3326257) (lf 35738289045536))))) (node (node (node (node (lf 1409359877) (lf 680003) (lf 1876069) (lf 3195205)) (node (lf 17593863946260) (lf 6241787981) (lf 62129722712165) (lf 1695768)) (node (lf 55528357404677) (lf 120960776315090) (lf 508967238281003088) (lf 125356808634426)) (node (lf 16174686381) (lf 121510733455517) (lf 69827176546398) (lf 138552693194836))) (node (node (lf 13490069641) (lf 125908377247941) (lf 495453140528414758) (lf 3277139)) (node (lf 10805813403) (lf 778319) (lf 110016382146554406048989228) (lf 10469629980)) (node (lf 58827831877675) (lf 9076798002144061472918) (lf 811091) (lf 983104)) (node (lf 549473243359494186) (lf 53332690034719) (lf 141304359002353) (lf 15301804132))) (node (node (lf 1695919) (lf 57729796874309) (lf 66527500755017) (lf 3285391)) (node (lf 10671579287) (lf 101553901283135817486237712) (lf 130307497500845) (lf 13892943916)) (node (lf 486415151055273996) (lf 6376087579) (lf 8523849851) (lf 116561655005256)) (node (lf 1564735) (lf 140202699579551) (lf 3350935) (lf 1564735))) (node (node (lf 14027202705) (lf 630851) (lf 7449976939) (lf 14362001415)) (node (lf 53330676293661) (lf 14430150867) (lf 110621361578709332567638062) (lf 14362001462)) (node (lf 16040452267) (lf 53332555767837) (lf 16846250171) (lf 15435874383)) (node (lf 69823216672799) (lf 123709622460577) (lf 3326235) (lf 69823216672799)))) (node (node (node (lf 4630683653) (lf 55530505183301) (lf 468429893160960036) (lf 3342663)) (node (lf 1269787) (lf 7315628109) (lf 59930565189677) (lf 15301640216)) (node (lf 56628540203047) (lf 1761367) (lf 132507192107241) (lf 138550948364346)) (node (lf 3691405347) (lf 139103322218701) (lf 141304358985967) (lf 126458199326806))) (node (node (lf 9887797112474236461060) (lf 1630279) (lf 9076870068535266394310) (lf 3244381)) (node (lf 6375612447) (lf 1827023) (lf 132507057873069) (lf 123155772080156)) (node (lf 128654538801323) (lf 123709622509769) (lf 2056439) (lf 1695811)) (node (lf 12819325083) (lf 69825364451415) (lf 141304291885296) (lf 138553901154406))) (node (node (lf 5435957261) (lf 468418346611163204) (lf 66528037642313) (lf 3187075)) (node (lf 14966841503) (lf 132506252353741) (lf 9298240007368015970476) (lf 125355869110316)) (node (lf 4228259887) (lf 14832853147) (lf 8523833451) (lf 131954818023496)) (node (lf 69823350956091) (lf 53332690051105) (lf 3326217) (lf 69823350956091))) (node (node (lf 46731190542357) (lf 745539) (lf 7449960547) (lf 16107044871)) (node (lf 53330676293649) (lf 1761491) (lf 132507192090799) (lf 16107044918)) (node (lf 1450033) (lf 68725718556749) (lf 8389607532) (lf 983119)) (node (lf 140200551866543) (lf 9445746397715736690848) (lf 3227943) (lf 140200551866543)))) (node (node (node (lf 188423) (lf 55531042086981) (lf 1062977070778040516) (lf 3260747)) (node (lf 12550643867) (lf 15906513101) (lf 62129722662957) (lf 16912449560)) (node (lf 15503581351) (lf 47834259308566) (lf 9445818464107210014896) (lf 647232)) (node (lf 34638307581975) (lf 121510330736797) (lf 140204310388927) (lf 139652339056726))) (node (node (lf 253959) (lf 98531217821735768159698950) (lf 9076870068535266164902) (lf 3277151)) (node (lf 4228112407) (lf 62127843418185) (lf 139104396091621) (lf 10469965852)) (node (lf 59926403964965) (lf 123159866671304) (lf 2056403) (lf 15301640259)) (node (lf 2072763) (lf 105785658228184424664121374) (lf 3187075) (lf 139654083887216))) (node (node (lf 3288604689) (lf 114912455614661) (lf 132506789404873) (lf 11543085063)) (node (lf 35736342749209) (lf 132505178546321) (lf 62129856929895) (lf 139649520484396)) (node (lf 4228243495) (lf 53332555817045) (lf 8255135803) (lf 14227767375)) (node (lf 69823350956079) (lf 53332622934048) (lf 3244303) (lf 69823350956079))) (node (node (lf 1237015) (lf 1794253) (lf 16040960235) (lf 10469212184)) (node (lf 88521290514576) (lf 46734814781461) (lf 140203773485287) (lf 12482773050)) (node (lf 35737416605713) (lf 105180088500219139439820828) (lf 17249050875) (lf 17046683727)) (node (lf 35738289045536) (lf 7181475939) (lf 3260715) (lf 35738289045536)))) (node (node (node (lf 40133852209157) (lf 97926681079912863791333380) (lf 129757943210180) (lf 3211601)) (node (lf 981886983952629915) (lf 8707854109071898083468) (lf 68726792429645) (lf 102265050841116)) (node (lf 1450121) (lf 9076798002144061571270) (lf 9445818463007429755056) (lf 15033172032)) (node (lf 34088551759894) (lf 9298154428528259072156) (lf 9445881521099733975230) (lf 15033368672))) (node (node (lf 1302673) (lf 126458200178887) (lf 66527500755045) (lf 3309933)) (node (lf 10805829787) (lf 53331750363153) (lf 139104396091565) (lf 102266124582956)) (node (lf 216197523944275980) (lf 8255152219) (lf 17114783959) (lf 16912449603)) (node (lf 2072749) (lf 123710025195679) (lf 3260675) (lf 2072749))) (node (node (lf 10805715085) (lf 8560226109437932765320) (lf 16175145189) (lf 548871)) (node (lf 35736342732825) (lf 5839167571) (lf 69826572574767) (lf 13422362678)) (node (lf 12819243183) (lf 51133398294557) (lf 16980598971) (lf 15033172047)) (node (lf 69823216705591) (lf 123710025212113) (lf 3227925) (lf 69823216705591))) (node (node (lf 47832447049751) (lf 1925339) (lf 16040943787) (lf 524312)) (node (lf 3422871587) (lf 50583239688212) (lf 9372022478413690945710) (lf 13893058618)) (node (lf 11215908654132681342992) (lf 123709890978005) (lf 1153060609606910172) (lf 125358553464916)) (node (lf 35738289045536) (lf 15504023779) (lf 3211583) (lf 35738289045536))))))
set_option maxRecDepth 524288 in
private def p2460461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x540114237803608da11ac01b046908ce00d8232858b0a8c16242c985460b22040c01701010b6e15582da89f70ac427d44fd856213f21e5c2af07950f2615783c888ff0ac427f416782ce11fa16ac2d50091245e4658570922b0f041f549138a8208e421748a185be01f418a45d98bb200f20f4c8a103d1244603e87028b7316e4002490f86ca15b2414c0631051243629a843092170f04169832f07d1060e0c481830091184e13984e50c2619443214909869a0d242cf49078dfe0122482c5470ad9240e1d983af102517a601e85d30c9e17a2480c4bb083d23fe27b859c864f0abc15583ee86430c84299832683d707ac450c8a10079176632385d891fb065c18b48fb89e2220c47148f98982146a403c8070d3d0e7e050839e91ef007413048f585be0be217bc52705ee103a2d1c51d0a3e0a7423b828086970d2c1a4831e8b43168c29785a091e70ac4155851c91e315c4477c52305f123b616f831691d7151c2b848e987fe238a23fc47f025d239e17183a3062523962a3858a8b6b193c2da80048c13193430445cd8c9a1732471c53d09e210ba470c52f097a15fa46fc30b061a0b9c19a48dd8a9a236e1b685708c37186c13948d988ee147246bc2e711ab0cb418348cf870a0d4a1fec3fb07fa1f6a465c52305f5231603c87ea9173084445c48c18416121420e48bf80fa066a3f3c23108511f4e0bf87d300791eae2ac87790ab60b343c487e7109a14dc45f88cb0f5522fe2ac82cd0f12233c3d18779109a23043db84bd0f761cac0df86d703821aec16788c50ab61f9c2af87110a6e0c2c10588bf0a3e1bd40b7883891a705e410048cf8ab2233c3dd45d58baa00f2467c5590ef2156c16687890fce14dc467830a91a305e446148cf8ab223343d58779109a157c388820b05360a540e081bf0e561aec36b88c302de05e43db88bf0a3d23362ac87790ab60b343c487e7109a14dc465c2270615232611888c787ea1092462c55903821cac46286ba8eab037c10042f583821aea166c55911821edc2ac82f50eaa118c395855f0e221de442682cd097a07042bb86bb0a3e05bc46288390de9231606f86989187039c10048c18ab21cac2af8711118206fc36b48c182f207e445dc1c90de916f616f82fa85eb15643bc884d05ea1eac261855f0e2207040df872b0d7616f436b48b388a210622dec53508321a6406f845f0f6e1bd40bc883885eb156417a844d0f7516ee15e83da85eb08442ac8779109a0a0c3a086750eee151434c81c1037e1aec36b806f0b760bf417f8107020a149c29582e111760bd22ddc8b3081e01cc29383f707f2001417c85bb06be16f430ac61504e522fe21d84590dea1a643d880df07ea20ac41c813b081522f606f81fa9177123c3ed48b987ea102a45bc0ed010d22d61b388b09167103c29382fc9163084417f48af88aa106230bc6310b8309cc2e086168fc714d420087e30afd22b62b988ab8a421032454c49b0fbd229e00b80190339229620685210add226e1c2889a914700f40f688a18bb2191c300489f892615ba44ec2270609226e174830a91330ffc11284530835225e2768895895a1452449c4eb080610ba448c2ef063d223e06881fa911b07540fc488b85d20c12444c1850091221e25588858802105a441c5350b3920ee2ac883a9103118c28f4611897a0a022dbc5b70c2209ca17ac52d05ea102a43fc3f5081921f6161850c90f7151c2b7487988ce11bc205487785be0c52128c25100aa093a43ac553034d21ce292858a90e31e0c2d6877c90df13d40c2851c90db077c0cd486b85ba0c8a434c5250ae1219e112841690cb136c283486384720ca2430c61304e5217e0f781f10091217639084b70e49216e2d48859878214fc2cf485783be1caa42ac39905ce0c1a429c3a90b15214629c8306909f20fc116484d8ab61574140484b87fe105a262c4c50831212611284b7083d211e25b8418908b1214421c3550afd21061f483f1018a03da41fc29b053215fa41ec5590afd20ee278859c907307240fb48378472150419248358a8e20ce250856e906315342b8482f8a621062416c225083520ae1fa843f081d20a60af80c30091209e1748306904b089420e482385be0bf2410c3c1103f14fc191481d86ce0bfa2f1c6510bc517d632885f4877f0efc1a9481b85a6098240cc7590091205e175806a8bef16a438f45e58bca191c2fb481583be162a409c03d04e617543288612860314e4180841a90230e34183480f85ce0c92406c36701ce0f5a405c2eb0a7520261738322900f0e441c18280900b0b9c18f480385d60c1a400c3730ae11ffe01e80250ba6193c2e447fd884e14a40ce47fb86aa15d22eec60f0b8f00f42e385dc8ff30db41eb47f7834e15bc09a81f88feb12ec20c47f381da07ea3f8c2d907d90bc6178853a8fdf0d4c03483288fdb13b4202853a8fd7001401e85b90ca217523f4c0050b7a16ea3f3c385072a0a023f2c229082d1f8e1c0838f050100fe01f804103e51f860b281ad02591f7e2a6856e8fbb0b640c5851c8fb709cc30d85c5800a171c2e247d9830e145a3ebc0570fab00f40c087d38ba6193c2fd47d181ea03cc02447cf8a5206623e6c07d062d137608784dd084d1f2e03f83ab03a61f2618a852b03351f1e15c836b07b51f161ad83a307ad1f0e11283048f8307243dfc17903f1) (ReplayFast.packedGroup 6 0x17ec2b885750a92152c4308813094a060203ac5df00e92446488808a949b05f4430c49910c1292e1188318949318cc1db429586b20da43134229852a08a2523c07d0462291618b852b0339290e2958316948301f411888ec947f022451ec0710b7128ee160881294730a144094a37946628d62a58570946707e410089fb03a203bc4094a3187560e8c4094a2f8a42102a516c355060d28a60eb81d9102512262448a28945705d44308813145315242b74a2789be13644094a2581c21fe2511c23104a5231e21e84db118d232626d88c8910714f427885ab110610e2510c9310a42109250cc54f1431287e16f8312892b075c0ba81fe890f121c24a4a1d85ce0c1250dc4db126216342a7892a943315444094a178a4e109250ac4030a75284e1c28306942315442c3492585862492507c07d117e14ac18a41618a3e14540b0847e941b125c28448b580de22d2505c4dd11892826173853a940f0a6420f4a05860e0a64115483f907e08aa501c07707421902500c7ab132d27fe22f884693fb1b642a686f293f7074c4fcc0db03f527de0b4816b0b39058e0b1812e9113062c4444891878222424fac2330c1a185216ac3eb07e20f0c16a46298c520a6446749f38a4a16224f8c2e30fb527be18c87e913db18541d885c291f3063c2dc4607843a181c2e5418983120b4447c49eb844a279c20d49e9878220124f3c539061113e627c859c93cb0ea42c349e38816149c17c45e7834e06a423680950bce186a237c35d0ae10776237852c83b707740ed85c293c30dcc47549df86ca15c24eec4d50b0d270e3af89c293b70ffc3fa40a9839a02a40fd49d98a9a2002054c0a90351275e0a8861293ab0fdc205499b831a01e44cd49d389da15842cd49d185520a941f983ff084a1d9a4e7c61507f21fa24e6c6550d46204a4e5c079010d18fe0ef8588894f129c139863e93930b8417c49c78cea1d0440949c58cde1cec40949c38cd21cd440949c181d208024dfc6b5037a1b4230bc61706ed26f605881a893770dbc24c856c9373016428649b7840e080c17c49b5914e19624d9c2a30552141a4d8c3ff08a610624a4c94912e2204a4d7c6c50cae1b0c40949ad8ec61cdc335881293570bb429d49a981be234a4d3c0210119218e2a08862934b135c21249a381d2170a4d0c5230aaa155c4ba861a933f035c0fd499d81c2021a4cdc1dd033526663ba82808eb31d641404997896e15fa308c9930c21265649484bd0e49264616783ec899312fc2648990932712dc26189918eda0a02308c7a50eca18424c7c2d307d926360768200931702dc043484d8d0e213249ac50d126a0b0c2ea498981ce07ea4c3c96905f6208e4ba8822930b05442c4496392c6063436e4983802e0054045498183821a822fbc5f70e5525fe4be87b70b5a1e8a4bec5a90b4e1e724bdc287050a0bfa4bcc1bf03821a6a4bbc2a3054e0f624bac2fb05160bf2411c5c10c620de2315c9690ba617643158637076a0b7c41182fb05160de24b9c969076925c6103820305f925be06b81cd03f525b63af85ad0ed525ae39585a70e4925a6170833b05f5259e05680af0b15259615482a70b0d258e10382090a5924d62868509057224d24b0c55303c2137c2c4495f89aa10c24aec1c903f5125624a861492b7073c49d495989b6161a4abc077010d0d5e170835705f525561118453082d254e04783a106a5254600e808c929f073c45e494d8d361b34365894b85be24f24a4c017002a02224a3c1d703b2170a4a2c2c70b6e18724a1c47709f5250607680df0d5d24fe3718280927b01bc1b382fa9277154c4984939839e07e249bc2bf056a24aa49ac4d90c4d24ce117824e9263136c2c4492f8b86183411a492d87ea10a2495c3a5075a204a494c7190501249e1a380948bcb02542f28128924b0ae44094923874208bc1904921824e184a2eec3a10b3d08de15285dd046d247e0bc850c923b1214206491b8836106414d8228923314f427b842e919f14dc18348978e6a1d7c33487ea90c305d424488128ca30b642d5851e8c9f151c47281fb03f215c4057833b076a015c326c5c70c75191e27b84030905190619083230a8208f231cc4010a750efe14e829b0615026e174856901360dfc1df462d8aea15bc1b083750a921852314c537061110ce2198531086d180e2ae8896847f0ab411f423b855a08ea11ec2ad047908de1528236846b0a9411a4233854a08ca11bc205046d08d610282348467081411945fd8c0617f22f9c6030be5179e30185e68ba3180c2e845cf8c06173a172c63905c909ce31c8272807b18e401e40058c7200122dfc6470b7d186632686188bdf19342f745df8c9a177a306c64d0c19175e32885d68c4f194443045b98ca216e2312c6510c59181e32886068ba7193c2e946238c9e1902172c62905c9186631282e48bb7189c17245d78c460b92139c61904e500f62ed803c8ba7174c01e45c38bae00f2002c5c3000916fe2df80048b4723cc2d148c5802e2312309c2a90c250ff610483fc8fff00543ff48078dfe201a44bc2e9119d21fe2d3889690db10fc43f44ff831a21b2088c0190221044e00c8112822b006408a42e5840e0b92273c2a909cd0b1e15182c6843f080c10f44e585521392274c2a909d10ee615383b8876b0a9c1da43b7854e0eda10ec2030439009600a80248047)) (q (ReplayFast.packedGroup 6 0x6fc3ba466384ea06dc3ba45eb81da234a12fc20b04bd0abe07782a182fa080213ac2750e3109f6122842484eb09d43b84109800a17ac08442758dc609d43b2804509261cbc33182a1089215bc29285210a92152c20588f30aea0a2c0e881d31456204c4dc820084eb0abc29880450ad614043978663054209f413a86e30ec21b1c267849b02f2106421d845508c215bc3b487450a4215242a581f9040215d428684dd015a0a1c51d476183661d8437f42af8ec21bfc3718045055e05e40d986c6855f22340fc82af0ef11d8637180450e5e198c150854d031a0724054856f0ec215c251bc1a903f202a42b88341145523ce02284930dc61cbc33182a10892066c0fc81fb145e15d4055817d02ea0a2c409476d84620c4a3b0c1a903f20d045264687893215d2158c49905570dd42ba427b867615c2022c68705620aac022876d04f6146447987610e3205bc4c648f385620aac022876d04f6145428c816f0b561c643bc888d0dc50abe1578275056228da13dc71911e61dd413d82ab008a0ac43b685ad0a3605bc3718abb03f129560e4898884f71d8438c88f30eea09ec076868684f701143b6827b04fa0aac13a82b1040207ec0b7851b0b4e1de40e781b7154123ce38c88f30ec229543714abb855e0ac40e381d50ef216ac2d04a558e5e198c1508a550ef2151c0ea888d0b16162443d88eb03f6119c0a8828f0676259c02b881294ab01143b682ab055e0ac42d5851b0b4205bc0e381f891e71c644798a54955f03bc2e34a558eda10ec22f845908c61d943b487450dc60fd439786630542299c4fd8aaf06b20da4519861b0c4e295431986430b8e139c077805b084a0f6411883b8955f27ec53383f50e5e198c15085750ae22a4c24f854b102629545194aa5842223c2479c3cd0ad601143b682ab056216042d8851b11e6117c3b248f3906a061c3634891831a2aba3aec211082112d603b8328855b14fc44840458eda011413d84b5154a12140d987df0dfd011e0bb85de808b1db4022804702160ab42bc8774855b1c6436384850e5e198c150887b0ade21842ba87790a4a152c2d5876106d21b8c0cc89fb1466074408ec1771025011e022876d023a046c47940458d8e1db402287750d8e09f413a84d10e320ab422f84850eba011c479475d890a0abc13a82b10dc621ec3bc85ab0eba28de0e381c914b616923aec7610fe61a1a156c719055a12143978663054215d443d856f10c21de42a585ab0a7e1d843ae86e30f960da451b8ab98c4e05c40bb85d4855b117c24288f30e32011e0b782af056207e443d81c70b421de2022c76d055a1da4242827b04fa18440db86ff0e321b8c02380450ee1011e37181c9031a12142d3877915721dc2022c6ff0e32011c02282af056206340e481f30b421de455cc553034e07e4099886c855b11641564ab7857a141a55ac2df0f992ace2a3885295631eec3cf85ab0f652abe0ef8198955b0b7417d42978a3a0a5c28b4aab84220bf2554c03d0c9117862558418810317642f08080954f127c1b485748bd312e4255899881e317a40784a6b8aca1c32314c62914d5257e085895e954b13042578998954714e420b4a9d8f562a461c2857e930f25c44c34a5f80de2a724fac20513e9296e2b285610ac62a82156c2ad056210ca269c36511d5132e265827909a528ae0be8a2a8c570a9c3154987854e261a529c97714b528c61018a90926f0a9c49b4a278552289a492c2a3124927b61538a3092070a9c4f64327854e240a16ac32705a924ae153892a93eb0a9c4fa49f18406297a4e6c20713e1271e3bb89c6938b1dac4e248c98d4e273221ec43d119123ee29e88fa88df152c23748b9888222e2528c53f14a122ce1ff88b292ab0ffc4aa4237803608da425c45714a5132625b884a896b12d426449938962264a323c5610c8d2466201891895431bfc1404a9f8ee20a02535c56714d514be297853102ca05b424149a585c21714307861b0466269254ec37305f5267603e899c9537148c2b74a998ef20a0254bc78505ce1e4a222c4450462285e50b831693eb0ea41d289f4910b08942308884925b11044964a9585d60c2a549c2bf01de0f6a3f3c44107ea1f9a548c20f042a1f6a547c3a910a6148c1894a8d8a8e161a545c3f5021a10a223ac4d7024e11d2544c23108492a1e1c18352950b0db42ba4a05940a0c22541c49b10f52a060eb84e30b1129fe073867694fb0d9c53dc1c10d3908b612f829b045929e638d81790d9129de2fe861a9277077c49d4a7582f219e2539c1b70e1a073c3934a71877a158c2cf4a6f8a8e236a354c6a9050129b60ea858a886f150422d8239086d29ae2af8569133126ae2b1853f135529a6465856c94cf1524246856e85fb0bf4293840a94cb0d6c1d283d694c70af41e949cf87ee273a51ac361146929861ad83a507a5297e2da860504392976085812294b7053c1ed83d700b602ec2e14a598bde170a52bc3c10a7e0c7a52ac151029a109a41dc5a70a7a20ea425c4511095276e22889da94a713ac2018912886313ac201843091d311444744a2f945e15ba528c3c10b56166a51bc86114a215c42ba8549094a28da528c35906d228ca527c4f10a7a166c067859c80a3015402883d88bf7118c28e45df83a2074c2e385d30bf6177c1ac83691456186c0c088618a9212442b745df8ba6) (q (ReplayFast.packedGroup 6 0x2c3427285f30c95005e058801683772bf40e181bb15fe1252588c6f90aa6258a56fc1bd0d7912563df897883772bf40dd80df00de253c4c189710dfa2bfc24a86d895b3173401249f393e622fa0e1c50109bd06ee0dd850109be2ccc53f83cd15be19dc3df81c303f205d456c41bb8a02137c56f81bb0ced2b7e33d8afd166607ec566867d0cf62ccc5828b1715be17bc4ad8b0d831a154c5a78890960702d4058887303352bf628081b709bd131622a84c495b32c5c35f86570aa6162c569c1fb03f2015c5a949a585be269208ec1710239004e03680128ebb11343ae4475891611d24e7cb171621208e2a388228027085400942bb85520aea2aac2a31605082610489ce88eb155423a490d8a7e2432497c01b125d272e0138afc8eeb11543ba48f38b5223ca4c3c53f15b125ce29f8ad291ff14f447f45e9896e17a23ebc0e30401137e3eb8b510f6a1bcc339873f0ee62cfc24a84df00e207ec5668b45010a232e47c819a892b2cdc53f83cd01be01bc5ab849500fa01e42ec863712e6162c58683711195137e59b8a7f079a137c06b89ca89bf261c26f4b5781be01bc0434b518d2e1f5e5a8873b0ed619bc5ab864f8a8e162453f83cd0fae07e40a8864e8faf23ac1ae836f0a8e23942c481f903f60ecc0a8811d0fad2d5e5a881d50ddd2d465ab8b50966f03a459b4b5983661b4a5abca8313c22d560ea808181021af25a8c5470b122d442b748238a9e154441144df8b12162c26f862a9047148c411498583aa151c44681fb130a2d523e7c40b13aa0fe43e786270bda044a5a2c0d716892d5607487d496a702bc07849a381ae268a5a8c50503f12d3e0d38b4d81fa044a5a5cb050cb10ed61018209081500ae31d83b4802700ac083801f00251c662d68718941b05e45064b438a62120a40dc46310352cee102820908492cbe16f876c8e3312dc38c89fe84bf097c2054af9836e2be258fc67d036619e253fcb3b163e29fc3d04b1f96761ba459d8b1f165e06d4382818d16861b340fc854710ea04d42b74b49928207ea5a3c8eb06de0d740fc81fb02e2035c08e4b4581d217525a1c1bf037a2cbc3d0495f9122257c2c44b41836e1bca040c1bd0d39005e00b8080967b12ec28f4b3b96762cf42698b3f83aa1bca59ec7f309a61a5a579caf30a352cee59d8a7f94fe07040db86af129e1c1258fc1d50dd1261e2928523130e06644ba8b1f0b19208e41188ca967729fc59cc1c1036e2ce457f8988967303b434f81cf03f52cde0be81fe8b9f02342e782fe92a325440914b3588ba14622e7c0090b9d29fe53f8b3383aa19ea53fc68d038229fc0fd497b92f629d60e781b70cf925ee0df8a7503f1055e0ab84268b9f0bfc1ed808d00aa25ec12482c7004a173c310411d90c20472598c05101152cbe4f086ae85a30b4428c4b2d803a048a595c60904392ca61708094955b14ec1aa8aac964f0d8c15c83da9573100420c49878a46153c4c34a3393f62ae45194b2593f6218408e8a32964705dc1004a2189b62882509c2e914252c862268878963f056450c4b1d846211543d6484788b2211a58dc22b14392c662258497057a247a423c3ff108d26f61d689bc962f0aa4153858c962b226411d4a638752298a501ca030b15249641587228577249427286130c960aec2e3406780ce145a589c1b70e192c465138a190b112c3e06881fc961b16342c58551144d2c2e2568758961303bc0bb81fe95870e145614b0788a613161ff84c4955f036c5574b05802e00640cf4b0380b203c257ac05715e92c0626a810b08652bfe0ea81cf0db10bbe108882a80d70bbc035429590c215c414a85d495fb118c16b82608ee30e143b84afb816e0c5257cc1b30da92bde112845d04b92bd602d83d895e70acc1ed4af18c86139a577c1fb03f2015c0b880f095db16e42f6811095d70c543814ae9826a1032573c205040e1ccc1d4831295cb08c43524ae3802e006c18c4ae18a9a277a56fc0d501c6170a4fcc1d913f124be152892e942b005c00d88ed0ccd26f606d83d68bcf26f42f340978ab62852035c09700d513262d384c895bb0acc1274adb8966107247fc56111fd2b662b183c50b491f6622c87d895af1b4c26084af153d2b5625c84ab153d2b4e2b183c50b35019e03382da95a3045c0244acf838e07ea566c1d102ea07e2002c0050c912b2e28a80670a2d20a61c48a9e899323a425b84c90476095c4144ac98c7226e2563c1c709aa0e842d049d788ce275a486c4f108b2243255ec37f157924364868a50956f113c55b492380ee248a562c4b9153d2b0e1ca82808cc7198c3d2844d0e9d2b06145824e8cc7113c224874c872f0bcc3318396957f158c4dc841a957b0e241404abb85da0d4a51dc32f07dd23ce1c788f29373089c1404995872a23ce261883c9113089c263841e90bf13c4528483f8b5216ac3da482989e2115c28a47e38e4a12b44ca47d18b4e265a3bcc4f500910b5637f82d487271df41c986aa8eeb0ffc20d4771872a24a23b4c63b07711d963e683b88d8f0b9c3634045808a2222140c04505011d8602288288e8b011442f4183808a060a38cc0450fc5012602280488dff01143e846e3907e0c12363c32d0f850e5e3c386b9072e0e1c4cc466387320e141ca86a884eb01f450b4045808a1c6433186ff04ea1b1c0bc86e30e5f07240fc427584ea) (ReplayFast.packedGroup 6 0x1c6438188a107421a1a38cc5ab07821a1e16783910b420fb427a86fe8bff1bfc1c887f08103002c0c080810ba322ec38845678b56167c2ce83c30ef1020604085670ad3072457086e88acf0204005865b0dfa1be436c870503a2074c076836507b62634237857111e2016c2a48a388103159c50a85690a9a072c0e681c913b211bc2b889630dc20dbc040815390c204740a945698ace285400581c70dfa1be436c870303a2074c411856909be1c2a2b4c69f11420e842d5859f0b4214f427a84ed0e12201c52086fb131e03cc07a89068acf071c42c85ab0ace072c0e681c90dc21b7432c84df0ddd159e005865b0e16142e37e86f90db207440e984df84ce11bc244828d9456054e4e088128017002c0e3815304971d7c123c0ed12ed054e0c08777054a0a9c50f875b0aca09b41358265007600e401a82a9054621642d5876b02a606cc4d7415382f2126c28540378bb2170c2ea86370fd223e41db81010a9614b2005c03701be2dbc01b80e901ae060400585650ace15a433a874115320a0c37a81d10baa11bc4308626801700dc07680df001611bc430802f049609f2005c03703ea03b407480d701be06840e38181048e06d438c86a30caa126c451815308de2184017861b0ba2002a123c03701d2035c06f81d108de21840178b7c82831ccc3338812805f0dbc08a400b82860504005802e806700cc0ad850b0a12091c1624037904600da13ec1b50d39092e0c081d3114201f41db88ed0c660814313421f956221643c94115894a15d2080c101033900de343820110d206040bc8177051a06842378861124e15c42ba8521094a128409d81350bfe23c401b80b70406022c04382730c2a001c26f85f10c92182410f811509ce092c13e4927924e218423781a1038e0dbc2ff80b7017621dc1b28718924f159437a43798e6a1d0439983790e751c660d081b516b21aec35a83790d5d17fe0f688a30e3217fa146c1c703a6260c2378861124e23c44db8575051a0472493c1770b8e18ec0bc818106ca0dbc4e183b7138e04744e288a10aca0de4399486996de208e400852314bd1a1e0a782008cbf11bc53383e51025127e24f857489bf11bc43481030fb50f961b7821711e10de62d5885884cf0dbc34341918d761abc35a86b310be1ab20c0c181169607ec06b80df03f2015c1bc826712ca29fc1e686730e1e1cfc2a985890b16054441189a3168a01c43f485e30322249c0d44181969607ec06b81f900ae0de4133896509be06ec2a388eb10f623942c4835d06de12141d084d502a2119c0c08835135a29fc0b78b3308be20bc28b8519083222cc1f28539047a0c7c50a8b11023906063ea81810cbe29da5a5caff06f3099c1bc81fb01be2d2c5aac1b50d712d2e1bc81fb01ae037c0fc80570a8e23ac43d858906ba0dbc0a8846716f90de60ea82670de62d2c1bc826712ca075c0ec81d511d621841ae836f16aa03a45bec1b511912d5610089830dba04725a5c37916a925964b285470ee50de613380df13c209be59f81fa84cf06dc57f8b4b036e2df457f81f914fe07ec02b80d7079a25e40b88b170ad62d143128823010a2dfc133826f06f226da5bfc071147a232c36c81258322049443a4823962e25c44114b7d836e2dde06f8aff03f5208e411862b0b152cd62ad855d05012cce1698b348e33197c31345f38aba0e042f9464f8c9e02c40dd86930e322dda327c6850d02194c34b8b330c9d2dee1118b6a81631a243478b33016127261ae89c8816302c433d4ae9838219da058c98503762dec0db81bf0cfa19e42a9818d016221d41fa843f03f204cc5744b7b8d2e194c34086850c9d2de645c813b05dd193e0dd864e96ef29fc3444b598e0606d43564a738332066c087810d118926165398984968f0d5440149858d2a26143cf87f3039e1c345a381b50d6d2d1e4c2879f14de1ee24c2cb59130a2d1c1988b7296eb2ddc198845d10ce2dd4255882896ef0cc429c840110521f0a5bac2eb0f852dce23089ea96b31e9c34a8b590da61bc40ea81bd117a1ada5acc8350f712d1e3c28b4716b21b4a5a3c7b90f0a2d1c3784a0f8752283a5b8c305044308841404a0d89b628324e5c2d3139621025b7c1b503661a6a048c55301220eb443981a8930b2614539c1c10d6e29cc5b74b6785ce2d9a5b7c8bd0d292db60e787be963b063445f49858de207544c28b6d0da62d643c2830f16392d663dc89e116b12db637881d5130a0c3c5b68785163b2a5c34a87f303f61e7c06f8b1c96db1ee45a3c69503aa1dbc338873d168d2dae25c841e93af21ec475828f0676275a58ec6b7065620424c2c6f103aa1a544c287510f2608ec5218b1d14862bf411887ac96d30d645b04b6786560c1a5b2c87b11d621845b1c28f0c2d2d8625284910c3518e62b38638930b1ee43d389850f3e20d453786d316b306f435b49858f4e1a545ac870d039e26143c286f1031a22fc3c98a970656280a4c2c7b90ede19c434a86f1037620d44b7898496b31ee43d3883516b12d7e2e9861d0591105e25c841696bb119c5adc3fb0849290e03e8a429407154c50184fe9487290c45f4b5383aa1fca5a8c8110d692d3e19d82e306252c060ba89a295fb01f44f98b01033d178620085e090530dfc41445f38b5a265a0e1c447087e1d3200dc01b003210a2058c18d112221d42c4815908e6)))) (q (q (ReplayFast.packedGroup 6 0x4aa2cac6f10f3e06d4386818d0392002c17a819a8acf0cac4f44495831a07240cd43238b3a29c42b384ed03162b1432842d590de0b5217ac78500ee01f43c98a9706562082168c3670b9d09660b8828283030b440244071903e0964194401785da0f14191400b830201c400587bd092a037c17a400b80e206042ca86bb0e821ddc33a800b092a035c0fc8017037a1b5a1a8c351079517ce16b88808bcb011428d45e3829204b2038c0710b2b037c24ac00b03f50b3616784f108b20a5c2d085150ec21a1a042c2ed078a1fba038c00b00e22d240e08084855b12c414041919326184425687a48213030c0f94071810a070435b80850382002c03884950d6901c60c080850b52070434e86a70caa1a8c1e682cd001614042ca86ad032214fc1e08a5113a613542f286b107ea10fc2f18425084e01c4117810f021a0ab451e832f168a1a940fb82ef16f204222f2c8f30be61aa22f1c5a90b260fd421f86a5084a0cbc11782ac8b2b070400588bf036e063434f4593889a0844555884505fd11ce1fe842708e6040a235c5ab1215099e2d582d3078228ea064c637076d025652781f2810b025435c81b50ee619cc379873f010a1c3a04ac00b012a1a7435186550d4e07ec2f280d70d3e11ac5b740958c56002c0c081bd01920c3c50a81fb03f211bc06b80e9012a1b7437080170d7903260da8593037a099c06485e28b2718ac37485e50e0903262d580c884cf002c13385e50d7a1efc37742678d7e1efc38540c98782164c06485450ac615842ca8267127e1de4242856e84cf002c2f28a5b111e0e42064c5930782099c52885e509da13d40f986ff01920e4438c893e8bc7199c3ad87330dce02145ac459390b220042f28592812b0c3c50a807d148622840cf82a5076e05343264085831a002c0cd8199133607ec0fc8085029a03a45a285c70bc626840d4809516520d0417d477987220b3c3b0851a8e330bb454345e5831a1534005899b033206a40d381f908de15bc0a680fd08da04d42f24687853a0fb2133c00b0e1e1c0c37c865b0dfa18ac38281fb03f2034406b82670e1616ac528868710b205b4064803f120d1a1e29f83c10b361a7c2768391100e2aec550462b80161fca1c8c391132117fe37f87f1070617fc343426784ce11bc515446b83f2005e017846f0239002e0c080170dea0724388800b036e1ef2141c0530ffd092e25e86a8845b1c140e486e883970b7449e41198262059a080c1c90de5005e00b81190ef2072c2d4822d1086028438c82a1061e285414182df001606040e8807d0496228447685d50b8e081431d862b01da2c9c45b808b13da01c408087ff08d611c455b462b80fa0b7c31583b700e20d14080484385be0c3c4a0820102f2253442186e9127a1a72421c1c900fa2d5c0d9869e845b169c16f897d127a070435a41cb839608b40e481c105be06dc382893d0d3d08b616f86e9127a29ea0e5c1c10396210c11645d1836e1a7a116c5d10d39072e0e5818103820b340e3822d1087072403e81b716ae1a7a116c30f0a7a08fc29982f30d3a1bbc037884310b60e042f983bd06a615fc2d085130a1e13d41f683e9017e0ccc02480270459216e377893f095a20f41aa85bc90870e3c47041cb8302070416681c70b3e167453883a111421a740e585d181be06fc2e841cb8dde13b40e5893e8ef31bc40e48b128233046400b42a181d20a821b1c2310ea5046600586f303921c3c03e8118864b07240da870e82332d5c5aa40178232072400b86e6839712f41c7883c802f0c9408c81c90396005c1b140a385c20bea00bc1c703020b3442d86e90dc21de434e806f01da230c043817d002e028a3bcc85b0e331ba407688d315bd174646986bc86c7071c0e48181059a216c29f86ef0dd2169c076859f14fa0e841eb43258232072400586f282330464005850b038e0c94387870310b61c14005870f0bd606fc35f4325823206dc192800b0f4217ac57c432580160c940db8794864b002c28581c710b216a457c81b5049b05e43aa86b881470d9c0514119801604643da81b70e1504660058569049a1c3c37e865b023201bc0e0869e849b071c00585690ba20934125811900de002c0db8b54849b19a407689828233071c00585d10a1614fc08c87050e1e03b42d3859f0b3a0e841e284ed154212f442183d68233002c5a0897103a607440058719023209341b1821705fd09360768181040202341ab80530bb2174c40987d50c6e187424783b907b20b1c1268aaa8233002c38c80ed05e60c943bc81b708be178400581c7133208044c3816f09ea13c408c8950864b14fc1928779836e1ea2192c27708be17a44598419083e14e41118337047a255c1924719836e1e82343c4ed05011746285883f10b215a63ca81b70e05142e2ac85650e1d137e27885a4851b02b44c54283816e02ec43b41418a9615241464101947a23e4080852c81031d6c0a0400b8302002c2e880810506072c0e681c90dc21b7432c84de85070204005865b0a1502061418081001615a42a289df0e09164e52d871910461a7a141c00b05061c2c0e486ee850702042b085630a8a002c0e385ab0ef2072c0e681c9127e1b8436e865905060b3c4ec869d08de15bc3438153090a0f0c2c986bd0307060c28d48018ac2158c49f871910461a723bcc5ab0a8a1b6452d88010d3e) (q (ReplayFast.packedGroup 6 0x15d41aa885086c7099c29f836308d71b3436286c30cae1fcc4c681c70392177c35f8af50aca17721b1c36301da250420bc42b036a1c121b1c0c905ce14fc100898303f605dc0e381c903a605042b2859d0a76135427883f3076e105c0458087000e0d8c3fe8b3b084a043415287ea882f14fc2b282e70a760fcc0e3859d09aa065c1b18426876f1e6c39c87670c550d8e2b2853f0b3a13b42cf83c5050213c4173853b087610140c7cac916d5050638286f90dfa18aa01bc0370de61b5413381410f2a01f43398773076e034406f86b9071a0c940fc8a43117e067c3e48171031e0e844d183eb0bde0cc41b18112876f1e5403e86730e7e1dcc46982010116021c0fd87b502ee05c400381c703a6170c2ea828311f209040ce823b0216220c30887ae87230edc15282a706310b561028207062d00de1338141079a160401b80750d7a1b44365807d05420b5456686c50d86195c10081fb0392074c35f85d90c6e09ec2b78a4d146a06d434d4075879a160420b80df00ea1bbc34e849b036a27f42b7407581d2035c06f83cd0b0210ac1c880c9036a01d220bc41711a61bba20bc0c9040207ec0bc817703a619bc39d876b082e1e421c8c70b0df2196c37e8179072100de28080370cae1b1435e86cb00fa040c16ac0df0d3606d417a86be8207022c10081fb00a607440e987d4806f0f3400580370a9a040c06f842b0dba1b84373869d05aa08ec36f88610ae215bc25084a50dd6185c4748b4f04621bb2215c54d031a07243fb41038a9a257436e86590dc208040bb817112de15bc2e3848509422d84375833908be17844dc841e806f00dc06f80d701d2040c13e86d882070f342c08103019206d438186f90cb61bf420bc07d076f17642e3863704f615c42b78b61051b0b8c19d831484f7148c2a583b70629040e03a80c983a205c40fc40758caa218413d8269094a2a6c064403790c2160456780370cb21b8436c86e7036a1a74100816f02ee05c40fd88a3016e02ec146808b062a001c00e852b0a46149c2b8856f06ea128409d8135139a1bac081845f14b900de00584170e06196c37e807d040205dc0b881fb010e022c0e98037000e170c0508074882f06d459181fb006f07440e98861079a160401b84850942129413d8a35135a117c2f0882f083e29c44dc427b8d5a232403e854b05c609ec18a40378ade15d429285230a9626d40648375010201f418b808701160c5410282a5000e00da064c6ad0d4e01f42ec80c906290506235832b07820b9c40f853f0ace20442158141157a158442c859b007e032c0b6804882830cac1e082e7103e105c1f480c1028110ae1e0853f0aca21642cd853b03de11f421584fa88d70cac1e082e7103e14fc2b389d3157a105c23583e9018208f416c8ad11219099e005878704ce1b9400586c90e6219943ab862b0efa16ac2ff8782852b25bc14a464b8972147a133c09500161e1c36487310cca1d5c372862b04ce17fe53c83919152234c06b87bf03a22d142fa80fa84cf002c3be86e50f0617fc380818d039222fc0cc877b021614fc1e0890d13a622f40fd86ab01a20e441338759047a158c1c180848bff002c3c1877d0dca1e1c36485ff10c2192c06f81b50d55192e005877b00fa1e0c39886650eae160410081fb010e022c0bb8171038e074c00385d50b8e0a0c47c864b04820674273823b0216220c3c08231088e285a315c0ed040205dc2ef87f28bff159400583c110b229440e381ef03e220642ff88bd0d5512ce2598ab88b9f293415544178656245204ac0950de206f435b80df082e07ea16ac46305a60cc41c682d48a23118c1128900892b2cb40454417839206cc386421f9372105a0a0c06501ed025604a8141043e1ada17ac07d09290b360c6819a843f1bc4589809b81be257204ac1410da61adc4d487b901361e9c36984a102821adc5428094823f04143f440958f661adc378800b0f0a16043cf8ab105ea047c3d684f10fba087c04a823b05a60cc44378841009220a42b08a4e812b13c429e88fb11c610cc3a2853513ee025210fc4f10a7a0f044b989d3059a2a7a08fc6b705ea1604558879f0f66002c3c28421043e1d4416983310a2208fc4e5881b06fe047c2d145118a7e0f0423589d31051087e210800b0f3e090411e80130a22173c0e48a6b043d0bd6005879f05ea1ecc24a845908c61c343d68751047a144411885650026087c52145118f0a1e4c54b832b14ad087e005879f05ea160406f873d0ede19c40e381d103a6087c523810d0fd60084045409b8282002c3c286d30d6e1ee4378873d0ede19c428884850936124425287b30136117c2f0841f13720ce45194611821a1fa2288c6d301be234c542809a8647059c28881b1083e02744dc409b80161e143d9845f0bc20c8c2c0879f1562026a191c535157d026e005878516ea1d4422f85e110521bc417a862b0f5a0c8c29885330a7e20bc20d8793137208c41de8353011e026c38681c9031a15340d4409b877a026c30887dd0e8a1682308c04509ea144c02483ed00c2048c0858a448647002c3c28b750c561eb422f8323038e1842315c8e910be08ea308c75100161bc43c28421047a159c3c985cf8462290a2cac2870c2d0abe2ac87d0828f263415785de8283165437881b50e1a07243f940fb90c2126c2ba856f02820a440a1814701f6) (ReplayFast.packedGroup 6 0x11c0da86b2808f1c8c2b581a70dda1a4406f81fb03aa1ec40d980468b230d942ba44f98b4e20f226fc40113fd069e391870909be1e6c27c87230dda069c3d7838b0392063434888bf16ce1e3a26fc7230dda1c240e489890e121c8c37681a709be1aca2c7c54b06b215b22b3c5531029142e03c80d3010d14162508a2e83c7073c4c4406b80d62622048c1e30121069e3b3866d015315340e4818d0e5e07ec0cc81a70152053402b8a59169913e63c0800b0d21137e0e087ae8913126c244856f0aea14342a583d10b2912062b88b690add11b64a381fb160207e21a0c44704620d02218c3ff115d10b6430802f08de1852215c36d06450a0e56682b1082e074c1414417891228d4158881314561f5a202c56109f1025604a87ba878f077c50143b78aa618fa0b2c16509050e462a6852c86c70e845254351804203ac045434180fa290c50b8ac706310c960da86a08647126c2ba431d86e6245a16bc2d70a390c6e2a388e50b1207e443d850513ad0b062a08a08856f03141a842a18c9e1a2214cc56f0ae20a3c5ae84a6816b078c0d480b50b150a560da8676851b15d41b486148513135c5ad4283946a07e40fd80d5145509ee261828083c3191c3f088fe82ab07840d381550b11093613b827f0999081e18a831300fe24ba0f6c5870b1a053c50c41a188be2cf20c7c0ed07ae02ec4bb89830bb218dc1ed83b90bb218042ba8571051215242a6881303da01f416a406b81da0db4475898d029e260c46e8a350aea15c451283db12ee0a2429185490176016c40985d91146081431b8764806f01a40358036830312843ef4153894222920a5ca6710c21b3a0a3c9250e4105062b18352825f15342b781a7035215c4236834116c5045e2a68a36820715342b781a7015207e40a581350fa903ee1188447085101d615b82c1139d01ae07d87a9012a099c36a8103107e01d43d786f30f4203b40fd86d5040205c40bb86730e7e1dcc2ee832500d617542e181170d7101d63da80950a7a13c403a86f281f71b5407d810382f2234c06f86b903f20c9437940fb84ce1ed408188e901f62c52081c83f0f4203b413387af0de61b54339873f0ee6177410081fb02f205dc0b881c703920c943da883f0baa170c387850b0d72117c3d08103022f1e5403e899d00da23e43f4810d0339040e2f0853f05ce0c8c4c3818f050101ae379806b0daa1bcc173853f0f5216cc28080750b1e1fb2035c53f0daa01ac2d9850109e203ec3d480758f4203b4339873f0ee608041b1817100ea0d542ee81fb0ba6071c0e483250c3a142c35c85a506b60dac1d08a3307b2123c1638241089a237c10589d481f70ffc45989ab0bd101d60fd83d7038e07241d0850b0b4901ae173832b1022093441f4069806e099c02386bd034216ac03a86ef05ce0cac0bc88110eaa1a72023c037008e01a4365807d0d8a195c2c081470bba0f342d586d105422b3424485d90c6e09ec2b7857109320a344d74069808e00dc2c082070b5601d2023c26705ce14fc01b80470cae1b0c36280690b661b3428080ed04021fcc08181c70392177c03b86bf15ea15941d0881f06520cb408b406985ce16ac19586d10bba2b3403488110d3501a624482a10d8a1b0c32b80df146a08042e789ae808f099c01b80470b66011c03487f3082e2d22034c04700d203b44a081b5045901a60e481c7012a21842ee80c906c6140402382e70a7e1604100898302de05042b2853b04fa03ec196828302a6045c0358069063a06c42d2848109ea04ba08bc53f0636137c11e406b8392260c0a080c905ce14fc19483a10b220f141e38117144a01ac4bb862a80d701ac35141178a7e07244c181410aca0b9c29d83f3052a0edc22c891908660a0408b83bf03010a562138197021a022c0438007112d0a0e3a581678e5a1d0c3154153888e11341db83ff0f321cdc3b1862a81f714fc2b282e70a7603ec03481b109020c1c4f381670532261c14040fb8b0214041b180c90bba21844c1827d0a7e1594173853b07e6203c07d822f076e08f40a9842484fb0aa455484e682a72dcc04a89830ace10fc4bb87370c5503ee29f8017101e0b9c2b2853b08b210b4218885105020a644f340478b560cac17383c1103e01dc2ee80c906c6204402380df0d6a1a9c35186550baa17d4215817901f5011e2ee80c906c6260c469808b010e1cec3b58b51000e17542e38a3511f216e40a98b61033a03f407c802d028900de1338037008e1b5437987a101da09f43ca807d11a61ed4339873f0ee60d8c10081710f9607ec04580870baa071c00388f90506067412085b9047604343d7845911f509f646987b503f614fc0e381c90a1616742cf84ed078a0a0429f82e70a7611f4278840508be063a023c037008e1af40d0c6e90fe626340b8817701da1b8432c86dd03421b644fe829483431b8432c85810342228c05d87f904f9011e01b8581008e051e10383910cae1b0c36286cd028e1fca1c8c2070cae1b1436586cd00fa03b408142078bba03241b18207072117760e9899e840f03b44bb89830c560814103846b8f9a1cca1c8c7350cd21e2c03e839086c703a45914047806e0d8c29f846b0bfe072402385dd01da1c122ffc7f30f7e1e722eec047036a2502023c8d31306080439d876b008e1e721b1c03706c5159e173853f0aca14ec5b987990942))) (q (ReplayFast.packedGroup 6 0x15842b1828107120c1a353c0d101be0fac1c686a686431dbc38b82470f621b2c3b5896d06420e2c3e6878f0eee1b1629f83c113a50c8612387170f620c841e087770f1e091c3d8832107761b2c4b6876b0e3e1b141738a1d041616c43a184470ef916c637685b1095a15fa3bec2a50546093a190c2470d9625b43b5871f0f621b141f583e900ca0b4c11e832101821df442a80f68efb091c365876b12da1c7c1f482d30e861b1438b826d04d6099401d8039006a1d5c3be89ad0f1e280238fc717048e1ec4195871e8f9b091c3ddc38f0f451b2e3628717048e1ec428087bb0eee156429f85a90782167c2cd816d0d9620f41c5871e8f771c5c12387b103761d5c173838b0f670cac1834247848e1c5a3d8c76f0d8a09b41358265007600e401a87b10eae1ecc21d8447088610fc3a1876b109226b23d9c75b0e0a1b123d8c2a5054e287c3ad475f87160fa416984b70a261b8c299859a8e0b0a9c152875e8d9f0b4c28f46c58d0a09b401a803b0072099413581c111921c5c0df86c501be1b3c469876a8d9f1c1438b800b0eae1eb43bb853d0ab2169c278866d0d9e166c2be84bd095a0a0417483c5077a0cd437147ad962e1b840ea87168e0b1eb438b853d0eee1c1437047ad8e2e1ebc3ab87ad14260bac184809704411ebe38b800b0d091eb61988247848e1a123d1c38105011e861e0859a834f26cc0d34011892600423c5c1df161900ce0a7803282ab154c0aa40b58aa602d200cc01915d9087e13b821e8ddb0cc437645b186621e2a1f7c45f12010e4e1c58392879b0f342d84337879a0cda1cec3cd07390e6e1e6839a866b0f3419a42db879a0b6a1e4c3cd0791019e1f7806687db0fb403343eb87d6019a1f4c3e900cd0fc61f8806681e703cc03343bb8776019a1c1c38300cd0e061c0806686ff0dfc03343e387c6019a195c32b00cd0cbe197806687c30f8403343e787ce019a16cc2d900cd0b4e169806687bf0f7c03343c38786019a1dec3bd00cd0f061e08066859f0b3c03343898712019a1c7c38f00cd0b2e16580668b5716ac033438d871a019a07ac0f500cd0f761ee806687170e2c03345ad8b5a019a2d4c5a900cd0cc619880668f3f0a74503479d895a1e6e25e82808f3313ac44a45ff898617fa3c7c1ed0ead1e2e29b855b0aba1bb221ac541047210d238fc71f0d091e064b287768efb0a9415184410422093a3afc3130a4e1aca38fc00b0ead1c160ea8b168d670a9415484248d5f29e43c1428d94ce0a32346c1df0d6510e62c283d6845b23ac1ac836913f20472033c71f0d1a08b40de8066845b08b40d98066845b1abc11688bc80cf1a3438f80670ad61d7c21c80670e0a1e643bcc0470d9b121443d443980ce15ac38f868d0d9a10e43cc88350ebf01a43d144398d1a1c7c005877d0872019c2b5845f0bc21d7c3d185b10ef2121420f8161044a089c16d804108fe2b2a3bcc87b00cd1d7e346871f00ce1cd62b580688e0b019c41a86cc8dd30dcc5344669863e168411e84f08c5b117418044398dd21e7403384390ebe1cd433482830e3d10e63ce86af00ce1b340da88a90e090ac626a8438802311242b78521081610342ba82b10c5a00441b98b2a872306341c8477586ea04523b3c547031a077c4f084ff10f611bc01785e68c730bac31c476582b6139a3a5c29705010c0611289eb06020c2a39cc3ff0a751bfe0ef893080cf019c3cf46d389e2166a033c0670d9a06f4346871f12821c7c03386cd03f606cc116406780ce1c7c34681790dfe1b4a391c17503a207fa369c9410401019e34686e900ce1e2c38f87a1036e0bd4382413588b210ca033c68d0e3e1e8437f86af036e1c140338559129e1e8a033c7a1036e1c1438f86ff0d5e1a344a786e90f4206dc382818d037e1b3438f822d0d1a1bfc4a0800b0efa0b9c3ce86690ebe1e8c033853f0f3214ec1f981f702ee05c44cd8199007a042c2f887230da60004083813502251b4e39a875f112e29cc082891d0da51c8e21f844d09e210dc3a54719865a1762384c1d503f51bfe0e087a0826b06340cd81f710da01dc09a8817011e069237ec32d14391bb65618b708807156c20184eb0905019e280897f0f4612dc22f82af132a2b0c43f84ed110a019a369c50112fa156429e86ce8da3073406a81fa8d9f13c422c84cb8b3a166c28b8acb019e1d140af81f2886304c42654421865a0c7a023c431008d0b06160804683c3078402341478842051a365c42112851ace4af80468d23224c023468795fa011a262c4c5008d19b642380468ccf2c1c0234097812e011a328c7d9008d132626480468c9f1dd4023464d90c6011a21bc437008d191e4ed804682c310840b0463f9226011a31bc84b008d184641d80468c03293c02345ff92aa011a2fac9b1008d177e44c80468bb320dc02342398472011a279c4f3008d13de27b804689d713ac023453d8a7a011a2a0c541008d116622c804688ab1154023445b88b6011a229c453008d115e22b804689f7108427d44398872011a219c433008d10d621a8046885f10bc02344f189e2011a201c403008d0ffe1ff8046847f108411f447f884211fa11ec4210479114622880468a8710842a1435d86ba028a2e7c53f010916ce2008ada81d703ac598459590da004420541ed8016193a0d3ca2703da1422023c1a7008e06dc3d74047834e) (q (ReplayFast.packedGroup 6 0xb8403982f7055f04143c042298b862bc20f1c38b0afd03d62238a8880e312240fc40178fee005c03881c10f0e1e0c36481b511521c02065c0f5009101c635580170fee1a2438d86af0ea9005e37287f704521e2438d87d704521e242cc877b0a7e078c25b8247055e07040db840508be27fc20f879f099614e41cd84f5069224240f980cb002e01c419b44058a7e0e041e084048b331a2438d82290f121fdc39a8787036e0bd438042298e361b3438081cf0c22078c114845d0b3216042f0816105a61eae3f986888d9b18440f1822908ba1c6c2c08599036e1e1c2f0816105a606d4355806b0d1108a62cc81e30c22160422f841f0bc208a40b0461183c612dc36687868b3316643444601877a1b4a2ccc1e30cda1fdc2cc878904ce1c6a2ccc1e30cda1de43c341e38fee1b240f1856b0e360b643eb878885b320d43bf41e38d12078c3ff81230f0e0b643c481c1036e204c38d42d988b2156430886d30c020ef42cc804505b1078e3c381230ffe1c6c0e081b70d561c040f187890c22071c45e4405871e1f72091c71b080a160434487ff0fee099c3d587e101da07ec0e3812305660f6c1ec8355074215fc28985a082471e1434487e101da1ffc3bf843f03f6205440c874708c60fd428e84d5084e042c091801d0116065c37247e1880a1a243fb8267102a1ffc40c874705a61b3c3f0857d036e0ef41f48701065e1dec17a86e4902b101434488190e8e1ffc3fb816f008a1c6c133820101a203b406f82d307860e4c1f644058f121c6c344877f0fee1b2441a88150f0d057e0af815d1686101240cc71b0dca1dfc3fb86c90d1220643c38731038206dc355870101be004c0c681c9107205dc3b948198d9215ac41a80690f1120560e081b710271aac4a7870090230e3c2bf480f820e08542074801887e0fd4250840b0ade299c2a586a68fff1e0c3ff87010dca199439881b7036a1e1c35582830e351ffe3c187f70d921b943e0871a8ffb024c3c047f78ffe1b940d987010ffa1fdc3c184990dca200438d47f78a0206cc38086650fed201e1e0831e9003063433287310392045a3fec7fd0fff06fc3c347fd83661f7c38047f78fb61c6a3fac32f07d11fc60e885d48fdf06dc38047ed87760fa23f5c247132d1f8625e8b0a8eb3128443642d9859e0b64024875909de12b428b47dd93a61d623edc18d03921cbc0fd805702051b3e23186ce8fb314fc1e0859e8faf099c3444599878616643eac0450a391f4e1478467094d1f462a389308f870ba41bf87c28da714f436944218a820b9c21047cf843a182415446078c0e00923e6c8510581122610080ad09361424244815b082d1ec63f482a68f5f1354217428d808211fc28d4035806a0a32116c0350459004601a80108ecf00d43b34481806a1202236c03508d90a0e01a8282815300d40544489806a1222216c0350859121e01a8486853300d414c412f806a04ba3d6c0351289040e01a8102882f00d420b4117806a045a239c03508e5096601a82588c5700d4315478f806a2d823c0c0350fb5197e01a865e8efb00d45b24777806a2d7a3b9c03514e51dbe01a8a288ed700d43e74763806a2b4a08ec03502391d6e01a87d48eaf00d45194743806a2c9238fc03515dd1c5e01a8a18841300d410446ff806a2aba0f4c03503d103c601a80f08dc300d44d246cb806a1f4a353c03514611a1601a8a2a8c6f00d450d45e7806a179a31ac0351399189e01a89ee83d700d40f5461b806a282a30bc0351269076e01a81da8c2b00d44a345d5806a204a253c035094d174e01a86168b8f00d44a44273806a09ca2dbc0350b6d170601a85c08b8700d43134529806a186a1fec0350b8d0d2e01a85d4807b00d401e4321806a174a154c0350c290a9e01a85c2854b00d41fe42a3806a231213dc035114509b601a87fe84d70b3c1f84265930a1c9a123c8cd0a6a2cd42618265048e157c2a281ed0dee27fc02387250dfe1b6a132cb35098614d412388cd0abe1c044ff80470f06256c38d42478ab615744dc853504f61072040c529032a03ea01dc0350c6a18cc306862704660a2201ac0350f5e1d5a01ac247006900e619688510a8208e431b834b044100d604087ad0eee16ac3b5876f04da09ac132803b007200d415482a3054a26b4365850713a2121435388250e850a96190877305520a8c24984490a0d020604082a507821eb43bb42a5854e0a9434246a785520a9415189d1049e230428340818d4e1b8438280810dda0a02040c0810d4e0c843c08401095613b42b085a10906117c28b8acb0fea057c3a2812c8ddb0ba41bf83068d670dfc14040818ede02043b1843f07ea1aca040c3210d4e1b84382808108ae0b4c1f4806706fe0a042d184eb0ec216843c040818e861d8c37086a706421c14136826b04ca00ec01c80350dda02042a08b1b06fe0a044e987808e0b0b3c1c483e88ddb1b843b7844d054e0a94151871e8dc30a9c152832b0d0b1d6c342831900fa1b82353c76b0d4e1c5c3ad86ed05520a8c28384850e0a011a38fc313049e0b7410583088e2f1d8c19087730ed6124c4d986ed8d961d8c224876e8d971b2c221876e8d97177c3a1844f0edd114e22983ff10cd1a9e38b83210ee60a9c15486a7151a1dda210c23908411a9e342832b0d4e1b2c0fd406587d601941f446cb8a7e0cac17381c70b3e) (ReplayFast.packedGroup 6 0xdec1e8c7e90c5d065e11883190b7200643e5819716120d2a1e3c5c30b8214a432186310dfe139c1bd8439151d07f6118842502b2006209ec5c30b8214a432186310dfe139c1bd81fd15261dba079c3f5089a006c207840b020e041409d80f3027a16e407780db00360d2c12ac15703f1056e574869682af056c0ab413d87ea1134205840f026704ec10040f3894212142268b1907ea0814101873b0e7e103c127813b01e60d541e884f9036e07f404d81cf0df103ce250873f01e6070435140f3889a2a4c24783f500362c6407383db07ae03cc1028203167624b42078159027607f405d858504f903ce251848f07ea113400d80f30486103c083813d014a0d1c15740f387ea006c496842502b224ac273827d0c860e9c2e140738946123c2268211136e01ca065c53f0dcd02d629e84f10995024e19583c6810b03cc0654079810a02d404983990af601e2049c085048e024a05ac085048e024c4428770812715fc03ac1bf00e9021625884c312520214112889a810b15f425884c312520ba4203885d0af2091c18588270826021404982c10e3a000431b40938cfe0cac38e807d01ca14ec29e84ff0e55021641382e90e2a0214195871d0cfe14ec1a08542810b113c15e82e90616082c072853b0d7a093c3958231010901e635082470afe1dc4200835503c6106403c845f0e49021629f871c80f31c5434d867e80eb01d439085790aee15ec07280790e4a25ac2d686db00021c74173830b05ce27fc29886bd159101e636d8313008e08f449d872b0bee0bac1838335061614fc0428ac880eb15dc2bd81c10d421c4c32e842301ca095424b84490db6063417583070616082c208840b07e614841fa863703be01e405a887502aa06a4198813301261c5403a850c8c6f1cac29e853a84ab1c944b585ad0db601e6389865d00021c7446b82e70e2a0c2c33f820b00f2095224ec17b10f9122e26d82330c1e183424588650a12016c15c83fd03ce18da245c48b093a27d450882a88d7f0c2c35f830c8d83154c34646bf85ce0cd206cc44309b624c42928a210336248c2c6407981b2079c03c45e78bce13fa35ec18d03be154c0d489530acd108e21186c08d3703842dd45a385a60eb4363845d0b4519e62a583590ae112662498449145d108e2118499036a1afa211c69b0cf21af436186d503aa108a238c5ab0d89108e21186d6875b0cc43e141dd88e2077205ec0db03a607fa03cc07916060eb405e4009843a003c004808c8d87126437146578ec2019a24cc6bd0d86195c38b86d5022f15340e4818d0fb615bc24c81168e73227c3ed40b1801602c238bc6bd039225e433cc8bd0cf1108e034867884ab159c44883b702b21134590893704aa093c0108423046d1c4617387b28deb16a44ca46e3836e1afa20ac485082a104c3d7850689d3102c4ea83f509d11b362a4854b05511b2e12387388ceb19d427346c98656287233ac15b02a207e231ec42508520564088463988be14cc1748aa30c7226e230bc20b1529184e1c58331100518462d587d88c170b4c19885df047e2bda2e4c231169e0c5c3b685c300f629221c2c3850aba0ba437145c5870a222a2ccc38b0dc507862be81e0818f031c1a942ad89860ab2281c3bd07020fb2272c9790d7112a61058adc88d325d44b481ab8b8629220d2c1a50a4a06aa1e5c4430795101610784a308150f2e26d89310a42109a1d4c0bb0ff10c9619582e70a7e201a189c46106010c3e2cd859f0e8a05b408442bb82ee05c4153429187da0fac1698332851f0f2c1f6420786620b4c1f8419383261ae433b807d0d461a840ea8a4313e6067c211831a832719dc03e84ff0ba105160ea831a827f0b4c28a40fd920a1ca2075c3250ded000600080fd075201f418c822f0002064c0ce810b027e0c5429189e509aa10cc21d81e503ce2b8c075803d0c9217c449782e30a4e0c3c57381d502262d3407c820714c6289c14782910c2e0514365420788761394233840d08aa11643d2413f80020ea409f807d03260c5418c819d0a46108c4f241938a56064c18a413f800203f60ea867e81cb06dc37b403183821ed2000ca0f07520c3c5828ae70f92214c2c6887300fe148c2a8854f09aa0664189810b02b208bc2118433057610ec1e98031064200f410387170b9217c414582550046000408940318752214c2a88b05061e2b9c2c6854f0f9201fc439819902b2148c189842305760f4c1ec810b09aa08bc219843b156600c4202805101ca013412a828b0c2617042db82a90a1a18c431e837b0422084c25487e901f203f409f404f809a013c1ec403180620ea41878ae710a6163420285230aa2153c18982bb046a0f4c305860d0b861914147850d09c910161d48af487f30a8c51f834a87371184416437188d2119c07a435f85d208ae183830b066208aa19bc4a10ae904be11283ff0835026e19b86f50e56026c38881b70f7a06cc0da86d706be1aea04dc699025e1ef40e0809b0d7504be0c681c90d321d043f9812f039222f434c435f8dea1a6406f82010bba03240bb867507fa1d044308a350f1e0aac4e343378d32002c39542f784620fd41088b2f11da1f9c21288b904a2093c05c815910f2140c13e426388c60b4c13142af8946123c157400d889a08442058aab0822275429383f9001a0be42e2835f06e214a2039c2f905fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8b424086ff0401015e1508697077e108c2a386530d020c6c02b867707a606e60e781b90cf90f4e3b1858a8637151c54081d70635015e340865305421a5c1df867b0a8e07541418145111a07ec54080d500ae1d6a1dfc2a10d2e151c32986810cf6075453680c903f6094c06a87628763073c081c72f031a05dc08142a185420ec429b884d077e0ec42af867d0542073c2a2858909aa162c1d0884d071606fc21183d316da1a4a1e9c5ad059e146c1f6816f161d0f1e2d6899687630a841c5897b0d2616b40f184ad097a0a0417481b70cfa1af433d43ab8b66108a1d3c1d512610d161a2869886df0d542bd8af2868b039c53a81fa864f06fc21143118976108a0a8c50d02a2141a172c39509f10b8e171836911d50b8e0ef818d0a9a1f7c33c85e68593002c34742bf8d16002c3bd42ab89361422153c3fb08e909c61d58afa84ab02bc05587c884a707e40bb88610e3e0ff451a878f055614a207dc2310a42148c47e80fa84a307ec10081d3023908a616985ab07d107f60ea854710f6239444688eb03f6259c252833b023906062c884a5092219e43ab41158cf203243a183690229048e0c681df10e9044616987ed0b6103ce1c58a1d0a7e0f042d4880501b7095c1f4409386de082203fc4e90a1101ee1fa8211042e1b8202cc2e7012500d6010825300b2022a011c3f5006a0fd4226840f0462113412887e7046211341fa842502b2041400c8023092e102a011c23107ea113400d84250816093c59084a30c6a1ddc3b680b9062d005600c83f5089a05e40b88023020e041409d840b07ea113400d87e70462080c10781fd002a094c3bb807f059202ec05c88cb0c3d005622683f504061f9c0fe8231084a005403d807f01b60774040831681b714ac18887e90336074c153407f84620c643f4807f054d01ee00a820f040618d403d89030ed901ee00a87e8804703cc06d8215041e080c0b8817904620fd4226801b084a21b4129848f0222008c03d83270cea09f432183b100a101ee118876d06320b8c03d85d48223123c10782030b961734028890305c61db2079c3f5089a103a06dc01902f2083c164861d0c46187c101817104620fd4226801b084a21b43bb848f00a2139c1d8855103b2162a065c3f5019600d43f3844d0402036c082813b076a07f206dc44d040205bc06580db01e60fd41188425003221b43ac882b090a082c09181110301048e065844d01b603cc00c812307162a520c0c4d50a360b3c379813d966a078a091c44d07ea006c46987b509422294082880081e711341fa801b003204c439880f30f12048c2d485ab0f0e1e0c35780708247101c09140f38032101c21e88350f061e1c2d6812281b70fd400d82f303da0bda065c0cb16f20802065c019048208040fd817901b603cc3c8877b01961e5c41a81cf0ad1032e0e38019026204f411480cb03921c0c0db8180845316ac2cf859d077a13b41408229097a078a114c131030301a43ca413d8aca156438181810f2903ce0e381790032090411e813101e614fc1e080ff0f06099c2d585590fb103fe195880481e705e4079809b0032090441a81cf0dca1b64377832b0c5203fc088c5ad0de503fe173832b080e166437940f383aa026a06dc1c70cf61a2434580db0d26075417386990a7e0f042d5866881b71a24195868a80a3123c25185c2806b11344074019806a00644c4404f87ea113400d82a70bde0ff431d85d5091e21b408281110fce109c27083b8803301440b8803501ce11340798215041e080c58c83f5009e036c4fc89fb01760f64121892d084a0064436848f0b86190c3b24019820a0062027c44d07ea065c09e804e81b70fd4226801b01e6080c10a805102e205dc153820f0baa123c08f886c80a3230c01a404f8486109201ac44d006a05c41fa8254806b03cc107821104060fd4226801b009e10942138243006a17b402883db032e036c1bd86310b82123c43681050222014410089fb02ee0d2a06dc4a1114a1d0c0828110806b113407983f5009e10941218427006a085410782110406006c06d82290be209c429680ff0b71065e0cb83da84e30afc1724229889a0fd400d80f3040608441078035009e109412180db084e0854138852d057e175a06dc6250452170c2a4854f06f60f6c1e980db0dfe1da215fc343067a0f4a138c0ff11f20442114c345067e0f4a0a5c3a51421013e58c80f30406083c0a5804f045203b40ad422981e62c640fd813d889a08a413883f500360afc2f7813d04fa16142c181d507ae0f6419e82430a5a24b407f863c827b11341fa83a7027a0f5c1ec833f067a090c29680ff12590afe322861509cd08a654982bf032f0cec1ec413d8176074c1ec82430c79014606d80ef0695013e58c844d01e6080c107814b04220fd400d813d091e2c6422683f5003603cc1018211041e052c09e84e1006a08544368105009e006c10185b8809f006c2f68633032e0ee41a5804f02ee03bc15f805100b9065e06d89fb0c7a090c1ec80bb03f504f62e185c1027a190c318817709ce0dec4de85d4829704c420384a1106a163c0a58228806b03cc107820307ea113400d82310fce10944738159032e12843a1886d006a04142f7863c832f113458c83f5003603cc1018211041e08c421288e70fce05641e3848f10da041410a8197075616e40ac834b1526) (ReplayFast.packedGroup 6 0x1ad41cb84ed0cee03b418d426981e21aac35080ab0d62036411b86b701e60cdc01b80190d4a0fd421f86a3081a102c083820b04d20e5c232833d064a1ab4196828a867b03b433b432587b60f5c14283a30f9d0a2e07886ab05ce0c22134c6b701561ac401b83f5087e1a84079840b041603c435580d900321a9437e869d0d6e03cc35080d901561ac401b801907ea10fc2068107081608dc0788677079e03b404583db050a015430340f3846e036405586b1006e1a8407886ab066e1ae407986ad036e1a7c34e82f50ced08de1aa8237049609a406c86b701561ac401b83f5087e03c43518655081a102c2ca810505160f441bb426981b21adc05586b1006e0fd421f86a101e21a8c00c840d0816041c145821d0f9e1824317886106f5092e06c80ab0d62125c13486b4846f08dc35a833d0d7203c435580ab0d621a8401b86b701b20d5412582e701e6006446a86a481e70c9419580f304790cf635080370d6e036407886a30caa10ea11bc33f06720d5413482370ade1ae211bc5a7046d09a606c80ab0d62121425084f90d71092e19e803701561ac41fa86b7067609a41aa80d9087e03c432a86ad0eda092c1ac86b906de121424b84f90d690dbe206840b020e04144f8424b867e09a419c835501b21adc05586b1006e0fd421f86a101e21a8c32a824b0d6a125c436843b020e0df43178b2b0815092e06c80ab0d6216ac11b88330d7108de41e84ad0495051614585d2825f21ec2a3858911ca0cec3e940ab8156036635086a30caa06e434f869d022e1392055c6770d3a1a8405586a30caa18ac09786b881571a8405586b90d6e00dc07886a30caa10ec35a814501e21aac35d82370b560364192823d05a60dbc2d1443b888601c60bc807081b31adc43080f10d561a8c356860b0d4a2b9422382870ae215d4291854b094a03641f8c3f1062d0a1e5a785d3050e2b0211bc0f10d5614dc2a285630ac215c44dc83550615051605586b901e21aac01b86a3150623ac3be86b506aa0cec19e871101b303c435586ad0c161db435240ab81e2091c1c983c70d6a02ac35d869d006e1a8407886ab0d6e07540c986ad06560362055c6b7006e091c0788393078e1ad435086ab01521bd42d484b10d5206dc1d6869f0d4a08f419286ad0d3a2b341a080aa815316a40f14037806e25e401b80a90a021a8432a86b9037210ea01bc6a10d4619dc34e812f0d7200dc0a286ba825f03c435581b70d3e072417a86ad0fe61342054c6a10d6a02a411b869f025e06dc35c412f82f203c4351865503f204bc24442378f821a72054c6a10d6a03c43558655025e19dc34e81b90d3e02a40e4818d05ea266c35c8b3703361ab403b82e70e321a9426882bd01da1c8c2dd823706aa185c12744d187261c4221dc69d0fb61a7a097c0f10d561adc21d8449089e1ac409786a481e31a840058676815719540e4818d0e5e066c0fd817d015603c2267c1870d9d0fc605c81aa86670fc41f683bb0665133605c83b889970b3c32542e58b022a741728280898f1a5c0058786898b1a0c00587468983117c2f044bf89860e3c41e44bb870224a2211c1b90ded0c1636d86e5001619ea14dc29b0efd01ee10d807a85931b7c17a874885370b24390424d85360a741824131826209320c1c1830845099e09882668967199c21144af8ca2108a01bc131006d06860d08422891712cc21143ef87de108a243c51108451206262842288eb222421144718c8e108a0b1c13102c505260a4842288cf04c4267443d8262134221cc131099904b6098812c8823131c21141c5826207121d8c4af084506f62608422836712fc2114187830e108a09bc1bd084504ae09b87df025501a629f87a080631a4c01886b500d2037c39240698e4a10443da83b103661bbc03487090f6d10460db83b0881f05b427d43b18e4a0ec438580310d6a295437743b18e4a1c2c34986ef00161e0c1d8838b0e220bd43c843b18e4a1c2c33787db0f6900c639286ef0d2602843378031037a26fc0da87350e160ec43db43fb8ec602ec0d543d38e5215643f181e2879f19dc03e86ac877f072442b411187160b9c0884233858a05fe1fe862082970fd426d88c709ba052c119848b0c1e18342fe84870a0e1424161817e856322442c4810b05610bde077867e837f19ec33f81b70cfa07240df41e1877a0a020dfc1e10d2606fc21187bf0cfd015e2d4805685430eec1f541e1816a015e34c80570cfd02d62d686530b0215640f082a1071e0e2c3dd8689095a11c443f80b50d160b4c1ef868313a614c434a87e5088e0bdc34742a18d2a0efc33f8501054219ea1dfc5ad1079078634a81e10a0213e433d82a10cfd07862d6843b07161a243dd84710d16118c34185810ca606fc0f082f708be1a3a1b7c3c10fb20cbc32b431b840205bc1b742a18d260a841df831a868b06dc1a242a185420efe0e081b70cee0d1652a867c854312dc34784ad097a0a0424280ef0d32169c3298681038219dc006868305420b4c0688502854306dc150867c863712b425e82810d120ba425b857d04550a864ae867e8313062421141f588ae18fa077c0ef0d2e015c2c081c1068a19da0dcc1b3084503be2a380570ca61a0446d86790ae221ec33b822d084603bc0fa81b903f507d60fa83cf0b1503be1b481f9040203bc1e7876f08ce2a32116c31b0a8e)) (q (ReplayFast.packedGroup 6 0x15ac2d785010e0219943ed86e482bb16ac04d40f1875a0cc4112845d110e0a0410f853901e1052619682e708ae108411c85d9074201dc1ec808b056623da0a3c3c1013505062798169086504f60bf82c6825b06442f487b48243007c3a9411f870e008a088c5330a72154c15840f187122272060c389050102fe1f482cb050102d62638728815314041328ab080c70eec3fa406183be2c72021c40d0026047a00fc01f013609942d6804307021fac0df806107020eec2ae82ed06a607040118277016a03c4195832f0152005c058806f00c502d601180bf045603dc054801700ca02c4037832f00c7164c38a406180c216b402183810fd6007c04d801701621c740728111037d01862d6804307021fac13b835e80871e74030838b016a010c06081c100c603dc05f88168087007c3ce85ad00c2078c2a2838b027a0b3c02183ed0742048422c85148243277404d40b58b5a1e74030813d059e010c05a40c181821c4404140b588b2147a030c01f0136018405a82810f7616b400b80b10b5a15fc2a28535036e1bdc470801f0136010c22c868d0db5044636d807d077e0b3205ac04308b216b402184eb0806145c0ae8149036e04b2030c0430b5a1fac25b83ff08a20e3c1c587bb00c21f92021c0430b5a1fac26f87ba8087007c2d6804305a602d41c58207066216c41f48111056d02d62d6804305a6007c04d8501002e02c43f180b508c6058205ac01f013616b400b80b101520fd4132843f0ab615fc1aa8981037e02d438e832f0b5a0b4c231851509aa064c1178424816b01bc2de408f8cba1c4c1fa843f028e102c08382ae8087007c05a8281097a16b40478017059e05843dd81c10242146c23f80410086057c195814082bf007c2d680f7051d023e00f809b05e602c40548715003e026c072855313020c9c32e871304ca1b6c0c6808e82830b3c25e801f0f7616b413583e9018a011414680f6816b007c04d85ad04f212b42ad813d002e02c438a857f06aa2604134806f037d02a639080b10efd01862d68060811f0fd417781070a5a0b84157800c80d313bc0b2406185a6115c3cc404b87ee123c206401f803e012c1c784f88097012c0af82808097007c1c084f8803f007c0af85590b5a12f4034824b12520ef43af822907d20fac032871b0e2a0acc030804a80d312f425b801f02be01a414085ad070a0a8400b406982be07843d1822880c31d14030830e803f057c00f83bd0f36007c1ee84f880c3071c2d68559132e1b4c0af85330b2e20f40348485036622e43d386eb0cd61cdc383818d088e08c414083390282023c0cc81a5049e04340938213041a1e02025c5a10a2620f200fc5590b5a1b4c00f82d3047a0f84167815f0502173c00f82cf02be0a042d6855907c2265c1f3835f0521007e2d6815f05ae156400f86110b5a167c2d0804b0a660f8c4cb88e1016a002c1158016809713d426a85330ab216b4369823f02be1c9c0d6824b0e421c741f688e1107a0fd421f8929090a143c0a080bf01ea012438a806104bd007e2d6815f0ad6140405480410516092c1f680d1010a007c38d83d3035e00fa00fc023016a1c9c2ac85ad0da606b4390843f07ea1c4c02581c705e601bc1828087011a01f4034871d09aa0cbc2138715032a007c3b9428b85420a2a16bc7bb07d90a2e0af85ad05160b9400b428b815216b40af84bd050200fc00b81af835e180a054c15f0ab216b41458017071602a41f684bd018603dc053860305010a2e14582a1801606fa145c745038e15642d6815f0dee1b6c0c6824b07da0c3c29f871d117e06fa125c381071e24a20d6c15f0ab216b41e384bf0975057e2d684ed095a092c41e81ad07c2057a143c4c50e2906b62d684ad09da1564125859b0b4214c424181ad0a5e042403382d309da16b42ac84ad0152092c00b80690da602d4182800b0e4e0d0438a424b895a13b4125415f8ab216b4256851b02be166c2d08531090606b42f1426991621c82034c2f30b5a1564034825d857e1c72125c4f9095a16b41e183df0bc9045637287870cca1cc408a42378db61b940dd86ee82a728d443084a1066e054c2b78375020e14843e7840a83ff04cc0e98201146a1dd408e4103915207240814193909e0972039c073001904ce06481fb117a035412940f38c02026a078c381054103661c68022815f08c414340ab8d2e1e5458e870e809f118c16b4037841624cc20a402381561ac407986bb01b220d435c82370046162c2a985d0804700dc07986bb0496138c09981ff01a21a8405586b101b21adc41a86b9087e283435a85ad01e20e4c35582070d4a1a8c1d080af07d60cac35686770326008c1d780e9041e013a125c13303fe034435080ab0d6203cc35d80d90d6e20d435c8037087e283435a85ad01e20e4c35582070d4a08dc1fa858d01ea0e84356832b07d508de07986bb046e1a820ffc6a101561ac407986bb01b220d435c81fb039e1742099c6a10d6e03cc35d80d901561ac401b83f5087e1a8c32a8133081a165408281ff02e205dc4fc87b083ff1a8407986bb0cee03b40ff823783aa1a72099c6a10cee03b435b80d901561ac401b801901e2128c11b8009026620aa11bc0ab0d62036424784a30d4203cc35d86a30c0a16dc2a883a514da1a72079c0d901561ac435080f10d5608dc07983370d7209a424284970496) (q (ReplayFast.packedGroup 6 0x41408382a304b2022a004c86d001220aa137c1e10f2a01f407680870116001c12c820084b706e4080402d856a00b20d4c7810ffa155c0d4424d801e10c2080c1010e1d08363d48737022e1baa0f8c66300621e9c225875083bb08ac14041c3845209aa0d5c0ab0e1e0724394419986260e6c200839681730cac12640a98152070405c80a9064e04b64c481f9003e05e401840b9817202a207ecb3905ed02e60db8afe81532cfc05881fb0d2e1fcc06f80d90e22045405586f28013128c004408186620364401403d83721c3a007c01f0a02003c01e8067025a1ca405880d905ee037c1374067801e12141aa8904807b003c2428355003e0dfc07e8160802f002c01e400f863e003c00282d302ba14742428355003e0b4c0ae82b904ce09a43b08067066215d405a400f88c6001614e800509560a040548017063e05742428355003e0ce41a680f3063615d4339873f0ea61bcc3ca85bd05be23d4118800f0eda083415288ed01ea02e404081dd0355005e14e800509560a040ae837f002d001618f829d0386095c002877f0e9a007c1aa848501520c8405487370cd60574242835506361e342de82df11ea003c10681f1165e08c41d0831704d2071c3758081033204343f486cd0ad9070e0ae80a9053a0c940e1822904ae096a192c01f000a0a7419e827f073e02a4192815d04ae0c7c18d874906aa1d1c47a8485064222b40ae831b0e920b7c20486df0722045437d433d8152007c002832502ba0a7412b831f06361d243a3835505be1214190843d050203cc1fa86df072206e437d4325800a05741928211002d0c96242835513c6005a190c7530f521e1c226821113c50c6e0a381e104f100161bf829d000a0ec414040f98a4615242a580f8800b007c2428355000a15d43d44005803e0a7421e846508f611dc18d800481f308c410783f10ed900160ae80a9090a007c28086730e7e1d4c12d823d07ea03fc3ca87e701ea21b407c815909ce041c00240ff828e078407f41f182ba096a054c29d0a021cf433880a906422b5c54f8ad508ca11ec23b87a704ca1bc40f88751064a09e40a387930526036412d844107ea1a540098a4715120434087800509cd0c960f8875101520a741908a9f08ee099419286f1003e2b5410981e10f260cf40e3823114861a5219ec53304d20f7408a8a05073d07c6054829d06422a7c23b8265064a0b4c0f8833d04d107c60f882b8867b099c15c43258e1a12141aa801f0f7215342b9432186fe0a4e1498784863f11dc14e801f05020dfc05a831b890a1fea187cacf04ed03f617b800b01f90a4e34a800b0e4d096e22c821304f209ac1ef80cf0fa9095e0fe81ed0501033612b825b0b89031e06680c6805b128c1b5802d041e0a4a028c34b0baa01444ea42ef845204d2176c8bf0a4a227a0dac2e7065607840a381b50c810b961d080770c9904fe22b813e85c3121420c42cf80fe0b3a16cc11f104d0936173824d1635025e04b877085af0c7c38e42d589aa09a2167c279081e09da117c22f04722ad438e42cd84620a242e442c78742051c597871c8187071c0f880c30db61bdc033818d065e0b0e45f871c857301142fd41838762060a15bc4d504520fd407a42b185a6081c23183e9018a01fc02288d9044107161da876a814302840e242af81420e7207bc0a101ed027e050809e80470e0c01142a18732008a0e0c1c10045029e053802281330264011428f8b020f32146c58108fd0a2e2c084fc8137169404d42798b36026a13bc59f013509ae2ce809a84d3168404d42678786026a12fc4f7013507be0f7809a83e307c404d4255878a026a127c4f5013508ae276809a845313c404d421f8b4e026a109c53d013507f62b1809a83db158404d41e18a7e026a0e7c565013506d619688088367156404d4003800611ca0d7c2d50c4d04ae4b88468825304ac09441ad87ea16520d2cb05119502b60568254802b05dc00a41a184061f3a0c5c5470b1102564c28094809f062c0274195830e06820c9c18b0be504b6203812c82ff11745bd40b1816200f20b2c1ed0079058601e871a82bf1ca409bc01f006102160428022817b1fa415d407f877a026a02bc5a9013500f6372803d00ae1c040e487aa80af06dc34481b900ae099c04d403d80fe1e1401e805701361cc433280170b5616a40188787087606e203fc0570136005c2d480bc807b00f403f81b8822b06d4011407f80ae026c01e81b700fd00f609b803d022a00c40af87870966015c04d80170b5217ac344415f8e0200f409b854d0ade12142fa4115802e04dc01e83ff00ae026c27881f508e2132408a85aa826f00f422a83ff123502f63c387010e62199409b403d8f0a057c02b809b00fe00f4018805702ca026a01ec15f007a015c04d807f84ce1a2201ec68902be1dfc24b81790892015c04d8665002e16a4076891f0dca0af416182b9017a1c8c190803d0c0a1924004807e82bf057c0b041658b4e005a0b0c3270f0d057e398866503721c0409bc1170dc904be03580ee80af04dc02b812f05b104de02b81b902bd04be02b856b0b02005c2d78501080e1cc433286e50a8e15c40ea81fd025d015e3c380570fdd03be09b802280af073c02b87f301dd015e3c3816100ae005a0b0c787003e005c43881cf0aa6199449881fb01d2258423685ef0f1608da0afc0170b02) (ReplayFast.packedGroup 6 0xc2060c02f002203643888115035502fe013809f0022017607781b9020222f2008c057004e027c0c8802f05e60044250805d01be234c018815d00ca01c41208331017210fc1da815281730b4c0ae8229027e0ae4126826707d101c6018815d01be08ec100816f02e205dc45e85dd130621842b781c703fe09f42a285210e5a0de407a809480bb00bc040802f004e064402b801101b21c4425082f3047615bc2928545136a01740ae805f087e0bbc08d809480bf12842b7854b066e21841da81450a0901760c884a1006207c41da8070802302e4120833101de0044018818702ba0174060831f00bd004624c8203002102e607780df117a1774100898303a207240dc86fb0df20a0c018875b02ba01940108910813f027c33d40ad81b20c1a04fc6970322009c04f80ad0942194c3408575031215bc0ff813306c2152407180d50fe102b6329810301470a5433e4071889201c204fc0270d2e194c3408191013e0a0c3ed8b1e813f194c14a867d0a9a1ce2033c33100ce0ac204ac0f3042608a422c86910e95015e013804d812a1a52021c0c10762133a017c02702c2002c0c8805705ea010c04984c5005e051c197800b05ea128432986810cf60134018815d05a61fec1f4404d8942002c22487bf0506234c0e881d30aaa247a017c0270322058402b8043057e002c17a80930942194c340867b005e0f94064842d14ce11bc12882730c1a0fec05685f9143e047432f8235009a1d640a181050251024e22682110a09020e11484590a39015e01380570321017616982ab0d9d015e0b0805702ba00c400586530d020bd433d828301dd015e0b0800b0ca61a0417a867b01de0dcc1418aa50aea00c42628485099d010e00586948067124c2ba40278cfe06f40c886db01260cac013805702ba1ca40198030804f0cac04981bd004e06cc00f838b03c604c4021833100ba051c07f80db0d91017619881b303c60e2c36d867f0e3a06dc072818d117e071c02e826908ee02fa02ec2670106027c40b40438e4e0644013801f006211240d9809303c612141c5832b0db619fc0de87130cba1c5405c871d01ca01f40c688bf038e010c1d0826904ee13542228212808701f418a83190a4e010c20581db048a090c014817b01ba0172013c32b01261b6c33f81bd03221ca4019872500ca028c198846305a6031410383e904ce03dc0138263032503160de838906fe0c92019c4a10e4e1c4c22480110932227c0c48575041614942a5854911561b341aa86c90b8604142f7871d0c3e0bb407c819d0066044a051c71d00fa1c9c38a823b056e028c13481c71486067c118810b0269028e1d0826700fe0c6402282310595024e0b0867f037a0644195833d0e5204dc02b81910cfe01bc39384490db606f424b82fd0436085c285801f0366024c38a80a30e3a01f416f88a10b7a021c1d0812b06aa0344232857f018a0fb2051c1b30db607840a3832f063609dc0b680a3036e04241f540a3828e078403787270892142c32e83550496028c189846504be082406e84dd0b8d0cf603784a10dd10cae0e08191037a0c861908728864b0934494822b0a290c86250830f8fbe03aa049c7270cba024c39481b300ae164c03781c08127084422684a113921d744f1840b020e024a165c21308b208a43488297125106f60de829f864e1ca20dec0ef037a064433f82cb0e4a057403286db053e1c5419882d3099e019c02f83e8853f090411d87270e3a0adc03e8423031a22fc14f819c8597124c3ef8422853f071c085826906c604d20dec16101de0dcc0c881bd02ba0a7c01841bd82c203bc1b9819105961c94187871505a6133c03383b1037a19fc494806f00fe16f41f4832f0e390c3e1b982110cfe01bc17f42cb82c203bc1b98191053f19fc037830e844308a425741cd8a9a06240fd856f039a123451a85d481830cc416980c10e0a1acc1f440c180fe030402f41ed86621bb4140822107120c320dac6f90cb617520c4c375093d060e41883750ba9031e0e78100818b0b2c21c405f840e0b4c06280f700fe017c0c1822b050208840de829e80cb051c0da82e706561c140c4828103fa0dfc06383eb00ca03da0c4c1ed04560c6a0c1c18303120a0218fc22b04ce0f7c0c14313810e0bec03b886a861f124c53442f5837e1a5a16ac26707d90aae03383e884c70ac413142a580fa22fc1188765142d0a7623c84770c7d0a6e2ae8a908323064439042598886136c155419d80fa0672106c1c70632285c1d082d48323064414d402f83020dcc2b881ff0192152c2a480e301aa00bc2ea419183221e3412c868f01be083439b866b0dd60bd438381b70f5201ac0ff41918d1e0a9414e8259041a0c3c0a3825500d61ea44d481b30f4a064410f857e861f0a940f082590d1e037c14e820d0e2201ac3d481b311a61e9410f830e854b1a3c054820d04b21cdc335875511d60dd41b088bd03b2047214ec29d07161ea410682590d1e037c39b866b03fe1baa14ec68f0dd6096403587a901ce06dc4ae870684b3083433586eb022a070438381030f51083612c856b0cd606e4106870684df0bac516857084b30c9c3d4419981c20f5a08cc753038e1cfc3398697098e1bcc08081d503a607440e781b904de09643d4846106021e7c0cc82af069e0d240d88119013509660768201001605dc15d86090012)))) (q (q (ReplayFast.packedGroup 6 0x1c5433f801100260094251848f00321c74118872707ea113432e80f50fce1b6c0ac807d15160d440d74019806200240c8801100ae019c001871500321ca410f8025090a19fc45a8161036615fc1ca8771045606dc0f0826b04f2033c2f2803f05b50096004819100ae019c0018715002200643948031043e06cc33f88b502c2004c0128335070a1f8c2bf877108ca1c9c22683f50e3a101432e886d08160414353863507461db2012c67f00621b6c393844d07ea102c107820b10da0414072821f0026063417381e101ca06cc389865d061614ec3b8847d08ca09ac0e381a8800700240338057002206440018025005310ac3944025804a084c3938449092e090432e81b30cfe03840148161005e1c743e387c50db626741b7806d041100be173832d012e1f32014c67f004a01bc1b380e112960664043871d074201dc0e5864c804b1c9c12087130cba19fc1fa8449092e0384436810508161f1c1b7807b1279000e0c8800900ce015c008867f0006006c0188229042606cc10f8027009e09e40e380cf009207bc0b486db0dee10dc0c682c280070024008819100ce015c001801b8e5200662508a848007002402b8067048219fc00880310006058407286db0036006438e401b8e4e064421f899b031a0fd407087130cba01f458e899d033a022c0ab806d021a09b42da802900a60154302801b06b60dac10e808e80370384393865d032202941ea83470346023c0a184a313e1006610f81b308c6078417388d70a761dc42be847d04d609e428b80cf0089000e004819100ae019c120867f002201bc1b3865d0e4e10fc07087131296207436d82170436023428582fb06ae14ac00c85b90b86041408680028033172c3198025077201541ea400980ce015c00888d1005e0044026806700ae039c0c880310012006c00c8459045200e424284a30942123c339873f118605bc0b881770a32262415983d9032e02ec2ea40398032084c22680e7118605c40bb802d13120ed454281c70ce61a5c08086f3039e074c04d83a107ae0f641ad875700a2012c10a809280371d4c0358682801300c40178011009a0644033805701ce06cc10f80390032006c33084c50d0608040fd848505e604ec2bf800906aa182452940398062087c0d9806700ae009c0e3812c8037006400d84c4805f0044033805711a20904008804d0322019c02b80e7006200bc02e84a30942123c339873f0d2e131c039822900721e54059875506b605c40bb89ed0f5a0f6202ec24101ce01740b08095045200e405b836d0ce61a5c3ca875502ee262437981d300fa267415d808b00da2b6205bca850167084c073898907ae071c1d080c70135025602e824101ce02e4039c241017d0176179800b00e602d2017c03108c6039c0d9821f005e058402e801b040212140b7829b0afe145c1ca81dc80bb087c0d98463042608a40138279009e033c02480390572050406683c88037039c1fa843f0402006c1aa840b0afe082c25e84ad00b9006e21f83f501ce07ec4368105020e04e4052801b076a02cc05e402f843e06cc073800b06ce1a0432981fb04020f6c0e3816f0566009c28f843f090a00ba049c10504920a8c045406984da0fe2033c1c100ae00440c8806700d200c404a8093016e1a5a05fc11903f502de076809f83f6045408040938942027c0498241060a0bcc05b80b9887e12843ac856f0aea041c2a5854906d2068428240b7845200e4056c67b01da1fcc3ef820102e205dc32c86e70ade09ec291827081271b7c049844d066e14141aa820b0d7d024e0b080930989027e250859102c2027c05680b70ff6235a05bc4a10cf22a9c533856f0a4a148c4538757040a11ac340403985ce0cb40fa8039061102b6341866102cd027e250844d0ade149402d88a7076a18aa04ac05706420642034c057002201a404a85eb0d2d025628080c501da016a039c6810ca6060418240698322015c24b830f0e51019e02b81910f7212843ef81150e19017e026872680bb226c1404057864e015c02f805d00ae0044097805f8d2e015c02f8653037219ec3ed867c80bf015c329868100b60a0c33d405b8ca61a0414a867d022e19ea02bc0110e5203bc021c8dd084500ce08f8280805f039c461817102ee01cc4f1812d042e20341ed80bb0279009e10981c2804306442248030803b14942a689fd117e1c0a00ac12b114100460138011003e00c40e08327135206fa008c0110de6005404f802f0322009c02b80df00220074062815d00ca0bcc0108241066202e421f86dd02a500860ae84a101be08ec10087df02de05c40bb88bd130615bc13d85450a4602ec05b8095062a032c3a4401d803a00c40ae8065008606e406f8201117a053c4c186dd0dce1b7c36c844d0fbe0734242802100b6288c110401d81be227c10085230a9615342a4817502fa00cc24c818903f60d5410582030b86260c364834b037202ec05b8aea802b004402b802f05e606440778015006200740ae80d90662081c0f680ad061a233c4288085045614cc033806904d5007602f844d0dbd00560c8844900bd00460138057013e06440178011017e030406f80c502ba01943ca807d002a0cc423182d3017208fc130801d011500563ca807d018a05743a9823b056e06ac0e7801503ee071c135826906c6084a00ac15d02de005404a40c591a6) (q (ReplayFast.packedGroup 6 0x5616f80148073121402b402f8002126c221802e806f24ec000402f8a8e1f4426d82591376141c0f281e702f608ca009c02500da004a007c0550501000e0248a948003000c05980470002084c06682f101ed0006001800f0002058409b81bb01ca007c11b8047011a1eec07b80b7019a02cc36085330d79002e06680691021000e001800f0169000e0078161016e02cc041820b00060dcc4784003801e058405b80b300061f7c08a80eb001619f2000c001001e0a4a000c02f0002084c01b80b10416003c0b0836705f20b7406d4037838200be05b800f02c202cc05a808300ba082c242836511de243a009c04b00ad0006017800f02c202cc05b8095008e020c11b8031000206ec38e854100261c542278036805f003c01781650e5100be00781610a8e243c2428046802702cc22d802e801f00e4007873f00f2003c34080390e7e0414009801f0e7602f43894013801e1b7401c873f019a02cc00082c10e65003e009800f00f3084c06680b3008e02c404682f10135004e132800f00f206fc00f810500261bbc05e86da8027003c03c8105037e02e400f8031002602f64d481c08173034406580bd011a0a0203cc2f7001e02e4018810503820384469804d80f21b6a01cc039009904460288030809b084c05980b701060184026409985d607f408f82d9066a026412a8352806f0af401b405981360a04036805882170ce4140400385c2000a084c17f000503c60788002806f00dc00141078996000a082c481000503e61d5800281ef0ab400140f38c5a000a06dc6cb000503462298002819f18e4001407980f2000a066c2470005032e1d68002818f130400140c18602000a05fc79f000502f62ff8002817319b400140b788aa000a023c047000502ce1ff80028163193c001400d801a0a62056c195000502ae1f780028153121c00140a596e6000a04dc9b90005025e4178002812b27fc00140938fd6000a048c00d094d023e2558002811b12c400140838836000a03dc45d000501ce25c800280db104400140698986000a033c41300050186113800280bb10640014059883a000a02bc41f00050156200800280a70c44001405188be000a027c4b70005012e111800280930894001402588c2000a007c00f05ee012417b804e801f0094025800f0091013612b880a8093000c1ff8455009a106c2ef823b044e0122007c04b00061bcc39481d507fe1154023841b0bbe089c007846708f60b043ca823b0d0d003e379872903aa22f400180470de60144007872903aa1c4408a80aa80a32d4c394404b8e5203bc0dc870f129e013a012c0390096013c00185df009a08ec01280a0809f000c10983ff08aa11d4245828103fa0bc2025c00301de012c06c85df0e2208ec026c00304260ffc22a8047083610bc113822904be119a025c00307fe1154023841b090a0454113803f0db602b4024c257058100fe3ef86f70cb618aa01cc7790005009600183ff039e0b02006c407000700e40128003001a29bc0544039807e1ca4012800314de0032012c025001b00340774025804a000c058800d00720a7a01fc00d064d00e6001802513c20582016c1210e9d009601680250072000c0c8849306622d1c4824039800600b419880a900721ca200cc0190de50096012802d0662000c2a3826e805b000c17b800d004f03bc0dc802680431c5438e86db046203d403e8020804f2ddc008c6db00221bda010c3190b0a290a006c003004e003200cc70f03be0164055400d8006006405480210e520bd4006816104821b6c009c0e50023018402c871c801b000c00881910026006405484970e521974389800d0381008600980030a0200440108019057a064424b850709b2054424e80a90cba1c4c394898101ca00b453080911256069a00cc0030152006436d40398716200a00cc00301521ca438a803f0032184c0b040198322004400980030a02008401f82f501521c5432e87130e52125c01c845b045e006438e88a100fa1a1c1d9858511da0794284817b125d006600180a9003100fe01f800301521b6a01fc0030022000405480130a0200840c887290e26197438a871d029608e400cc01901c900e60088013000606442808021092e136c1fa886d035a13742848507081604140bd8285058a186c034861f03ce0692017c63f053a10d40b5828a8027000c0c888350026009600180a902bd004e0188025002629bc0014013800602a436d800301521ca4389801302c2009401c80e100220644000871d007e052438a802d005e039201fc00301c22994000819107ea1974389800301ca154c0c681df024614b409281270c32176c04782a9043216fa01cc003015219fa017c567031a048c1db83a502aa2482009c025002600a603780e105a100960128003004f20d40c84025800602a400dc1c10e5100660ef856709fe0444172401385ee000a008c2650005002629d81e10669000e008819100ae019c00480030e2a004c00c802903661c9c33f88b502c2038410982bd092e113436d869b06aa0d6c1b583d90a0e05441d084d50136071c30b81c480331c5415e87270322125c226865d07ea21b4082840b0a0e135c33f80e1032e1a9a009c0110012000c0c8806700ae004c00d80310452116410981b3043e009c13c80cf008a020c14b82db008206dc0f940138012064402b80670006) (ReplayFast.packedGroup 6 0x1c0c13e823104e9005600280c90022057443081f9003a2c140b7856f0206041c252810b0369004e33086fb02061b7a007c0050006004407780d911a608040fd8031022205bc0e3815d018e041c12b828105d201fc05b827704d2029c0364003802a003c34b80050006006400888c302f21a4c0638ac30025003e002800300320054329868101ce0db4007868311b619e410083db131215240b88177056a0ea42ea400f8006003c2428a848033005419386970006237458f401580060014008801511a200c408880c70032087c0278a9d00a900660028003002a2344018806b018e044400c88c302de05c40bb80051312071c33980e700221bcc05085dd039e0ff431d801b06aa02fc15783d706720d3c1dc81b100fa058c24a401b8022073c35f809b05d2209c19a8255013a0d4a00cc00104820014001806b004a003c060857d0232262200ac005064e000c03580e704b607ea001c00302b6000c004c05b0009000e00280ed0382000c04f80048007001407680ef00221fcc2f58679040200c40b88177031e0d5400186bf0022018412b8111018e009c140806705d2002416c4013843e024a007c049004a015a005c0ab095202b2002c0050a0219fc00880190036008c0b0806f063a1ca406685f70016004c0598929001e0234556857e80270004002867f00460584009801b00de0c7439480190022039415381e10db6097428580148047004c00d8019000a19fc00880230e52126c2b785750a460dd401580010e4e110c389823d0e2a03fc166871c80570cc40524013853e19fc00981611046006a010c04901960cc407c89e700b1004e0008727064e1ca400284430036006433f8011002608f438a80ff0e3a08c414486db000208c432e871300fa291c5218035062e0c6408783430176060c0f540138026012406580f9125100660008727000a110c33f8713002200640b0801b01c201bc4a587c706ce16ec1ab8087007613340cc401b800a03bc00d88a901d500660028019004210ac3948023809a1c9a010c32700861ca200cc0050cfe1c4c07786db03821ca424d802a800b000439287270cfe19743898011003200840b0802f02be0014037837300460a1c11e84470b7a097437481e1028e01a417f835d05f6129424882dd0a4e170c19480770112021c12280d3084a10a40ac834a804719fc0b0806f0022031c084828103fa01fc01184850dd1008e169807b02ba1b3c04b8045018609da002c0010e4a0044017815d0042058433f8111018e008c143823d058e00cc039828103fa001418d86db14820972002c011000a05741278513010a0cca019c0010e4e004402e809707e614d429c827704f2071c26a86db01d603d40c6819b096a0972011c0330212008c14040338022057416980330a3e041c28e808f0502093c03f8063010a0a42019c15d006500be392867f0042058401788230e52013c037811100ae082c40e402f93021ca457080ea80430004392867f002200840ae80f1047a1c5407f871d005e1b6a019c185008a021416a402f80021c9c11884470cba02c404a40218022006433f80210e4a1c9c03a800102221c9c392871306da237446d8679018e1bdc29285450a9215d45128485094a0e8402b8097019e170c024809b0c8608f438a809d0db6111c1a982a506060b5a010c0190e4a0044017872902220082017c72512d60a8404940218cfe1c4c06386db0042009c242802b822a00fa013c01100ae026404d402181e60424019401981de1c9433f80ab041600640b0806f103a0bfc1b9815e803300043928187022203bc0298727002202a402e823d0e2a0fcc19387290086057407f851700f21c72008c2f700320044010802701be0312013c6db00321c94010802b02c20bdc01380b5006e0392015c02100321c945418729009a0992010c01100420064018802b00020c9c4ad803c80570004132844309b6151c3e883a703ae076459d8659082d008600c872500421b6a008c00101de0064018801102f2045457f81c10fa224e43874011803200c407782f7002205840138029838202d2013c00104ca197426d8547008e0964015818b1152161c025817b076607a4520802e8023006c05c80810021008601b8422803300640b285010042057c0b089e10a0203bc00c81650042057c389816101d61d9c18240218032008405a816105ee140401481c08043006426981608033008402080f1003e009c17b86f30032075445e8114804f031c280811100420bdc02082f3004e23ac43d8861090a129402b809b067202f406f88bd0402260c0ea81d90dba047205ec0d10ba5009e17b804101e2009a010c041003e1ca4078850105ee0444000826511d621ec1aa848500ba0fcc388802080230454008404185ee010405e80fd16a61bca05ec04104ca01d639480c70ee201d4049404185ee02f4076806b130615ac1478041045a034608a8b10817b29bc05cc7130db60b8c0754041800214040888053015a02ac0c380a900c2031c28b82db00820a3205bc37f06a502ce000827f059d02c6000844704622c7403e820c812b01f45238a43063200d408780bb03d5020e3ca801f0f2101e626a80f480db0fb4289809680d303744d3402b8002126c2a3825912622564482817302f602ec19d83fd0055015604d8056809700040a6814f0795011e2a3849b121d))) (q (ReplayFast.packedGroup 4 0x276458f400180020014003800305ea194c34082f30022002c21d869301e208f434180ff0d16002433d8001146a21840ff80c901aa038c12985d501f60dd42b84009800e000c00482f4801700040018007004203bc3418447000200843418011047a03fc3458231000a0bd432986810cf60a0c349815d0015001e0008005001e00340098003002200ac11e80ff0002037c4698031005a020c00f8447046219cc39f86f300fa291c521808b010e00d4086810f03a6001c3d840138002000c007800501be0034469803101e2260c008815d00ca004c45e81c7040205bc08880c7020e095c140807f04ee09a404b84d5090a15bc038852101ea1b9a009c0050e5a07fc36f400d80020c9c0018021001a004411e80ff0f2a00140dc8012801b0004002800f0006004401088bd146a037c4c18201047a03fc0dc8015001a1534368883112c6045c3ef83750d0a1b9c1b88090801b00042238a350df21c0c36c8283046203ec006401585921bea007c0050006036408a81c10e22003c3ca80138e1e1bcc0808b1c801f000400281c101de000c06c81150102218438882f3001e03a406b8013003200540188179093622a40fc856f01f61c0a00ac0c700a2005200cc001088e1b744fe86e7015e15c200ac0010a02111c00288610022032400a81c90cb6) (q (ReplayFast.packedGroup 1 0x2d41828345000200a4001c003000205840038373064623c42ba8111041600e2003c0050002005c3298681060a045c0514003800203bc002801702c2) (ReplayFast.packedGroup 0 0x5f0002001400b800305ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460461 : (runProg 6 (evenMask 217) (s2460461,get4 s2460461 0) p2460461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h73 h84 h90 h92 h94 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460461 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2519 121),Z3610⟩,⟨(R Z519 u9 9),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2745 101),(R Z3946 u76 76)⟩,⟨(R u1 Z827 1),Z2145,Z2859,Z4056⟩,⟨(R Z1205 u20 20),Z2358,Z3211,Z4135⟩⟩,⟨⟨Z159,Z1749,Z2594,Z3696⟩,⟨Z652,Z1958,Z2771,(R Z3965 u96 96)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2218,(R u57 Z2923 57),(R Z4073 u96 96)⟩,⟨Z1447,Z2382,Z3261,Z4151⟩⟩,⟨⟨(R u71 Z321 71),Z1818,Z2650,Z3818⟩,⟨(R u71 Z736 71),Z2030,Z2795,(R Z4002 u96 96)⟩,⟨(R (R Z1098 u30 30) u150 150),(R u37 Z2285 37),(R u121 Z3039 121),Z4101⟩,⟨(R u94 (R u90 Z1545 90) 94),Z2414,Z3324,(R u94 (R u90 Z1545 90) 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1869,(R u84 Z2689 84),Z3915⟩,⟨Z771,(R u57 Z2070 57),Z2817,(R Z4039 u91 91)⟩,⟨(R u71 Z1165 71),Z2339,(R u121 Z3142 121),Z4119⟩,⟨Z1568,Z2472,Z3427,Z1568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1678 1) 37),Z2551,Z3635⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z1908 37),Z2755,(R Z3951 u76 76)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z2167 u74 74) u122 122),(R (R Z2881 u64 64) u184 184),Z4060⟩,⟨Z1224,Z2366,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4139⟩⟩,⟨⟨Z261,(R (R Z1760 u66 66) u97 97),(R (R Z2618 u59 59) u179 179),Z3704⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1974 7) 37),Z2778,Z3970⟩,⟨(R Z1046 u5 5),Z2222,(R u57 Z2927 57),(R Z4077 u96 96)⟩,⟨(R (R Z1470 u30 30) u157 157),Z2388,Z3293,Z4156⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1831,Z2658,Z3824⟩,⟨(R u71 Z745 71),Z2035,Z2799,Z4008⟩,⟨(R u94 Z1104 94),(R u101 Z2304 101),(R u57 Z3110 57),Z4106⟩,⟨Z1554,Z2430,Z3351,Z1554⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1875 37),(R u37 Z2706 37),Z3925⟩,⟨Z775,(R u121 Z2096 121),Z2832,(R Z4043 u91 91)⟩,⟨(R u71 Z1172 71),Z2343,(R u121 Z3150 121),Z4123⟩,⟨Z1574,Z2482,Z3469,Z1574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1726,(R (R Z2567 u58 58) u178 178),Z3661⟩,⟨Z602,(R u37 Z1914 37),Z2762,(R Z3955 u76 76)⟩,⟨(R Z938 u20 20),Z2183,Z2887,Z4064⟩,⟨(R u57 Z1253 57),Z2370,Z3245,Z4143⟩⟩,⟨⟨(R u7 Z304 7),Z1773,Z2642,Z3746⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z2000 71) 101),Z2784,Z3974⟩,⟨Z1076,Z2260,(R u121 Z2936 121),Z4085⟩,⟨(R Z1499 u89 89),Z2395,(R (R Z3313 u96 96) u124 124),Z4161⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1842 u44 44) u164 164),Z2674,Z3868⟩,⟨Z758,Z2053,Z2804,Z4013⟩,⟨(R u7 Z1139 7),(R u101 Z2313 101),(R u57 Z3117 57),(R Z4111 u124 124)⟩,⟨Z1558,Z2450,Z3380,Z1558⟩⟩,⟨⟨Z455,(R u37 Z1885 37),(R u37 Z2714 37),(R Z3933 u124 124)⟩,⟨Z780,(R u121 (R u73 Z2109 73) 121),Z2837,(R (R Z4047 u91 91) u124 124)⟩,⟨Z1184,Z2347,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z4127 u124 124)⟩,⟨Z1595,Z2487,Z3505,Z1595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1731,(R (R Z2589 u82 82) u122 122),Z3668⟩,⟨(R u73 Z632 73),(R u101 Z1936 101),Z2767,(R Z3959 u76 76)⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2908,(R Z4069 u96 96)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2374,Z3257,Z4147⟩⟩,⟨⟨(R u7 Z315 7),Z1799,Z2646,Z3756⟩,⟨(R u7 Z723 7),Z2025,Z2791,Z3978⟩,⟨Z1088,Z2276,(R u121 Z2942 121),Z4093⟩,⟨(R u94 Z1534 94),Z2408,Z3319,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 Z343 7),Z1846,(R u84 Z2680 84),(R Z3905 u91 91)⟩,⟨Z765,Z2057,Z2808,(R Z4034 u91 91)⟩,⟨(R u7 Z1148 7),Z2332,(R u121 Z3132 121),Z4115⟩,⟨Z1563,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3386,Z1563⟩⟩,⟨⟨Z499,(R u101 Z1892 101),(R u101 Z2732 101),(R Z3941 u76 76)⟩,⟨(R u1 Z814 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2847,Z4051⟩,⟨Z1197,Z2353,(R u94 Z3199 94),Z4131⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3524,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3613⟩,⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z1905,Z2748,(R Z3948 u76 76)⟩,⟨(R Z833 u145 145),Z2154,Z2862,Z4057⟩,⟨Z1212,Z2359,Z3226,Z4136⟩⟩,⟨⟨(R Z162 u20 20),Z1750,Z2613,Z3699⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 (R u7 Z1962 7) 37),Z2772,Z3966⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2219,(R u57 Z2924 57),(R Z4074 u96 96)⟩,⟨Z1461,Z2383,Z3262,Z4152⟩⟩,⟨⟨(R u71 Z330 71),Z1819,Z2652,Z3820⟩,⟨(R u71 Z739 71),Z2031,Z2796,Z4003⟩,⟨(R (R Z1100 u30 30) u150 150),(R u37 Z2287 37),(R (R Z3050 u91 91) u124 124),Z4103⟩,⟨(R u94 Z1546 94),Z2418,Z3325,(R u94 Z1546 94)⟩⟩,⟨⟨(R u71 Z368 71),Z1870,(R u84 Z2692 84),Z3918⟩,⟨Z772,(R u57 Z2076 57),Z2824,(R Z4040 u91 91)⟩,⟨(R u71 Z1167 71),Z2340,(R u121 Z3143 121),Z4120⟩,⟨Z1569,Z2474,Z3443,Z1569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1712,(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1910 37),Z2757,(R Z3952 u76 76)⟩,⟨Z917,(R (R Z2168 u74 74) u122 122),(R (R Z2883 u64 64) u184 184),Z4061⟩,⟨(R u84 Z1227 84),Z2367,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4140⟩⟩,⟨⟨Z264,(R (R Z1761 u66 66) u97 97),Z2632,Z3742⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1988 71) 101),Z2780,Z3971⟩,⟨(R Z1049 u5 5),Z2250,(R u57 Z2928 57),(R Z4078 u96 96)⟩,⟨(R (R Z1471 u30 30) u157 157),Z2389,Z3298,Z4157⟩⟩,⟨⟨Z334,Z1834,Z2659,Z3825⟩,⟨(R u71 Z748 71),Z2048,Z2801,Z4009⟩,⟨(R u7 Z1132 7),(R u101 Z2307 101),(R u57 Z3111 57),Z4107⟩,⟨Z1555,Z2434,Z3352,Z1555⟩⟩,⟨⟨(R (R (R u73 Z436 73) u74 74) u89 89),(R u37 Z1879 37),(R u37 Z2708 37),Z3927⟩,⟨Z776,(R u121 (R u73 Z2100 73) 121),Z2833,(R Z4044 u91 91)⟩,⟨(R u71 Z1174 71),Z2344,Z3158,Z4124⟩,⟨Z1577,Z2484,Z3495,Z1577⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1727,Z2573,Z3663⟩,⟨Z609,(R Z1931 u166 166),Z2764,(R Z3956 u76 76)⟩,⟨(R Z940 u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2888,(R Z4065 u96 96)⟩,⟨Z1353,Z2371,Z3251,(R Z4144 u124 124)⟩⟩,⟨⟨(R u7 Z305 7),Z1787,Z2643,Z3752⟩,⟨(R u7 Z719 7),Z2011,Z2786,Z3975⟩,⟨Z1077,(R (R Z2273 u76 76) u124 124),(R u121 Z2937 121),Z4087⟩,⟨(R u94 (R u90 Z1531 90) 94),Z2401,(R (R Z3316 u96 96) u124 124),(R Z4162 u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1843 u44 44) u164 164),Z2676,(R Z3895 u76 76)⟩,⟨Z759,Z2054,Z2805,(R Z4014 u124 124)⟩,⟨(R u7 Z1143 7),Z2325,(R u57 Z3118 57),Z4112⟩,⟨Z1559,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382,Z1559⟩⟩,⟨⟨Z458,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37),Z3935⟩,⟨Z788,Z2117,Z2839,(R Z4048 u91 91)⟩,⟨Z1186,Z2348,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4128⟩,⟨(R (R Z1600 u91 91) u96 96),Z2488,Z3506,(R (R Z1600 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1732,(R (R Z2591 u82 82) u122 122),Z3670⟩,⟨Z641,(R u101 Z1937 101),Z2768,Z3961⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2201,Z2909,(R Z4070 u96 96)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2377,Z3258,Z4148⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1813 u67 67) u97 97),Z2647,Z3757⟩,⟨(R u7 Z725 7),Z2026,Z2792,Z3979⟩,⟨Z1089,(R u37 Z2278 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4095⟩,⟨(R u94 Z1536 94),Z2409,Z3321,(R Z4166 u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z1849,(R u84 Z2683 84),Z3907⟩,⟨Z768,Z2059,Z2811,(R (R Z4035 u91 91) u96 96)⟩,⟨(R u7 Z1149 7),Z2333,(R u121 Z3136 121),Z4116⟩,⟨Z1564,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3388,Z1564⟩⟩,⟨⟨Z500,(R u101 Z1895 101),(R u101 Z2734 101),(R (R Z3943 u76 76) u91 91)⟩,⟨(R u1 Z817 1),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2855,Z4053⟩,⟨Z1198,Z2354,(R u94 Z3200 94),Z4132⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3545,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u37 (R u1 Z1672 1) 37),(R (R Z2537 u81 81) u97 97),Z3632⟩,⟨Z547,(R u37 Z1906 37),Z2753,(R Z3949 u76 76)⟩,⟨Z871,(R Z2164 u122 122),Z2863,Z4058⟩,⟨(R u84 Z1215 84),Z2361,Z3231,(R Z4137 u124 124)⟩⟩,⟨⟨(R Z164 u20 20),Z1752,(R (R Z2615 u59 59) u179 179),Z3701⟩,⟨(R (R Z676 u30 30) u142 142),(R u37 (R u7 Z1971 7) 37),Z2773,Z3968⟩,⟨Z1028,Z2220,(R u57 Z2925 57),(R Z4075 u96 96)⟩,⟨(R (R Z1468 u30 30) u157 157),Z2385,Z3263,Z4154⟩⟩,⟨⟨(R u71 Z331 71),Z1822,Z2653,Z3821⟩,⟨(R u71 Z740 71),Z2033,Z2797,Z4006⟩,⟨(R (R Z1101 u30 30) u150 150),(R u37 Z2290 37),Z3105,Z4104⟩,⟨(R (R u94 Z1550 94) u96 96),Z2420,Z3327,(R (R u94 Z1550 94) u96 96)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1873 37),Z2700,Z3921⟩,⟨Z773,(R Z2086 u9 9),Z2829,(R Z4041 u91 91)⟩,⟨(R u71 Z1169 71),Z2341,(R u121 Z3144 121),Z4121⟩,⟨Z1571,Z2478,Z3446,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1723,(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z2758,(R Z3953 u76 76)⟩,⟨Z932,(R (R Z2169 u74 74) u122 122),(R (R Z2885 u64 64) u184 184),(R Z4062 u124 124)⟩,⟨(R u57 Z1248 57),Z2368,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4141⟩⟩,⟨⟨Z267,(R (R Z1763 u66 66) u97 97),Z2636,Z3743⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),Z2781,Z3972⟩,⟨(R (R Z1070 u69 69) u81 81),Z2251,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4079⟩,⟨(R u94 Z1475 94),Z2392,Z3304,(R Z4159 u124 124)⟩⟩,⟨⟨(R u7 Z336 7),Z1837,Z2661,Z3854⟩,⟨(R u71 Z749 71),Z2049,Z2802,Z4010⟩,⟨(R u7 Z1135 7),(R u101 Z2310 101),(R u57 Z3112 57),Z4108⟩,⟨Z1556,Z2435,Z3353,Z1556⟩⟩,⟨⟨Z451,(R u37 Z1880 37),(R u37 Z2710 37),Z3929⟩,⟨Z777,(R u121 Z2102 121),Z2834,(R Z4045 u91 91)⟩,⟨(R u71 Z1175 71),Z2345,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4125⟩,⟨Z1579,Z2485,Z3500,Z1579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1728,Z2579,Z3665⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1932 101),Z2765,(R (R Z3957 u76 76) u124 124)⟩,⟨(R Z942 u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2906,(R Z4067 u96 96)⟩,⟨Z1355,Z2372,Z3252,Z4145⟩⟩,⟨⟨(R u7 Z306 7),Z1788,Z2644,Z3753⟩,⟨(R u7 Z720 7),Z2022,Z2788,Z3976⟩,⟨Z1080,(R (R Z2274 u76 76) u124 124),(R u121 Z2939 121),Z4089⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2404,Z3317,Z4163⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1844 u44 44) u164 164),(R u84 Z2677 84),Z3897⟩,⟨Z761,Z2055,Z2806,Z4015⟩,⟨(R u7 Z1145 7),Z2329,(R u57 Z3123 57),Z4113⟩,⟨Z1560,(R (R Z2457 u44 44) u176 176),Z3384,Z1560⟩⟩,⟨⟨(R (R Z465 u9 9) u26 26),(R u101 Z1889 101),(R Z2722 u181 181),Z3937⟩,⟨Z799,Z2122,Z2841,(R Z4049 u91 91)⟩,⟨Z1191,Z2349,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4129⟩,⟨Z1614,(R u57 Z2490 57),Z3519,Z1614⟩⟩⟩,⟨⟨⟨Z141,Z1734,(R (R Z2592 u82 82) u122 122),Z3689⟩,⟨(R u73 Z644 73),(R u101 Z1939 101),Z2769,(R Z3963 u91 91)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2203,Z2910,(R Z4071 u96 96)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2379,Z3259,Z4149⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1814 u67 67) u97 97),Z2648,Z3810⟩,⟨(R Z728 u143 143),Z2028,Z2793,(R Z4000 u91 91)⟩,⟨Z1095,(R u37 Z2281 37),(R u121 Z3036 121),(R Z4097 u124 124)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z2411,Z3322,Z4167⟩⟩,⟨⟨(R Z360 u136 136),Z1865,Z2685,(R Z3909 u96 96)⟩,⟨Z769,Z2064,Z2813,(R Z4036 u91 91)⟩,⟨(R u71 Z1158 71),Z2335,(R u121 Z3137 121),Z4117⟩,⟨Z1565,Z2462,Z3390,Z1565⟩⟩,⟨⟨Z503,(R u101 Z1896 101),(R u101 Z2738 101),(R Z3944 u76 76)⟩,⟨(R u1 Z823 1),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2856,Z4054⟩,⟨Z1202,Z2355,(R u94 Z3204 94),Z4133⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3551,(R (R (R Z1630 u30 30) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u37 (R u1 Z1677 1) 37),Z2541,Z3633⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1907 37),Z2754,(R Z3950 u76 76)⟩,⟨Z883,(R (R Z2166 u74 74) u122 122),(R (R Z2880 u64 64) u184 184),Z4059⟩,⟨(R u84 Z1221 84),Z2362,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4138⟩⟩,⟨⟨(R u84 Z186 84),Z1755,(R (R Z2616 u59 59) u179 179),Z3703⟩,⟨(R u94 Z681 94),(R u37 (R u7 Z1973 7) 37),Z2776,Z3969⟩,⟨Z1032,Z2221,(R u57 Z2926 57),(R (R Z4076 u96 96) u124 124)⟩,⟨(R (R Z1469 u30 30) u157 157),Z2386,Z3292,(R Z4155 u124 124)⟩⟩,⟨⟨(R u71 Z332 71),Z1830,Z2655,Z3823⟩,⟨(R u71 Z742 71),Z2034,Z2798,Z4007⟩,⟨(R (R Z1102 u30 30) u150 150),(R u37 Z2291 37),(R u57 Z3106 57),Z4105⟩,⟨Z1553,Z2427,Z3328,Z1553⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1874 37),(R u37 Z2703 37),Z3923⟩,⟨Z774,(R u121 Z2093 121),Z2830,(R Z4042 u91 91)⟩,⟨(R u71 Z1171 71),Z2342,(R u121 Z3149 121),Z4122⟩,⟨Z1572,Z2479,Z3449,Z1572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1724,(R (R Z2565 u58 58) u178 178),Z3651⟩,⟨Z599,(R u37 Z1913 37),Z2760,(R Z3954 u76 76)⟩,⟨Z935,Z2170,Z2886,Z4063⟩,⟨(R u57 Z1250 57),Z2369,Z3239,Z4142⟩⟩,⟨⟨(R Z269 u5 5),Z1765,Z2641,Z3745⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1999 71) 101),Z2783,Z3973⟩,⟨(R (R Z1072 u69 69) u81 81),Z2254,(R u121 Z2935 121),Z4082⟩,⟨(R u94 Z1476 94),Z2394,(R (R Z3312 u96 96) u124 124),Z4160⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1839 u44 44) u164 164),Z2664,Z3866⟩,⟨(R u71 Z751 71),Z2051,Z2803,Z4011⟩,⟨(R u7 Z1137 7),(R u101 Z2311 101),(R u57 Z3116 57),Z4110⟩,⟨Z1557,Z2439,Z3359,Z1557⟩⟩,⟨⟨Z453,(R u37 Z1882 37),(R u37 Z2712 37),Z3931⟩,⟨Z778,(R u121 (R u73 Z2106 73) 121),Z2836,(R Z4046 u91 91)⟩,⟨Z1182,Z2346,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z4126 u124 124)⟩,⟨Z1594,Z2486,Z3501,Z1594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1729,(R Z2588 u122 122),Z3666⟩,⟨(R u73 Z631 73),(R u101 Z1934 101),Z2766,(R Z3958 u76 76)⟩,⟨(R u84 Z950 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2907,(R Z4068 u96 96)⟩,⟨Z1358,Z2373,Z3255,Z4146⟩⟩,⟨⟨(R u7 Z311 7),Z1791,Z2645,Z3754⟩,⟨(R u7 Z722 7),Z2023,Z2790,(R Z3977 u124 124)⟩,⟨Z1083,(R (R Z2275 u76 76) u124 124),(R u121 Z2940 121),Z4091⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2406,Z3318,Z4164⟩⟩,⟨⟨(R u7 Z342 7),Z1845,Z2679,Z3901⟩,⟨Z764,Z2056,Z2807,Z4016⟩,⟨(R u7 Z1146 7),Z2330,(R u57 Z3124 57),Z4114⟩,⟨Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3385,Z1562⟩⟩,⟨⟨Z493,(R u101 Z1891 101),(R u101 Z2729 101),(R Z3939 u76 76)⟩,⟨(R (R Z805 u76 76) u96 96),Z2126,Z2843,(R Z4050 u96 96)⟩,⟨Z1196,Z2351,(R u94 Z3188 94),Z4130⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2493 57),Z3522,(R (R (R Z1627 u28 28) u30 30) u160 160)⟩⟩⟩,⟨⟨⟨Z156,Z1735,(R (R Z2593 u82 82) u122 122),Z3690⟩,⟨(R Z649 u69 69),Z1957,Z2770,Z3964⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2217,Z2911,(R Z4072 u96 96)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2380,Z3260,(R Z4150 u124 124)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1817 u67 67) u97 97),Z2649,Z3816⟩,⟨(R u71 Z733 71),Z2029,Z2794,Z4001⟩,⟨(R (R Z1097 u30 30) u150 150),(R u37 Z2284 37),(R u121 Z3037 121),Z4099⟩,⟨(R u94 (R u90 Z1544 90) 94),Z2412,Z3323,(R u94 (R u90 Z1544 90) 94)⟩⟩,⟨⟨(R u71 Z362 71),Z1867,(R u84 Z2686 84),Z3911⟩,⟨Z770,(R u57 Z2067 57),Z2815,(R Z4038 u91 91)⟩,⟨(R u71 Z1163 71),Z2336,(R u121 Z3138 121),Z4118⟩,⟨Z1566,Z2463,Z3415,Z1566⟩⟩,⟨⟨Z512,(R u101 Z1901 101),(R u101 Z2742 101),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u1 Z825 1),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2858,Z4055⟩,⟨(R Z1203 u20 20),Z2356,(R Z3205 u122 122),Z4134⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3608,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460461 ok2460461)
