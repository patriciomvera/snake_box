import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1885785 : Store4 := (node (node (node (node (node (lf 155653) (lf 9076653868811560468630) (lf 139103053717709) (lf 3490077)) (node (lf 10134659219) (lf 46734412161093) (lf 9076870068535266164902) (lf 3539297)) (node (lf 121506572230797) (lf 15906611405) (lf 7584210991) (lf 15302066276)) (node (lf 96218878664867) (lf 48934106603593) (lf 1007675) (lf 2031683))) (node (node (lf 13221601413) (lf 11585104751532957909034) (lf 1008928926708908190) (lf 3424565)) (node (lf 117108525703317) (lf 8412634141899923931268) (lf 128108608659625) (lf 3359091)) (node (lf 12819095707) (lf 62128917192721) (lf 141303419363561) (lf 16644374568)) (node (lf 1062952877965025420) (lf 119311307448473) (lf 1139548160517701820) (lf 138552693194836))) (node (node (lf 110511187435657) (lf 103915996946589) (lf 9445746397716005126304) (lf 3178821)) (node (lf 10268893333) (lf 99135754527523827993837576) (lf 15906726059) (lf 3408255)) (node (lf 1335331) (lf 14698586323) (lf 13651140118577370775602) (lf 125356405981236)) (node (lf 35737416605737) (lf 16846151899) (lf 1157563659344150720) (lf 35737416605737))) (node (node (lf 2214731785) (lf 864796144030826654) (lf 130307766132963) (lf 3490133)) (node (lf 102815008792731) (lf 1794243) (lf 130307900350637) (lf 16912539772)) (node (lf 56628003282983) (lf 990909030104334484) (lf 16712130743) (lf 15436529766)) (node (lf 3557187619) (lf 68725718556749) (lf 3211535) (lf 3557187619)))) (node (node (node (lf 1106053) (lf 12953510041) (lf 9298167940976811344076) (lf 3227943)) (node (lf 7748434236364146507923) (lf 117111747322053) (lf 57731273498697) (lf 3457383)) (node (lf 8117414157133615939724) (lf 778319) (lf 132507192090855) (lf 16912679036)) (node (lf 129205167038635) (lf 123709622509781) (lf 16846250171) (lf 125357748158536))) (node (node (lf 188423) (lf 138001528610971) (lf 53332690051161) (lf 3359035)) (node (lf 7822230218758660702340) (lf 98530627489893313900199942) (lf 132506789388489) (lf 3252619)) (node (lf 35736342749213) (lf 132506252353741) (lf 9445818464107210014896) (lf 102266124582956)) (node (lf 11879702695) (lf 136904298930329) (lf 7986864191) (lf 16644833376))) (node (node (lf 86321394720901) (lf 35738356244527) (lf 6913040483) (lf 3342663)) (node (lf 14563877013) (lf 128106595147973) (lf 68727060930667) (lf 3539327)) (node (lf 11476983971) (lf 8043744303020015894674) (lf 2023603) (lf 138550545711156)) (node (lf 62126769446929) (lf 53332555817045) (lf 3195139) (lf 62126769446929))) (node (node (lf 9731940489) (lf 175926223028256) (lf 129757741859012) (lf 3424599)) (node (lf 981886983952621714) (lf 6241787981) (lf 132507057823917) (lf 12080840756)) (node (lf 100617059360931) (lf 103367511432038939215151126) (lf 16712130777) (lf 13087752250)) (node (lf 12282388643) (lf 123709890978005) (lf 3326223) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 16711606425) (lf 6510338139) (lf 3424553)) (node (lf 46732801187861) (lf 117111478853765) (lf 57731273269289) (lf 3285391)) (node (lf 4228128799) (lf 1827023) (lf 62129856946281) (lf 94569274638376)) (node (lf 1053937981860438178) (lf 136904298930391) (lf 208915598884972) (lf 16107823216))) (node (node (lf 1237127) (lf 9224227824150619963546) (lf 12986944728738600517712) (lf 3350935)) (node (lf 1252047977422446598) (lf 8486430125394151096454) (lf 132506789159081) (lf 3375485)) (node (lf 53330676293661) (lf 8855446076609906966672) (lf 9445818463007429755056) (lf 16644407340)) (node (lf 12819226795) (lf 6241869851) (lf 1720442135784439870) (lf 138553766936676))) (node (node (lf 112710479093893) (lf 4362592287) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 14563877001) (lf 128106595147913) (lf 68727060930637) (lf 1490951)) (node (lf 3557138467) (lf 12544182333624451366932) (lf 1859795) (lf 1597622)) (node (lf 132503030849709) (lf 51133398294557) (lf 3326211) (lf 132503030849709))) (node (node (lf 11879587985) (lf 581699) (lf 108203214782563847118798886) (lf 3227993)) (node (lf 51129505521691) (lf 5167947789) (lf 139104127590605) (lf 1245251)) (node (lf 8486285992611741450374) (lf 9076798002144061571270) (lf 1153058410315186392) (lf 16644522042)) (node (lf 1482805) (lf 121510733455517) (lf 3227927) (lf 1482805)))) (node (node (node (lf 1089541) (lf 16711491737) (lf 6376054815) (lf 3244331)) (node (lf 117108257235091) (lf 125907840311429) (lf 62129453998121) (lf 3408241)) (node (lf 4228112407) (lf 62128917192781) (lf 13577312605488510795824) (lf 123156577386536)) (node (lf 1062952877965025450) (lf 136903762043033) (lf 141304224653533) (lf 117661971955796))) (node (node (lf 9740205138888510980100) (lf 139100906021045) (lf 12986944727638820388896) (lf 3473729)) (node (lf 118209782145171) (lf 48933703852101) (lf 7315742819) (lf 3506557)) (node (lf 123705863954585) (lf 5704933395) (lf 1007699) (lf 109963242962996)) (node (lf 16040583343) (lf 14832853203) (lf 141304224751841) (lf 16644964464))) (node (node (lf 1433759) (lf 106115691405471) (lf 15772475619) (lf 3490125)) (node (lf 50031738724379) (lf 8560262142083443753096) (lf 132507057873125) (lf 1695879)) (node (lf 6778429481) (lf 121510330671253) (lf 974951) (lf 14228570196)) (node (lf 132503030833297) (lf 53332555767837) (lf 3514795) (lf 132503030833297))) (node (node (lf 1543675923) (lf 1630403) (lf 9076870068535266394310) (lf 3375457)) (node (lf 10478164982626875768844) (lf 14832771277) (lf 8855504637150434525356) (lf 1695896)) (node (lf 10920940892388331929608) (lf 9076798002144061472918) (lf 8389615707) (lf 126456722931776)) (node (lf 12282388631) (lf 123709890928797) (lf 3277083) (lf 12282388631))))) (node (node (node (node (lf 286725) (lf 12282405033) (lf 121510330736797) (lf 3522845)) (node (lf 10403094675) (lf 55531042054213) (lf 9076870067985174806694) (lf 3228003)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 7449960551) (lf 15436284006)) (node (lf 102816082665643) (lf 53332287348809) (lf 16980599019) (lf 2031811))) (node (node (lf 13221666949) (lf 11585104751532957909018) (lf 1008928926440472734) (lf 3473717)) (node (lf 117108257235077) (lf 8412670172895966150788) (lf 136905372803303) (lf 3391859)) (node (lf 14966579355) (lf 101553310987325458780586000) (lf 141303419363505) (lf 138549740404776)) (node (lf 3288719403) (lf 136903762026649) (lf 1153060608667254972) (lf 16644751446))) (node (node (lf 6198790635083801870468) (lf 139100905906333) (lf 9445746397715736690848) (lf 3342661)) (node (lf 10805780631) (lf 99135754527527676485877768) (lf 16040943843) (lf 3441023)) (node (lf 319523) (lf 14295916691) (lf 2056439) (lf 126455917625396)) (node (lf 62126769446957) (lf 14967070875) (lf 1157563658807279808) (lf 62126769446957))) (node (node (lf 3288604689) (lf 1581121) (lf 1062977070778040516) (lf 3539285)) (node (lf 102814874558611) (lf 1925315) (lf 139104127639725) (lf 10470227996)) (node (lf 10847144907794593103878) (lf 990910679573102740) (lf 16577781975) (lf 16107618416)) (node (lf 3557187603) (lf 51132995575837) (lf 3244303) (lf 3557187603)))) (node (node (node (lf 1335429) (lf 16711688375) (lf 9298154428528259072156) (lf 3326247)) (node (lf 1220629) (lf 125907840344261) (lf 57731273498665) (lf 3506535)) (node (lf 8117414157133615890572) (lf 909391) (lf 1080995317913600174) (lf 12215091228)) (node (lf 102816082649251) (lf 119311441764553) (lf 16846119099) (lf 131954818023496))) (node (node (lf 319495) (lf 7010609527555859234970) (lf 53332690051105) (lf 3391803)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 132506789388457) (lf 3449251)) (node (lf 53330676293663) (lf 132506252353737) (lf 8892402629997261095088) (lf 116559775957036)) (node (lf 12819243183) (lf 136903761928345) (lf 7449862207) (lf 126459138850916))) (node (node (lf 95118293082253) (lf 35738356244511) (lf 7181475939) (lf 3424585)) (node (lf 10805780617) (lf 110514274869385) (lf 68726792478821) (lf 1245191)) (node (lf 15235080355) (lf 1744981) (lf 2056419) (lf 12483739706)) (node (lf 91882494582086001678942224) (lf 68725987057755) (lf 3227907) (lf 91882494582086001678942224))) (node (node (lf 10805715081) (lf 1441187619047604256) (lf 129757943210180) (lf 3473751)) (node (lf 1286173) (lf 7315529805) (lf 139104396091597) (lf 1491096)) (node (lf 127005875298467) (lf 103367511405016791359471638) (lf 17249018089) (lf 13893058618)) (node (lf 12282388627) (lf 139103322218715) (lf 3358995) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 12148088985) (lf 6510338135) (lf 3457321)) (node (lf 46732801122309) (lf 125907571875973) (lf 62129454227529) (lf 3309935)) (node (lf 6375612447) (lf 1958095) (lf 62129856946225) (lf 12215189544)) (node (lf 1417261) (lf 123709622509721) (lf 208915598884956) (lf 2031695))) (node (node (lf 1368199) (lf 9224218816401005428890) (lf 12986944728738600517664) (lf 3375425)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 9150666052579047833768) (lf 3391869)) (node (lf 53330676293649) (lf 1728595) (lf 1007735) (lf 12215287860)) (node (lf 16040452267) (lf 6376087579) (lf 1720442135247568958) (lf 131956831289446))) (node (node (lf 112711552966797) (lf 4228341807) (lf 15504023779) (lf 3244363)) (node (lf 7969714099905612644488) (lf 8560262142083443769540) (lf 68727060930605) (lf 1491079)) (node (lf 3557138473) (lf 12544200348022960848916) (lf 1728691) (lf 13423263816)) (node (lf 97318390276241) (lf 68725718605853) (lf 3350935) (lf 97318390276241))) (node (node (lf 14027202705) (lf 680003) (lf 108203214755541699262988326) (lf 3359067)) (node (lf 10478164982626875818004) (lf 7315628109) (lf 139104127590573) (lf 1597592)) (node (lf 8486322024707362447494) (lf 8191327264458147414166) (lf 2056315) (lf 109964048269376)) (node (lf 169328347856916) (lf 139103053766813) (lf 3277079) (lf 169328347856916)))) (node (node (node (lf 73733) (lf 864791196094234776) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 117108525670547) (lf 125908377182341) (lf 132506789404901) (lf 3457393)) (node (lf 12819112095) (lf 62128917192777) (lf 13577312605488242360368) (lf 125355600674856)) (node (lf 1062946280693907596) (lf 136904298930389) (lf 1153060609606910172) (lf 126458065109076))) (node (node (lf 84122371432581) (lf 103916399599773) (lf 141302345490641) (lf 3506497)) (node (lf 118209782210711) (lf 48933166948361) (lf 7315742763) (lf 3539325)) (node (lf 88521223381137) (lf 6107619411) (lf 1007667) (lf 13893009460)) (node (lf 1450033) (lf 16846135515) (lf 141304224686305) (lf 138554572243056))) (node (node (lf 927837191354318982) (lf 105015911309487) (lf 15504007331) (lf 3178833)) (node (lf 10404224882845128286226) (lf 12175328519692063703106) (lf 139104396091627) (lf 16107233392)) (node (lf 3557138437) (lf 990910679573217476) (lf 974935) (lf 14362787926)) (node (lf 7084346957107568115856) (lf 68725987057741) (lf 3547567) (lf 7084346957107568115856))) (node (node (lf 1812111379) (lf 1728707) (lf 9076870068535266394278) (lf 3408225)) (node (lf 121506840682651) (lf 14832738501) (lf 1957999) (lf 14228324436)) (node (lf 11879653543) (lf 9076798001593970114710) (lf 8389615675) (lf 131954281152576)) (node (lf 12819292327) (lf 139103322218701) (lf 3326235) (lf 12819292327))))) (node (node (node (node (lf 286739) (lf 12282405017) (lf 139103053717661) (lf 3178785)) (node (lf 12013707411) (lf 55531042086981) (lf 1908841) (lf 3359079)) (node (lf 8117288054694580748428) (lf 663631) (lf 7449927727) (lf 16107372656)) (node (lf 102815948431523) (lf 53332287332425) (lf 16980599003) (lf 16913031292))) (node (node (lf 882786900221427845) (lf 105015911211163) (lf 1004422578034032798) (lf 3506485)) (node (lf 117108525670533) (lf 1630279) (lf 136904835915977) (lf 3424627)) (node (lf 14966841503) (lf 101553901283135817486237712) (lf 141303419347153) (lf 98967589650476)) (node (lf 7449485359) (lf 136904298930377) (lf 8255168575) (lf 138552827412566))) (node (node (lf 7379454313395251101828) (lf 7084401006900703232156) (lf 9445746396616225063072) (lf 3211591)) (node (lf 119307817394327) (lf 114912455614661) (lf 9224444023324234498218) (lf 3473791)) (node (lf 352291) (lf 14698602707) (lf 2023651) (lf 131953475846196)) (node (lf 35737416572945) (lf 9224371956933029675162) (lf 1157561459784024256) (lf 35737416572945))) (node (node (lf 5436088337) (lf 35738356162593) (lf 129757943210210) (lf 3359063)) (node (lf 120409073885339) (lf 1053962173398220994) (lf 139104396091621) (lf 11275534376)) (node (lf 127004935774371) (lf 1761367) (lf 16577781943) (lf 2031798)) (node (lf 12550840499) (lf 68725718556701) (lf 3260687) (lf 12550840499)))) (node (node (node (lf 1597573) (lf 12282306713) (lf 1826911) (lf 3375401)) (node (lf 29139004465171) (lf 112713432342661) (lf 62129454243913) (lf 3539303)) (node (lf 1302559) (lf 1712335) (lf 1076488969238724782) (lf 116558702215196)) (node (lf 129205167055019) (lf 136903762043093) (lf 2072701) (lf 16644636744))) (node (node (lf 581639) (lf 9224227824150620029098) (lf 53332690018337) (lf 3440955)) (node (lf 1252017190627065862) (lf 127008023060679) (lf 136904835899593) (lf 3187075)) (node (lf 35736342732817) (lf 132505178546321) (lf 9445818464107209818288) (lf 125355869110316)) (node (lf 16040468655) (lf 9150593986187843240136) (lf 1720442135784570974) (lf 131956697071716))) (node (node (lf 112710479126669) (lf 4362592315) (lf 7181492323) (lf 3457353)) (node (lf 119307817394313) (lf 114912455614601) (lf 68726792478765) (lf 1245319)) (node (lf 1017911383730471075) (lf 12544200349672429731908) (lf 2056403) (lf 12886392896)) (node (lf 97318524526761) (lf 53332555816989) (lf 3252619) (lf 97318524526761))) (node (node (lf 11879456905) (lf 175926222913568) (lf 1892455) (lf 3490135)) (node (lf 18143888236565) (lf 6241755205) (lf 139104396091565) (lf 12483493946)) (node (lf 127005875364007) (lf 103367511432038939215052822) (lf 17249018073) (lf 125356808634426)) (node (lf 12550824099) (lf 123709890977949) (lf 3178773) (lf 12550824099)))) (node (node (node (lf 1597603) (lf 16711590041) (lf 6510338079) (lf 3522857)) (node (lf 10182981046450943836164) (lf 125908377247941) (lf 62129454227497) (lf 3342703)) (node (lf 2080595991) (lf 1712209) (lf 62129856716849) (lf 109962437656616)) (node (lf 130304812884109) (lf 136903762043081) (lf 208915598770268) (lf 2031823))) (node (node (lf 1630343) (lf 9224227823600260169882) (lf 12986944728738600452128) (lf 3408193)) (node (lf 118207768879251) (lf 1646665) (lf 1925227) (lf 3416479)) (node (lf 10625756950164884652048) (lf 5839167571) (lf 974899) (lf 105565196386356)) (node (lf 12819226791) (lf 104576584825608357357961242) (lf 1720439936224313406) (lf 16644882534))) (node (node (lf 9961593105864873607174) (lf 4228341791) (lf 15772459235) (lf 3293515)) (node (lf 1269787) (lf 8560262138234951729288) (lf 68726792429645) (lf 12483354682)) (node (lf 6778363945) (lf 121510599237843) (lf 1126035161941164210) (lf 1491023)) (node (lf 132503030833321) (lf 53332555767885) (lf 3449251) (lf 132503030833321))) (node (node (lf 7674638256168252833928) (lf 811075) (lf 108203214782563847118569510) (lf 3277151)) (node (lf 10478164982626875817996) (lf 100344827939109294114897932) (lf 130307497500845) (lf 13423018056)) (node (lf 1384489) (lf 9076798002144061571222) (lf 1024123) (lf 123158187999296)) (node (lf 103366241173652) (lf 123709890928845) (lf 3195163) (lf 103366241173652)))) (node (node (node (lf 106501) (lf 1116998272919339160) (lf 123710025195735) (lf 3375413)) (node (lf 86321931657349) (lf 8412670172896167502018) (lf 136904835916005) (lf 3482023)) (node (lf 14966595743) (lf 53331750363153) (lf 13577312604388730732592) (lf 126455112319016)) (node (lf 8707709976289488486540) (lf 123709622493337) (lf 1153060609606910140) (lf 131955623329876))) (node (node (lf 110510650499205) (lf 139100906021037) (lf 8302034753247350751392) (lf 3522881)) (node (lf 7895918115861830975622) (lf 99135754527527676485877828) (lf 7449960491) (lf 3359103)) (node (lf 123705863938201) (lf 5839151123) (lf 811091) (lf 117659824472116)) (node (lf 35737416622121) (lf 14832853147) (lf 141303956250849) (lf 16913465468))) (node (node (lf 1187857) (lf 105015911309471) (lf 15772442787) (lf 3391829)) (node (lf 10404368998033204142098) (lf 1679555) (lf 132507057873069) (lf 2031623)) (node (lf 6778429485) (lf 990910679573217428) (lf 16712130791) (lf 15033876576)) (node (lf 8855301943827497287824) (lf 53332555702301) (lf 3227913) (lf 8855301943827497287824))) (node (node (lf 1812127763) (lf 1859779) (lf 8781695141208057757862) (lf 3490145)) (node (lf 86322065875085) (lf 15906480325) (lf 7584211051) (lf 14362542166)) (node (lf 1400875) (lf 1777753) (lf 1007723) (lf 16644571200)) (node (lf 12819292311) (lf 123709890863261) (lf 3391773) (lf 12819292311))))) (node (node (node (node (lf 9518817198302440767492) (lf 16711606453) (lf 139103053652125) (lf 3211559)) (node (lf 10403111059) (lf 97926681079912863791333380) (lf 62129454243941) (lf 3424615)) (node (lf 8117414157133615939732) (lf 647239) (lf 110620845065368920025317422) (lf 2031768)) (node (lf 129204227498147) (lf 1549291054346977352) (lf 16980598971) (lf 116561655005256))) (node (node (lf 73735) (lf 138001528610987) (lf 1843297) (lf 3522869)) (node (lf 117110136348821) (lf 56630687899719) (lf 136905372803301) (lf 3539315)) (node (lf 1318945) (lf 123709085556937) (lf 9445818464107210014928) (lf 12215222316)) (node (lf 7449600047) (lf 123709622395033) (lf 7986864223) (lf 125359358771296))) (node (node (lf 42333143965709) (lf 1564735) (lf 1859683) (lf 3227975)) (node (lf 10805780629) (lf 119310502125765) (lf 1941613) (lf 3506559)) (node (lf 811043) (lf 14430134419) (lf 2023635) (lf 16644472884)) (node (lf 62126769446953) (lf 1810525) (lf 3162371) (lf 62126769446953))) (node (node (lf 5436219409) (lf 175926223028272) (lf 127558718603460) (lf 3408215)) (node (lf 981871590655615122) (lf 5436448837) (lf 132507057823949) (lf 11543969836)) (node (lf 127005875314855) (lf 103367511432038939215151174) (lf 16577650871) (lf 16912924796)) (node (lf 12550856883) (lf 68725718491165) (lf 3293455) (lf 12550856883)))) (node (node (node (lf 1335431) (lf 16711606441) (lf 53332690034775) (lf 3408169)) (node (lf 46732801122323) (lf 125908377215173) (lf 62129454243881) (lf 3309933)) (node (lf 2214846491) (lf 1695943) (lf 1974385) (lf 16644276252)) (node (lf 129205167022243) (lf 119311441764505) (lf 1711436586065690716) (lf 138551887888456))) (node (node (lf 1122439) (lf 9224227824150620029082) (lf 53332555800609) (lf 3522875)) (node (lf 10256777031044682629126) (lf 7896134315035445444742) (lf 136905372803273) (lf 3219847)) (node (lf 53328528777233) (lf 8855378520966094717072) (lf 9445818464106941382832) (lf 131952938975276)) (node (lf 11745452199) (lf 6376104027) (lf 1720442135784570942) (lf 16644866148))) (node (node (lf 95118293049477) (lf 4362592303) (lf 6913024035) (lf 3539273)) (node (lf 14563942553) (lf 119310502125705) (lf 68727060930661) (lf 12080701492)) (node (lf 3557105699) (lf 12544200349672429731860) (lf 2056371) (lf 1491011)) (node (lf 106114751783085) (lf 68725718605909) (lf 3260675) (lf 106114751783085))) (node (node (lf 14026940553) (lf 565315) (lf 108203214782563847118798918) (lf 3539287)) (node (lf 18143888236557) (lf 7315497029) (lf 132507057627309) (lf 12886147136)) (node (lf 6715398561535624495238) (lf 103367511432038389123694614) (lf 16712016089) (lf 131953878499386)) (node (lf 12550824083) (lf 139103053766869) (lf 3211543) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 16711688345) (lf 6376087639) (lf 3195179)) (node (lf 86321931657363) (lf 117111747289221) (lf 57731139051561) (lf 3375473)) (node (lf 6375596059) (lf 53331750395977) (lf 13577312605488510992432) (lf 117659019165736)) (node (lf 846773498580123788) (lf 119311441666201) (lf 141304224768237) (lf 16913129596))) (node (node (lf 40134926016521) (lf 106115557187757) (lf 12986944728738332016672) (lf 3440961)) (node (lf 118209782161559) (lf 44535120453701) (lf 7449976939) (lf 3441021)) (node (lf 88521357631641) (lf 6107603027) (lf 1007715) (lf 13087703092)) (node (lf 16040452263) (lf 14967087323) (lf 141304224751857) (lf 138553901154406))) (node (node (lf 1302673) (lf 106115691405487) (lf 15369789603) (lf 3342667)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 1597575)) (node (lf 3557105669) (lf 121510330785989) (lf 2023543) (lf 1695926)) (node (lf 106114751766673) (lf 68725987057749) (lf 3482023) (lf 106114751766673))) (node (node (lf 1204243) (lf 1614019) (lf 127008828350631) (lf 3318163)) (node (lf 10478164980977407000588) (lf 14027432133) (lf 139104127393965) (lf 1245263)) (node (lf 2751782921) (lf 9076770979996205891734) (lf 8389615723) (lf 125357211287616)) (node (lf 12282388647) (lf 139103322218709) (lf 3244315) (lf 12282388647)))) (node (node (node (lf 13221568645) (lf 1531963) (lf 123710025162911) (lf 3391797)) (node (lf 99516339658901) (lf 7822338331541218279556) (lf 128108608659657) (lf 3539313)) (node (lf 10671579287) (lf 62127843385361) (lf 141303419363565) (lf 131952670539816)) (node (lf 1062952877763674252) (lf 136903762026697) (lf 1153060609606779068) (lf 16644735060))) (node (node (lf 110511187370117) (lf 139100906021021) (lf 9445746397716005191840) (lf 3547567)) (node (lf 7896026205551422750854) (lf 99135754491495030974873608) (lf 16040960235) (lf 3383707)) (node (lf 123705863905425) (lf 14430150867) (lf 679987) (lf 123157382692916)) (node (lf 62126769446959) (lf 14967070931) (lf 1157563659344281792) (lf 62126769446959))) (node (node (lf 2214731789) (lf 864796144299262110) (lf 1876069) (lf 3424597)) (node (lf 10404369013426501148690) (lf 1794253) (lf 139104127639781) (lf 2031751)) (node (lf 1368103) (lf 972894631594852500) (lf 16712130775) (lf 15302312036)) (node (lf 3959857203) (lf 68725987057693) (lf 3162383) (lf 3959857203))) (node (node (lf 82814444134824463330082835) (lf 1613893) (lf 9076843046387410583718) (lf 3514795)) (node (lf 121506572230805) (lf 13758931085) (lf 7584211047) (lf 15033630816)) (node (lf 10994736874783114616866) (lf 53332287348821) (lf 1007707) (lf 16107724912)) (node (lf 12282290327) (lf 139103322218653) (lf 3440925) (lf 12282290327))))))
set_option maxRecDepth 524288 in
private def p1885785 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9de13b801684fb09f400b45d18c621742305c6310c1517ee31885fa85b719dc16d40558cee0152003c691000d0c9635483248ca31aa433846098d5218222f8c6a90be1191e35486468c7f1abc32845c98d5e17222efc6ad0bbd185631f86148bcf1aac2f345e38d6a178a315c6b50c550bd633f82f48cab19fc336464d8d3a1a6a310c69d0d1117ae34e864c876b1afc1da407f8d7e01fa2a0c6a70a81179e35285408bc71a8c2a043258d060c921dac67307690bd632c82f485b7195416d407f8bd601fa02ac5e700a9177e2ef80548b9f178c02a40078b9e001a2e8c5d1000d18061c186208a5f21ac297444f83ce180213ac275089d0c4e13b882083670c4c0d9450784fa1ffa1fac3f510b9114613e87c488430e54411413f89c604fa0b1c02b02c502b601480ac864b09d42284305860a0c92143c26f050d106e185850686130c2420d4039804e00e2155c02d05550aa601682a886470c1419140b1805202c2057c029015d0cbe13c880e853f09dc14f4045805e0112021c02f00850c36186832e817b00c405e40bf806202fa0b9c03302e505c6019817082df00cc0b74311862210821a4c27b06910a7613b829c854309dc150450b8626142a212c3110849108e1888422856709e415942af84f20aba286c3130a190ac613c82b08b8f03fc2e343c386220f0a118c23100a90de61f28378911f078c0f081570b9917262e480068c5f18fc31746298d7e18a2404c071101122360e9805a8bd31afc2f441d183b2074402d488b811e1f1a444c1850459221e2c4822c80eb010403a452989d214a22fbc0dd0b97001c2e585f6910b21840f94835906a164a440c1e704762202441c1e7110316240c4822c90ff05f40cc487d8dca21ee0ac870090f305643d646058c0a0152310c431056e0d9a302c5df0d5a18121bcc0910c410dce1b9854706f121b62ba85928bcb158c156837884631a442f2422b8462153c11543bb82b21cb2196c3bb077a08ba03ac32d00e914be436852e854709dc1514877830e131243ac0b506e921ce05b83748a5f14bc2988301097e0b9217cc2fb05f20b4a438c55306e921be0ae81530e3521b613b827905a521ae189830d0a5d0dae19a836a908312a4231462183e61884420859290d306140cb4867830a0532207c33b081e0d9a2eec5750b611026025813b02150ee635485dc8607041c08183b906061022432c37706f20d14210460d8d0a18323ecc1f30fb20d3a32bc65705b51f0e202835c85870c7416142cf86ea0b3c1bd444f889a113c3e1486387ae0d3a430c53f069d20d641a834e90bf16443f6851c8bc3178402a485d8a9a111417b835a90b712942b8461380a6067a2ebc5d70c25184635586108f93126c232464b8f92192a329c65305b521662a6854310af02dc1bb485581e20d4a429c3a510a312b42b8484f852a11a23e2c54b08aa1f142cd484d8526119a09fc23d0312067a09cc139027d20fe2298563055a127c23f48238aba129441f47fb8a7614d43fd48219042167417d88228ccb0fbc42645ed8d7e19922e3c083077a039a04ac007012a171c35685ec909b0d041b0484b88a60a3c24f8466883b10741a2837090930d041ad484781460d7a422c0b7055a0dda421c5750b21210635586b6836712fc28581b9036608b2410c5a30b3e136c2758820907f0ab4408855108fd0f0e09183c3084116d619a83688b6716d429985b2907b1604110483b8a6a14ec2d848398e8e20de0ac87ae906b1adc32fc6ab0cbd20ce1998374906314ec2c946018c02016c417c0e104ba08ba300c1830c0120b614784628ed3038c3b446518ca20b6a300c25b045917662ec86009057061411942598142101419f835c84af095c12c4829882616c20e6c1cd00b5209e11f859e904b0e8405080d29047160c410c58505c9207e2298462903b13cc23245fd8d6a17f240dc2110e2520662728464902f07542768530902b0bf417d859a8c07180c409c20f0dd5180e10c8331841a1d9216ac60305aa0b5c145833090230ab42b183768af715ec2c9480f8aba157c159480d8a8608ba405c01704ee09e416a425984b2016a404c1ab0236016a301c30d061e0b5a2edc5db0c05201e276859c8fff154422b87ff06bd17d635785f4900b13cc2ce48038c3e18d230bc6af0c2d20061d583a10f3d1ffe04c80168ed30d0c04446d58ed21b5400b47fd87560e5c3d147fb8fba099a3fcc55d093a15c23fbc05505b6178435786508feb0fe41ae47f3894e15c23f8c587080a167a3e6c7cd04d919f633f867c8d6710cc35986b50cf51fbe19f83768fdb1f2c34c47eb8fce1a5a3eec5af0d7b1f7435e46878d561a1a3f4c3d9026210ca3f3c6bf0d791f9634386ab0d851f8e2c385548943114c250847a8fc31b0c334c6ab0cd11f7e1a085548fbb1afc31946278bb6189a3edc33f06e11f6633086248faf02641a1835c8d430f942c9413f827e016a2f4c6a10a81029e05381f48343012c0d045d380aa174c2f447d58096016a03ac04b00e91f4e25387d189d21192330c5d90cc11f3e0ef81f28f9b18d43e5c6b50d651a1635f86848f931aac31b47c7800e01542e486af0bc1173600385cb8b9a172a31ec5db0c79197635a865c8f8b0fac1fd82e48f87001c16d85cb0d52194a3e0c3f70b3517562ea86208c3f1ad430f42e385c6005a3dfc28f06b5) (q (ReplayFast.packedGroup 6 0x7ca125c49b04951dc620384eb0b411dae46687708bef1dac1f984070bed240e15688ba8a3313f428c4901867e0e341ae48ff8f960f5c43648cb890e2242162c1f31196164a035c2c50a55010e1d285bd06560b4c16b801f008601ac03688b508860edc29748fd8b7a1afa448c6d909fe2242479c0a106c515e62bc840f11e6164a47dc5790b2523e62c9859105e60f2c32948f7898e1ffa348c55d0d2123d60e2813304d923ce3e586669197022c1e3835c882f17840ab814f03c6172219dc33b082e156c27f88ca91e3093c12887f68b9b053c2e64577899215dc2c848ef8a0213f43fb46b38d66164a265c4cb108517ae2f5867a91db133c249885e911f223c0f948eb898e11920b0c4ff049e058436c88e98fca11d2473c079015923962f880ac91c70f1c2c948e187be21b2464c4af1191237e27f87ec91bb07a42b2816b0401236e2ae857091b30c6c21b47eb8b661fac34548d789be1ffa46ac27f08c5200e2be880291a70cd41b348d1867e0d6a401c57f0fed1ca622c85548d4b0fbc1ae450d8522211a244c5310a4e06b42864177891211240bb468b8636126428d466b82620244136880303e5188635287288bd719741a742c181261f1a0bbc66b0bd61884160817708e51a1e237868b0d0e195436183670a7222da467c5830b39233637682110e95232e153878291930e942b848198b721afa189c4e50b3a0c4c2a58462895712ac40c48c7825609a2462c55f071a1f6a444c1ed1111230e0f780e3045d128e2de8571094612bc155458f82ae163a3a4c749040e1d9a460c32b05b122fe1fc80a106b922f601182a08903120417d86829177159c05b87ee9173063c0a647cd83d207ac13b45958f9a16523f6c8430fda145a45bc55b082616b20dbc55d08fe11e40db816e8d7f157c35f48b58b7a0cac1d284448bf7088c03e80dd8442088c25d80dd0bf6195a408c0b9068e204239cc739094a1d0a3e8c2ff0215092e22987d0821f092c087826891670c5422243238646146a087c10f044522c606a8106837b06f412782668d1f159422d816b08f5163e2f084d7829e172216dc4d705b61a3a08ac115044509ce1f084d10b1d09be139826f069922be229849f08c922b622b84689157013c0124143828605e2454c4bd02fd1e5e0b181788cdb1e5c00a800d002619b2453c1c704cd229618a843c8d4f16142c186f9001a1a9a44cc27f08d11e46272859a802f13b427b8791002a003400980168e5f13b444c472d8e5e139439648a3846e194a450c1570b9a2082353c6f90b061614353489f8642146a44ec13104d1006e00d8178913313cc3d643d584f609f42aa431986320f5421842ed869e0bb41a8430991320c223c2c27304de0d422b1c563093e1e12124c1bd0492099a44dc4f30b41226619b83af069d19062ef85e10c82172419c834f06a20bb414341118222044c2d842558b02105412a42538b02094c28085ae912f09fc01246c58d8a188423747e1849a1f8244ac4ff0ab216b212ac2550b6121060a9873085170a2c420489380b2015c0ee48918fd6145a445c58309be1682435c1c70ea1217612686aa90b71f3c30f86351053093413443bb82a60eea05dc0bb06ed208e31987e70b65208612782510b9d207631987e70efd203e0aa87248eff160412686da8e77071c3bf430f8e760c3a1b8c757002a0034009832e817702ec1888370901b160436d47ff88a6127423247e18b021b621cac54b0a9a11fc0ff837685c712742298395055a20fc23c803303fe05b40b588110a160d1c17184bf0526118a3e2c47908fe06dc2854785855a114c41f8479036e142c25f84648f0716b43f08366879317441e483d50cad1dfe12682668ea31604126873784ce1af436c46f38266053c0ab888a8dc3114c24e881c8883103418a8440857b114c2f5864d0a3a146c26384fb08c611e413f82a505791b6e2ad88288db3156427f85ae8daf173c32382708dab0e5442845f7801a17da357c7950b46136c27586a30b0a167a351c00d0d451aa63ca86af0d511b3e2b18485093211e4156878c8d9b0ce41a7430f802a004c006830e8d7f0e442b846a58ed61a92349c1530dcd015625e80550d26106a35ac40d087d1a9635286af8b3e168c2c1858509ee0032356c55d10b51aae0e082668d53167c2d185830b0a13dc35146a7802a004c32c46a58b3e168c2c1858509ee17de00a80130da90ece1d985f68d47005400986308d3b1274229846708ca0bf414f469b8aba16dc348c4a30ae102fe08f8087017d1a2611d804b032d1a0e2a6835c834308ec0d0467f830a221c00a467783de0cb420180e30026162411743c58b160f12339c4550aa90b860f781ed05c108de0f081e30b99075e070825d0455073e11b81cf03ae19ca2a4c549101919ce12b805b01c208aa338c1ed046512062a6835e88fb11f42a28480889f08ec22740178db6005a336c6e10ce5196636686708c631b7c336432f8da61962187c6cf0c610b9636c82e484f300d413c42b3861e0cba158c30f05650abe18782ae85570c3c1584271860e09c2154c307055109c613882aa855309c415442e58dae0b9200ac01505c9003600682e48027004c17240178efe005a339c785002d19c637980168cdb1e0c00b46598ea2005a318c737002d0b86170801684f309e400b427b84f6005a16ec2dd002d) (ReplayFast.packedGroup 6 0x8ec02982570cfd029e0b2860080e701cc0c2800f00160b8411d80bd0cfe08ac02980e1014e05ec39041b38376074438f84ff0bd505ee007886903a60732053c23b017a22242a5800f00160b8433f849300e607b40538838817b095c11d800f017a1dec090817b0d0e21a20bdc1ed014e095c11d800f00160b840c2822900e620e439040fd83661c7a05ec23b001e061412b8809032d021e38d871f0f421c72039c23b00e60e7c07e855103da06142a6822d04ae021c11981210f12029c00781971212053440481cf00b601b40fd80bf104a086a043c18503da21a40bd814c80e708ec007800b05c206140f68087073602f42a6822d04ae0fe43c4807284530a240cf407383da061411682330242003c2128869101206ac21e807300b506ce43c87448203229c31987e70aea1b62043c78903da0614007823b010e02841d180bd0a9a08b41198257032e048440481ab00b601b406981fd017d021e0c2800f00160b8411d81b30cfe08ac02980e1010e07440cb40878476003c00582e1036619fc444854b092607b40538789030a08ac04380530ae61c5411481010915124e27a884e89171d743af87670ec61d4c18d88ec820323741078101033e131c144848b0f4e056439f448b89161e3c3dd87730f49122e243871911be1c12114c1b304760614007800b05c219fc02981bb032d06ce0c2823b04ae067c344800f04ae20243bd812103a208a40c281cf0376091c3c48715091608ec263849303661bf43ba8716836707b422d816b03651dd613386350f96210c38444978aea1b6a249c00f00160b8414484c70d12095c404877b024207440d5805b03a606140e781bb048e125c249875c892f125c3ba4789867e0e3407e449384ce18e432687050ea60c6c249851c892f1d8c3a9831b0926147434f863d04ce1d32249c50f092e124c38d477b830a003c00582e104760424338840300290a2627082888ef308ec0cb41b38aaa06cc241833f055d095e0c2800f00160b8411d81ed00a6012c00a825708ba19c42c48121089e24241304689830a003c00582e1047607b4434868900a6005422e86711212048402d4773922a1eda38cc74302b21eaa38bc7750ef61dcc48a87788e2b003c00582e10476161c20285a10ad313dc27180148917151c2b480fc851313d400a41018e321c5438b89230e3903f60c2800f00160b8411d81ed017a0a2400a867f08ba19c42c481210aaa1584309810101fa0d7207fc1ab01fd121e243848b0f56123c3d6448b891612543d944878e361c7c243871c8c27061411d81ed001e24240cb80ff839e098205ec185001e002c170823b03da1e2405e8457121203fc14a801509c219c40cf81210fa903fe22b835b08d2100c2708014817b0614007800b05c208ec05e861306b6100c07f86710029184e0c2823b0016184c1504789830a003c00582e1047619fc201835b0c270bf43094497892e125424c8788892f1eb424b878a85130a24201835a924f0e641d582ae924b1674180859e858700dc1614923922a1c7a418c61f0f9620c40f948ef87de10041b8482b848613cc2c285a085c308ec072858b05c220aa443c39f0f7d21d62c3888b0b4213c41b846078c0e058a433c1590ebd19c62c48670908b100c1f883708f0b07bc19747498b16039411746478982221a302c59d0ee20fcc26d837089ab0d1c43a44cb8aea132c421859309aa0f2c3fb45cd82ae173209ac605026918060f6845b10cd139e0ac87488947049418844638e120f161088766860b03941e242e78aa2118a159c5671089069e15984a282331174273402987ae15d42c986b10fce22dc1bf85ed066a156c20983670d6e197c1a686b90cfa180436d81a70b6a04641858029086610c403285cf0c8e09c417385df0cb613fc18246418f0a1902171c56505c505862ac81608f8f156c3e348c9861623ba040c55101010cee2bf833a8177159c05d43958ace0e5233fc1ed0cfd21161cb8844808712bc02144a3806a128a42bc56710ad1f2622987c8917316f446444e783da22e2145c4e7051522fe1ce88be823f158408f49138ace244a00bc4e3002d1cb6397872c8dab157c36a46a38f2a1a8a336c5890cd90ace01a82b2856300d415842ab806a0aaa460c1330b9d0e9e1d388c0924305240b848078b6e201a48fc18904652476271859c92370f1c07948bf8a8e22fa48cc79f067e1e8a1dfc125077e0c4245dc37d07060e1438387a311761e7a48bc1eb0c610abe01a82ae81030d6c1ae8023010209f248ac48d09fe14f2489c34701720dea18ec31d026610e2465c31d086d1f1e20986db0a720d9a17dc5750b5902f61af835d05f60a82043c087017914162ac824f0a0a16ba143c34d01260a1a235c13107b211aa3d0c575099e232a2f5c4cf0fd911c63d085b70f3911ae2f5843284cb13cc23541a38892121c238414582660994110814503461f1a08fc56708261e8a05ec11f017924460058170921f007c151488d83d209e23c1c0910df51a1e0d5888c8abb0f7c35944bf8aba114c24e87c508f212fc3ff453d854e156c1c184130d0e14dc29e8782921b1e5426f84f10d45242e3ca84eb09b61a8a336c5870b1619b2484c1b1036a0532120c72702a61c4a053c241014d241e1e684110865241618d843091f702dc2b3838f0fdd0f4e1e988fa902f16ec40b408d811a))) (q (q (ReplayFast.packedGroup 6 0x1c1c36e87810f2614d4076837d0ffa0e3c3c6879f06360a342cc40ed8f72071c3d4855b0f4615643da87070dba1e043c985350aae0b543c6831b01da1e7c2cc8385051b193434585a70b5213f445386350c76187c33e81f30862055c0a7808f079103b63c6831b0b1a1c1c2ad87a3016e15643da85330a6a155c1a5833f075e0dd43b5840d049a1cec31986350c7618a430f867d04460a340f983c7043a03b421a451d838e1cec31c864d11d6147216ac0b7055a127c0ff847d007e015c16a456b80661c840f885c5072320e42ac82bd0f690b8e11f82430ed6217439841ff907e20440b58630806715ac0ff855704221b9437782e30e12156c37e803307221bd438a87f910f91c5610885bd0e0a071c0ac84990e021c463ff84c710861fb435d85a90c7a229a2b5c1ff04220b8c2ad86fd1032127443e41ff84221b9417181ff0ad621f20ffc21103fd0af627287c883ff21f42ad86fd05c607fc3fc838d05791be627487fe8d7f1a2c2d488a6857b12742ab86e50dee1bc436586ff0dde1c1437d855b0b320af437e42e38ab21c0a0ffc2110ab21c0c37281ff0b8621f417187fe8ad71f24171c4e90d2507fe108855b0dfa156438186ef0dfe1b2c37886f70dca15ac2ab85b70e0a07fc37d859910fa0af63778705038e1bfc17186f509320c6c1c282bc8b3314d431c8623114e06cc0f98821011e17320ffc2110ab61bf42ac87030ad615b42ab887d067e114c0ff80230cee15542c185850b2e19c440f402380460a6c2cc881e8d2f0fcc20383708d130fcc20386a28d0f0fc435142c786ba0b1c1b0467f847e08ba33bc1eb11190e261c4867111a108a61fb833f0712155411488d08ce30a6c14a82e50026005413b466d88ae155214bc403052d18062cf892507de1a8a2e9c29106c515a60f489168777127c229882d121a0d041f787be86ef00c401a8376858b14cc29a861f05890d5e43783bb0e210c9e2a8835708d10b9e14782e7110d03fe19f8326813f03fc04f407181fe01c2008c0ff002113be07f866c89a703fc30044c381fe15a20e6c0ff039901ce07f8072862703fc189400d81fe0032009c0ff0025128e07f8676802b03fc00a41d181fe074223ec0ff10c9114607f8450827303fc09c444f81fe113a02dc0ff00b503a6081810b077a03a222ec3c306e90a5e052829706c50cb607f832d0026003417283d4887b114c14a8555087716242c586a2884308f4398441f847e1fc2011c35b00460d7220ec1e70b0e1554229845908b60e541ad835d004618c415080b905be0dd42518200875f079c2c3855508a611641c5839587de1004351438b86b60d7440a88bc810b02140f6832e8497054c1258730864f0e2c3df42e98a3e1ffa0ffc7ef03fe11fa162c7cb05890b862c1891c851b14d40f9808b06b90a2647b8842807b129c47e4033894a1afc1c88811007a1294019403d81fe0e44156841d094a11f4210847f098600c422d827d001a0a3419382d2806703fc1568395102200cc0b581f702da07fc1ea85e5083e10ec02d803d05ad08a61ae80230f9908763cf870f080a1ef20eec43305d210da0ebc5870b41073e3de87310f72161c27685a0838702443e741b3826607241364173838605ca0d1c2a706cd067e2e68237011e07ca0cec04f013a042a0bdc5cd0ca505ce26987ec820315d434b86990fce1f2c2d683af0b2503fe3ca875704221be205ec3ff047e168a053c1330ba5027e20383f30029021e1d28391055d01c6008860109ce1ccc03882150022139c37540718022139c21e80a708b6117405e8185047607b4043850f01fe065c0cf81dd060201c4085809f043903fe00886010e8d021e11d8185017a11740cf84ef0f71004611d800f00160b840c280bd045211740f680ff03ae05ec0808487010e091c444854b02e606ec008819f040e0534263815f0f72042405486970d0a1ed43d785590345042628b80a989fe1ed2008c00f030a08ec00582e1017a08a40e680ff03ae05ec22e8101090e05cc0848073087a021c12388890a9607b4008819f03ba0c04038810b0152084441c41098e3606cc38e410183a213bc0ce4087847602f40c280ff03ae05ec0e6800f00160b841148487010e065c0cf82070376131c3dc857511221ed2043c23b01fa065c0438101039d03fe11d800f030a02f4144845d0476003c0c280bd0ce221a440480ff02f6067c070810881ff03fc389467181fe08ec0c280bd045603840bd8712810f06ec0e8808682e708ec0c280bd032d03fe07f845d0476061405e819f09de1d8a07fc1750476003c0c280bd03da143c0cb889302e605342a580fe82e706a40b946138ebe0564399445d83da0614007800b05c2005422e814d047619fc05e867101c207ec30941cf8476065c0e7877702b21cd2080c1010e3107760cb814d03520772336c4e70476003c00582e1030a02f4114875e8c03139c11d800f00160b840c280bd0452219c05384e70e2517ae2ba87dd114d139e0f6818508b605ac0a6448b8182237221ec0bd030a003c11d8289839e065a137c6c10b5d095e10886e883a7156c39e40ff81fe08b20e6c185047602f40cb800b0476003c1708185017a08a40e685690f7a07b40e9872302f603841158233101219b4084c3010211074e27387b0839b08ec0c280bd033d0596137808f0b9102f6007800b05c2) (ReplayFast.packedGroup 6 0x1d1c3be872106fa03143878131028e0e843c6830302a6116424fc76b08bb093422dc81d1139116621d863b0cfa10cc46c83c7039d10ee39887bd04d209b412381c711060e540e743038aea15720a3c7470f3e0cd41d740c581921d1c3be87210f5201dc3d180c50f7a051c20282c10ed616040ef824d0efe1b2431e862f1052088c09388b0858310140f387f10b0e171441785a10846242c1a08304828f1d1c3be87210f5201dc3d186dd0f021e4c3cf833506061dac2c081df0efe1b24360863d0c4e18bc2f181bd10521f3c08781470266023c1604303875a1ea43be87210f46104c06287bd0b0e1b7c0a98731089e01d420487b90d12071c22c84e31106062412384c504ce13ec41141b18dbe01c422786310276012c0718102818b1e8c3c087930aea00a43cf80c50ed6077c126877f0d921b0431e862f0f96229c42e82210af6210c0ac84bb07960f6c16d40c586c210ec31881e70aca06c4062830302a61cc4027845a8363079c36f8565019e0c0c0d8804908b7042c1aa840307e2155422c86a28877134c420436183ce02cc3b443038a9a16242c586a308061f441b0407786fa0e641c787470f521df4390879f019a032403b40cd819a1c3c098809107b2216c3b583010f7a08f44204301812215d41bc853f1069033606682558f7a090c42040cd8dba1e043c9815302ae1cc414e823b0ed501de1cc87470efa1c843d4838f0f3e1b743c0879306fa01dc3de83d70aea164c35b865f02a6055c398829d0ed609540f380cd0e1d09561bc809110c103360ac84ef07321ea41c7879f0f7a05643d784530dbe02dc06682550c6215341e44255816e15942aa81b1068e09ec09d816b029a23741128302819b15d41eb85930d6e197c36e87810f26006414e876b08a60df40668254853b15d41eb85930d76189c31e86b10c52077c12688290f9e099c12fc08f0289095636f843b04a903360288299004a11a40668301021509562b2855503620ccc01d8049112e0d3203bc3990e4201dc2a781eb8e8e20e40a9845d0e6105b609d816c83630224417805a82db00ec024810b004a101c14e40898aca05b412d820080ef0e643a3877d0e421ea436e87810f2602dc2b281b100ee0d1c04480d503d61dac2c3855508a620e20f5c58103be093411186290c5618cc36081bd04d209542e688c083630e643a3877d0e421ea405b81eb0c62116c0b5814d11ba05f40d88247019e054c3988185030e1dac12f858103be048423f82210e1e18a4319889c88ff027c08341eb87321d1c3be87a9071e1e7c0a9873103d61c3c098809110b61dac235c58710721176279845d100907ae1cc874702a61cc4027883909e607ac22ec7c90b890ef62a68345121616820f5c399019e040c08583bd0d1224344674115822a17ea05cc1eb068e02e422e808887d3160c394416f88b605ba0e9c02303a50f260718088875f024423542d5801a005416a432d813a00ec18dc13b01a50c3614d884680470c34383802304121d92186c023042e082e10586ea85ef027445542d58026196204ac07b01290b1611e859c853f027404b863084971014479407583b204ec03a422986ca0f5c3cf8919071e0e420ffc06102f1075e23484f509c21a8c1f48848836b02741ea416f82d611fa0a2c12b028903b6020805a8067071c345402380661d94375821902de1c4c0ff871302de1d3401180ed103223f43b38763038e05643af85630ea61264388416f8ab21d82011c71303fe05bc38981b510ce1d8c0e386eb01da0e642ab85710b861d743aa874f0da214d4229883f08f61d4c27d84990636146c28e864d119a161c0eb855503de07b419780230b321d620b7c71302de07fe24e886682df1c4c0b781b582b2090437c875e82df1c4c433875d0ec607fc3a9831b0e2612640e386eb01da0e642ab85710b8614d4229851d119a161c0eb855503de07b40b7832f035e06d4011875911ae19ac385823f0d2e08ac072887483af1d7419f83450eb2235c1b8866b09e21c2c11f869703ad07fe38980ed0ac6219a076c55b0eb500ce019820f00df0834383403383e200cc390883900661c842ac87b5049600cc3be872101da08a43de85bf0f72054c39881c70ab21ed422987070ab61e8c1c980b70a6614d4162879f06f21c3c09e81ff0f1a126416a81f30116034c037844507fa0fb435184e108d2007c14f406f8a660c54037885f061a131c17b846885ab071c31185d50c9a18dc35b88a710da16a41e388b30a3507fe229849f109a07fa162c1c70ab21ed4229855b0f46155c19f884b058a1e3431a8499114e1cec2d4876b0fda079c263843d08d108a60f888390ab21ed411482bd0f7108a6383855b0f460e4c05b85590f6a1b7c29a855708a608a43cf81530e6213cc16a86350c3e07cc04580910e1e04f41ff82431056222c08580530d450b5639d88a70ed6091c2c381e7047a237444185a107f60cb2114c3f7045223442c185850ce103b6019877d0e4203b43de82d503e220e42ac824b0f690e461e383df06ba028438742d58f52156c3d187070f720b543fe838f0f1a1e7c47f839085ab1ea43dc81590f5e156c3d185590f6a1c1c2ab82d50f1a0e443e5886d07ae1e7c48c82c48723071c31a86990d7d03b6019877d0e4207c42b5839101d90a36098885a81db1c840f888390f72071c3d4855b0f46)) (q (ReplayFast.packedGroup 6 0x2dc102847d01da0b3433b827902d2080412381ab03722424223855108ae0b3c1ab840d07860c441db8105020e065429580fd090e13fc23787e50b650436004846d008a159c05c80b7040a0d2c0698127026e04ec23e803500b60434405867702d2080412d89090aa2115c1ba840d06220b7c15182d9062a10dc340863d10521daa086c56708fa00d402d80190f261e0436e8721021a1dac0a9829d0e6220e43de829304c904360f3825b040206a40d781530e62013c3bc40d188da011415a80b70ace00b415283070552215c42c847d06e619242a98059021a10341e183bf0402248411a87210ed6160412685b10d9218f441481bd014d015e004846d008a159c05c80b7025e00bc01f82d110ae216423e83730aa60ccc13d8059021a10341e183bf0402057c490823501a2015c30e86330ed61e4c3c086dd0e4220a43e782490de5015e24286850fce015c2398537089216c4126876f09521db2068c141056a0aa432286170e421dac2c0824d02a6077c06885b10d9218f4317824902fe20f2097c00908da01142b380b9016e08140698137027611f401a805b025e19dc13c816904021c8441c8457121104be2b3847d0592009402788410e41015e27f85670d0a1f9c23784750a6e057c36c85ad048e10344388200808b02dc2b382ab10ae11f41b9855300b2015c09b83bf01a6080448880448013083400440f58fce17b42ee878f02ee1e92023c13108260a9c02386c90d8e18f432a867d04d20d541b68367025e0d12023c13108260a9c0d8836d081e0d9c3e38539067a094412788b7015a140c2f785f30bea18fc11880df07ba011c0ee80f50bb61a020d8c131082619bc2f6863d0cf209a41aa8907025e077412787f71006140c45b4177854e1f1a004c205001208443be4009801208443d440d1889a140c2f1826e818b0f941804009801201e6108874680ef0a0c0bb400980ee0024062821100f1033e2ba841310da1acc2bc86b9025604cc33e87f7062e10c203cc80106fa1e4c3c086dd0f6a1c843cf87bd0f1a0e3c2ba84910f4614f420982a70a06037438780cf0ed61dfc36486c10d8e189c3e586550f9e23e403c836c819f02841b087b5071e1e8c48a87b90e42033c066c84101931b7c008823b0c62013c081810b01c2039420181d1032e062435140c584220df43c987810dba1ed439087bd0aea00a41eb87fd10da1e3435886bb0d6e1ae43f3863d0cbe19f42828355063a17842e7814f02ae17340b2833910c5002600482110e4100262c680770012032440080cd026203441cc83a3018a1e6c3c389150f3a11c40a9872b09da06c40e0c58705890346098880106fa1e7c3c6838f0f46104c0a980d103631dac3bf86bd105103462c68731047a1162066c70f07461c32064c21106fa1c3c09883d90122216c3b58587009218d433d826d04d210cc0e082470e62032420987fc8193079c1a5837d075a159c05b80cd111212ea024c61f0cba2212004c00900920314064876b0b0209340ef877f0d9218f431788290446049c06a8211100203ac2c683ad043a0b8c050810681932004108823f05820eb2062c7a307461e62024c009069601241d587fd0f261e0436e825501921dac2c0824d03be0312064c3ab00eb21042c386df089e01d42e28805106d01261a582110759002603b837d07320e3c3cf80cd001221043b581df049a16041be8399072e0e3c3cf80cd0f6a0aac36f80b70ace03243f085af0b621ee427d840d09da0dec48985510666033c1de83c70d121f6404580490a9a21da024c5530092013c13d40c983be0934364863d0c5e056413388a7107a06ec397887e80130e640048840813f161c0f3809e801302dc0f380cf0b0e0e5c1c78399002203240688009036111fe1338269038a04d21a2c33d11ca20820fdc1370205063e2d0859f09ca17120b6c061026905262c081df105209240878135049a018c133409f813e12ea026c04d0975027e11f85870cfe08b4072818f013e00542cf87710b8903b601780ec828b13942548464801305142b3882f0976096c00441198aaa0d1426185a10b3a066404f85c50a461312074c4f31159013610081490459003e11f8587105e003c0fd825b00b6046423f809f01ca042c026801480930124074820100b205c2024c0e90242040a004c23f0b0e0aac004805b02da0124081802507860394112829906f600342a884df08ca16742628521096512ee100822d035e05c224fc1c104d904be09788ca80f301e42e643e9838a20821eac129025a173a1d0c23d11350d5612888c68693104c4694303860e1b5a172c1c50b1d09f61f7840106aa0fa42aa82e5001a0054009827c84bf1f3c133815704bd06d637987ce828b16142c1800d080e0146028810a80ef0814106821100ed03760988302818b1dfc364863d0c4e18bc41482670f9e023c04981448097161c0f3856500e2113c02580970369012e025813b00e2161c204810307e6101c071834907aa0fa4006407b8aea125c13486c1024e1f2c471810a80ef01dc1be87470f521df439087a30826031403d870f02620c0c3de81530e6208f424f407b8f461d1c3c0879301d60e843b5858103be09343bf86c90d8218f4313862f0f960b8c08782230f7a1f3c2bd884300f60f2c1ed80dc874308ec42042558e8e1e7c0148254818b1ea403b87a30826) (ReplayFast.packedGroup 6 0x1cc4022876b047600ec3c68385063a17842e7814f02ae08dc0b281f2806b1b7c0f38071011208ec01a8630801f1e7c390874700221ed436e87810f26012c387800f0116027404b86310916091c0a9873109ce1dac2c081df10b61f3c068812b026618742ea86c90c5218dc2d78221037a1cec02a404b8f3e1d1c098809102a6216c398876b047a11aa007c79f0e421d1c00887b50aca1b743c087930012003c3b58581049a01b40a980d10f461cc436480b70486030c0f5400f8e421d1c00887b50012003c420823f0dbe012a061c54d0ae6160c2c28375081a0f0c18885b1026e09342fb8106808b0934068403b855a216405b81e7056617941e183bf045d00d6027832d00b603840fd400f847e079c2c3882f0ace02dc05c804508fa022401a805b0276034c01d8279001e2372008c0110f510306059808d8b9a078c04640b3837a0f5413483e904d902ae14784a905a5015e36f844f1102162c24086a2802300443be4025880a090c34185a08023004400487210f3e00943b58581049a015c06080a10e1e227431987e70efe16c43d18919081a047c1ba4057840a1d1c3b581df049a16043cf87810f2611b400480ab0f7a015c3d184130efe1b2436080c90c7a18bc3e58829044615ec2c883b107b610bc06e811481571dac126879f00d2227431987e70efe1e8c02bc0b700ad01a63cf858d0e1e087412c868306ba1e8c1a0877f0d9218f442e873b05c61cc400b85a0804b00443cf82050e8e1c8436e87810f26009404580a1014602643878631026201a43de857511c21ac435d87e70c7a189c282835504da07cc0e2841680d31d1c0a98731030a079c2c3823d111208cc12e85c7031e20e2012c0110f3e08143908009004a02ac05b80b301861e8c07684130b821ef42ba80c905f6225427d87b900d204c447083df0d761ae431e867d093e09b421a8731037620e418a84e90a59032620986c10d8e1f2c32a886d078e0d8c41c828f07221e3419982a706dd01a638787470aea104c3cf872108da225406687b8804b087c008879f040a1c8436e87810f26002403487a3082603b42e087bd0aea009409888e1008e1ac435d878d0fce18f417d8895093e09b427d87b90e6206ec41c84a90a5100963cf870f06c208143a384130e42032436087cb10da0f1c1b181590f3e1ebc147878d122a0092064c79f0e1e0d842ba86df0e42081423685dd112a091c3dc802502aa1cc40398881019218c409d8297089e162c00640258f721c3c3a3879f0e4211b43d7884100e6032431880cb009e0a6c01240fd86aa06f42ba886d0b220f6c1e582db0fee04cc24f40ed843e00443cf82050e42002404f870f0262031431d867d01d9011e1c1804681db1e8c23682b10f3e03b445d878d10720a3c1b1866506be243419340ed8262104c36e87810f26011c219878d078e0d8c1478838818b163424f84210875027e11f82c080d311b402bc5670fde0cfc155837506ba0d7c1db82cb062204740694045847e079c2c3882f0ace011423e809f006a01a2008c77d00220304045820500121e4c3c086dd0e421d1c02b876b0b020934036885b01a21e8c33186c90ace16c4062840d085620cc1a74057840a1d1c36f87210dba1e043c980110182022c23680570e1e04c41ec815301da1cc407e834b0ace047c3d1837f028d015e04e8097025d00463be820508da002402b837f0f261e0436e87210dbe1e8c3a38567016e03143b580110e1e04c404883d901da054c39880fd81fa1ef42ba883106f218d40f181bd06aa0b9413640fd8b0e08f4026c1e7009903b6098824704ba096c134805b0c6618d402e87e70bfa187c07c81f3003a14ec41d82370a0a10542e7401180ae0024102872106fe1e8c2b380b7018a1dac3a380ed002103161c2878d0e8e0dfc3d186dd0f021e4c2c0824d018900462b3872108da079c10081530e62004411d84bb02e215342c5805906220dd204fc23f013d03b61bf87a3016e159c1c2878d040a1d1c36f86dd0f021e4c12380690ed61604062c0d10d761b242d880c5085215ec3de40d183be18f4313862f04be09a2062c5810b621f8420687b906ea15440a2883880eb10b4134406984ba096c02d80ed0635015e102805708260cd403480ab03fa0da433785ed0cd218f433c86c30fd200a43bf87bd0e421d1c387876b05c601d2034c057082608141a58069028e1c3a034c057040a0d2c00487930f021b7439082550e8e01b43b5806900521ef403ac0c500ea1e32062c7930f021b74036876b03ce00a43de85870cfe039448a87b90ee21a8c440884080db1dfc364863d0c4e20a40de8355036901a63a3834b0e42095436f825d04b6016c09d80d300d201b40818225032e210202bc7a3040a1d1c05b856708da015c390870f026202441ec80c510b601243de876b0c6a161c0f3849f04d21cc4123823d0099015e2b38009017202dc102846d008a015c068810d007e03f402c811902d21c84318876b049a054c0ef873102ee24840a581050596119c41c410583be1b743c087930ace215c42c8333020a1ef41eb829d01261f620bbc5810ace0804092837506e6154419982cb029a119c0be87af107a11242f3862c82d300242368045021a00fc2b380b90e4204be3188011108104662a9867710ad0416121811881fb00242368045021a00fc06585670172)))) (q (q (ReplayFast.packedGroup 6 0x1c04a800b00121d6c2098011048e027401d870b0262025c31a86390c76193433e80c90ec21a6c3b181c70c3e04c404e85870eaa1d3c368808d1042054c1908727086a08f41e383cd07ba168432984c70a31032604e8131012e18e432686350c3e161c3aa874f0da202344108153038a1c9c11e88070ec6123c27f889e812f161c24f826d0e4e071c11e88070ec500ee2c386d30076092c2028097047e154c1a085a101da21d432382fd09f100463ad81530e4e004406840978076003c0398097068209ec27b84e30019004606488cd08b621ac008870a8193161c20986d3047a201c3b180c9122a04c43a9870b0076092c0398097052209ea042c095042a002439980090016001c0428094816b12b44164085816a027443385870abe0cfc18680df11de240404c80850cda0cba06fc58708aa19cc06f8784816b09643858131016a03463b081530e4e0564370875e816b1d3c12c870b0da209a431a861f011a186431986290eaa012c364855f067e11b405a840d118a1354155850d065e050406880df119a16040ef8153044216bc28288a881bf07b43f140d188ae219a05ac1530b62032439381590b021d8c39688cd0b6e0702003c00700121d32003c009000e1c4a057c335067202ba00cc08f0d99001e00c809500121b443a787550eb202d4208841501a2001c06140dd8242039a003c3d90e9e1b44098809110b6054c46687270b0e08f44038763038e19ac13681e103c6055c31a80070bfa17e406f80f2816b00243aa874f0da202d4068c76700ae030a05ac0b5018503260e384ff104609aa05ac3d90eaa1d3c36881310122012c42d81530d021b244668727086a161c11e88070ec6071c190866b03c2078c450883a813f16dc3f940978b0e08fc04b81ef01c6230c11981890306027c081810700a60fcc009404f83de038c48f8012808b161c11f889b07e6101c027813f0019006604a80090eb21c2c00580c9081a0024209875b0abe135420a80b501861d9c1eb85750eaa1d3c36885930d7618f402288cd02a61c9c038832f003223d4066c57507ae164c35d863d037a189c0cf85ce818b054c39340b58826085439987550e9e1b4405a88cd0b02054c02287270d92090c43384f3018a1d8c3f087ff0ec102d63ad8153016a1c9a064c009019a0dfc1c2875b0ea60324061876707ae15d43aa874f0da2164c35d8045119a054c044872700e20cbc034886681930dfc3ad82150e66032443380d1013903261bf875b0eaa1d3c368815301921c9c46680b5816a219a066c009019a03743af40ed8b6e18142cf40dd82b2030a066c009019a0374061876707ae15d412782510eaa1d3c36885930d661adc099865f104217840a781570b9a08dc0b280eb86721f6206ec09d048e085411f85870e6603143b180dd0eb603ac1e388751136222c072867f0456154c0f683050322016421140eb866a094422f87550e9e1b4407586790cf617b432e85b5069e023c04988e709ae17ba075c335049e094418c8433120a04cc05388030c92190c07586670d820d2444a827081d71974143804881bb027410a873301a302d412040c58b6e0312066c0cd0ece0f5c2ee86c10f9621b2066c2150e661d543a786d102a61c9c12184f3019223342c380b50b42201c3ad83c70d2e1d8c19a84550312071c26284fb0b661fac36087530cba12b446a834c819316042d880450d9102d627982430b0e01c404485a1065e1a5c027813e80d300fc0344089812e0222005c009016a0024005875c818b129c189400b80121d340058009012a0e641be870b0eb21d6c2098335075e030e10a8732814f04ac053400b8016002405ac3a30ec9008601082a0811307bc05a8088813f046c13040778f6a12443c6400b8012002c3ae402980ca04d2005c37d001202541cc83ab124e08542b6856f0e9a1c4c3ac80290c26114c0db800b0d3900a6014875a80db13cc0e040298e661d84368874f0eaa1d4c0148915054e01b43b387630692233403b823f06261d7a04ec24d0e950256004876481130d1c1e4407b88a615940f4816b02de0534241849b0302061c285406985260bda004c20d001100ee05087c2806b028c318400984220022012c3e500961aec43640178c1a11d2008c0a1080a0d741a08017001f028401240098f521df410280110f6a159439086dd0f021e4c0048747001e0d2c01a870f0262015c3de803b0ed6160412688290c661f9c3bf85b10f462464206887280af238402ac6bb009718f431380c08077079c1a5856500761e8c48c80b70fde240c3f18477083900ee3a38131018a18ec33e86350c3e18cc3f385870b1a1b743c0808d02a61cc411e803b048e220c30083950b8a143c0e7403b88261e043c986db0afa15fc329883903ba0eec1c1878c806b0d2c3a387b50aca1b743c0800901d6028401a876b0b0209340ef80690f7a00ec3d1880d0d92189c31787cf0446053c0ab8094807702dc19f8375081a177436087cb009500d605087b500120d8401d87bd006a1e8c0a9873100e608ec318804f00aa091c24b86bd00f50156050836100e618c414b823b00ae220c3438408806b02841b080b7006a2102025c22910d900ee12c809e801f1c843a380110f6a1b743c0879300121e7c00787bd0aea00a41eb886d0f461aec35b86b90c7a189c32f867d037a0d5406081530e1e) (q (ReplayFast.packedGroup 6 0x122419482d480870e940d38042812f0cac1d284af0b7a099c13481bb024e14bc45a409382861e5a014c4630052025a043c6b10d761f9c31e80dd0bb901a635d82888057021c25f402980521bdc10887548053029c015802900d20182009c0e30026041a034c1c704ce18d43e58843098e133c3ff806584221d7a030c1c704ce18d43e58843098e133c3ff8700805300a436582110da1017e06f80c30dd500a612688cd048e00ac236805f0dd61d3c10a8733004a1c2c309849d08a600a424c875308be09043ff84ef0476138403484f506e203ac1974029804a094412781c70aea0024213806107c213442ca802910bd0186030857501a6036a02fc24d119a09441278247038e15d40158009084e037c10886f1004a1b8c04983e109a209cc2ca86b9026a019402f82f502b2217c140848501d9024e10886f1004a1b8c12688cd048e024c2428495093203b637a870108a6054c3ff84670dce13d4270829309de08ec16a865901d7162c46140db8b261aec35b86270cbe07cc29f846704fe0d4a049c6f108da03cc030c093011e01841e780ed0f9615dc0bd40618012109c075802504a209340e385750b261ac435d87cb0c7a185407680e704da0cdc2d58061076a050c2e580da81e7002421386f101d6071c2ba846d01e6034e1e780ed02ae034a076c009084e03ac12781c70c6a183c07680e704da13f4030863f0286181a079c8310c6a09b4032887d11ee217a076c6350c1e07fc13640eb804a15d406886350f96164c2bb83cf11e1037e10382568057118c01580a790361b92015c02b012f1d8c1088704809f09b431a8157012d00b610387628057013405382110e0601340538211009d005e01680270056005c0bc404f838e123c27f87ed09a213242ba86e90d961bc437b80e70c6a1f2c2c983cf01bd013610a804c80270fb41fe804f0b12004a053c7610e661d54368874f004a1c2c27f848f038e15d400486eb075204f407386330c6a18e43f387cb0c9a2254053859281cf071c3f684d109920094004842704da0344032851b0d32040406fc65302ae173404780d281bb06f4134811308fd034e3e58577012d01ae0ef824d00d503460e381bd114e09b41288134819b071c39b40c98d5e0fec1f586a31216233a05fc5bb017d02e60e38381054e032420c81610171032619a8381034502fe2728451095502e615384ff091a0cec28d851708de0bac18f844d0fed029e28d840d078e2292004c0a704c6001c1a580090dd1029e13180070e0e098c003804c803f101c00f40958b3e161c31040898d520b8434440758b6e0254353840709d6168a039c6590ace02e2026c2070dd5002600380090ddd007e27885a0803b161c4134009800e002437d401980620132004c01d00e601d40044011889e07640d04009800e1bfc384800904a21bac10783d710da1aec31e86cb0de21bdc37288f5011100261eb886d0d7219f435b865f0d7618f435887e70aea1b2c37886f70bba16bc20a80a702ea00441338019001206942f085df0c36007c0e540a787ae21b435887e70bba105435c867d0d7618f436586f10dee1b9400880090111025e30f883103e60f3c451407580e6007403a8251000e1bdc37886cb0dfe1c2437583d710da1aec31e820f0dca06cc044c157019901d60038073003a1bfc38483d710da1aec31e88a70109007600386fb000e1bfc0398007003a1bac12688cd00ea08f405340758dd6093446681e70b0e091c36586f10dee08bc06a809711060224371878302620f6407985ff0bfa175431a80c100e902262c3808901ca0b52053c6e702a601d200ec0a7000e0074121823d0dc60324376401d814e01cc003801d0dda032437180bf0e0a16dc40384ed0b46101c35340c98f060a3205fc8130dca21f443584f3008b1ffc381401d814e001c36586f10dee01cc2c388070e0a0114371878302620f6444e86330c6a1f9c2fe861f0cba03e40f9801d0a7614fc0f081e3107616bc1a985d1082213f41788656808b001c0538073008a204c43e40a7800e01cc04bc6e702a6021204ac5b70ee2167c2ce83f309b60b52044c40709ee1682042c8130dc901162c3858d039a226c022840707e6013c32c4075841e1b92039c0070e0d01ae2c087e10ea21b240e481bf0c7a189c317826903e6043c048813480cf0d04352401f82b605442e440118d621aec3f3863d00ea1772005c08f01d50026099826b00ce10e2003c00704320252003c00700121d72003c0090e9a00243898007012a002406140078022002400386d10e9e1d543b380570e15001e003800b001201ac0428247013a090436980a1047601cc006835d06be2114251818904ee08ac00f80bf01f6034a006c0730476154c2a68341068609ec116829703120032042c06b000e0284008800b00121b443a787550ece1d6c2ba84970d921b040a9863d0f96099c1aa81bd114e164c2c881c5078e0f6c1e584cb06ba0d8c16d875f068212d4338406b800e028404a800b00120cfc2af837706be01ac04e8089048201cc13b830d10cd01ae00380a1012a2404005833f06be004400483c70da21d543b388450aea21b425a86b10d761f9c31e85dd0b5e229c35581bd04ce09a420684fb0ec61c9c05381bb118a137434a841b08da0aac257806a80230024389809500120044061403b845a03741194011810a) (ReplayFast.packedGroup 6 0x16ec064404f84860222024c4ad05cd010e22b8492806300c404040418aca05ba010c2ff0041009e01c8027003a002400d85870b1a1c8438783ff040a08fc3a388410dbe0734227829f081100e6000801b041a009c020801d0072161c3908731038e099c31a861f0cba08143a3809103e620e429f87fb113613cc05483c708a622641a94039840a00e2020c01d047208f43988039803a1c840a9874680370074383400b918622240ce832e800b023c0f181f28003009c00e87070eca0004001c20d0e41000600e8707049a1dac3b282050e8e079c2c387930dba1e0436f82470012109c000870f07fe19fc09e823f01c60384072822d0006016c02e882101a218d430f888f0116102442040038316063414f863100a21a8a000c01d0e0e09343b58765040a1d1c0f385870f261b743c0824f048e024400086350bfa187c04683d502a620e4398823d045e226c06a891a8003007436e87930e0e1d9410287470f02012c3318091038e094412780c1016609b431285f1025a176400080b1015a02bc001807d10060f8c1a982f101ed000600e8707049a1dac3b282050e8e1b743c987810182188c2eb81c704da04b430e80b30002012c34f866f0cc602440f38251049e091c0048427000a0cd41c080030b4a200c1b783e306060d4c236848f05de0422001c01d00020e043c686dd0f26071c3838765040a1d1c136812d0f02030431185d7016618241dc804b0006123c24a87b50f5e054c45784f30e61000e00e87930dba094412785df0cb6071c00580930072000c0b1801a80171a7c0e3801d08da13fc084804305d6146a002c65101221c1c36e87810f460e1c05b8567093208040af817900360aec2e682370672215403f4001803a1c1c126876b0eca08143a380910b0e000431a8049078e054c41c83a10e61000600e86dd0f261c1c3b282050e8e1e04025869f0cc602440e38251049e0304059826d0c3a17c40968041009e02b405780050002078c00582ed0bd20f443fb88c9089612e432084990a2d010629c8040809f093c00e86dd0f2609440e3824d0ed61d94102874704da04b411886750f02030431185d70c3a02cc02586c90cc602440f38587048e0024213804f0f460c2405b8567112a16b410087b509f613f40af81590f5e114c367855500360ccc0a78237064a17a2027c01d0f261b74128824f0bbe196c34f866f0cc6071c19a836b06d20bb41a885ab00860c0c24c82b70a35010e34f868d0cde071c00e87930dba1e040048427091e02e4191404185da200a013c027003a1c1c00e8330805b079c2ba86a110da1c3c1e3813d047622043a4804f0d45009e00e87bd005a007413185bf0f72007402087210aea00740048427114e17ac0e380cd0c6618d431b830b09fa14043f387cb0c22210c350886d04e614441e787810dba195c021860b0222009c0494041803a1c84128824f049a091c00e8009084e1e0436e87930e0e1dac3b280250e1e01043da8043026a0174420813d0dbe113c269823b1102162c35183fd009f014c14f810a8087071c2ba826d0c6a1f2c2bb886d04e6013c1e7808f02f5010600e870700121e043c986dd004a1c3c09e81e7038e15d427f848f02e6039c39886330c7208ec44087e70c9a1d2435188950a360ff42204027804e05b2017c02f0e8d00ee383802f840a1d92016c029005700743b24029803a1c1c1028746803b180c0538029001216e400e83a50d5a00ac4298545028a15843758059018500ae004801d074a0d2c01580eb008500ae0148009003a00bc01d88cd0b720e9435682b5005a00aa017c02f007705640328700805b00ec435802c80770854381402b8e8a21ac015402f8b72161c020805f0b3e167449283eb010600bc01d84e3042a0b5201dc4f9098200ea041c19309f2130401d81550e8100ee0f282330076020c0fa405f847208f4407874080571ce446d8742803b0024014801d00be00ac06d80090052007402f887d005716e425384e508a2119200ec009005216e402f80dd0056007410880598ec600242dc84270eaa1b443b0806b119a01b4062401d801216e401587050dea1bac00e8702805700ac3fc401d8ac212640e386f70de21b2c2dc842709fe01ac46681e700b2131c27884df0a2e0b5434f83eb0096007437140598b0e12640e386f70de21b2c1a58451017a166c2aa86e3078e0ccc3c1804b0cc61a7c1a783530572146a017c725043e161c0e08095124a138c017404187fe0072017c3eb061d00a60148709078a00a6053805f001200a41a580d301be0cac1d284af0b7a098c42986d50086069c2a2856105ae0a2c01780cb008203b445a84430d760edc20584250c7a14bc04b8059024a048c0ed809d0476152206fc009074a07c41a5826301be086c075c1a701d503b619584af0b7a210c43684c7078e14c429388b5035a04e2075c32b074a12bc16982d70196243c17c88b481bf158445c40d380be00a400480d311fa129c06ec87d01b7084443340d381a61bd4108875281a7034c00481590ebe129c2de86eb075215c42a281530fa61c9a069c2110dfa034c43e84530422054c3e986e681a71bdc36586f1004a1b8c2ba850f0012109c3818491054e21f422f80d3010e210c43683e1079e054c16d8503089a1b142d740d3894e00242de8247049a23340f381530dce08ec27488830e92))) (q (q (ReplayFast.packedGroup 6 0xac3a381590e4100160048219003600140158009001608443898263004e008c003800d003e098c0138023000e003400b85b90ff21d8200bc027002e212c3b040178046098c0038017003a1d9a00bc767002e0d9415784bf0ec1005e3aa875b12021d3c36887610142016c385400b80560024002801b004e008c1318007001a002c2dc83f7042200c438980170ec500c62dc8030802f21ac3b5806d0481002e00483c50012206c0158009000a006c013802304c6001c006821100161d8c01e875b003a008c131800700161d8c01c88bf0a8e16f43aa8575110e0d741ad80c704fe10fc222840d062a1d3c368870b0ea6012c24882a70c9e1aec36482bf108621b41e985dd0b5a00dc25b82f311e1002e01187550aea098c00384ff038e123c066801702e61fb43a7801d048e027439384c7006601243a980190e1604f40054015868219c41b180a304f6010c00a40338a9a16242c5867106b500c601c85430f2100be47485ae803f16f4348876080370024032802b0012007c108801a803f0564013401d8da21d3c3aa8575078e0fe42c980550e1500160048005004600741088758801b0e641d481d3000d002601580850dd2098c0ba8009001a1c2410d8023003a1bec2b080310dfe21ec04f8705038e007c20083ef080a0b5437184df08aa04c413686390c9a02d437a803309fe011200fc87b0046007437d8561013e1c140e380310dfe010438187f9007604c4371802f0e76229c376824703ce161c00f403b8ff2158404f8705038e09b4017c02f09320172017c6390c9a114c24e8561007613ec3ff847b0b2e13c426f81f7005d0106011801d0df6071c24784ff10d61bb40f3858700761a7c31e88a704da091c09886e3003f08fc445801f00a500ee34580470a2d00c62b08023003a1bec2dc83f70ae221ec01c849d0e0a1c0c43586ed03ce161c2cd846109e2137c017c7df05a9003600481750dd2008c00e86fb0dee1bc436582630b1a086c2b0802f0dfe015c371800d00621bd435684a50b8621ec229882d0516147c26c82d50d1e11e41a083f1009a0b1a018c6cb0de21bdc01786ff00ae1b8c2b0858d0046007437d8263056a21ec24e87f908a6170c018840307e20b5426c8509103e1a3c23c8359053601cc15740318ff212742b08023003a1bec01882af12020134174868e8063114c0208479009a14241ae8363068219c2006c6cb0de21bdc01786ff00ae1b8c2b0858d0046007437d826310f6003437a84ad10a2170c018840307e20b5422a84d9105900c607f804905621494055400d8046007437d8561005e21ec22f87030dfe0ad4155800d0076016419f87db0fde02ec1e081f90062155202cc491056a163401186f70de21b2c37e8413070614f407a85030c661ac407e403b8dfe158400e86fb0dee1bc4365824d0dda079c01d86fd067e1f6c3f780bb07821f7c018c3b708ae00c201dc3830075003615a82ab0e061b2c37886f70dfe015c3718915001a1bf41f8833f017500be2b08023003a1bec43d803900b200bc02ec84b0de900be382802300c2093437681e7048e114c24e801d0df600bc2b086f70de21b2c15a805b0dc6054c373888104761f143a48389055d016e025806880b3008c00e86fb0ac221ec01c8705038e00bc381848f09fe00343f680478dea131c02440398b7a1fca006c703092215d40ba86f70de21b2c06684ff10d6091c0b986ed0dce00643718071001a01341ae4019838e1fb426484d100961a7c35d851b07a60c7c478400d8476153400c800c805f15d437b86f10d960f1c1fc859300aa1b8a004c6e902ea008c00e86fb04c60e6c1c6839f0dfe1bf437a8039043615b42b780090e1200bc22e877f0dc61b2431e873b10ba1c14373824300e900be01186f70de21b2c37681e70b0e107c37180470e0609f42cf823d0d250026011801d0df60e6c37f838d0dfa104c1be86f70de21b2c0178023003a1bec1cd838d0dfa0e7c37a887b08be1bfc36586f10dee015c371857500720abc1be8247049a1bb4004803b0e06114c23c84fb116e1b24360863d0f96164407e84c7099a207c373829500b500ee1278491054e14f401d850307b60162004c39f071a0abc1cd86ff0a1e002425f870280b7079c11d888100a71d2416a404d8136029432c403b854e14f4029850311e20b0c32588f480731584375402f8bba1b24363863d0c4e195447a8355037a173c2f8888f11ce0da419e85cc8057013401d402980ce0fdc2dd890b0d061f0200dc2190e2500261c6839f0dfa245437a4005800a1bac0048732800b001403c86e8800b08140024009842a1d92000c0090002008c01780090002008c00d802784221cca00dc2150013000437580230dd200161038706800300ac00d820d004e002400d850f000200743b587210dba1e042c082050e8e1cec0ef86330c6a053c0ab86290fce187c11185b1000a045c1d940278a1e009a004c01b0a1e007401c8029001218d430f876b0426070c3a340098a1e00e4000826704d204a403180290012109c00e876b0dba1e043c9858104061d1c0ef809100d607cc3da861d0c4a15940b386290fce088c2d780f101b203bc27d85130a2a232425082f5050a1eba014c50f0072000400e876b0e42071c13386350c3e070c01440598706156c067400b8476002a029c3cb0af1004e11d801280a3) (ReplayFast.packedGroup 5 0xaac03b87650ad223ec3d182a700161dac12680130e1e02843fa8683002a061c262814d09f6057c017400b800a1c1c000802b0e8e008c1318007073a1ef400c8839002e1e4c3c080030f72054c39884e90f921ed43b28569005a115c0ac85750dba01c40c2870f029a012c0af868d0d7611cc421859307a611341f382da80070014383802b0e8e008c131800700020e74001800d07ee1f5c013863100161d1c41c8153051e03a4398400d800a1c1c0068003000a1c1c01587470046098c0038001073a1b7c41c815300320a3c39880170a0e075a005c01b0e41000e002800b000a1c1c000802b0e8e008c1318007073a002400183f7005a050436e878102a61cc42798025001e1dac387824d0b02077c39d86330c521f9c41e822304a616bc25e817f01ae173430c401b80361d92001c0050eca0014383820d000500b600b87d70c61000e13180050a1e16fc01587470f7a002422f87070046001c000839d0f261b743c087210032000c3b5824d0e76004c319870f0fce04f435a85dc800700143838001001200ac3a3802304c6001c1ce872100321f5c00b863102a61cc43de845f0f261b743c080710e1e004c0018764803300ac00287470f7a000401182630e0e001c3c986dd0f020f1c1fc886d00aa1c3a001c00500561d1c0a987310f1a126400080090e0e008c1318007073a1e4c36e8781002e1f5c0018631055e01c403d870f0f6a13fc00c40258b0e0e8200fc01f0b0e0092013c0a30ba500961fb839d0fae005c318802900a2007c05082450b06161402186a2803f16ec3c840178536005a00ec3f70b760e2c3e083411215006e002806e802f028c1b140138aea008c02586bb0d92210c2c983d30b5e0bcc25b8653011a175431b88a70d560b6a001c1e7067e23ec4688567087a0aaa000c02b000a1d1c01182630e0e001c3c986dd0f3e00043dc800900061ef427285bb08a202fc0a284690f921c8413f87b502a6055c398806d009e1dac387824d0b02077c04887cf0c3a189431386290cc2088c3b280d901ae004c2a0835307c609d2009c79f06660cd43d1839310ae0af41554003800a000a008c4a9007e0a4c1d340038e0e1d940018575005600143a3800908be1e7c00087b90046098c3838007084e1b7c3c986dd0f0200940a9870f0e6213a400980871086164c17983cf05b612dc2d786c90c7a18bc133814903761dac11d807100220664113802c802700143cf80010f720024274802b0e8e008c1318707000e04f436f8247049a1dac0f3823b00e200444408749053e152c351801308d20a6416e400d86621c82005c72106621c1a004c0050eca00143d7806f000a)) (q (ReplayFast.packedGroup 3 0x4002400780021bbc1058706800b085c3a6400384121c1a000c263005600143a387070046001c00080030f72002400687af1072002c0ae872106561cc42588816801b0fdc00f400b873a00a400680a30b760fdc36f87470f5e20e400e815d0e4215342c185850e620d6c35181d507ea003c0c081388013001400187b90e0e00ac3a3802304c6001c000839d0dbe002c004828f0952004428384668017001438383310015003e01082a105fa066a006c0990069002e002878d0f7a15d4015874700061ee4383802304c6001c000839d0dbe1e4c36e87810e42056441c81530032005c01684570e621f5c27487c90f6a) (ReplayFast.packedGroup 0 0xa1d94002800100061df2002c0070422)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1885785 : (runProg 6 (evenMask 217) (s1885785,get4 s1885785 0) p1885785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1885785 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1393,Z2372,Z3456⟩,⟨(R u65 Z415 65),Z1723,Z2645,Z3764⟩,⟨Z687,(R u101 Z1939 101),(R u63 Z2815 63),(R Z3954 u12 12)⟩,⟨Z1050,Z2225,(R u63 (R u57 Z3118 57) 63),(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1469 u30 30),(R Z2432 u127 127),Z3566⟩,⟨Z479,Z1761,Z2677,Z3833⟩,⟨(R u71 Z745 71),Z2031,Z2890,(R Z3996 u60 60)⟩,⟨(R Z1128 u82 82),Z2264,(R Z3209 u122 122),Z4138⟩⟩,⟨⟨Z185,Z1543,Z2485,Z3632⟩,⟨(R u92 Z575 92),Z1842,(R u101 Z2736 101),Z3882⟩,⟨Z811,(R u121 Z2096 121),(R (R u57 Z2929 57) u58 58),Z4028⟩,⟨Z1193,(R u101 Z2316 101),(R Z3313 u127 127),Z1193⟩⟩,⟨⟨(R u7 Z339 7),(R Z1604 u127 127),Z2568,Z3713⟩,⟨Z628,(R u101 Z1898 101),Z2786,Z3936⟩,⟨Z924,(R Z2168 u122 122),(R u121 Z3029 121),(R Z4045 u27 27)⟩,⟨(R u57 Z1244 57),Z2346,Z3384,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u92 Z1426 92),Z2376,Z3501⟩,⟨Z436,Z1749,Z2650,Z3789⟩,⟨Z702,(R u37 (R u7 Z1973 7) 37),Z2833,(R Z3958 u12 12)⟩,⟨Z1058,Z2250,(R u121 Z3149 121),Z4108⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1489,Z2436,Z3589⟩,⟨Z490,Z1787,Z2685,Z3854⟩,⟨Z761,Z2051,Z2907,Z4001⟩,⟨(R u71 Z1161 71),Z2268,(R u63 Z3229 63),(R Z4150 u60 60)⟩⟩,⟨⟨Z284,Z1555,(R u57 Z2490 57),Z3651⟩,⟨(R u92 Z588 92),Z1847,Z2755,Z3886⟩,⟨(R u65 Z849 65),Z2112,(R u121 Z2938 121),Z4032⟩,⟨Z1202,Z2330,Z3319,Z1202⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2592 u82 82) u122 122),Z3719⟩,⟨(R Z651 u69 69),(R u37 Z1907 37),Z2792,(R Z3942 u12 12)⟩,⟨Z954,Z2193,(R u92 Z3088 92),Z4052⟩,⟨(R u121 Z1276 121),Z2356,Z3390,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1430 92),(R u63 Z2385 63),Z3510⟩,⟨Z459,Z1753,Z2657,Z3823⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1999 71) 101),Z2860,Z3980⟩,⟨(R Z1072 u69 69),Z2255,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1497,(R Z2456 u64 64),Z3613⟩,⟨(R (R Z518 u12 12) u27 27),Z1814,Z2692,Z3873⟩,⟨Z774,Z2061,Z2911,(R Z4014 u60 60)⟩,⟨(R u71 Z1169 71),(R u37 Z2285 37),(R (R u63 Z3234 63) u64 64),Z4156⟩⟩,⟨⟨Z291,(R u63 Z1563 63),Z2511,Z3663⟩,⟨(R u92 Z592 92),Z1854,Z2767,(R Z3905 u27 27)⟩,⟨(R u18 Z869 18),(R Z2141 u58 58),(R u121 Z2942 121),(R Z4037 u27 27)⟩,⟨Z1212,Z2336,Z3327,Z1212⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1672 1) 37),Z2616,Z3727⟩,⟨Z656,(R u37 Z1912 37),Z2796,(R Z3946 u12 12)⟩,⟨Z966,Z2217,(R Z3099 u122 122),(R Z4062 u60 60)⟩,⟨Z1288,Z2362,Z3425,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1440 92),(R u63 Z2401 63),Z3521⟩,⟨Z470,Z1757,Z2666,Z3827⟩,⟨(R u7 Z722 7),Z2025,(R Z2883 u64 64),Z3992⟩,⟨(R Z1124 u82 82),Z2259,Z3198,Z4132⟩⟩,⟨⟨(R Z163 u12 12),Z1533,(R Z2461 u64 64),Z3617⟩,⟨Z535,Z1829,(R u37 Z2706 37),Z3878⟩,⟨Z791,(R u57 Z2074 57),(R u57 Z2924 57),Z4022⟩,⟨(R u71 Z1175 71),(R u101 Z2307 101),Z3302,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),Z1582,(R u121 Z2525 121),Z3677⟩,⟨Z609,Z1870,Z2780,Z3920⟩,⟨(R u18 Z879 18),Z2161,(R u63 (R u57 Z3010 57) 63),(R Z4041 u27 27)⟩,⟨Z1224,Z2342,Z3337,Z1224⟩⟩,⟨⟨(R u1 Z389 1),(R u101 (R u65 Z1698 65) 101),Z2641,Z3758⟩,⟨(R Z678 u30 30),(R u101 Z1933 101),Z2802,(R Z3950 u12 12)⟩,⟨(R Z995 u28 28),Z2221,(R u57 Z3111 57),Z4074⟩,⟨(R u92 Z1370 92),Z2368,Z3446,(R u92 Z1370 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u92 Z1422 92),Z2373,Z3458⟩,⟨(R u65 Z418 65),Z1726,Z2646,Z3769⟩,⟨Z699,(R u101 Z1940 101),(R u63 Z2817 63),(R Z3955 u12 12)⟩,⟨Z1051,Z2228,(R u121 Z3136 121),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1470 u30 30),(R Z2433 u127 127),Z3568⟩,⟨Z481,Z1763,Z2678,Z3835⟩,⟨(R u71 Z746 71),Z2033,Z2894,Z3997⟩,⟨(R u7 Z1132 7),Z2265,(R Z3210 u122 122),(R Z4144 u60 60)⟩⟩,⟨⟨Z188,Z1546,Z2486,Z3641⟩,⟨(R u92 Z578 92),Z1843,(R u101 Z2738 101),Z3883⟩,⟨(R u18 (R u1 Z814 1) 18),(R u121 Z2100 121),(R u121 Z2935 121),Z4029⟩,⟨Z1197,(R u101 Z2317 101),(R Z3314 u127 127),Z1197⟩⟩,⟨⟨(R u7 Z342 7),Z1606,(R Z2588 u122 122),Z3715⟩,⟨Z631,(R u101 Z1899 101),Z2788,(R Z3939 u12 12)⟩,⟨(R Z943 u27 27),(R Z2169 u122 122),(R u121 Z3039 121),(R Z4046 u27 27)⟩,⟨(R u57 Z1245 57),Z2347,Z3385,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1427 92),Z2380,Z3506⟩,⟨Z440,Z1750,Z2651,Z3791⟩,⟨Z704,(R u37 (R u7 Z1974 7) 37),(R Z2856 u127 127),(R Z3963 u27 27)⟩,⟨Z1060,Z2251,(R u121 Z3150 121),Z4110⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1494,Z2439,Z3591⟩,⟨Z493,Z1788,Z2686,Z3861⟩,⟨Z768,Z2054,Z2908,Z4008⟩,⟨(R u71 Z1163 71),Z2269,(R u63 Z3231 63),Z4153⟩⟩,⟨⟨Z287,Z1556,(R u57 Z2493 57),Z3654⟩,⟨(R u92 Z589 92),Z1848,Z2758,(R Z3895 u12 12)⟩,⟨(R u65 Z853 65),Z2117,(R u121 Z2939 121),(R Z4034 u27 27)⟩,⟨Z1205,Z2332,Z3321,Z1205⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1631 u28 28) u64 64),(R (R Z2593 u82 82) u122 122),Z3721⟩,⟨Z652,(R u37 Z1908 37),Z2793,(R (R Z3943 u12 12) u27 27)⟩,⟨Z958,Z2194,(R u92 Z3096 92),Z4055⟩,⟨(R u121 Z1277 121),Z2358,Z3401,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1434 92),(R u63 Z2388 63),Z3512⟩,⟨Z460,Z1754,Z2659,Z3824⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z2000 71) 101),Z2863,(R Z3982 u27 27)⟩,⟨Z1076,Z2256,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1498,(R Z2458 u64 64),Z3614⟩,⟨Z522,Z1817,Z2698,Z3874⟩,⟨Z778,Z2064,(R u57 Z2919 57),(R Z4017 u27 27)⟩,⟨(R u71 Z1171 71),(R u37 Z2291 37),(R (R u63 Z3235 63) u64 64),Z4158⟩⟩,⟨⟨Z293,(R u63 Z1568 63),(R u121 Z2516 121),Z3665⟩,⟨Z594,Z1865,Z2768,(R Z3906 u27 27)⟩,⟨(R u18 Z875 18),(R Z2142 u58 58),(R u121 Z2944 121),(R Z4038 u27 27)⟩,⟨Z1220,Z2339,Z3328,Z1220⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1677 1) 37),Z2618,Z3733⟩,⟨(R Z675 u30 30),(R u37 Z1913 37),Z2797,(R Z3947 u12 12)⟩,⟨Z968,Z2218,Z3105,Z4067⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2365,Z3427,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u92 Z1441 92),Z2404,Z3545⟩,⟨Z473,Z1758,Z2674,Z3829⟩,⟨(R u71 Z739 71),Z2028,(R Z2884 u64 64),Z3993⟩,⟨(R Z1125 u82 82),Z2261,(R Z3205 u122 122),Z4135⟩⟩,⟨⟨Z178,Z1534,Z2469,Z3618⟩,⟨Z538,Z1833,(R u37 Z2710 37),Z3879⟩,⟨Z795,(R u57 Z2076 57),(R u57 Z2925 57),Z4024⟩,⟨Z1182,(R u101 Z2310 101),Z3304,Z4163⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1590,(R u121 Z2529 121),Z3689⟩,⟨(R Z620 u5 5),(R u37 (R Z1888 u5 5) 37),Z2781,Z3932⟩,⟨(R u18 Z881 18),(R Z2164 u122 122),(R u63 (R u57 Z3011 57) 63),(R Z4042 u27 27)⟩,⟨Z1229,Z2343,Z3339,Z1229⟩⟩,⟨⟨(R u1 Z392 1),(R u101 (R u65 Z1703 65) 101),Z2642,Z3759⟩,⟨Z682,(R u101 Z1936 101),Z2806,(R Z3951 u12 12)⟩,⟨(R u92 Z1001 92),Z2222,(R u57 Z3112 57),Z4075⟩,⟨(R u92 Z1372 92),Z2369,Z3449,(R u92 Z1372 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u92 Z1423 92),Z2374,Z3469⟩,⟨(R u65 Z421 65),Z1729,Z2647,Z3784⟩,⟨Z700,(R u37 (R u7 Z1962 7) 37),(R u63 Z2824 63),(R Z3956 u12 12)⟩,⟨Z1054,Z2234,(R u121 Z3137 121),Z4100⟩⟩,⟨⟨(R Z87 u82 82),Z1487,(R Z2434 u127 127),Z3569⟩,⟨Z484,Z1765,Z2681,Z3837⟩,⟨(R u71 Z751 71),Z2034,Z2899,Z3999⟩,⟨(R u7 Z1139 7),Z2266,(R u63 Z3227 63),Z4145⟩⟩,⟨⟨Z190,Z1547,Z2487,Z3644⟩,⟨Z579,Z1845,Z2748,Z3884⟩,⟨(R u18 (R u1 Z817 1) 18),(R u121 Z2102 121),(R u121 Z2936 121),Z4030⟩,⟨Z1199,Z2325,(R Z3315 u127 127),Z1199⟩⟩,⟨⟨(R u7 Z343 7),Z1614,(R (R Z2589 u82 82) u122 122),Z3716⟩,⟨Z635,(R u101 (R Z1904 u69 69) 101),Z2790,(R Z3940 u12 12)⟩,⟨Z947,Z2170,(R u121 Z3040 121),(R (R Z4047 u27 27) u60 60)⟩,⟨(R u121 Z1268 121),Z2348,Z3386,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1428 92),Z2382,Z3508⟩,⟨Z446,Z1751,Z2653,Z3792⟩,⟨Z705,(R u101 (R u71 Z1988 71) 101),(R Z2858 u127 127),Z3971⟩,⟨Z1064,Z2252,Z3158,(R Z4111 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1495,Z2442,Z3593⟩,⟨(R (R Z514 u12 12) u27 27),Z1799,Z2687,Z3866⟩,⟨Z772,Z2056,Z2909,Z4011⟩,⟨(R u71 Z1165 71),Z2270,(R (R u63 Z3232 63) u64 64),Z4154⟩⟩,⟨⟨Z288,(R u63 Z1557 63),(R u57 Z2499 57),Z3656⟩,⟨Z590,Z1851,Z2762,(R Z3896 u12 12)⟩,⟨(R Z859 u82 82),(R Z2138 u58 58),(R u121 Z2940 121),(R Z4035 u27 27)⟩,⟨Z1209,Z2333,Z3322,Z1209⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2594,Z3722⟩,⟨Z653,(R u37 Z1910 37),Z2794,(R Z3944 u12 12)⟩,⟨Z961,Z2195,(R u92 Z3097 92),Z4059⟩,⟨(R u121 Z1279 121),Z2359,Z3412,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 Z1436 92),(R u63 Z2392 63),Z3515⟩,⟨(R Z462 u12 12),Z1755,Z2660,Z3825⟩,⟨(R u7 Z716 7),Z2011,Z2869,Z3987⟩,⟨Z1122,Z2257,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1499,(R Z2459 u64 64),Z3615⟩,⟨Z523,Z1818,Z2700,Z3875⟩,⟨(R Z780 u12 12),(R u57 Z2067 57),(R u57 Z2922 57),Z4019⟩,⟨(R u71 Z1172 71),Z2299,(R (R u63 Z3236 63) u64 64),(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u63 Z1569 63),(R u121 Z2519 121),Z3668⟩,⟨Z599,Z1868,Z2770,Z3908⟩,⟨(R u18 Z877 18),Z2144,(R (R u121 Z2945 121) u122 122),(R Z4039 u27 27)⟩,⟨Z1221,Z2340,Z3333,Z1221⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1678 1) 37),Z2619,Z3754⟩,⟨(R Z676 u30 30),Z1931,Z2798,(R Z3948 u12 12)⟩,⟨Z970,Z2219,(R u63 (R u57 Z3106 57) 63),Z4072⟩,⟨(R (R Z1339 u82 82) u122 122),Z2366,Z3443,(R (R Z1339 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u92 Z1445 92),Z2409,Z3563⟩,⟨Z477,Z1759,Z2675,Z3830⟩,⟨(R u71 Z740 71),Z2029,(R Z2885 u64 64),Z3994⟩,⟨Z1126,Z2262,(R Z3206 u122 122),Z4136⟩⟩,⟨⟨Z180,Z1535,Z2483,Z3619⟩,⟨Z541,Z1839,(R u37 Z2716 37),Z3880⟩,⟨Z797,(R u57 Z2080 57),(R u57 Z2926 57),Z4026⟩,⟨Z1187,(R u101 Z2311 101),Z3307,(R Z4165 u60 60)⟩⟩,⟨⟨Z334,Z1591,(R u121 Z2532 121),Z3708⟩,⟨(R Z621 u5 5),(R u101 Z1890 101),Z2783,(R Z3933 u60 60)⟩,⟨(R u18 Z882 18),(R Z2166 u122 122),(R u121 Z3027 121),(R Z4043 u27 27)⟩,⟨Z1233,Z2344,Z3353,Z1233⟩⟩,⟨⟨(R u1 Z398 1),(R u101 (R u65 Z1704 65) 101),Z2643,Z3762⟩,⟨Z683,(R u101 Z1937 101),(R u63 Z2808 63),(R Z3952 u12 12)⟩,⟨Z1023,Z2223,(R u63 (R u57 Z3116 57) 63),(R Z4076 u60 60)⟩,⟨(R u92 Z1373 92),Z2370,Z3452,(R u92 Z1373 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1424 92),Z2375,Z3500⟩,⟨(R u65 Z424 65),Z1735,Z2648,Z3787⟩,⟨Z701,(R u37 (R u7 Z1971 7) 37),Z2829,(R (R Z3957 u12 12) u60 60)⟩,⟨Z1056,(R (R Z2248 u12 12) u60 60),(R u121 Z3138 121),Z4105⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1488,Z2435,Z3570⟩,⟨Z485,Z1773,Z2684,Z3841⟩,⟨Z758,Z2048,Z2906,(R Z4000 u27 27)⟩,⟨(R u7 Z1149 7),Z2267,(R u63 Z3228 63),Z4147⟩⟩,⟨⟨Z262,Z1553,Z2488,Z3645⟩,⟨(R u92 Z584 92),Z1846,Z2753,Z3885⟩,⟨(R u18 (R u1 Z821 1) 18),(R u121 Z2106 121),(R u121 Z2937 121),(R Z4031 u60 60)⟩,⟨Z1200,Z2329,Z3317,Z1200⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2591 u82 82) u122 122),Z3718⟩,⟨(R Z647 u69 69),(R u37 Z1906 37),Z2791,(R Z3941 u12 12)⟩,⟨Z952,Z2191,(R u121 Z3041 121),(R Z4048 u27 27)⟩,⟨(R u121 Z1274 121),Z2349,Z3388,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1429 92),Z2383,Z3509⟩,⟨Z450,Z1752,Z2654,Z3816⟩,⟨(R u7 Z707 7),(R u101 (R u71 Z1997 71) 101),Z2859,(R Z3977 u60 60)⟩,⟨Z1067,Z2253,(R (R Z3179 u58 58) u64 64),Z4112⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1496,Z2448,Z3596⟩,⟨(R Z515 u12 12),Z1813,Z2690,Z3868⟩,⟨Z773,Z2060,Z2910,Z4013⟩,⟨(R u71 Z1167 71),(R u37 Z2278 37),(R (R u63 Z3233 63) u64 64),(R Z4155 u60 60)⟩⟩,⟨⟨Z290,(R u63 Z1562 63),(R u57 Z2503 57),Z3660⟩,⟨(R u92 Z591 92),Z1853,Z2764,Z3904⟩,⟨(R u18 Z866 18),(R Z2140 u58 58),(R u121 Z2941 121),(R Z4036 u27 27)⟩,⟨Z1210,Z2335,Z3323,Z1210⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u1 Z1666 1) 37),Z2615,Z3724⟩,⟨Z654,(R u37 Z1911 37),Z2795,(R Z3945 u12 12)⟩,⟨Z964,Z2196,(R u92 Z3098 92),Z4061⟩,⟨(R u121 Z1280 121),Z2361,Z3424,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1439 92),(R u63 Z2394 63),Z3519⟩,⟨Z467,Z1756,Z2663,Z3826⟩,⟨(R u7 Z720 7),Z2022,(R Z2881 u64 64),Z3991⟩,⟨(R Z1123 u82 82),Z2258,Z3186,Z4129⟩⟩,⟨⟨Z160,Z1528,(R Z2460 u64 64),Z3616⟩,⟨Z529,Z1819,(R u37 Z2703 37),Z3876⟩,⟨Z785,(R u57 Z2070 57),(R u57 Z2923 57),Z4021⟩,⟨(R u71 Z1174 71),(R u101 Z2304 101),Z3301,Z4160⟩⟩,⟨⟨(R u71 Z320 71),Z1581,(R u121 Z2523 121),Z3670⟩,⟨Z605,Z1869,Z2776,Z3914⟩,⟨(R u18 Z878 18),Z2148,Z2999,(R Z4040 u27 27)⟩,⟨Z1222,Z2341,Z3335,Z1222⟩⟩,⟨⟨Z387,(R u101 (R u65 Z1692 65) 101),Z2636,Z3756⟩,⟨(R Z677 u30 30),(R u101 Z1932 101),Z2799,(R Z3949 u12 12)⟩,⟨(R u18 Z973 18),Z2220,(R u57 Z3110 57),Z4073⟩,⟨(R u92 Z1369 92),Z2367,Z3445,(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1447,Z2415,Z3564⟩,⟨Z478,Z1760,Z2676,Z3832⟩,⟨(R u71 Z742 71),Z2030,Z2887,Z3995⟩,⟨(R Z1127 u82 82),Z2263,(R Z3207 u122 122),(R Z4137 u60 60)⟩⟩,⟨⟨Z182,Z1536,Z2484,Z3620⟩,⟨Z545,Z1841,(R u101 Z2729 101),Z3881⟩,⟨Z802,(R u121 Z2093 121),(R u57 Z2928 57),Z4027⟩,⟨Z1191,(R u101 Z2313 101),(R Z3312 u127 127),Z1191⟩⟩,⟨⟨(R u7 Z336 7),(R Z1603 u127 127),Z2541,Z3710⟩,⟨(R Z625 u5 5),(R u101 Z1891 101),Z2784,(R Z3934 u60 60)⟩,⟨Z917,(R Z2167 u122 122),(R u121 Z3028 121),(R Z4044 u27 27)⟩,⟨(R u57 Z1242 57),Z2345,Z3382,(R u57 Z1242 57)⟩⟩,⟨⟨Z410,Z1712,Z2644,Z3763⟩,⟨Z685,(R u101 Z1938 101),(R u63 Z2811 63),(R Z3953 u12 12)⟩,⟨(R Z1046 u5 5),Z2224,(R u63 (R u57 Z3117 57) 63),Z4096⟩,⟨(R u92 Z1375 92),Z2371,Z3454,(R u92 Z1375 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1885785 ok1885785)
