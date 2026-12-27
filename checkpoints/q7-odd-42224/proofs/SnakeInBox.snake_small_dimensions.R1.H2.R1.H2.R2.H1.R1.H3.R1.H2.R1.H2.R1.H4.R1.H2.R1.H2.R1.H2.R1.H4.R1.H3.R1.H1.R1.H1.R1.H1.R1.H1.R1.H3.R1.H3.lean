import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 138549740404776) (lf 141841429446662) (lf 141841429446662)) (lf 132503030800529) (lf 140202833862871) (lf 16980598971)) (node (node (lf 11879587985) (lf 1597519) (lf 11879587985) (lf 11879587985)) (lf 106115691405495) (lf 1908841) (lf 9482770506747171700960)) (node (node (lf 12953329823) (lf 126458870415456) (lf 12953329823) (lf 12953329823)) (lf 12101532530700077006856) (lf 62129722662957) (lf 3457353)) (node (lf 102816082665643) (lf 12618104422856248672326) (lf 132507192074417) (lf 3539321))) (node (node (node (lf 13221798021) (lf 102266795671606) (lf 13221798021) (lf 13221798021)) (lf 105015642841255) (lf 15101321437) (lf 139105067180221)) (node (node (lf 100615985488019) (lf 16913031292) (lf 100615985488019) (lf 100615985488019)) (lf 1581121) (lf 57731139051561) (lf 3162383)) (node (node (lf 8338730055520019054755) (lf 139654083887216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7315497029) (lf 132507057823917) (lf 3359067)) (node (lf 130304812884109) (lf 15101239497) (lf 1007699) (lf 3539327))) (node (node (node (lf 11342585993) (lf 105565599039546) (lf 11342585993) (lf 11342585993)) (lf 8120705065) (lf 15504007331) (lf 14093884496544902398014)) (node (node (lf 119859250970779) (lf 14362001487) (lf 119859250970779) (lf 119859250970779)) (lf 680003) (lf 132506789388489) (lf 3522851)) (node (lf 56628540203047) (lf 1695943) (lf 62129856897071) (lf 3539301)) (node (lf 16040468655) (lf 16846151899) (lf 16712114389) (lf 1736711))) (node (node (node (lf 1302663) (lf 13087801408) (lf 1302663) (lf 1302663)) (lf 105565801365676) (lf 9003074083391570215076) (lf 141304358969585)) (node (node (lf 86441664369572614550798358) (lf 14363033686) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125908377182341) (lf 7449960491) (lf 3244351)) (node (lf 128104447402149) (lf 1728595) (lf 8855513644349823500462) (lf 3441009)) (node (lf 91880723694654925561987088) (lf 139103322218709) (lf 206716307161192) (lf 94569274638376)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (lf 12550856883) (lf 140202699579551) (lf 16846250171)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 106115691372719) (lf 57731273498665) (lf 3195139)) (node (node (lf 15100813457) (lf 139653010145376) (lf 15100813457) (lf 15100813457)) (lf 1679555) (lf 68726792429645) (lf 3260747)) (node (lf 837765199746654370) (lf 14430134471) (lf 141303419314385) (lf 3391869))) (node (node (node (lf 319495) (lf 109963377180726) (lf 319495) (lf 319495)) (lf 855784546461073558) (lf 15101206689) (lf 139104664527037)) (node (node (lf 10805764233) (lf 13893173320) (lf 10805764233) (lf 10805764233)) (lf 141300197744829) (lf 66527500509225) (lf 3293455)) (node (lf 95119098552453) (lf 15906513101) (lf 139104127590605) (lf 3318163)) (node (lf 8707709976289488486540) (lf 2040021) (lf 2007267) (lf 12214255623))) (node (node (node (lf 1155085) (lf 12482895930) (lf 1155085) (lf 1155085)) (lf 1414197357163397146) (lf 1603338648727339076) (lf 141304358985967)) (node (node (lf 761883) (lf 15301640271) (lf 761883) (lf 761883)) (lf 1728707) (lf 128108474212521) (lf 3522861)) (node (lf 100617059377319) (lf 53331750395977) (lf 110620845065368920025317422) (lf 3457383)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 8523817079) (lf 15033171975))) (node (node (node (lf 1695919) (lf 14228652096) (lf 1695919) (lf 1695919)) (lf 69823350956091) (lf 108203214782563847118798886) (lf 141304358904001)) (node (node (lf 14966595743) (lf 16107864176) (lf 14966595743) (lf 14966595743)) (lf 1630279) (lf 16846282987) (lf 3375425)) (node (lf 128104984289445) (lf 14698586323) (lf 62129856946257) (lf 3539313)) (node (lf 132503030849709) (lf 1135030266232520908) (lf 8523849851) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 1843297) (lf 1711436586065690716)) (node (node (lf 945853788618670227) (lf 15301640259) (lf 945853788618670227) (lf 945853788618670227)) (lf 140200686117023) (lf 66527500755017) (lf 3285391)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 1925327) (lf 132507057873125) (lf 3227987)) (node (lf 1053944579064422562) (lf 999917328870719638) (lf 8892402629997261095088) (lf 3506557))) (node (node (node (lf 1368199) (lf 117659958689846) (lf 1368199) (lf 1368199)) (lf 104465886920854) (lf 7181475939) (lf 9445872513900345000124)) (node (node (lf 10738647176) (lf 125357748158536) (lf 10738647176) (lf 10738647176)) (lf 141300197728417) (lf 128108608659625) (lf 3277079)) (node (lf 774711505958748292) (lf 15906611405) (lf 9298240007368016167116) (lf 3473761)) (node (lf 7449485359) (lf 1117015867253227720) (lf 2056403) (lf 12885426183))) (node (node (node (lf 112159850864772) (lf 123157785346106) (lf 112159850864772) (lf 112159850864772)) (lf 9224227824150620029082) (lf 130307497681061) (lf 1153061709118554302)) (node (node (lf 1279072873855795212) (lf 16107044943) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 1459208065542299714) (lf 9150666052579048063176) (lf 3359031)) (node (lf 127005875364007) (lf 62128917192721) (lf 140203907735787) (lf 3539307)) (node (lf 1450033) (lf 8389369947) (lf 8523800679) (lf 15436144742))) (node (node (node (lf 5436088337) (lf 126456722931776) (lf 5436088337) (lf 5436088337)) (lf 34638576148511) (lf 128108608643239) (lf 141304224751809)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (lf 8486430125394151096454) (lf 62129722712165) (lf 3547567)) (node (lf 1044928033423917192) (lf 14698569875) (lf 13577312605488510992432) (lf 3506547)) (node (lf 106114751766697) (lf 69825498701911) (lf 8523833451) (lf 13892911144)))) (node (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (lf 4228309015) (lf 1585320401457348640) (lf 208915598770268)) (node (node (lf 10671546515) (lf 16107044931) (lf 10671546515) (lf 10671546515)) (lf 140200551833775) (lf 62129454227529) (lf 3416479)) (node (node (lf 12013838499) (lf 138553901154406) (lf 12013838499) (lf 12013838499)) (lf 1053962173398220994) (lf 130307900350637) (lf 3424599)) (node (lf 1351139265060642828) (lf 1761493) (lf 1007735) (lf 3408255))) (node (node (node (lf 1188972292932182022) (lf 131953610063926) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 991287) (lf 15504023779) (lf 2089087)) (node (node (lf 120407194820755) (lf 138551887888456) (lf 120407194820755) (lf 120407194820755)) (lf 1153027620231053472) (lf 136904835915977) (lf 3522847)) (node (lf 1368103) (lf 647239) (lf 1957999) (lf 3391845)) (node (lf 91277957943850287122169894) (lf 14967087323) (lf 1728691) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 136351925076026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106115557187757) (lf 9003074085041039229124) (lf 141304359002361)) (node (node (lf 4228112411) (lf 16912449615) (lf 4228112411) (lf 4228112411)) (lf 117111478853765) (lf 9150666052578913616040) (lf 3440955)) (node (lf 1384489) (lf 132505178546321) (lf 140203773485287) (lf 3309935)) (node (lf 62125695672361) (lf 8389369933) (lf 7986798647) (lf 16644104312))) (node (node (node (lf 14026940557) (lf 139650862661696) (lf 14026940557) (lf 14026940557)) (lf 69823216672815) (lf 1071984270166999206) (lf 141303956250849)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 57729796874309) (lf 59930565189677) (lf 3227975)) (node (lf 32438747504683) (lf 14832804037) (lf 141303419363565) (lf 3424633)) (node (lf 132504104607917) (lf 69825364418591) (lf 8255135803) (lf 125355600674856))))) (node (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 132504104607889) (lf 140202833862815) (lf 17114816747)) (node (node (lf 14027071633) (lf 1695939) (lf 14027071633) (lf 14027071633)) (lf 106115691405487) (lf 62129454243941) (lf 9482770504547611443392)) (node (node (lf 15100813471) (lf 131956428636256) (lf 15100813471) (lf 15100813471)) (lf 8560226109437932765320) (lf 68727060930637) (lf 3490121)) (node (lf 129204361732267) (lf 12618104422856248672278) (lf 141303419363505) (lf 3187075))) (node (node (node (lf 882795696314450053) (lf 105565330604086) (lf 882795696314450053) (lf 882795696314450053)) (lf 105015642841239) (lf 123710025212113) (lf 139105067049149)) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (lf 1441187619047604256) (lf 66528037642313) (lf 3211535)) (node (node (lf 95119098552483) (lf 138555109113976) (lf 95119098552483) (lf 95119098552483)) (lf 100344827939109294114897932) (lf 139104396091597) (lf 3440987)) (node (lf 6936768500368374268044) (lf 1843413) (lf 811091) (lf 11274616839))) (node (node (node (lf 13490069641) (lf 12482797626) (lf 13490069641) (lf 13490069641)) (lf 1531963) (lf 1876069) (lf 14093884496544365527102)) (node (node (lf 270363) (lf 14362992726) (lf 270363) (lf 270363)) (lf 811075) (lf 132506789388457) (lf 3162407)) (node (lf 88858040197222780681601030) (lf 1827023) (lf 69826572574767) (lf 3359079)) (node (lf 11745452199) (lf 14967070875) (lf 16980549861) (lf 1736839))) (node (node (node (lf 1433735) (lf 109964048269376) (lf 1433735) (lf 1433735)) (lf 138551351550138) (lf 9003074085041038983332) (lf 141304358969569)) (node (node (lf 10805829787) (lf 15034122336) (lf 10805829787) (lf 10805829787)) (lf 8412670172896167502018) (lf 109412288176133265261609002) (lf 3277119)) (node (lf 97318121824393) (lf 6107619411) (lf 9372026984762365821102) (lf 3457393)) (node (lf 91882494649641645491159056) (lf 139103322218701) (lf 17249018089) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (lf 12282388643) (lf 8265145767599913156766) (lf 16846119099)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 106115691372703) (lf 66528037642343) (lf 3219847)) (node (node (lf 15101075617) (lf 126459138850916) (lf 15101075617) (lf 15101075617)) (lf 1794253) (lf 68726792429613) (lf 3342667)) (node (lf 1053937981860438178) (lf 14967038151) (lf 141303419314353) (lf 3416479))) (node (node (node (lf 581639) (lf 12214460470) (lf 581639) (lf 581639)) (lf 104465887019174) (lf 9445746397716005126304) (lf 139104127525053)) (node (node (lf 1319063) (lf 14228717640) (lf 1319063) (lf 1319063)) (lf 141300197744817) (lf 132506789404901) (lf 3326223)) (node (lf 125905692598437) (lf 14832738501) (lf 139104127590573) (lf 3375457)) (node (lf 8707709976289488437388) (lf 1843401) (lf 2007251) (lf 12214919222))) (node (node (node (lf 3020038157) (lf 13893058618) (lf 3020038157) (lf 3020038157)) (lf 105016045559979) (lf 1603340847750594628) (lf 141304358887615)) (node (node (lf 270349) (lf 15302516836) (lf 270349) (lf 270349)) (lf 1859779) (lf 136905372803273) (lf 3522863)) (node (lf 127005338443943) (lf 62128917192781) (lf 110621361578709332567638062) (lf 3506535)) (node (lf 16040452263) (lf 1810525) (lf 8121147495) (lf 15033491552))) (node (node (node (lf 927837191354318982) (lf 117660629778496) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823350956079) (lf 108203214755541699262988326) (lf 141304358772929)) (node (node (lf 10671579287) (lf 16644735096) (lf 10671579287) (lf 10671579287)) (lf 56630687899719) (lf 16040943787) (lf 3408193)) (node (lf 128104447385737) (lf 14295916691) (lf 62129856913489) (lf 3359091)) (node (lf 106114751783081) (lf 1826911) (lf 8389615723) (lf 13087604776)))) (node (node (node (node (lf 1597603) (lf 14228488236) (lf 1597603) (lf 1597603)) (lf 837769598262853778) (lf 53332689952801) (lf 208915598884972)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 105015911309487) (lf 66527500754985) (lf 3293443)) (node (node (lf 1306097770826088483) (lf 139653278580836) (lf 1306097770826088483) (lf 1306097770826088483)) (lf 1794243) (lf 139104396091627) (lf 3277139)) (node (lf 1417261) (lf 15101255893) (lf 9445818464107209818288) (lf 3539325))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 855784546461073558) (lf 6778806307) (lf 9445872513899808129212)) (node (node (lf 3959676955) (lf 126457259802696) (lf 3959676955) (lf 3959676955)) (lf 869299194305052832) (lf 136905372803303) (lf 3326231)) (node (lf 1026915284316102818) (lf 14832738445) (lf 8855504637150434525356) (lf 3490145)) (node (lf 7449468971) (lf 1794139) (lf 2056371) (lf 12886007872))) (node (node (node (lf 112161729912964) (lf 125356808634426) (lf 112161729912964) (lf 112161729912964)) (lf 9224227824150619963546) (lf 134706081112293) (lf 1153061709118423230)) (node (node (lf 1302559) (lf 16107823216) (lf 1302559) (lf 1302559)) (lf 1459221259950268482) (lf 8855486620552901755048) (lf 3473719)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 140203907735783) (lf 3211631)) (node (lf 62125695688749) (lf 68725987057741) (lf 8523800663) (lf 16107044871))) (node (node (node (lf 9731940489) (lf 131954281152576) (lf 9731940489) (lf 9731940489)) (lf 69823216705591) (lf 131407277777063) (lf 141304224686305)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 8486466157489704943750) (lf 68727060930667) (lf 3178821)) (node (lf 1044931881915957384) (lf 14832804051) (lf 111225344864161882050265136) (lf 3252619)) (node (lf 97318390276241) (lf 53332690001951) (lf 8523833435) (lf 14228455464)))) (node (node (node (node (lf 13221568645) (lf 131952938975276) (lf 13221568645) (lf 13221568645)) (lf 3691307031) (lf 12986944728738600452128) (lf 141304224768221)) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (lf 140200551833759) (lf 62129454227497) (lf 3547567)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 139104127639725) (lf 3473751)) (node (lf 103915460059301) (lf 1843415) (lf 974947) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 136351656640566) (lf 92918464454789) (lf 92918464454789)) (lf 532521) (lf 15772459235) (lf 69826438225983)) (node (node (lf 120409073868947) (lf 139651399532616) (lf 120409073868947) (lf 120409073868947)) (lf 1153027620096835744) (lf 136904835915945) (lf 3359011)) (node (lf 56627600613411) (lf 778319) (lf 62129856929895) (lf 3424613)) (node (lf 11879702699) (lf 16846135515) (lf 1126034062429536434) (lf 647175))) (node (node (node (lf 1187975) (lf 138550948364346) (lf 1187975) (lf 1187975)) (lf 139101174472891) (lf 9003074085041039229092) (lf 141304359002353)) (node (node (lf 6375596059) (lf 16913129596) (lf 6375596059) (lf 6375596059)) (lf 125907571875973) (lf 1925227) (lf 3473723)) (node (lf 2751782921) (lf 132506252353681) (lf 131407411994799) (lf 3342703)) (node (lf 62126769446957) (lf 123709890978005) (lf 7986667575) (lf 16912539772))) (node (node (node (lf 10805715081) (lf 13422362691) (lf 10805715081) (lf 10805715081)) (lf 69823216672799) (lf 1044962122311188646) (lf 141303956250817)) (node (node (lf 6509830175) (lf 138552827412566) (lf 6509830175) (lf 6509830175)) (lf 12101532530700077023300) (lf 68726792478765) (lf 3375433)) (node (lf 32438613270563) (lf 1098999269653364932) (lf 132507192107217) (lf 3449251)) (node (lf 132503030833297) (lf 105785658223678075989245982) (lf 17114833147) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (lf 8855234388183685070992) (lf 140202699612375) (lf 17114816731)) (node (node (lf 14027202705) (lf 1736771) (lf 14027202705) (lf 14027202705)) (lf 106115691405471) (lf 66527500755045) (lf 9482761497348356702400)) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (lf 12175328519692063703106) (lf 68727060930605) (lf 3195211)) (node (lf 102815948431523) (lf 12618104419007622332438) (lf 141303419347177) (lf 3219847))) (node (node (node (lf 73735) (lf 12214362166) (lf 73735) (lf 73735)) (lf 100617327796375) (lf 15101305041) (lf 141304224653501)) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (lf 106115691421873) (lf 66528037642281) (lf 3244303)) (node (node (lf 125905424130211) (lf 139654620758136) (lf 125905424130211) (lf 125905424130211)) (lf 14027432133) (lf 139104396091565) (lf 3490139)) (node (lf 8707709976289488486564) (lf 16711852233) (lf 1666398940256026706) (lf 11275395112))) (node (node (node (lf 110512261177481) (lf 13087752250) (lf 110512261177481) (lf 110512261177481)) (lf 1414197357364863018) (lf 13134568226422340206660) (lf 14093884494345342271550)) (node (node (lf 6241394715) (lf 15033172047) (lf 6241394715) (lf 6241394715)) (lf 1614019) (lf 136904835899593) (lf 3211559)) (node (lf 100616656707747) (lf 1958095) (lf 69826438324327) (lf 3408231)) (node (lf 12819226795) (lf 14698569883) (lf 16980549845) (lf 14362001415))) (node (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 138551150198956) (lf 1892455) (lf 141304358969537)) (node (node (lf 10805829783) (lf 15302557796) (lf 10805829783) (lf 10805829783)) (lf 7822338331541218279556) (lf 16040960235) (lf 3309887)) (node (lf 128104447402121) (lf 1522266157846519874) (lf 9372022478413690945710) (lf 3482023)) (node (lf 97318524526761) (lf 139103053717709) (lf 140754200461544) (lf 102265856147496)))) (node (node (node (node (lf 1335431) (lf 109962706092076) (lf 1335431) (lf 1335431)) (lf 12282388627) (lf 9371954918371161129118) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 140200686117047) (lf 62129454243913) (lf 3227907)) (node (node (lf 123708011454609) (lf 131956697071716) (lf 123708011454609) (lf 123708011454609)) (lf 1925325) (lf 59930162339885) (lf 3440973)) (node (lf 1053944579064430763) (lf 14967038103) (lf 9445818464107210014928) (lf 3441021))) (node (node (node (lf 1122439) (lf 13893025846) (lf 1122439) (lf 1122439)) (lf 104465887019158) (lf 1859683) (lf 9445872513900345131228)) (node (node (lf 1237129) (lf 117661166649416) (lf 1237129) (lf 1237129)) (lf 141300197744801) (lf 136904835916005) (lf 3211543)) (node (lf 125905424130181) (lf 15906480325) (lf 130307497500845) (lf 3408225)) (node (lf 3288719399) (lf 2040033) (lf 2007219) (lf 12482723847))) (node (node (node (lf 5167751181) (lf 14228602938) (lf 5167751181) (lf 5167751181)) (lf 7010609527555859234970) (lf 1603340847951945796) (lf 140203773386943)) (node (node (lf 761889) (lf 15435874383) (lf 761889) (lf 761889)) (lf 1613893) (lf 136905372803241) (lf 3178801)) (node (lf 127005875314855) (lf 62128917192777) (lf 110621361574202983892762670) (lf 3539303)) (node (lf 16040583343) (lf 68725987057755) (lf 8121147479) (lf 15301927012))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 69823350956063) (lf 108203214782563847118569510) (lf 141304224751857)) (node (node (lf 12819095707) (lf 16913170556) (lf 12819095707) (lf 12819095707)) (lf 98531217785703672605851654) (lf 9224444023324234498218) (lf 3506497)) (node (lf 792726454291169416) (lf 14698602707) (lf 62129856716849) (lf 3391859)) (node (lf 132503030849705) (lf 53332690034775) (lf 8389615707) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 117659287601196) (lf 873787397950718084) (lf 873787397950718084)) (lf 1499191) (lf 1585320401457348688) (lf 208915598884956)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 140200551866551) (lf 57731273269289) (lf 3326211)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (lf 1925315) (lf 132507057873069) (lf 3359063)) (node (lf 1351139265060642858) (lf 14430150857) (lf 9445818464106941382832) (lf 3359103))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 532535) (lf 7181492323) (lf 9335178535360133824700)) (node (node (lf 6107389979) (lf 131954818023496) (lf 6107389979) (lf 6107389979)) (lf 1153027620231151792) (lf 132506789404873) (lf 3522845)) (node (lf 1026915284114751620) (lf 15906480269) (lf 9298240007368015970476) (lf 3514795)) (node (lf 7449468967) (lf 8255168603) (lf 1859795) (lf 1597575))) (node (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (lf 9224218816401005428890) (lf 130307766132933) (lf 1153061708313116862)) (node (node (lf 4228128799) (lf 16643981391) (lf 4228128799) (lf 4228128799)) (lf 117111747322053) (lf 9150634525732254580904) (lf 3359035)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 132507192058031) (lf 3244399)) (node (lf 62125695688745) (lf 6510321741) (lf 8523800631) (lf 16107233392))) (node (node (node (lf 10805715085) (lf 136352327729216) (lf 10805715085) (lf 10805715085)) (lf 69823216705583) (lf 131407143526599) (lf 141304224686273)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 1646665) (lf 62129722712109) (lf 3227973)) (node (lf 1044931881915941000) (lf 14295916741) (lf 13577312605488242360368) (lf 3375481)) (node (lf 132503030833321) (lf 69825498701855) (lf 8523833403) (lf 117659019165736)))) (node (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (lf 34638307581975) (lf 1585320401457250336) (lf 141304224768189)) (node (node (lf 12282224791) (lf 16643981379) (lf 12282224791) (lf 12282224791)) (lf 7084410014100092207262) (lf 66527500738633) (lf 3178761)) (node (node (lf 12013854883) (lf 136355548954736) (lf 12013854883) (lf 12013854883)) (lf 6241787981) (lf 139104396091621) (lf 3490135)) (node (lf 103915460010125) (lf 1761481) (lf 974931) (lf 3473791))) (node (node (node (lf 11342520453) (lf 138550679928886) (lf 11342520453) (lf 11342520453)) (lf 991297) (lf 15369789603) (lf 14093884496544902529118)) (node (node (lf 102265185853586) (lf 1736783) (lf 102265185853586) (lf 102265185853586)) (lf 565315) (lf 128108608430249) (lf 3391779)) (node (lf 56628540153895) (lf 909391) (lf 69826572574827) (lf 3457381)) (node (lf 11879702695) (lf 14832853147) (lf 16980582645) (lf 1105999))) (node (node (node (lf 1302673) (lf 139650460008506) (lf 1302673) (lf 1302673)) (lf 139100906021037) (lf 8707908163813707907236) (lf 141304359002337)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 125908377247941) (lf 7449976939) (lf 3506491)) (node (lf 97318121824421) (lf 8855446076609906966728) (lf 140203773485231) (lf 3375473)) (node (lf 62125695672337) (lf 139103322218715) (lf 2039929) (lf 17046683655))) (node (node (node (lf 11879456905) (lf 13423370312) (lf 11879456905) (lf 11879456905)) (lf 96111964126363120197550110) (lf 1071984270166769830) (lf 141303956119745)) (node (node (lf 6509830161) (lf 139652339056726) (lf 6509830161) (lf 6509830161)) (lf 12101532526851584983048) (lf 68727060930661) (lf 3408201)) (node (lf 58827831877675) (lf 1761367) (lf 132507192107185) (lf 3473785)) (node (lf 106114751733905) (lf 140202833862875) (lf 16980599019) (lf 131952670539816))))) (node (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (lf 8855301943827497320592) (lf 140202699612319) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 1736899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200686117051) (lf 57731273498697) (lf 3162371)) (node (node (lf 12953329809) (lf 138553498501216) (lf 12953329809) (lf 12953329809)) (lf 1695949) (lf 62129722466349) (lf 3244363)) (node (lf 129205167038635) (lf 12618104422856248573974) (lf 141303419347121) (lf 3375485))) (node (node (node (lf 188423) (lf 13087719478) (lf 188423) (lf 188423)) (lf 105015642742935) (lf 17248821457) (lf 141304224522429)) (node (node (lf 7896026205551422750854) (lf 13422420040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115691421857) (lf 62129453998121) (lf 3260687)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (lf 14832771277) (lf 132507057627309) (lf 3211615)) (node (lf 8707655931444491223180) (lf 1745097) (lf 2056437) (lf 11543830572))) (node (node (node (lf 13490266249) (lf 109963645616186) (lf 13490266249) (lf 13490266249)) (lf 1414197357364863002) (lf 1603340847951945826) (lf 115457101795695841518534718)) (node (node (lf 221197) (lf 15034081376) (lf 221197) (lf 221197)) (lf 1630403) (lf 136904835899561) (lf 3227943)) (node (lf 127004935774371) (lf 1712209) (lf 69826438291503) (lf 3424615)) (node (lf 16040452267) (lf 16846119067) (lf 16443547861) (lf 14362402902))) (node (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 108203214782563847118798918) (lf 141304358904033)) (node (node (lf 12819112095) (lf 15436775526) (lf 12819112095) (lf 12819112095)) (lf 8412634141899923931268) (lf 15906726059) (lf 3350935)) (node (lf 97318121808009) (lf 14430150867) (lf 1974385) (lf 3506545)) (node (lf 106114751783085) (lf 1008927827197329612) (lf 2056315) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 11543371820) (lf 1335443) (lf 1335443)) (lf 12550824099) (lf 9371950412022486253726) (lf 2072701)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 140200686117039) (lf 62129454243881) (lf 3252619)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (lf 1794255) (lf 68726792233005) (lf 3457357)) (node (lf 1053944578930204834) (lf 14430036119) (lf 9445818464107210014896) (lf 3473789))) (node (node (node (lf 1237127) (lf 14228570166) (lf 1237127) (lf 1237127)) (lf 100617260679318) (lf 6913040483) (lf 9445872513900345131196)) (node (node (lf 1319049) (lf 123158724870216) (lf 1319049) (lf 1319049)) (lf 141300197728433) (lf 128108608659657) (lf 3227927)) (node (lf 125905692565637) (lf 13758931085) (lf 139104127393965) (lf 3440993)) (node (lf 4228259887) (lf 2040009) (lf 2056419) (lf 12483354682))) (node (node (node (lf 95117487743109) (lf 117660227125306) (lf 95117487743109) (lf 95117487743109)) (lf 9224227824150620029098) (lf 130307766132963) (lf 1153061709118554334)) (node (node (lf 761869) (lf 15436734566) (lf 761869) (lf 761869)) (lf 55530505183301) (lf 132506789159081) (lf 3309873)) (node (lf 127005875298467) (lf 53331750363153) (lf 132507192090855) (lf 3441003)) (node (lf 8781505959783715651750) (lf 6510321755) (lf 8121147447) (lf 15435874311))) (node (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (lf 34638576148527) (lf 108203214782563297027211302) (lf 141304224751841)) (node (node (lf 14966579355) (lf 17047388286) (lf 14966579355) (lf 14966579355)) (lf 7896134315035445444742) (lf 1941613) (lf 3522881)) (node (lf 1044931881915957412) (lf 14430134419) (lf 13577312605488510992464) (lf 3424627)) (node (lf 132504104607919) (lf 69825498701915) (lf 8389615675) (lf 11274936360)))) (node (node (node (node (lf 9463472261) (lf 123156845821996) (lf 9463472261) (lf 9463472261)) (lf 4228309031) (lf 12986944728738600452128) (lf 1711436586065690716)) (node (node (lf 1252030385236402182) (lf 15436636262) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 140200551866543) (lf 66528037642341) (lf 3350935)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (lf 1925339) (lf 139104127639781) (lf 3408215)) (node (lf 1351139264859291660) (lf 16711868629) (lf 9445818463007429755056) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 450601) (lf 6913024035) (lf 9445872510601273245884)) (node (node (lf 102815008776339) (lf 136352864600136) (lf 102815008776339) (lf 102815008776339)) (lf 1153027620231151776) (lf 132506789404841) (lf 3440927)) (node (lf 1026915284316102788) (lf 663631) (lf 9298226494919463764140) (lf 3375461)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 1859763) (lf 13422362631))) (node (node (node (lf 647215) (lf 131953878499386) (lf 647215) (lf 647215)) (lf 9224227823600260169882) (lf 130307497435301) (lf 1148555359906676926)) (node (node (lf 6375612447) (lf 16644694136) (lf 6375612447) (lf 6375612447)) (lf 125908377215173) (lf 9150666052579047833768) (lf 3391803)) (node (lf 8486322024707295297670) (lf 132505178579089) (lf 140203907735727) (lf 3285391)) (node (lf 26941055115281) (lf 8389402717) (lf 7986798679) (lf 16643981319))) (node (node (node (lf 11879456909) (lf 138551351017536) (lf 11879456909) (lf 11879456909)) (lf 69823216705567) (lf 1071984270166999238) (lf 141304224555201)) (node (node (lf 8191210140627843104918) (lf 131955757547606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 44535120453701) (lf 68726792478821) (lf 3342661)) (node (lf 1400875) (lf 121510330785989) (lf 13577312604388730732592) (lf 3408249)) (node (lf 106114751766673) (lf 69825364451415) (lf 8255266875) (lf 123156577386536)))) (node (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (lf 11437512784544503480342) (lf 1585320401323032608) (lf 139105067180253)) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (lf 9371806279240076607646) (lf 66527500738601) (lf 3227913)) (node (node (lf 12013887651) (lf 138554572243056) (lf 12013887651) (lf 12013887651)) (lf 7315529805) (lf 132507057823949) (lf 3539287)) (node (lf 130304812884133) (lf 2040023) (lf 1007715) (lf 3506559))) (node (node (node (lf 110512261111941) (lf 139650191573046) (lf 110512261111941) (lf 110512261111941)) (lf 991273) (lf 15772475619) (lf 14093884496544902529086)) (node (node (lf 119857371898002) (lf 1736911) (lf 119857371898002) (lf 119857371898002)) (lf 581699) (lf 136905372803301) (lf 3457315)) (node (lf 56628540137507) (lf 1712335) (lf 69826572574823) (lf 3506533)) (node (lf 12819243183) (lf 14967070931) (lf 16712114405) (lf 1695879))) (node (node (node (lf 1433745) (lf 12885450816) (lf 1433745) (lf 1433745)) (lf 139101174472877) (lf 9003056068993060733092) (lf 141304359002305)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 117111747289221) (lf 7449960547) (lf 3522875)) (node (lf 92919941079177) (lf 8265082710607389065360) (lf 140203773452463) (lf 3408241)) (node (lf 62125695639569) (lf 139103053766869) (lf 8121147497) (lf 17046757502))) (node (node (node (lf 14026940553) (lf 647235) (lf 14026940553) (lf 14026940553)) (lf 96114251527134608588390430) (lf 1071983720075411622) (lf 141303419248833)) (node (node (lf 6510092321) (lf 125359358771296) (lf 6510092321) (lf 6510092321)) (lf 12101532530700077023240) (lf 62129722662989) (lf 3424585)) (node (lf 58827831894059) (lf 65427317907527) (lf 141303419363561) (lf 3506553)) (node (lf 132504104607913) (lf 123710025195679) (lf 16980599003) (lf 136350717116456))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4019847c8927124c25484910ff5124e3f68493116526960fe89a49527195432983450b6613a4115814d0ac12a4614c829b00d52a3e09b8774951b010404345df868a0cfc2ca44638b36177c223445d88c616a422e4a8b869a15da544c14b0abe11e250cc03f14312a1e21c8a74950b1ebc0354a8389d6062a540c201008a05ca501c5a9140529fe1b183ed07011bce2e685e08d0f0b4437987830d0e000237ac7730de929f611c882294f7173424b85e094f3011c0b947798ef21dec3b04a7781260e1234fc7730d3d29d62a9847694e7148c3164a7191fa176c41f4a6f83e20ad2536c33300a129ae11e887894d317bc533c3d70c291c2e385830494471e2c5114a6587be0f22531c34f05fd29862da847e94bf1cf42234a5d827208ba52dc5a714af19ec3474a538c26293e4b88576949b0bac23549b583ee079c035493183c224c402c473d936a1cf24ecc4fd0c251a8e3518058932f0c942cb494783fe24ba206c5fb11be17f445288ef128e27642d885a714ae17ec2d388a511be27644778a5b10f2265c40f8a5311760ea449285fd128e293411f840d100623f42e68a4b059a0cb41928a4e932f14bc4cb4a558bf6237c2fe88a511de251c4ec85b10b4e295252dc5fb11de0ea452cc23d1249295e4898a5585ba0dea529c5fb074e23ba527ca4f0e731a6439c4a5184ce0ae2527c44d135a140448d8921096e28da526c5fb11de229446f89d9093a293416e8912949b17ec45288df13b216bc2d384810946127449089130a461162525c5b10b4e0dea0ddc1bb031929260a6822a9267178449989fa948f169c522c6710bc9290e1978460948312ac22d4a3f869a107a51ec0a3045d1c1e38383049477027c1164a398962116a206c5fb11be1f7c45285ff0b6616c411f8239047a200c41f8879013e08bc116814d05160e6c1ce840d05e20e4251bc1ff0b2d28d6054816c946714a422d4709828a08aa348c3050d221c22518c1c302360642517c2db08bd28b630b859f088d282621c84b1141128ae508812d02e2116c22f832d00360b92514c4a7069a0bfa513c09f045d2896258816e94471ce43c48a21888e167c3094a13849e093430580eb017d1c562df84bf0cf61792128c3df142504de3cb8714826708241408250800f04cc0038136943f041c0fe82b88dc71a9c3ab86e2943b125c27e8a1b8bc224d43094a19825a05c250bc0e9142b02040354a1386d20dea508c5c7025a0b8422f4a0f8b8617ec21c85590a2e11e432884ed08b6051c0a5828702560622506c54f087e11da505c09d00d52826092845a83db07b40354a078a22281621d84589407053423d4a018aa6053423c49ff840607bc03549fd8102070403549fb885e111a4fcc3510aed27de17984bd05dd27d62f4861289bf137426f84448c8b03bc1e1840c80df0bf403782fa8c8719142cc864293e717d41224637839607040b946338c66169c31b49e78302279a4f8c1c902e527be16b845893db14fc2b749eb8b5e18d24bbc65f12ed27a6382830493cf0a4c12749e58cb218c24f1c86f0a3a21ca4f0c12302d9277e3008607124d0a16141828493bb0fc432049db852a08b2114c149052608a24ecc5fd0bfe0c624ebc7950f0d2756147829100d525f60b9811502e91d0e4be874293a70a0411649d1829201aa4e7c1f5025605d24cbc25f132d273621c8458939714ac22d49c98a3a116a4e3c4ef079618b24e2c5b10c69270e14d822c93830cb4195862c937f05340b849bd8bf618b234cc6990eee17824ddc5e91373142c30949b78bde18524dac7650f1d26ce2e382d708bd26c60a2820b045d26be0a2816c935b10bc242844893570a343284285850a01aa4d4c149051208c24d3c145041608a20dfc1bf01ce01aa35ac1eb029205ca34dc69b0d6924ce4998738934b07ac03549a38aee2686226899f8ebe26763c58738933705d40b98115026926661438250932f18bc31b85fd128d26564ca81f103ea21ca4cac80903fe206a4c9c5c30a5618ba443c887002926461d7898f874e23aa4c6c7c3117e01aa4c5c36b01211cee3bd873a908b21143d7801493131974436498783fe16524c2c63d13071e543954981889e16ea4bfc52908c20cac31b497d8f2e1d724bdc2730c8125e602c83050d461e1438249778bf618ba4bac4ad0bc91bb637687338e6a1cca4b9c4190e5b1e243c5872c92e3254c3af496f8f2a1d723a3c77b0e8d25b604d822c8f2b1e5c3ca496b8ef61de24b4c439096211e24b3c46912cb25343ba49638f361c663bd871892c313bc309493b851a24ea3b5c76b0b491aae0ff810105711a5e02c86970d55257e080810700d525761eb841892b7046c0ab493b852207fc035804112752566290845a92af0804020817292ab06ac0d481170321254e3c5878892a30dc42dd494f8e6e25363cb87428da31e5c368494b898608040ba807f0b2d1a3e26685e48d1b0004347868c92931d9439e46ef8d361bba4a3c3df07ca0c624a2c28d052a09824a1c05d00be0a724a0c3e10c5924fe083893d808202c249dc17302ea04540ab4939860a1c2c34ac0010d2e1a5249bc5ef0c2524d63c489338f161dda498c6a10f061b32345c0590d461a263458689000124be25b814d02e50c5618a8014925b0d2c1ea841e92570f3c1f68418925324a4485848b121924a624b84851229) (q (ReplayFast.packedGroup 6 0x26264c4887896230cdc19e8574961f0b2416585ba961b0cdc19d841c961719dc33a890296132c1c43c865b10e52c1e32f86751241035e29585c30c69035606a80d70c812c1619e833b0c792c0e16082c303f52be62fa83f515f127ae4f584608e531fc43944b018f3a1c442334aff8e1e1e6a394c009002600443944af384be2bca57ec53f0ba218f2278c4f115f710c42234af984ee190257bc8d70c6618c428985230bfe227a57ac5fd0a2e18d23dec0090f792bce15d82b7051626d21c7c38f045d273e43389ce85d30ba429c847695e309ac136869295df10bc244844695db0bf422486fd933a1bf2575c5f504d22772574c4e50ac11d964168013001200443b24571933e15c2046c08d0b752b9e2fa89dc95cb10e4256845a95c717d437c4ae188ee11ec0e5856295bf18f44b1c9630701268e0ec8501069a268a56ec1c10ac12b6e1a7834913ed27762e989dc8df3174429f863e85db1a4c37c82ec95b310bc2354a81868e15da530c5c3121d0f2607680f50791283e12f85250c65227e004889e93ef0fbc1fa897892b729841c846b982f610dc35c41d783ae012c0cc48a1917e097c4ad88a093d300443a449cf802600440048762933317dc12244e189c201643ac854892b718c431985fd0bfe14bc004493b8cda229625985e4914318c431985fd0bfe14bc3dec0130f79227e00980110ed91a2e0bc868a913707642bb489783b615da449c05d0409223e0758089014d222e2ac843f09d9221e04d80b7016208a4020806a91030a0412c82b3136a0274440488383e20aca440c209045921f62e3843b0b752186108820f0625010e0218359010d209e1968ac503520cbc1bd432d86620cb41bd480b8c0e093a3f5c03b010d1af630389988d230fbc1f8870b0d221af434a843303f51f2e2e38460816f08441b58099016e02423e1c0b10732029a3dfc5ad0b720dea05dc0bb06251ef600887848f7316b42dc820f0f6b0b141bd47a7803e01423cbc28f12751e2e2588a0e802b1f5400a47718f961dc23b7c7db0edd1db63ec876c8ecb1eac3b247638f661d8a3c2c7c3110d1d463e387508e9f1f443a747498f9a1d2239ac7df0e691ca63d287288e4b1e9c39247238f721c8a3c1c5ff13ed1dee1a089ce86331efc18c46e78f7a1b9a163c033058d1dce018895a85e70d0417942ef86820bba178c34105e11c863df872085db0ce415f82ec86331ed418c401380260c62004c009063100460088318802b226c00a4771911e00523b7c8a100291db644f80148ecb209c00a476390c200523a8c88b00291d3e44b80148e93224c00a4735914a0052394c7eb00291c9640580148e4721f400a472191060052373c88100290c4e1898014858f0b1c00a42c985920052184c30900290b16162801485970b2c00a46b38dce1aca02cc72900b10006394800086cb1dcc1b246c78ee61b1a357c7730d5d1be63b986f88de31e144f446a18f061a82361c7830d8506e637881b882271bc408940e18de20382364c6f10d911c3e3bd870e8dff1dec37f470d8f161c32354c78b0d511b5e3c586d68d7f1cd435f471d8e6a1c72381c7350e051aee3b286ba8d6f1d9435b47138eca1d8a388c7650e911c063b287008d831e5c36046b98f2e1ae22d2c7710b491c3e3b785a48e1b1db42d244e38e9e138a365c75109c50ede39183b68d831c841db46bf8e4a0eda1b2c71106c91af6389836486471c3419146bb8e1e0c8a0dcc6cb0371044e36081128d731aec08946b78d7e044a354c6bd0225038635c80e08d4b1adc07040598d520162350c6a100b11a4e352805880031a4c0004a2b801228aa182c33d060929962678a8093ef0da453249e7890a27ea4e7c2c713ed153610489e68453082411441438986273a04bc0290285009e013809686cb0b041b2454b867a152a2a4c33d0a910fee19e854c85a70cec1fd42d1857a0b4a01cc2bd05a10096012803885db00ac17646a7852a1a9a4fec34513f9285e1a18a1684a3171412842e5858a0b921afc33f06bd0d7619f835c814f00bc053495b8386256a0aac03102a915861a2856082a700c40a941578062055a171c2c505c50b9e16282e68ac70d142b1440f8686103a205c34308150bce16382f285df0b1c1774565868a1592178c2c705e125d62df89749507071c54146458686191256bc28d0cd20ae256ac53f085e11a2569c0411531094e12980588d4f181c32b427d8d4e09f2568c03b02d92b3e24f84a512191b7e37886de8dab1e5c36a41bf810206fa566c43d02412b2e02388628ed712442f041fb8f2e1daa0f4c1fb03d201aa382c185049d0dc604c837101210c1618285490e0a1e143a94ac98f2a1dd2563c5b30ca52b16198833303512a4e549865302922b0e2d9822a958300bc01680b0957f155c2c94a8590962a1255ec9350c212aee146823095730c9c1988592956f172c24585e088bb148422e4ab5823a16ea559c3f907ee25e2558c13902e52abe33485530b1d2ab629c856e9557105417b8380955314843abc12b08b91b8e2f486148d4f1b8c02c42538eae1a9a126c2530b660932553c2e906052a962e685cf10612a8e428885d07e2213a550c5510a2a164a54fc17d04891e261a2834108f91a6634c878893a308b4115809d13a12a7604d80b09537122c25188b295330a2c144806a952f08e411f87e2952b) (ReplayFast.packedGroup 6 0x53425d8789171a11ec2d785b7088208bc1158b0f01e2073401d806a942b0bac2e983f116b6167c2d18ade930f19d44c349c591ae145c294889e92bf038c50a485b91ae148c289889e86db18141b64335866a290a109c0130022002418c8213161d17ae2f584f70c25210e1e783ef08311eb609c816c88c70d3420a404997ba2f444208b5910b201242e7895f10410126024884d155e2f7c428884d07aa0f3c1e5846310b62f444208b5910b21eb44218849138a215c33a8aa7157710c45954aaf96b2216424e83a7108d2a9e2e285e10eee2674223844909de0b3431685b106f527162e28b5910b21eb44218849092e17843bb899d09e21c1c3468433088e11242778501059a201c1bd825f13892a8e29f8468934f07f40f58a9900d6251e04e823080932f745e8884116b2216411c882112be012424e8485092e211c42a8857008e251a4afcb5910b2172c2e685c910aa213c42e814d0f5f027c55d404997a221045ee8b5910b208e4410884b0f5e17843ba81370f2a2abc024809f1352269c116820d108a00f44af895c80932d6442c8bd110822f7c42885e10eea04dc3ca877f0e662abc231885b009203e420c83eb1546197c2b6c5fb0ca501265ac885917a221045ee8bdf10a208e441085e10eea04dc3ca8aaf0efa1c4c42587af009215b40e881ff03e207ac42b880700d614042bb834d013a211c02380b08adb213c5ac885917a221045ee8bdf10a217843bf87330eee26743ba813708c6216c15982b904be197c33a88071546215c20a8501069a111c4f3844d068e211c2d18855059a011c1c084bd154d01264278b5910b22f444208bdd17be21442f08775026e1e543c087770efe1ccc557899d0d92118c42d81fd143e0acc32f867504be21745518857100e10542808347088e2a342cf8049167615b40cc4aaf97a221045ee8bdf10a22d6442c82391042212c3d7826715320a34083804110ba25744278aa313ba16841c180930161257604f80b088c72f7c4288bdd17a221045ac885907ae2f044ae81ff08c525765ac885917be21445e083d712ba118e42b84fd0c321e3439d896b08c62b4a4aecbdd17a221045ac885917be21445e083d7155e21542e585e10eee1dfc4a987330c2a179c2f4885d0cd208e44108ad7051a03e432983eb12b92b4e5ac85e110b12abe1eb8b5910b2212c3d784b7155e1e344b586f30472213c410809f029a24bc569823097832d6442c8bdd17a2210424e8485092e211c42a885703fe2d6442c8047125e2f02557c6190c2a13bc2f48aaf10b92f8652f89ba97bf0e8c4264bdd8fca2d6411f885897b70f3c1f7841497b324d44fa4bd78a02201a5eac55f051e19424a0c5c512812f4e0d881ad08d12f465ac823d10b12f3e2558bcd88722f2e2e18458979306ac0d1851503212f1e14682b7056a2b1c4fe4a8789562a1a4f7c5c713dd2f162a9864f01ea19425e1c23f0fc92f0611c882092cb25942364bbf83ea163a5dec5eb09f6184a5ddc0f905712ee6403850b10a52ede39e89f4976713345d946d38da611aa0e4c1c902a52ed6320898308312ece33085e48dfb111437e82fa975317b453f8ba90c29299e2f48a6697630f342f68614975f0f4c2818618975b099c07c82b2975703cc0534ba992a61c5a5d3c3f307da25e25d2c3d7149d2e8e0ec8a4e974314e459d49fb89fa27ea5cfc28d13fe16044d586550b6603cc4e14b9d8caa18142054ac781ca03a45634b9b8b7e131c2f24a4f949e18625ccc4bb14062d925cbc5bf097e17925cac48f0a8215d2279c4f30bd6184a5c9c5430a7a25e24b9c9730c292e463968614971f0d3424689ec971b12ec23e4b8b827211b25c4c4fd0932294a4ebc9d713e92e1e24682eb0a822d8a5c2c48d05d60bfa5c1c3d71703184439684148d5f1abc0134ad589062b5255ecabd0bc12b1e563822c96ff18c42c2863496fb2d5c1c34b7b869a10725bcc6f90b3e119a5bbcae516d32da422c45f38be217cc4bc4b7587022dce2d1846696e310fc2dd4b6f8be618f25b6c94d08cd2dae1c185a113b92da601082e496bb121c2178b5c96cf0bac2334b65897617925b1c7430ae92d862ff83df0c612d7e1f884148e871d0c2334b5d8e2e26742244b5b88ce1d2c3a3871d0f360e042d08b3a96b30ea44264b578e3a1d2a5aac6590ca12d4e380873096a3049c0978314969f10e423d4b4d86f6115c31a49c9898627225a5c0bf04ad2d260e481cb0ca1062e0e1818a8e0b083c382418b8236062a0f6c20103d9274e10489d28da71c443694b478116029a505ca99045608b40a88a0a95f713e457d4b4586c624e25a1c20b041a0b125a0c63d12de15ba59fca5f0c212cf64a4878f0c252cee2e983f10c792ce6309897192e215ba174c5d3026e1e541c082e90c792cde2f285ad04592cd623d84771667072c0a94b318a0a07645294985930a1052138c6650bc909be138826f0d252cbe2d1846a965b1544301864e96571c1c219868c965309cc31f4b27851a08b2592c337067a15ba591c433088d0db61b685ba964310f42304b1f8ea60fea58ec8db00260024008876e8f7b22fc3de4b178b861474316427b962e09ea58dc9cf0a4621ca58cc5250a5e27a258bc51d0a5227a646980130012004400a427b921a232c2918013001227a213cc27b04f21a8a58ac0fd083d2c4e32f86771211))) (q (ReplayFast.packedGroup 6 0x19a446f4585991a233c2c286130b0f1e3439d89e6860f234c13d830f141e308c3f881f509de0cfc1a28583060e16542408a1b0b0b179c2f48be511bd0c1e46987f10b0609ec29088cb060e08e4416814d119e12142f045838b96173c64343078eee254c469827b061e283c61184ef060e27d446f43078cd2320213dc7f111a609ec64888d7130e320418883070cea14dc33488df0b9219d446d85850b0e13bc1a0833f13ea1e344b58c97008e0c0c22b8582992f321411c8c87919e053441645838cd2237c2e4834102ea011c6428239119e160c416498791a60c4419f8307068a324c43381ff190e16544658537096e261c4674c9398ee32461d488be84f713bc4698311060e09ec46d85371922219c6498125025a1c8411e88d7173619e433088c711be27d43c38795046a20b451e8c95841a230c115826718d5324e18883070a6e130c64988d71736161c0b74c9391b63204648c4c3191a233c27781ff190e19ec33488d711be27d43c6896b0b960d0419f816f190a115c023830284f7234c64688cf061e0c444c3827a98f731ec4164c8f8e72111a646c4b70f11261e2778987099e133446b85cb13ce26743bb8c84930f261c46b866d8b7a19b43474987867e0d144c38c80991708d44164c89847e1fc2643c4c303fe177a642c76b1151320e4618397117d320611e886698ff08e44164c7d8472235a63dc23510cd31e645483a5117d31de11e88d698eb0d141a188df0cb2193a2b8c50117d6120c2b84c7398420a4c0354acf8ffa2b3c48e4c71952e08dc41d4c638936318c5774c6f835213bc2234c6d921e247427e892298d717a44ee4c6998d2126c25388b098d3243425088b498cf13f42264a43873e290a531c62f066218c201bc03714c531961ef83e50ec9202e143880a98c714fc2b84c618b662c6262fc2e10f7d0ca62ca83290b1d317649a89ba98b7144c3194c5992d617820dbc641036e18f262bc0590eb13156288845a834706040d14c53800e31461718022989f144c3b24c4d8a2618ba306cb0f062a0c4c3064c378a5a1182612c5c111d9308e2938515163930160c385150a9e13b2206c40d17c717141ef862c8d232c0c34848878016221a348c33b0d212f7e5f28be296ef16fc5bb4b9f8b162e7a4d1c4a713452e9e15e8c2495b70cec56d4b938ba6308a5c3c33d17252dce19d8ba6969b175c5c34b458b862d32559c33b156527de19d89f69457175c5b949eb8b8627aa4fdc00b17bd123e24789fa8d0f0af434342c185822d1250cca1914552a9e2588aa6972b07545ca4ac785362b1a3dcc2110f711e2e32f878a97df07cc61b4a058b8e281201fc4c9007d2f3e2648c04963319a45f74a41887229024e4c5c313912c4e28e8bce95eb170c57a4ae58b7e2b92507c51b1631262658989889117180c445489f8cea283a3d3c8d7113d1dee19787a6806700cc3bd42f380660bca178c03305e121665ac88589897046c0aa4c498302093a623c51b0c5d31161a6848d05f52d2e2178487088d03ae12b80eb1695310e24682eb16e704dc4a68b7307093106106876c987f05345a74c3d8a5606aa568c1fd15a130ee1408c39841208aa61bc12915a128662648a18986b0aa43164a0585ae132450249eb85c211844f5843b07be0f940044b4f89622d3a619c26715cd30c62dc8225072127b62808beb133e27b25bbc43908ee2b8418684e516ed0bbe01982ee852708240a4829304552fae2808bea94df097c5374c2f891a14fc50a4c2d8882051c23c4ad9890e2b622c1c14d08fa160c0b74c2b85ce0dea614c36f01460e42613c34f08392936243842f1499086e10d846a984b0b3c49c4c2387e227742d08380984308bc078822a97332e640a6838f80660e3c1774c1f8b1e1654194808306bd30764a784669837181c14a8650983310bc2ec813f02f611ac354c6a90e89305e1c285a58e3a1692271c53b02fa138a369c01b02d90b6e2ec86d3043d03ce0358a91138603cc16d47438e8615ba20dc3eb08351cb61eb80ff0e5930562f78c0e982700bc018822e8e5b107c3968618952b05bc54a82069823052414c822a96af175c2cf85a108d62d5c1c24c0f89fa2cf45f64c0d82de00640b94c0b83e600ec604c12902e91c261058708980f16d41bd4b2f965e0e1216dc5e50b4e194a01fc03f05b60c0a602c03f180704b40ba4c0184e62b9a5ffc8ed0cda23a25dbc4fd176e2fb25fec20b041a1d8a5fdcbfb0cf619c448f4bfb90e619b443b4bf987962ed25fbc8690ce223b25fac02d006205ca5f9c28105692fc62de86590bc92fbe14785570ca12fb627e8bea84f3175413c86a307ea19025f5c42f0906111a5f4c3cb01f2106256ac5d115a92f9e434867b11d129162de8a4497bf083454c8bdf00d52f961a283430c9d2f8e03589d5057203a43294bdf814208b25eec04702e92f46022817482ff1c1c0bf8692978310fc2a7847e96b7082c1634a038976053423a85ad140608bc019809f17812a560b7807d02e111d60a684bb073e2d6c23a822b046216dc0178bc108f511d625d8a95029a073423a847b148700cc5e0447596ca053425d8475155e290c2c18172952b053425d8b8d152a2f061d782ee96b70534595c20d013608ba56fc0ff15a717a41eb8972947b083451e4aaf8b6e10fc115864b0ac52a9e21c812d024a0b1c23d4a43805a) (q (ReplayFast.packedGroup 6 0x12ec3308a43171a11ec2af8aae996721f46024cb18752269a657c3a910d132961a6872c9947304c425822b045a054404e806a94e3328c53889250baa20ea538ca71072e23bc2ea882e94e329c42ea85d31061328e6518ca5195b2494655c5d319532cf447c4ca7807a0534118822f0f1606fc0584a1989622862652c39f14062752651cc9b194321d464fc23b0ffd32762fe85ff18092cf61cc88ea8bbf2cf42ef4c9b87520e7c649cc9311dd32661d48869192f08ec3f94c9587522382649c5d311c127564ea85d10ba623d2648c47f006611e2646c4b70aa611f2645c559087e11fa644c51b0f4d321e32f85fb1521321628b8460990332042e585cd11e9320647c85d7122d1e2e2db814d08f630345ad40bd86ce12c421c85c71422320441e87ab0cbe17ec3c58b990b761d94202878310c202f2640c14d051a31dc11549778bf6171432f83670f1610e45cc89770b761e9c12d84050f0602f632980ed017931fe301887c98fb12c421c8a1118ee16ea63dc3e5095131e663c890d093a22d263cc4a3092e22c263bc14d16b62d3a63ac14900d531ce602845e96b708345ad4b1b8c062c6a05ec08f017931be004801100261d42254c0110012004c3b8449f8952127c4584c41801204c2618c5cd154a2f1c47b4c0585c20b7418c8be58022004c1624bc78cd2154c4d54b9f8022004c004874e9733171c1f2852913792c6e2ac89aa8bbf166c2ef49778b8a17ec32f863112ee0f7c4e24b158b8a18c453183df0f4d276e10489da95e7004c3914ae38416310254cc8730a262c6a252c4a9094a22d2548cbc71355289647085db105d282e0178031046127564ea891a93ff024c4fdc13913d7099c11849d58bae23f24e8c8ef0cb223b24dac11502a5269e47385d711c126962a98478930f0f944e7495f8b6a0ddc230495b84221dc24acc12b0872256200bc01718e5237e00b89a491b7005c4af48d7802e27aa467c017134d084e00b82129197005c4fd40f3802e03ca463c017173d230e00b8a0a83db005c0f648bf802e2bca004c0170011004600b8010910f005c44348a9802e26d2009c0170025220600b888090cf005c54c41bf802e06fa425c017152120b600b89d49023005c4e841e9802e07a23f8c01713fd0a1600b82848f2f005c3cb406b802e01aa3c4c4390a4227ba390c8230bb621aa2efc4fd088d160e5538a248783006c17343a587be0f943d343a180fe02140b94391878216ea1a2c43f0c1230121a1c5fd0bfe1e9a1a0c49b088d0c7620c831d08390cfe049830f841208ba14fcb650b5a2e6213dc917099a245200bc01704f6235c14f85d10baa233c63b882c84f71fc400bc8bf1922235c13d8017074e22a410ec4a30bc1005e10e88db074a005c46b830f119e31dc25d8a4518f50c462de867104b618ba187c01711ae0e7c46183ad053e09ec4638c2f18f10a7e10e88db11be17ec63a4017802e3202034c2cd007f0bac6224017802e00fc46f828d18fd019e1a88b14807f005c13387750f2a0e9413d806900ce18e418788c3007e212c14f8ae3119e05341d0403f807e005a187c5df002e099c3ba8795118e2b9c425803f850231fa00bcc7f04f6087446d898711be0c3c467853f09161dd43ca894d002e04e4234846d0b3e2bf418788cf043a236c4c388df007e230c1f882eb118e0eac454403f86820d0c04f8c310459005e13d821d11b6261c46f83a5061e233c29f848b0e121ddc4ce8775068201a4188833f187608c41158191012616e41068721002e232c01f88a90722310c4614017843a236c1d2827b085e2fac40881f10252097c637801702d90c3e1d28341068a053411585b708fd087610e895b0f11087610e88df1922235c6498867074a0d0c1a285830b96173c467882d061e2f924adc77712a6177c463821d11be324446b8343068a29a442586a718fd1e2613d8c9111ae2adc2f088cf092e1e2446547f1874a160c2e585cd0b9e233c461882d0743027c4ad421d917e0874461836707420e44416421d9922235c2e485e904f608744678789143a232a3c4c3a509621e2441683a1992231f210ec27b1922235c55b821d115209ec29f85e90eea1e5459d83a1118d087613d853f1922235c24585c90bd20bac55b8775129a1e54621846d0df2024c09c821d04ce08c441643a5874a1fc23c4c3a50fe205343c44c8385d60e0263bc3a50fe2053425d87889847254c5344be5851a195a5d6c5050c25256e1a08343068a256a1c8c34106860e421d2cc910749286e1a880fd0839261e1a183450bf6195a469c5a115f9046e08d81528cf3024c1c3427b992209ea2efc3a3117d09ee46985df04f60cfc1a285910cf2322446b467991ae07fc64045df98ee235c13d88d3067e0d1443383a50fe212dc26781ff119e164c2e586690cfe19d446f88c7190a236c3bb858592a6299a1c8c09f07210e9611f88d6861f0d041a285af08fd0c1e1f889dd175a106213dcc9111ae08fc27788d3061e1fc413d8521141e308c0fa88cb060e235c26685df0cc219ec46f88670b0a27d43c3894d027208d4416814d119e320c2e888bf074a2934454458583ea13342ef866111be19ec43389f50f0e1e5433c88c719160d041a1816f181a048c3908c2919290c1e469827b061e283c61187f1060e148446584ef0b0a323446789e70e7608f43c6886713ea) (ReplayFast.packedGroup 6 0x277431e82670a7208ac2db8c9096d724ec1958b1b847e1f9a552c0fd184d0cae11e893a85db0ce417642e586560b92501c5c507be0f941b9839b0b760c64004801300220b2a172cb130a3a0b940108a4092e71804317493b8f5e053450187d9120a21d4492893b07320e9c47c82ef116e0fc44b9891d01fe2dec39581370f2a2bac42c8209061e08ac049826716d525ce0a684b708f616dc1178c21015a332249dca0311d51ebe64c8ca0860b06dc182863c8c8b12b45bb45d98b7a24ea2cdc39f16790dbe1b780a301221914614439b8bfa2dc21bfc441196903ce00c8021060501f607985dd00fa32042e5839911cd02f611e887080fb03cc03e80bd07362a9205ec07d073602f403e85d917320a343358397143e282c04e8cc4817b01f44b980f30b9a0e6c3fa407d81e6173c03e882f01e601f41cc8aa480fb01f42ec80bd029a1ebc628807c817b01f44b983990fe501f603e89730bb203cc2e6859911f61fd40a68b99051a0e5c3848a0b0456026c04e8cc512ee16dc2d98a190ea2041c568878b192230c4479801d090214e427e8a8d068e2ce203ec0f30b9e01f42ec8aa512e61f8c1ce882910662f1441c834d09461eac2fd860f0b3616641bf88230cbe2f5425c8b1b04ce0a4414388df10420aec12f8805017a20d428084470e6e1cfc36a8733048e0324061841e817b03cc2e789730fc6176455280bd105d2c6e50f8b1b0ca52f163d585fb0aa612dc32d8bc503da0ca46658c4f0b1d01f62ec85fb12e603cc2e68c530cbe0a345e38b4917aa282c12f84b9057225dc102807d12ba1fd2629cb9918a30e641bf8868943316b42db814d143231da5ccc0f30b9a08f4435499384be264a5a4c28d1416321a514c39910d125d61a382fa92e708fc079488b829a329c44545d981e617242e685d911f9222e5a78b5b045d17661cc88ee872f0534118437f847a03ce1cb80f30fb228a41bf8c81122e17442ec892510760a3404f822d046216cc1058653169205542048a1f00d50dfe51480f30fb20e5c445892312ea24941bf8107021612e441689050abe19541f583d701f216644b945df85721fc4204865486ff0dfc0798b3c86ff03cc4ba89251116248c51487d9072e166447c85db10760a3415c89770ffe2e6448e837f18da243c24d85de97332f1c3f885b3013a270a1bfc0f3072e1f6447c85db107628a44ba8925051a0ae44bb87ff1116248c47589910746171c45b82ef120a2a1c65b837f123925de0a688ce92eb03cc655488b81e6222c41d85db1951222e07983970fb225d451485fb17aa12e4445890f051a2f1c4d588bf0572247429c881d03a214042cd88eb13220e8c45b890509320d34223899f0ae5222e445897696371024035497781e620ec2ed88f9072e25d44758977152331c43ff488b81e60e5c4ba85fb14522f543ec828d16362f1c54888bf0572096c0dd8c510136053c4758b9905c209444454c5184620534102807d016128a60798a29167a320252fc14d119e05ca514c0f3072e25d432f89230cd228a46368a5e955f05646384a5f81e6243c48e859b0b32264445b849914be184a514c0f311d60e645144a538c0a101432b4a2981e623ac2e3839712ea197c4918669123a19ac48287d911f2176c41d828d132222dc1778cb7134e0dfc61f87fe934f041c08080ab00d60544118437f81e60d3425389a7103a0e5c2ed883b0fb2220442c84a7069a0a342e3843914a60acc1eb8a690f1a1e4437f8733082a0dfc51480350162026c0a7812f004606843e5414f95c61db40a7822a94a71f642cc81d11152294c04e89c309de02c4571801908c12896170812f0f95269e2cc8b3092eb03cc65644b9820e040403540f3872e334407983a9073e269a079c39f01e509c641782370fe503ce64d83a9097203cc51283ad051a09c44d58473187608c401780ab013a2a4415c88a904c909c62d98605194608ac02e847308161952079cc9b075225d451282710b52290c23d80310b4e2f542d683af075a0ea41468aaf01e6053c3298b3700ba041c04d80ad08160ae41858313115201dc62944b999360ea44ba85bd148a2d9425c83ad144a17ec5ea828d1356194c2398231045600bc04d80ad0156027410588bf057201ac205800700ee0c2c628831299a30e5c3328c9a999f027c4e94bbf896e2efa666c51f0a221e9a665c605080a193a538c12d024a1db24e5c5c30256272a1cbc39714e2330641d8cb1846a21d2390c52d0a321e9a1cbca7119621c841cb8868996329c46588397197b08d44174cb1875228923acc25d0c5d0fee1fd800180021d625aac5fb16a929c65388cb110ea32f459e8cc1198f24141d188ea998332040a687d9198e027404d80ad198a278440e899119822474664c1ed125d331e640814d0fb208bc11885b715c608344258c91007a329c5f78553097a207448e8cc1990222dc177834d169e243c24c8501198133160a68b8d00d616dc661c55f192127865f781f313c21db2660cc810b36111c39d87610ade15dc29c81d103b632440b6881d088204a43b64085810a163a65fc23b10e932f66588ca09117271444587a6997714ac2304cb7996e180c65cc605180932de21c87d905c20b7457185bb06d20dac3d38b0f029e322a65ac14f08f532c65388c99073e2abc6584b8d9826212c4084aaf955e0ebc14f4aaf829a)))) (q (q (ReplayFast.packedGroup 6 0x311c58a4ce5980a3392646c14d191933fe092816e989b17146268b14857f0afc15e887b188a2252530c50b169508ce0a4829904652446308859f068100ee01d8129004506fe0df85bd14c106fe49185bf122101ee0df807b02e50c0e254851312050a76073829c808b01141814ca7852a08aa4e0c9c10a522f3218cc3190022329a35cc13b0d7133f6118820b02a929d62598a748e431c8440e418b89d6062a67dcb050bd2236267cc17b13e52da65b4845a992b325431e4cf7893a1782120c24119ad33d611e8cd699e705143b64cf18bd22762677c5f50166091a676c5fd18a533ae2fe85ff0c66148c3de4ce984220b1a673c68f11d113ee28784fb0e15339628f845899c7182c2dd4ce18c16301266fc43508cd2d4e20e8b5305fd2f862858be098ab10ec62a4cdd899e07b44be4cd799ae01f431c82a10746038266dc4390956290422c837f19b300841624cd791d618e41508cd299ab1e540db4c4f8a46313a669c3ad19a301f40704449891210bc224873d0c2900ae015802908d5331628484449123027c47d42c3857a0b0c44884970891329e0048013161d272e25889ca993705342d785b3144e324263ec5c718f9005e104801689c713d4271421b8bae086a5d4c3cd1751304e6098c9a8bbf19a42ef44698ba211a25bcc5d116f12aee1618aba94bb175c52e4c878006329a445c4b11115005e60980169887175c62144e38bee138a4f6c48313d90cae006832a949b097464342ed80560bb24afc5d7149916ae2d5895e92b312ac4ac478989561e225dac1591769314e1f08c5298a3170c62843118c020c4200fc32f003d046e0e1811a939710e44e540a5805e02940354cb78a4a1d6265ac6c7012d2bce008800915e52c4615e82c3088925be582896f16212f4626781ed17a201aa656c0c1012132ae1de80c08df31be45648ab692cb124424a87fe8c7706b424882eb0c7625942f04ca38a161cf45a54c9f847a1db2509c1c31425161e4dd850b0b0d2b162908596838f2b141998ab9038e255264dcc2103da05b264cc2c3057a112c4484c958a721642172cb1705ca2c4a643c51b030e0692642c43b08b531ee297863497ff16c4305860917fd2de629f894d0f2a2de210dc2eb090e10bc3868c170e8a086a628c43b1909038662883a918f60384411823910e931ee62883a9046a038411e883a912f1264280834d112d1bb60ed8a3f0dda0a8a628cc51046a21a20d1c1e5034531de308873d0899118e1f8846298eb0b34277844c81db093c076825495b7106456d841e98e30f7c60244698a7e11a2076c0ed017d2546108895098a70f7c63d4c5181c220ba625c5b10bfe2ffe602837a803f007c1734bb58926245c24a88b6966711ec23b811516652e4e380877c88d325343ca84690b3e2bf2578c4cd15e1234e469838296fb17845648afc835b124417581ac845308a42f04b1b829a12c455389be95e307b40b941ad835a1782575c23d11f106b60d6877495bf30bc3914679887613b20d6c1370cf206b2558c0cd16f5297652682eb16f9296661788e093f7026c4c5498787be261a49dc879163621d243cc23d193d210e11e88ea8d5b0fc41c145858b0a1e62070c0e117aa1ab2362c6990c291ab60708a5910f10cae091816d03ca07cc03540e181c20ea447180e1075221a407083a90f5e0cac47380ff0d591ac661788e88d5b0ea41d7839f0bba2f1c1f888ab185e2b4c47488ed17fe16f434745f1829205b2136c5f50c7d0386070886d04d708f448242698d121b1404b41ad8f2a06b2114c7330efd0386070822907e2094e514886a8453038443a832b10e208a4049809f10d621a41d38c4b10c508a60708875065621c4514886b10d20e9c431849105d624ec2f08775035b04dc4a683810b42168c32089fb08d50386195823d11aa22743eb891711d626441cc88b7178e06b404982eb07e20e1c38c879b01c106b64758399178e0fc40d68adf124506b64758399178e0cac48b8991116e1f5c44e88d50f5e08540d6822910b106b607f83f105d617d41348aeb176a1e843cf879d07aa0f3c37786df0e3a1ccc38882a3048e0e1c1c08aa50166168c0d6422981fe0fc417587d711aa085410482290be21e843cf879d0dde1c743998711070e29fc1c08aa5083a0c742d1834704a60a8c1368af084a730bc48e82eb0fb21f5c44e88d5042a07440d680d300d60104129853904d5094e1758a1508de120455841ad804e1ab435886f104a615140d6846e8be308242f88267045917c607f8c2f123a0fc417586410c862e4c2cf85390e3e1c6c09b86ef0e221cac151841d03a20d1c135c26b0902121c2c8851d121d09ae52e846a81c303fc1f882eb070e1c7c09b872b10862a9420c831d01c209b413540e18c82190c2f8854712f20324070426b84d625e42f985451675312e24882eb0bc22a3c1c3493b892224ea17ec2eb05f91ed616487b486df08341b74c31941631d4118493b98b21e6a3d7c93b0f5d309e1d488e297ab0ea447747598c021d625e3cc9511f12dc6104824f04562dae0e18c4a95e31abc578493b847a2c6a19fc63f0c8617a41f888fa865724ec5b5814d065621e44368a29067e1dd42f08bc5074e21a219fc86b07e2053409b879516e216842fa8383067e21025e2c86305de12745a7886e9733030c1234b778eea17825b8c3f1029a) (q (ReplayFast.packedGroup 6 0x221e07f8a3e8eb704ac65d4301817a08fc3fd88e70086245403e87d1047220dc1d388b315360d342f0877f0e061d6c01a80410602219c16687bf10211d6e2e387d10d2e02c404e809b11be1b3c3a782e1025a008c1288c5106f62e7c2da83348d9f04944d74697897202ac4d444e184be035a26fc7d1013e24fc4d889a90972232c058803d0e9d0dbe15d82b703ee0a12178c505174509ee300825b0ce218c2021c0430ff6239c11f80db8752245a021c611008608e441b4043937a21c4021828d12360a0442a85f50fa2219c03682670ace01f446687cf05e2120413d85e10eea1b543ca82450366036c270863e85e326f443880430fa2219c020807d051a0a2468481ff02e6037611380b0808726f443885670fa2078c48d804301ba245c13d82e280871f444de887103fe0bc42218047099e05d44be86b509720acc0ce804306dd06760ce801d02690dbe3e884b900d60c7604e80b083c707fc3348ad7143e12e46308b8c81bb0bc4459849d137a21c410a81ff0ace01f446688950f9e17843ba87810eee1dfc36a81370f2a1b244ce89530e66239c1cc88f507e22a940f1885501ba17a448c867505ef096c5f940dd87e22a944ee8b3b036e09f407d80dd083a24ac18e8c49060a0bdc26f41e382b226f4438856700fa23343e78a690bea2be40d9891916761a5c02c867514de1d6c36788190a92078c26e817d03290bc64de887112160dbc3fd84c3192620dc0ff8c1f0fa20bc442a828113ca05d435a812d09721d3c44388e693cb00f4020874f013630c405b88e686df08fc63542f1937a21c448584c3192620dc0ff8c1f0fa20bc401e80410e9e219c106896c85e326f4438890b0986324c41b8c4d123207fc53489e505e21f442088243129619a448d87910e661e1c3ca8c1f0bde0f5c0a1817504ca04b4183874f06de23d24f2cc1f0fa2011c5e786b50e9e12e454e494b898607fc4a5804702861ad413284b90575252e26181ff13ca09942908aa9158a04ac192894b06bd324e11c8610989b3134635c715122d31363e88239047e20dc3fd81ff0986307460f874f180700f46014c1f828a33fa60ec67503fe026c4d484b9057224fc43349bd847a184659b89168bdb196c4de44c1898227ba1e6c5ed079a184205dc0bb173d25ee2fa897a97ff2a6c6864bf58bde17a442a828712352f9e15d82b70516237a5cec27719dd2dfe33286528dc717a43718cd50f0d2d764a9899d14412cde1d488e6945b26744a98a2c926b24d430c4b0f8b8e2ffa580c047097a05c251cc43914712bde24e8aed995e21d24c6c07d0bea07ea4b1c4b70f16292235bc3d719bd1a2e2e28af7189a17f41d2462b85760ad40838284876f2c0432385a312c50cfe2fa824713e602cc3454007867e2f941d480070e2a2392003c67b000e23bc138828d073e282c1d682e3118e2b5c08084b91632155c5ce42e3941619ec59b80ab013a1fc415c40078fe60ebc0038079846e20ba003c67b073e23843f988ab09422f9c2de8a450bb20eb447388e305d60fc403c8539000e227c12f81f9131a056e08382ba800f239c2a288e307e210bc45587f300fa1f0444288bd1026001c171825b109a17d40ad862d0bfe17f43de831b076e33e40bd813b0d6e1b6a1dbc93905820f3c05a870f076d056e175842f09421f0445e84ef0a26148c3cb87bd0276056c1d98ba715d90b8e6758b7e80f310bc03e8c1d160213bc2fa83111099001e221800711c622ac47382eb00fa1f0445e85390a8a263402d810704060aec15c8ab90c56188c171859307ce01fc03c83b30162008c049822301362c3c624810f174e2d724c6cbf5131a07bc14485930c560ad24c6c98d013a0a2c67e822c97eb0c9c1af4be791da0e7c470894f075a238a386c99d0a6e1c325f2c3a911d10cfe5f283a9067d253e2c28c6a8a6f0d8c1608ba719890cfe1508be711d20ebc0ff84cd075a22ac5fa839f13ca290c470833f065216542c7835f09de0e84020813902ea067c5cd88e50a6e1e5c50688e68f2f257c4a78b4a867f0eb4471839f0a721e5c649833e8f2f13340ff8bf514b62c642a984b90f2e0ae219fc8ed11de161419f4be58b7a19c41d48ce696032c0432349e5856a0aec25c81cd183d0b662fd85bd13c90b5616c82d517c9348641e82371001347e00381151921234e2e981370f2a234a53bc5b906c229dc1174b298bea2ca268ec52d0a32273a68dc651038a13b268cc5ef03f50e261c482ee9a2f154c60d46a587e602cc1c387190d4934561c582ee983b01f42178489183a2bba670c60919c1337e2828618831b0d642ca4121831a0482624c3f1070d0a0e2d385ad0506312206dc277048e036c32047798ef217824b9c25b12e514ee29d8cde980f01f42f047cb980e1f2a3abc4c70ead344e12581c50311344639c8bea836709d412281b30c7d343e18583170a65190e30086308be70c2c18b8536835f18f432181af0be534361eb86c4865705141954ac589862b12500c4b7140128862858a209987052c6614cb986f631fc65c85ba9773185430c85ef1771342e08a81190455342608484b901c111ae2e682eb092211aa62bc33d18ae152a507c25d0eb218c41ef8a0e96eb1c7c3a68b749a0f053452485b708f5321628c8c849a0b16cc32b4a3f87ae28fa681c4fd11c934060958c50991314bc6444b158b8a) (ReplayFast.packedGroup 6 0x9d42a383b6942704dc4a68b2e85630ac450984b895370adc0de80e5010201aa1b7c36f0c5604044544a8983fa2a32543c3a7005d2a161b385ba94eb12e45468285110527a61f283df13d1000e0018be686a3000c1a841df8006077a34bc0030d2d0dbe001836e83c7000c0f1494b8006252a52fc003183929260018d0885ab000c16a4a4180063362315c0030c5501ee001807a947f000c66e4a3980062f424acc00312b128660018af08f6b000c3da48cd8006233225cc0030971215600188548bbf000c2ef47df80061f7a3eac0030fa91f4600187d091bf000c46f460d8006183246dc00311b5233e00188ce942f000c5ef48c78006231a506c0031685282e0018b508abf000c2af41ed800607b245fc003117d218600188609153000c45442c580060b12165c00305950c4e0018312862b000c18a42c980060b22184c00306112206001888090cf000c433484b8006212a416c00310592046001881083d3000c0f449fd800627f23f8c0030fe128260018a16850b000c142406b800601aa501c2391239280611c883893d7171462549e59a0623a21fac3f501aa10623d5c67b0bc61eaa4eac2a10c72275407083a30f090116267835900891f6617584910a7e310c04989eb16f1137e2ab828f0ca9000e26f83a900061f624eac5c919ad11962328adc8087345c02148a5914a010a4e6ccc30085272e68f8042938328e402149bf9602010a4b1c963008526f65008042934b269402149b788ca2ba215fc465057d26c66838042935f323402149a79382010a4bbca75008525a6506804292b3336c021492f985a010a494cc9b0085246e5248042923330fc02149179396010a172c2e5008524562328bb492232f14021490b88ca2dc2480ca03008523d658d804291cf2ccc02146458c8a010a2ecc5d900850e6e1cd8042919b25dc02148c388ca3202459c9690085225650c80428f171e2c021488b977e010a438c959008521566648042906f11944ea4397872e010a40cc9cd0085053e0a780429017322c02147fb98fa010a3efc9a700850dfe1bf80428fb7321c02147d594be010a3e8c88b00851f3e64880428f9b11945b545838b06010a14fc29f00851e263c48042868b0d1402147c7969e010a3dccbc100851ece55380428f572b8402147a5979a010a3b9ca4100851d3e58980428d7b2d940214611937e010a2b2ca8700850ba617480428ac32cd4021455f9186010a2adcae50085124e23284928ab32a2402145559412010a0a8c1510085052e0a58042828f051c02145538aaa010a239c4730085153e2af80428a9b156402144d78a9e010a26ac55b008511062208042829b053402144d388ca134a256c4ad008512de25b8042896312c402144bb8976010a25ec4bd0085134623284d4895f12bc02144b5896a010a259c4650ee505562328154895711942b0415788ca055a23fc47f008511f623e804288f311e4021447b88f6010a23bc477008511d62a9804288e311c4021443f887e010a21cc43900850bce23282f2855b11942b2406388ca1342030c92f0085016e2558042806312cc021402f88ca135a016c5110b1900360ff84c30b2d002e33b8632800708e43d5800d0006002c23a806300c217d423a805b0f56137c018802f046200b41568ac0805b00bc0188231045e16cc2e2807d005a0e643e380b104ce0034001800b01f2042c15387710c620fc45fc4475801a002c001876308ea177464f44758fb20034001800b07521e12031c735051a282a02dc7db00b61ecc2a687ab006200bc1188267051a1f7c3e3802d005e02c400680030016042c4a7877080b71f6c03082a10bde1eac031805b006200b40068003005e002c11e8cd70fb21cd411785ad04761e9423a8bb300861f5460787cd098e05cc0b8812b040d1536006800300160c3e1cc878480c31eac031806100b62a140178031061d137e006800300161e121e6c0130321036e0b182308087010c06d890086a3096c31582b703fa0a1206dc3a311cd02ee2f78bac8087239c02188370472036a021c0bb0796010c48a807d119a22543e88b37122e08f443883511232239c1d388b315360d342f087770efe1df44a987330e2626dc20f83cd10aa03e4440881887a7040418e435186a222cc1d388e686a32cdc48b823f0ff608f44388043122a02ec1e5807d069a128c2f0877f0e6610541f5830112360fc426f88f4860317ec146865f0ca5077e12f86011102153425c41af86a2077c2bb41858f221cfc48840ed84be311a05ec4fd0e5902ee30888e700fa010c48a80bb1252242c05e89190b8a0e6447a85e10efa1c4c3bf87330eea1e5446688950f9e0e9c459834d047a21c411c8837025e246c2fd865f01da2ab44d5412f869a2f6c23183f107aa107455280fb170e06bc2ba40ed89de140431a825f103102f6021891509fa0f5c30c878d12d608fc37987fb047a08e447a887109be20da05dc043122a01f44738301123202ec42a85ef074e2ffa05dc301123202f447385c70086245403e87d1161e03b41bd82e105ae0b741cc87b917fe0f4c2f48bf51032246c12c880b0d7a1c140c380ba81db171c2da85b906d20dac1b383d3103209640768185030e1d3c5cf8c05025e30da1e9c8f507ae010c48a8cdf0f1a25ac1d38a9b0de50f3628285770ade074c1e684f313ea18641e986f1163d))) (q (q (ReplayFast.packedGroup 6 0xac2088c07d01121dc401381f10b32044448185e10eee254c2f58909051a27642f788510563096410489db110218ac28782b08bd7240c6788088822326fc45787710b32009c0f8807d011223143e481e3121217a42f087750eee1b544a6895311c618542f58445085e0e64478846b0e1a032408882490d2e220442842b18562329a3b8c8db10651ace217848d0a762b642338707036a32d22ccc481090a127450e88ae85fb22bc24882fd11e1143e04d89da89f701045c6445d899e2f721fcc1f50b8e050c2618c55008211740b7877b1462069a1fbc5990b3e323a16ac4c9145d06f60de89b481c3041c2af406f96ba1dda013c817011201f446d8833184e2414436890901c21dc401388ff05aa161c1cb893f10cd009e40b8c27120a236c43689bf088620cc484807d01c21dc45688909140a22bc419808900fa231444687c911e206b41fb807d092217843bb8953177a27d428787070dea13ec359877f0e060fe43ba802705d628ac2a3806f15651dc6044807d118a22343e480930136027404f88f1135e161c47f8771115e124417581ad0bc20fdc3ba87770efe28ac4a987030a8a151c4fa850f0e0e2acc37a806f85a201ba3b8c77109920b523b8c2d511be307c5e78770935f027c4d782d514cb12f450ec0470fa926be044807d115e0bbc4b188ff12320b524b1cc5d19ed21b6613890511b620cc4b18a650136027416a8a7310da23fc48c8add11e921b60448a73135e240c0a6807d047a21b461d88510bde28724d7c9af10aa2b7602382ee94cb258c46d8833184e29944824ad18fa20b52539c09f14cb08fc3fb8397047a0a344364a4d847a21b24b1c963137f0e9c4714963984e241446d88330112205c03e88af092226fc4818505140a23c42f087750eee25344a98613126e167c428896308d528161cc88e2937f08fc11e87f703c621b24bbc8a50b5225da4c4c48d05d62d5a4b1c13912ab082465345718a7215c2483c14d03fe2994433896291b708e439ccc271209160e58c806a86eb016c21c89a485ef10e42dd426b95ba04ce08087f081af12dc23e4089920e01f4613890511c61714135886d0112205c06b85ff07be0da411c823f10661fdc17b88ff0266125c280837b059a0dd42264133902e0f7c2ff85c50f9222344628903161607fc0f1862d0266242427788510952279c39b86d50d2e0ae4133886700da0cfa254c1ff088b12dc572896286eb01f439c42f790da0bdc4818b0b162d0bde3fd8399074e22bc24885c50ace0dec1708a0d060621b44848989135630444db862c8267180412d82f7050204cc15b81eb11b5035e044826b120e238c613890501ae0b5611f87f68307074415c40db8bfa10fc26b84ec81af21b4482807d01ae036c2548c0505aa0b7c197832511fe2934457849d059a28340c187391359060e466855f020e2a3206dc0d710da171448285fd01b610fc11c8833119a05341ba8183073608345068a410da50c060a687fb06d6160a06dc0d7102e241406d83011065036e166837901b50c0e47888af0fb22dda06dc3990bfa0c3443685c500fa0c0c06d84ef0a2e111447f40db891623c42fe85c500fa18b44c485e10eea1ddc3ec899d115e2fac06d43018472241206bc81710da241406b830081b7281447f40d781ae036c5264901896e19d40ff851309ae163a06dc6971202189c46f809d01b602c2480c3a7115e01f43e4888d118a099c146828110ce2424428806d127e088c4808491067e316436c433f99f20cfa313c2b30c4e0ae21c4c86710210c06482886d01ae171403e8389060608e441983a70b8a0dec1b3856706ba22bc1b585b90d2e255425188f1007a02c404e88df08160c0448485e10eea1f642af814d0fd60074568495580a61dc454488670e110c0e58583030c590e26482886d102e035c2e2807d061a06ac4df85b50b720dac1b38955061200f41d388af0712293448184a311e21a5c058809d08160c0448485e10eea1f642af814d00be158c23f495592060c3403e895511fe125c11c8833028a1c2414682890ac634443e74a6d828a1c24467828910ce25f425c807300fe2a324dfc5c506f525562948125164106ae33a8a7281af17142d885fd18a60dea044c26b10da241c47185c5184e097c57487f70112314c06b85b30b6217fc30084a90a5e0dec0f8832f035206ac4aa8123148201940e282b3015632b206bc86d15d21fdc0448c5304be171431a80d70a5e12a41b489bf02520e9c61549bf920a2ba43fb807d137e293611c8832937f171412f86350a5e13bc06b81f115e2240c482825111fe0b34222814d137e05b401e82e6888b125c21787390889256e2208183841616ea044c86d15d21fdc0f8825f061a17f428d8183030e29340d481290246256c3b8805104aa022449f41838a3617f42e2825f0c6a0c5c5788ae90fee07c448282391066060c441886705160104060832b06f23404536817502da05341d3806294db04a43b8820d13f5060e0f884b9020e060c0d281a9025229b2578c25f0b8a19d4292889f19da18ba574c23f120909ae613826a95cb07fc433804102e62b86113893e95bb2ab415a828909712b1612d862a9583219c15c41e3851a078a556c2b70576080c4334aa98556251c46f47d9929a14fc24582eb17161f624adc20f12b52a9e0a689be953b027403543b78bea) (ReplayFast.packedGroup 6 0x1b0e03288928d4b08f44344685847a19f601788688c3708e4417402f8b8617f42ff8c050c3616c401786c30025186e2ff85fd0b621b0c004402f8bfe16c42fe8c050b861b0c52a861b0bfe17f400889d5005e1d8a30fc9cf0022004c00489d48c3717f42ff8c050b6216bc2e1861b0d0a2f2a30dc5fd0bfe30142d885af0b86187c26385fd0bfe2954096812502d219f41f283a50022186c4ea89868c3700bc26184b10bfa17fc6028a550b62170c1bd85fd0bce186c31189e9056a099c37c467d8bfa27aa017c5fd0bfe301433e802f0bfa17fc60285b10b861a9439486c387ca0dea352c5fd0bfe30142d885c3047e0e941bd461f86f6187c230402f898e00bc25646858c3e0dea262c02f0ce6295425f84c50d030e7c474867f915623846178374805f0ea42fe85ff180a19f433f80570d0200bc345868384d608e463246818bfa17fc60285b10b86188c1bd467f8bfa17fc6028a870cfb17fc2fe85af0b862f2c22f85290a5619de0098c40805f17fc2fe802f0a5214743de83a9150d00be31986710cea00bc1d3867391d60f1e11f87f284d709ac5564391877e0e421e2c3c5078e16ea337c54103a615d2335c35b105912be257843913dd10062008b2c8ccf0f8c319466380d61fc42a985948c77174431d41ad8ba206b232ec5d10fb1191607d86a4876f175c1db418589fa0612134c6650f5506ce2fa81b2805300a41344615861633922f5c5d716e9174e2eb8c828b0b174c6244569820e2a222acc5d51651137e2ea897a895319a426f446f80be292202bc67500ad10462088680876310441d843e988220fa21f3c41107cd10ae208868288531044342435f88220d7a1aec41106b9102e208840a804f10ac01341098212009a086c10d004d040e0818026820b041401343dd87ba009a1edc3db004d042e085802687270e4c01343ab8756009a212c425004d109e214802686ab0d54013435b86b6009a211c427004d108621180268807100c01343ff87fe009a1fec3fd004d1006200802686a70d4c01343e387c6009a1fcc667004d0f86210802687a319fc01343a38746009a1d6c3e1004d0dd61d6802686df19cc013433b8cba009a19cc67d004d0cde3358026853b198c01340cd8cee009a02bc65b0ce63342005c0cd11aa17ac06688d500160fe202ac25b0cea07fc315400b80aa002c45384bd143a033430a88d4801722f400584ef019a235414e84a300fa11ba005c33910ca033446a829d0946015c013836f0fde015403e846f0016232425885c7066e2064407850511b219dc64e89408017140427e880f11b2097c1f0800a8673033411e88d4866f171c09589c0853b0dbc3f788d1019a235402a8239047a20ac254886480af0dbc3f780cd11aa015403e841100ae18e4668829d11a207fc11c844510550a7619d8337094615a42f084ef0eea1dfc3ca873319f62c1420a85e70bea0f2c424825b0c8a18d202bc0cd11aa0ce419b807d00ae0b3414e88d109460dd42f0429d91ba033446a836f0fde01541e8849d053a23221e8c057059a0ce419b83d106eb2e4c17d429d887226f41fc405791ba0dbc3f782f5019a235402a807d117a015c46484b10872171c508855908be206409284ef0dce15a4468856508ea0dd450389bd0a3e0bbc0af801114a6332c1b6866910c2022c14e80b08ad3128c237c7791649015e06688d5093a0f443bf873300ad0f460668c0711a90dbe066823f11a90cf63308a4312ed07862de8bf1148a17943378cd080ab015446a80cd875222f202bc33b066e10540668b0c80ab08fc3f7823d10ca015446e82391056078c468848b06de168c03e805711820e6445e405786760ce43798a8f070101561b7859f00fa0154582879b12d608f44328057156e234202bc67f004e19d446c8585160901561b7842f119210dc2cf807d047e08e411e87ef105621941e888d919f61e643ce89530e22015446884c303fe300c60f86e70136184c4d484ef0972165c15c828110ce0d6c4a5405580ae015419d833d06720cdc2458b4112de11b4282809703c21b0c36643d1847a219411c882b047e1fbc1b7842f119210dc2cf842d10fe015c3dd833d067201f41e888d109162c143ce871104d211b21e8c9c90986297c28e812514822f2a1b7c33b067a01f41e888c9090a0dbc3a3879b0ad2234411f8239047a1fbc415886503fe078c46e8cfb0c7a19d4562846e8c8b171445e4615847a21922f5c23f0fdd0f461e888d10ad301f4245836f129a1dd455b446f8bea21221fcc23910550f4619e833900fa08fc3f784c3047208f4415886503fe078c60f88dd18061b9c52f8cfb0f3a1c441b7846f092204e453c88a686df0ce419e8466860709641b742fd94861912158c665051a0ae2013cc27004e2ba43fb411183e607940354089813626a449f88ca804f1ce43b880270112183c2ee8a4d03e2044447f812b0b320ac417e816d02de010426188670d020ae217ec2b112121dc40138a4d03e2044447f812b0b32220403e814d11c60e9c1cc88af09220c0c481852107f10ac63b88a4d004e07c408888ff025601f404488c5111a078c48182b110a217bc47183a70b8e22bc25185e10d8a1dd43bb877f07b20f444a689530e06184c27984ef0e0e270437a839905a223c417e82eb006a0bec0b685691715166625c8149146a26a2158c28d03e2)) (q (ReplayFast.packedGroup 6 0x17c3ea84bb0902109c46684450a4e29945208749003a04a43f5834706aa14e42b1830d06ba0e8c47488eb0bc21dd43be87950e2615bc212891304da214a212c07d11de140431f85f5100d0d563ea84bb084e2334222814d14ca24a43e7842d0b5210fc1aa853306ba0e8c21184250c5a01f43ea84bb0902109c37388e511da13f4223873b133a1e343bb8cf10bc224921aac5b50b520c9c1aa837b07611d2618a82cb0ac61f3a0cec4d5020e257426a81070f5608341058a4109aa041c3ea84bb084e23342228a65143e0acc0ce8a8d08460ec41ae83270f7d13563ea84bb0902109c46684450a4e0534532855f10ce16dc106820b072e290404e809f00d61f3c4e684d50f921a5c37387490f9610446634749856601f452085e10eee254c3a4812904ca1f2e06686270f7e0ec23a4c74906260c2409a873519e2097c58e46e7919a111453286e712391f2646687bb8d2e0ae23bdc16d0b32010456046e7916a1b9c03e85e10eea1e5429388570ef623dc3dd891b04ce0a344908ae7074623a23ddc8b50dce01f42f087770ef60bbc48c890d119a05344a9899d041a082c00a803d02da2904094881b1442247c47487bf0d2e189c3d5c22301611dee1cc88e88dcf31e424880a59232109c37387d1112a246c1778041039a0292190c5c7025a0b843e5431f86420c7c17d41038212040c0354301860205141758a7685930dac164477983260982207cc750c590a161ad828486a70c2c1a9802701ea103a38ac663004d1bd60f784b7029605ba20cc1ff056507ae0f584b885ab04b416a407180e2106231ec43908b518de3be87130efe1ccc3ca812e8be700bc58b4229894608a423145df82fa05e4383407180e210522ecc3d102160ae2298c057196d149e0a68c3a84f716f413d4515893a1b1225fc4c913650c060a687fb0dce12c4180889518420dac0e081ed02221ecc54a41a187a206821c4c4bf0711132e2e283ad0c5912fe105820d0e6911be29f894d14562de44ff846c884f1f4404d88f487c71164192858c87bb0f741f187bc835b0fc40d643e7816a1dc2197c533062e0f9a0e2c2ef08ed039e07381c483d30c2c18b8530821b07a42c94105820a043403542e3959218f209ec32f162d02be1f38c5a8063017c1af400786ea19ec00388a50b521764476813d11de17a40188a670f0e1e541cf8a4311c22e8423b4007815e1fcc03c80af0ace001c13382e30fe207bc04e822d0462082c0aa42e38e2a239433d839f11c20ebc4558567000e099c03e813d11de0ae407c810b08de12e41f88ad311da16f4055822d046216cc09c81cb0f2e13bc2c9862d15720d7a057c567000e099c1d7867b03fe133450f86ab05720dd403580af0c6e0ca41af859483430d6c2138ac0827b06843f9813d0ace001c13382e300f1068633d856703fe296c58c8a17000e099c50f413d897e239426687f30a2a204c26588ab006219ec2b381a10972001c13382b90b02231c2ef8b55105e2384476813d0a161e5a0d0c5270341145626687f3034207e428a852780ca12a458c8605073e102a28ac4b9056201e20d0c1a10b4e19a429385e483432c643bc81a107fa145440985270ef5068658c87790cd22dfc32786f5105a15ec2f9810d03411de62b3877916fe099c00347798cd2100c3f8806b021a0d6c3bc85928ef72c640c986690be61bd420187f100d604341ad85950ef3193415c46f58cd22dfc596864f105a1ef42bd810d0662009a2f9c6f50cd22e5c2f946f5948a149e26687f3046e20bc463810b15ad06860fc83d10ace0ae415d82670342149c00388ea8a4f08fc11c87f3105e15a443345158a4e14543de41c5838a01aa359c5970c961642304c7550a91144611d8868868b10e426b8c55140e144430484ed068a0cd408b8a408cc70f4408681050cc51a162e38c5518e500b626b802c80e701cc0b6467d8dea1872262c68d0ab500be52a802f065e177466b84c50d0a21a2262c32f0bba295466b802f10d219f426284ac8cfb00bc19785dd14aa335c5238868898f33d4434432f865e131c33e400b80161aca19fc00b067d04be005812e8a6f002c29b4771801624e239cc00b157509f6005827c8e1b002c498417f801605fa385c00b174d09e600582788583002c160426f801609ba383c00b12f11bc600586f08d47002c38546a180161a8a02cc00b00b11a4e00586a08c3b002c383455b80161a4a263ccf514a90cbe01788eb047e00bc19787f2866b00140078130865f156c197802f11d6187419a84c70b5e130c0ff899717950cd6017861b066a04b40928309005e23a452a85fb0bfa179c2d9896d04ce0a242b186f90dcf0534459455b805e17fc2fe87bc865f1ce43738335025a049418484c70ab600bc52a85af0ee22f2c197832504721c323b8c4b10992130c0b0861b115623a451e8a588e7300bc3f9466789461fb22adc0cd0ccd131e01785ff0bfa14a43de4335898e1ce452a833519ae00bc2ff85fd0b5e170c30787bd17ee25fa263c739098e295419a8cd7005e16bc2e1862108b6156c26288688e730cd4373c02f11d5053e116809b029d131e19a802f098e23ac342c6711735131e52a833519ae17fc2fe85af0b8621d44e784c714650cd601785ff0bfa1ef4342802f0b5e170c294833508c20c9411f861b0dce1fca386c82f0dcf15a4366c5b30711) (ReplayFast.packedGroup 6 0x1cdc4d689e7059e13e4158877101260e2204bc42f05d61b544a6895f08ce06d404b86c70dc21d542a585f702fa091412480d904fd104615285dd000606743a888fd024a078c031435585fe0d4c0ce83990666120415285cb0bba000c1aa87c511121d440878123024a205403188f30b0e23ec02a884f0bea0e8c2f087750eee1dfc36a8795133a1ccc0d98b9d135a279c16784f90d221a34552855a86ab0e8c15281ad03390bfe19982b107460a942ee819d0126000c096806303c6159c094839906aa23f4489881f08221a5c17f44118b962c1c67b89270eee267453042ff833a078c001812d122610bc1758129103e228c2b382a5003a05a424085cb02b20ae41338867050201b43f5885d068e0e241e982ff0bee05f427c82451696252436d42ff85d61874378869f0ea6009417f86fb142628ac0da854a87a70b3c28686fc871317e41b18c1686ab067415285dd000604b40318129073205a424085cb035a17843e288f3102a1dd43bb85870f2a267444889ad13ce015433a82cf09f2213c2fa86910d2e29443204333800622ac1a983550e4604b4199435580060494199435381360ac2199c19d054a177403181e311760e64456800302c212042e58c3b108e2cac15883330e461c24133832107450cce00181611876211c0ce82a50bba018c0f188bb11620e64456887b0f6e05a4094880d0b0e22e433a83330456099c433806d067e0e8c36b879915cd0cce11187ba854b0a9419983af075222aa199c8eb054a0cb61d388b6856326a415842a5854a027c19642b1897202c2152c2f50006067410a8159065a024c04d809d11be1a5c05682a5113a23e446182eb14e2243c217848711d60e8c158876d021e25f40318ad7124a0fc42c28a5d0e361c44233854700510ac6152832d0136000c538890f11f2027446f82f5033a04a440e82b1124a078c48e80630a02303409c879685630a940018129103a0674196809311f2026c538890f11d60e8c17587d7113a1a5c04e88df185e161448e871f0e2e1b7c4ce8a61124619d402a82b910b2099c433806d067d0a96196809d0d2e02b4199819d11be0ac41ba83a9054a2f1a199c8df0cf6286411382b8865b26a425c80b10557000c0af804110ce08c2152c6b111dd000e15582a5000602c20b1c05306660d4a06ec5e10b3e259a001c00305560374020816315810c862f08ac915cd0a96001814901ba0c82001c0dd0556000c3bd88df054a251a190c09d044e287c035430f95be1cd2155c1eb0b3109b617584910b96284c5bb416582ca22e433a80cd116a0fc455b88d30ee9059641b81650bc206b43ba83d1071105960d680cc81bb03744c8816510ce0aac0208ae102d9059618780dd0d2e09b40ce8a3b02ca04e40a48145065a024c04d809d015a237c0ba82b30bc622dc1d88355124619d4312832100c50d5646f81750902178c46188f905d6284c3c38b570c1e0d543a5871d0b0a2494309866909de0c84636435591be05d42f188f912be243c261896106410c3e06e82af86ea331a0b2caa9046202b40b640dd8d2e037446f8aa9013a058c05840dd82ca1a5c1598867008203740b64165833a172c13682af055228ec0b28047074e0eac5ee845d099205b42408139061e197c2f08777066f254c47488e511da13f41eb8618861f172c2f0877511de253418788f715aa23ca187c3f108d223a20b2c26d055228ec157819d0b96177434b8165066e026c04e80ad02da05d409c8149028a12041aa806300d62b5c33a8589151a0c3c2f0804f0eea1ddc09b894d12a60f4c208843f116222ec4dd880c887f257c0d689128823299c47e433785520cb6136822c861f1d4439181ad0e69059615482af04da05940ba8041102105961548697061e08c40b280b0861f0cb4261826d055228ec15785dd0d2e0674049809b013a02b40b686cf0272052419088ab11d20ec4470833713120c3c47743218746171c190837908c2109431385af087610442558656884b0ee420543218b8e0c843da43d38126172c44888b905d611ac2d18384865b130c240826d055228ec157819d0b961774277862508a6113c1e98093013a02b40b68139029217844db877712a610941d18411087e16c42f386030c0a0cb43098b1c887f16ec32b83690815109647688ab11d223844c4861287a728ec2ee8b270462104409c83a311de23b445588e911c217a4187c63b0df109b6136830f02da166411280b08713247c49388b90cba23ea1aac5d90756018a187c26d07a6237a136c26d02c6233a136c20d041600f40208867008e1c8c0ce85ad0b3209b452b8ad70bb22b8c1c481ad061d09b602088670b320ae4106820b007a01f41048845008e1c8c0ce8015091a09b439a83370cbe0ac43b78ae3067317bc686426d841a011c105803d0e460674136830f861e1d42136c53f091a01f450a82eb06722b8c2f0846f0ee906760a688cd033a05b40208867015a0e5a0cec8cd033a01040b5878b0abd067626a810700be1f5425d8481084e2334222814d033a246c5138267051a09b40918441139614e42b184e509d20d542128527087e0994001443f8faa12ec466844508220e8a212c91b0b8a0e6c1b98c350c690d5646684450a4e23a403e88e511de23ac2f087750f2a18fc1fb85f517ad09b60a6819d144e246c146807d045e026c13384d5020e))))) (q (q (q (ReplayFast.packedGroup 6 0x21d4663803304ce08841118081016222dc03b84bd00f500ce571803d054a21d4019839700ee02c2019c2a510ea14040ed8cd7124a02a41be822511d60e9c3df88b705de0f2c0198499069a202c52783a51245022600c881d0ffe0a9443a802319ae24945c6805d0082022404d822d04ce037c4878261012e076c66b892501fe0a8c37589530d6e23ac491836b131617ec6558b4481bf003c0028443026902263ff82a510ea006440e802314e2243c0198cc71236099c152887500ea02060ed88970ed21bbc07f82a280ef04240b18074806700cc03ac991116d00ce0b18cc6804700643ff80230065013e57182a510ea335c492850f19e6329a019cae311d6013c595876d074e0a9443a8cd7124a30444aa80a906fa2e340208171006601dc2b388b700c601d41d140778882202c090407581520df45c6804112aa05b4213843d159a171c46182eb0376180c63f84e70602118438d82cd0e023112027c8eb054a21d466b892515c62e34020805d103a05140a6876d0136143c1d3836b045a262c05888b704c2099c06083bd074603e404086ed0c0a058c0ba83d7121e248c0df8cb9089e18d2011c56700321ffc152887519ae249401e898f00462e3442581cf041223ac0278149044a081c03583a3016205d40718ac704c210a407480630f06271446b404f807a05c41188063013a06741d140238ffe02a41be8019131e0bbc45b803d103a013c0a689190c2205b4487848100ee140401e82a510ea23ac01183a3059a268444b404f8ffe00644c788b7103a331c1a682a510ea123405482eb06fa230c02e806d007a076c66b89250fae22744758163121e06740c7813900ea02c404980ff14261ba4395875d05461074496892b151619bc06f84f50e0d00663ff81e303221db44c78018807707d422e40198032243c475803d054a21d40d081430252022401d8cd7124a0b842e3818f009e2e3403585b7158e1d6c2144019916e0a9443a8cd7124a02a422188eb003208244ed8607194e0a545c68093027205346058a5d00c60fac329857f0d4d006622188b7007a04a4044803b03c60a9443a8cd7124a02a40d0807d003207440fa8a0903e624740cd81cf09060d3429c82eb085e2d8a00cc03d025202240b68019029a018c0d38b8d109601ac2d980e9158e15fc32b41a78106013c0118bc905be098c32d85251542069c20683cc83231ffc01d81e3054a21d466b892501520014106809b0a1e2cac1198b8d1386216409c814d008207cc0848075131e22dc475836b1316030418583170c0a06440f2890f05ce257c12887451846248a0f2c12b0b8e05d44c081a68077078c152887519ae249401d820d013624f45c641e3854a21d466b8925041613ec0f1403b93221db401e81e513c204e40a688b703ca02a4175837d1186302c240803d0162024c01d8a130df5079601e812901120c7403541e3801e082c0a289e11719073e0a680a906fa2e3442585b70462273454e41a1847a0aba01dc05d065607cc04d876d009e00ec04382cd12e90676054837d007a0b84096818f02da01dc0358b8d03821efc212819b909634145c64045808a008451c418f85c204b40114169816a02cc3834119808a28e41ac81ed023102a60b4859b015105a611e816882d703e45bd41698152000c514416782e205b41008c130b02162c42585b30ca105960c9813482c7225c4cf8bea82bb1adc47d411988ae1aca054c8e1000621ac1d48aea813f130c6014097821202c2044c1e50be1006601e8c08802b082c0a28c1f184207b2001c015000600640b58a6c8033000c00a8167055602a402088670566027c04d809302be03640358019008e067415285cb0ea20c54391849105d617843ba8a2b0a72073c0cd8c3b031d00560448119002a025c1a98784812f022400a86b509720a942ee8003033a04b4010801d0562027404f88df00d60bcc0b987eb044e287c21183b1008a025a00ac1190d6a12e41528003033a0e641a983a714820054096801d02520ac41d18093013a237c03581730fd604e41138347143e05740f1835d06160c34193840b0956292c32b415d82ba22b447e88f3102a12442178be113da23ec33a88f682bb09b440688b11176161c24281648233000c08a88cf12f903661458946802b0e8c1d38353033a0e6400183150ea203640ff81fd02ba119400a86cd155226ac18740d9874e05cc09c8353033a0e643a88723054a09b404982b0811302241d3819d00060a94044839d099e132404b816111c223a447283ab054a000c0ce8a7b0eea1ddc3ca899d13ce2fb428088ed1026077c091825f109a1e145a4809b11de30cc118409782520e9c47088e911ca204c5f5899d0eee29ea044c00302d20a942ee819d0666025c04480d9025a007403182b103c6027c47788e1035a042c2ec886703422a3206cc003054a05840b485dd033a1e1408c8123024a289c03188e103c623bc0d6810b0bb20f44433835b02c615a204bc333033a000c0b08169054a17741cc835305fe0d5404b83130e6a078c1468063002a08c461d812b013a211439280d90cbe2adc3b7877712a602ea06cc28d03c62a4c15c840b0215025e152819d07320d4c20884810bba000c0878123024a018c2b381e30fba228c40f891301b2025c42e40d98006058461d4097833a10bc15282eb0b960a8410a8159012e) (q (ReplayFast.packedGroup 6 0xebc1ba8661082213341cf866d11da2e6c470833d1156239434785ad0bba2e34021895710b204e44af8c230e89010e30383af115619841cf8043052a08244ed8ca711c2194c049813907d62972211c49516cd1076217848900560bac4af84670276137416044118fe6001c11d8cae83f307e40b940078752001a200c7a90f62000c3d142c785aa1ff20fac8630ce222e2076c5fd01d901de1638076836b07d403b4193832606d2019c03300ed0ffe0c98d0e80f7064c03d40238326008a01dc03b00ed00a60148076838f071c03b410d821a01da1fccc7b00ed0fce512807687df14c403b43e383261b0a181c30300ed0446088807687a729d403b43cd832619da19ac193066903b6076807683bf077c03b43bd8f1201da1dac88b00ed06ee0dd80768763064c68943a18eae01da1cecb1500ed068e0d18076872f322403b4389941e01da1c3cc8500ed062e0c9818a870b245c03b438190e201da1acc70500ed0d565f7807686a729bc03b4351941601da199c88300ed0cc64548076865f227c03b432b914201da18ec82700ed0c5644080768623064c4cd41e783ce01da029c19300a5061e0c38076861f064c29a43018a3601da17fc51900ed07c60f880768263064c0984205832608120c4c193031106a60d4807685f714b403b42f78a5e01da0d2c1a500ed09960c9826485e7149403b42e38a5601da0cfc19f00ed097612e8076825304a403b4123824601da0fbc1f700ed0b5617182d517ca280a172c1cd09550b8e5f2891d05bf08f443942d5800620e2168c26f0c8a156a163c02f132506060c080768227044c56240a9904602a43f342b18b9214fc245825e84f70d34280829316821d743b487670a7a150c36a86c90e662e740eb827a85570d241e942a58b4a0e02151c2c9041a16ea149c50111350a2e27080768507122c1f885f516f909ee1a6826d97b61c1a037c06f0bc1098e02d851f07c502261b3836b05920bbc3d98088817b0d3405e42618a4201da0d8c577036215ba12fc2e30bc1096616882fa83cb17f427284eb0c5e16b4127413d8e9e170c09e8c7103c9092e00388e8846717a42858616804f0f443318597004e0ffc3f84127824e01da112c8ab094e23a2111c01300120044163420f88820b2a103c42f15fe2bf2095c12b00ed08062ca832903f70d7c1d0805f00fe07e64be815683eb0da468e85aa83e710d427140dd8b9603720f6c27313e507ae21b813b1545079601782e483c722fc03b41db972210520e7c4fd151507160fc807683570f940d541c384b201da0dfc75900ed06ee12c8282836b2a0c0c481c308f1069e12f807683430af433e82d0833b04dc1b181fb076a174a0cdc0a907321fd20c8c3ef16dd063e2fa824719f20f9a042c08506bd059e41480030fd905860ee89f88287125c2264135873e2962090c31b139d046600a883a822707ac1a840ef878603bc20541098ace2654267858e820b168c29b410381fa03ec38640f387f21002072c55109da092c32840e3887a083c2dd408380ae04f203bc083100a08e403b4081805e020206fca9b0569025e072806a8107020c04b40c189b2071204fc669095204140134097901208f403b4089887a12fa041c077047e000c3f040818b860bda03dc27b06220cc41974077903a0ea440940758a8a05f436586df13e501ce1e881050571011602b868a806704ac039802984be30f2011c2650569006601086d2802b1ffc011891d002a053425b8032802b01d43ff80190046331c48e802901520df41798015121e230c40e88590fae227417580450272257c3a5871d14fe257c3a2899d0e9a10bc5a5850d09f21a8c34a804f82f6044a022c2f50ffe00640118cc7123a00a4054837d05e60054487881d054a21d466b8925165601141058ae3007a059c52083b10f7e09841e5804f1246298439e8bb8808b1ffc152887519ae2494054837d05e600640118cc7123a00a400a890f1186207442c87d7171a08bc115806d0126099c47580450a16248c4a2804f8cb61a2a022c48705d61e5c5a587370daa04dc5158385070e06d42d083f3153e315a019c2a510ea335c4928957171a212c5718231181a02740f64015802a05240278045020600cc5718225007a02c2019c0150292040c26182a510ea335c4928b8d00660104100835b18061acc043851f00a5013e00a814909860a9443a8cd7124a013c5c6803300ba0462027c5b70b5a0b54571401589860054152887519ae24945958a710eda00f40b3404589860a9443a8cd7124a02a41be8045171a00cc02e80410402089c0ba8a710762262c2e380b10182020c1e284510d650116054837d0b6e2b8c50883b08067130c152887519ae24945c6822d0082080404d8a7102e900a648e881d054a21d466b892501520df410489db0526181c6538295009e2e34049809d0272053410082f3008a22dc014809f121d00a624382eb06fa230c66b892514ba2d5c50983eb0f0e194c32d89b91245008e00c881d0ffe0a9443a8cd7124a02a41be81db004600a4104850f194e013c5388139029a058448782f309062fac280873b0f2e1d8445b8a8101e500a60118019103a1ffc152887503b6335c49280a9042a227442c8089041a29c448785010066073c5f587410d9206540bc817b131e22dc014879680670834538890f15c600f41058a41054a) (ReplayFast.packedGroup 6 0x92e2e189a6848317141c440f5847a03d2110c60b12a106ae2e281aa808b001c02241c9800e1a2a079c5fd01e506f6017828a8107001c04140db8a26036a0b1c2d5159d04c60348bf6823b001c42d4115893e113a088c24b01fd042e0038be481ff01a443440f5847e08e405440f38a2e19e2046c0a7168e023205ec8b7000e22d2051c7d7000e1f4a018c89d000e2262013c5c507ca0fe2011c023074e009a011c3a70b8e008c2408159122a10e44d284750aca0284177836701461e9c6668685140e31fc079803105c22d6a051c36d14a6047411081c88143171c1868614803b069400e805080d3210c1ba8c970146001c4748cf501422e6c1cf89d111c20ebc455834d025616fc396888709de1cbc4e083a10dfe01a2051ccf50142028c4e8823b17361fca051c00711d214141d78ca511550286472823d11d6001c47480a3014203d40b180bc81eb08f41ba88ea814708f44758cf5067a028c32c83af046a20bc11d829f0fe5028e05088e5047a23ac00388e911da0dd405e8501112e126405140a1847a2394475800711d2028424c80bc814323ac05080bd875e22aa050c8eb11ca33d419e80bd0a72028447689d1086a17ec07a84ef0c5a0f2c1ba807d11d6001c474834d01fe08ec3f986bd073e10bc5e3841f05d62db439540f58a7201f4475800711d223941ba834d04761fcc35e839f085e1d0c1758bc6814302f429c88eb0c1e02841ba40bd91d60dd405e88eb000e23a467a833d11ca0d3408588ed086a17ec5aa864f07d603d407f823b0fe61af4088839f178e10945bd82eb05b218b43958b53033e253401a87ad12bd042e475800711d202f417a82a119ea0cf447285110fe632f460d829f182a216205ec8eb000e23a467a833d11ca274405e829c8147288c3af40a191ca23ac00388e9093223b44f2834d0ade0cdc3af4091921e0ea4472408583fe0f44085407b810a1632011c023047e01ec475400180021522011c3a7004608fc03d8027916e129c48e4023847e113c2e38241090205640038aed122a10e4011863d10320b8401384d7180a114450683c50122049c4fd82c48123056419a813112b204541c74027804e171c40c82dd05c218f421c847708f20bbc08a803106ce0b140988a0d01460714542859119c20d7c02e8cad01460d9c04840278b8e2064170863d08720f44013858f038a04c408a8478804f171c40c82e10c7a10e42a984d7180a0da41ed802706b601ac1c982ef11ce28344ac80a101230f140484031837a00c44da411b823613b2011c23f089e001c48a8481004615e421c802d872211da011c23f089e001c48a824115da00b4240802307230e64177437f8332065402685de8047001c666836904c210e430785c702b211dc23d857d06fe115c473840307220884011439186d216ec1dd837a86ff10e423b857b0a72001c666836909de0cf42f4860f0b8e117c1708451141a100c1bf85bb0722216430683bb185223e438a8b3b0f32254c49b4451800e2aba227cc69000e22dc250890e805b00b42e3823f0482120422784a7116e07d42f2444f923a2fec2f2402d847e0904240800715da24544918675013e1d3c28e813d05ba135c042802c884308e441e424184820cf2201c20919c50ff611c823f02cd027e00383a311d60e8c04f83dd84720eb611f83ab8fe6000c417436f82f605f43b8409f813e0dbc19e4097845608b40a8809686df0e8c26341f78a26036c08d87b88217042c15d4169848a091c0bc816883df07445dd410d8b5a16cc31640e58a4608e411f8c4f00061ca204fc007021a07bc04f840307fa1fc442d810b15ae08e4627409f81ca04341b7809f0cd615b2072c0e5075a0f720f7c4210bf607dc07283dd06de04340f785fb000e2c5c04f83ab08061fc403585930b2e11d43268a1f09a11086086835b105a17ec1b7856d0806160a0f7c1ef157d043600383a302190f8630d88ea81cb17ec1b7855101ca193a086c6a511d503961f0836f0aa2144c2108593080617ec3f8810d18b617b42d480e50ef1108620185130bf60dbc210835b0bda01ac2d48d1a871b02c41c68baa834704a40d1444599ae21d221fc7ff0853001c163432b85d6284a17ec0bb09461a6213dc7f10bb106de0db860884ab2004001883c844b1c6c09b87190e261cac3cd812e80f70ea403d40f1911e095412680f1168d01ee1d78429086a0cf42ee8cd710d22fdc1cf88e100fa001c47488ed087e22ac112844505fa0dd41f8807b06560c0c0f183cb10b220bc2318983180101ee00388e911ca177466b8869110a1f044d1807b059e21642fa827a888b001c340443f885210d419e85dd19ae001c16383a917ee1fcc1cf86bd075e19fa21ec1f1034e0aea21ac5bd184910a619e85dd000e17a41d783a9073e0dd445588e9178e0d341f88c2f05fa27945c14427873e296445543b186921c1a19ec33d04720ec2208c3a900290ec61d88803107e104400a800319a5022648c84b1029a10e43fd8a110111104641f83b11006000c53543b1847e0cf65ea89248677072c0b64289823e0ec2066c0cd099507de19d84ca83cf07dc15940738b9217a429c85530c7e099c03941e3834e078c25c828903ce0ad218ac4fd13b21cf41a040e189321fb2021c31504120382018c0310b21001e02185dd000e32bc66b8bd480870ea40038caf197a))) (q (ReplayFast.packedGroup 6 0xd9e2e285c11245095e1b6837f052a0d9c12b418388a6060a1bfc36d09950386048811501c20b1a1a7c36d052e12f20c6c3db096a0634194834e86e30a5461c427b84d609ec132809d13a50cae104829506e208ac0498139065502461bf886f047a02421c6c28708dd0e2e2b983318a720d5a15dc33105750dfe472837f0752243a1bfc23f0472143c3fc43778bfe2f8a0adc7f102b50dc614a822c85330a641154367831608aa113c3930c5d06a61b68297044d007600e81a8868f0d1c2098c9486af0a3423742a386ee0b845068cb2824f10ec09383f305460d421a7c41d02a6004e009824e80370d2400d43438ee20f9c2fc8246864b31e40b1890f093222da08dc45d0712046c23f420384060f6c15c42ad875223b212ec003100223b41d4823f12450816127846f05721144102424f883a0f6c2374097857216cc08380968467000c0fb422f8842000c11e8876844f060412741bf8b8a09743008027037e0084180861e8447000c210420f924607de11f8800839b13743f34183853211ba0bbc1cd055a07e4020815385220a3c035411f924622dc4878ca30465047611e8a7c81cb17a455e40df926a178206dc3a301fd02be2e485e90d8901fe1468474802716bc1c78389044611da004c07f0cea000420e835b08de0a443f8828f00d603940c6828d050e125400380a700120ee4202863105de16a423b84b701bd002633a8001083a0d6c23782910fe20a3c03580e5051a02bc00482230022004c107847708fe12dc0a940af813e000433a835b083a11bc1488287051a1fc4147806b01ca01fc05780a78b8a00843178513042501fe33a8001083a0d6c23782910fe20a3c03580e5051a0a1c24a809f034e01fc25b80a7081604742e283670426036c08f839a823b03943de838b03ed039629183570b25029e03f84b7000219d41ad841d08de0a9c14887f1051e01ac0c6813d092a0a34003830b080a029c00282e704a2037a053c30b000e029c06f8251078202c206fca9711d501fe000867506b6107423782a7034e0a443f8828f00d6063409e828d050e12542c783290b2a144c314807f04260efc20282ef08fa01140a98311000a0e3205cc01101720dc2000c0df074e000206fc00711d6037c0008907078d037e00383e0815b089c06f404588822ad2010c5c516c1006e28683d5009a0b3c35d40018cea04f4273800701ca000424081150ffe07fc0bb804506160944173801b004205d2022c00712020e942e28675023a1e9c274832506f50006072800709ce19d409e890f116e000441d8045034e046412d88590fae22742e280c306fa0bbc05683b30bfe0f7c207862d0e6e1d0427786d50d92075c19f826704ee1f7c0c1837e815b19d40bb81a704b604f42e28007023a0d3c2d983430c46157c1ab837b0406041c2cb801f0b26021c23980ad045d0d3e2e280070356256c3d380db0f7207b60a8818882ef17142d8836906e604743164001808a096c42c81a7000e01f433a82370ffe12dc0ff800101870e6447c400184e617d400387d7113a027c2b383f100021cac39b80c30dae1e6432385390b1e1884207811c818709cc2fa8247067e030c064834f082d000613985f50daa1e540f68cf90c8e05f40bc800081db09cc36a8795036607b467c855902fa0002072c67509ce1714072832f034e03b434140e5847e139c0bb80e507f905de33a813d02ee1fe209ec09f005e04f428e805b0496135c03d41778cea240409e8003047220d2072c07d0cea127467b82390eea1ddc3bf86d50f2a26743998afb01ca096c02485f503662c0c0bb89010a2206ac20780030ec9144648085c50cea16c42ff86230c420dec00184e9064a1d920bbc2a1080219d43f181770b66157c0368203020e294419f41778bea171404f86750356103c394851301b618b40bb83cb0492030c56d440f8b8a0f7c207825081cb19d4072826b0fc5039648085c50cea000c63286330c6217fc072450f800620d227dc7f309d7000c30d44e9896e28da273c00707ba23aa08fc11f0311063625a818c89c719d42f944e190e6027c43b44c180b6130403d44dd995e08fc43a44d5852e0a540a9445b89de1414095845a89a30f5c266c34d05e1132e14a846e836b0dac1a881b481df03bc23a44c986da0a5419e44c78a720fac24a44bf875203fa091c123025304a43b142e5892a0b9423a44bd889e11ba254c4230b251286227806a885718e421542ad8c720ab224fc6390ac50cf632b833c892b193c19e44758ca60cf2237c651067911a632a833c88bb153419e4407880e0cf2229c55d06790a5e14b833c85230a4419e428f851e0cf214cc29906790a6e14d833c880b101419e440988120cf2228c54f06790a1e143833c851b0a3419e444f8aae0cf2211c5510679107623a833c87f3192c19e4295852a0cf21edc66906790f4e324833c8777196c19e43a18cbe0cf21c9c65906790e46332833c871f181419e43898c060cf21b6c60706790d6e2fd833c85a3176c16843458b3a1072103c5d1040d01d62fb807484bf172412f42838ba20a0a0cec5d70339071e18681c6866f07c41e9432b8bae0caa190c5cd064100ce0f880328453173411442d980b60d1214fc5cd12c50a762eb8422839f12640e7429389360a4a131c43904c507ae2e881ea827b001c09e428b8b9a1ab20a1c5010285) (q (ReplayFast.packedGroup 6 0x241ad83a1001e05641578aaf051a01fc202840f0972081402e88eb0b8a0e9431683ff01a70e6420540d18b660e3c51d840a8097102c0c584c8801f0234007802b00160abc048804b072210a435e84bb07520ebc28085a9148611dc29c843511561adc24c834d12e1012e048802b00160abc44e87d712460464285804b10b20db4143824f058e1adc3c6878f0e761c4c4c888b7064a05c41a684f1088e074c2b780a788660fea025c3d70a161f5c44e85ef0c2e1e1c3c9878f0daa1a6c364819702f605f43468991116e006c1a183e704de03f402580d0801f00ac005800906b60e840078859050e044c12d862b071a0adc1f189fc801f002c0158009058e023400181e1001e20ea046c7ff07521fca007c21501221404015800b00120d6c1d082af03c222743eb88eb0b8a264445b8325069a003c2078a1f08de12e403585390572034c0e885730ed21b240ca819902f605e402584c4801f0e64015800b0522054c46f810700820014188800f02da11c4046893e801f00140b2800f0f85001600287c280df07cc3a3853a80c7056c15a8133056d00ae00582af012200ac031823f0b961214053806f1001029e00185cb090a08e406f883c80c700ac0488235005608fc015800b058e0d6c1d0823900c606743f140638016000c163802b047220bc005835b035607fc02a80030742029c031829102a60a3c15380410f860014007816502ae05b2031c35b07421aac50f84a108dd00ae087800b055e02440158159091207f403185670a022fac0ec84d30e761d8412b8391075217942d388ab069a073c2b983311a41018e0ac810b123a018c55741fd812200ac2448159021e002c15783a106b605140fe88b70a022fac0ec8237069a1cec41d8761071507f61ad83a102b2247411b883b033b09241ab41458016001c0fe402b855e02440a28beb0e761e3435b802b055a248a015c1450ace043c005820300160e840a2809117d61cec39f87030e6e01f40018113009207cc1208091090610bc4a6802b021e0abc14a83a911560e7c0ce8bc6852b0244241842f129a00ac475810f116e0244241842f055e0e6447c819d85d600fc0ce8c190e150906120811884af22dc0e7892284071ffc0fec4d314890516048810f00160abc05e8031014610fc21482c702320f6c0a289230a1629841eb873b0f1a185c2f78859050e1aac50f834f00d5051604882af001607fc1ed88eb021e0d6c02a85c5009207f45a584ef028a18b402e8ca906fa105a0fec091055e23ac243842f0e6e1b544a6839911f20bac4af819d0556306410b877106de26620adc29102b6054a087c10f00160abc04881fd046a0244157800b021e080c11f81fc80c70f6c0aa806304d50926227815484070244157800b021e07f416383db04062a5a0fec24917d61cec3c686b704a6076411b81fd075e248c1d0835b0ae20d5a129c3af0ffd092621f823708260ebc48e83db040709ac0aa844f069e0d5c1ad826482ab0a3425c820302aa01aa120c3a9105d07f61d7883a82930d6c1d081fd11be054c0a4410f8016000c4c880ef874e186a031c34f04c9002e15780910f5e002c087822710c603bc120834d15da140424e8159073608743bb877d133a1c4c2b7853915da056411c8447104602a4216814d00c509065768235012103be3d782af021e2bb411388630122127400581590736037c43b87af05aa0abc087800b06b60eec07f845315da1de411c88230732082414a80ef04ad013602683490645065e0cb80c7049108d628081f881bf142c1eb80de844f0e9c07f41f9890a172c49941718ace0c9445b8923069a2e920a4c40908e905161ad862d07ca0e941af84a8825327c40fc410f847a0ed201ac1450416308451f400b80161ebc01a823d02b212fc08c406386fa1f3a01ac235001500661ad85bd044d002e18087af055e002c16a82f316120d6c0ac8019104602a41be80ff0b8a0a6a00ccb0905aa0bcc4ca835b042a03fc2e282410c5a0f944c384230212164c1af894308dd002e07f83010f5e0abc048825300320a5c25e8823012210bc5768a7b0efe1c0c3ba894d02b20e6c2b38caf10be0bd41a6819d007e0bac2358b85059e018c09c8035001605c4595810f025100665768a7b0efa1c4c1be80ff0b8a125c1ad8239104605340918b2b10c60d340a487cf0a7211742ba856f130e0744277862d07f2246c5fe80190f7d05260a685b708820b2c0a48c2106aa01aa263c92d0d0d048e0a68b2b02462a9a25ac34d16f6131c2b74301860208f425a44cb846a046225ac301076b1ebc07f8159046a0ea408c43018f5e0abc04880ff10ee2bb418082d5132a0f5c08e80f5096a05641cd8aed0de61b143ba85ef10820a541da84bd874e218a25ac48515ee2b2c030430182b20e6c43b8aed07ae0a6217bc2f70601114e2e2862f00422a6220bc35b074a10942118494853718b44c3842308de125414d8424882720ec003883883c312ec0f042af8746036c20984eb055d104e1d183c7055d103e228846e82c71774048849702c50e261c4846482ab027406c8155041608b2202c38908ba11ba1e0c15304090efe11b87fe876b0824195891a87670054660433b8a720cf214cc49709fa037a14bc23915d907061b68297067a070419d414982920a621cdcaed0b9a173c0544393883a0ed2180c3010e51) (ReplayFast.packedGroup 6 0xe0a038c1190016175445b8567064a1f5c44e87370e7e1cec3ca87330ec204bc061403593ba260c23140318396127a015c3d9059e31da00dc5d5014600c40768858802f024400b801b001601c43078587137608fc3c382c70f2a08e401a83d100561f8c04281ff096e099403985d9050a165201ac00b0122161c01a829f01e901c600b801b001633d4270823f058e027c08740178036002c2e48091002e17a42c383d7047e145411c8cf5080201c407a83ab011b0e9c1fe40718bd2299c3c8873307ae1e1c3ca83f5026e0fc43718071009b0bb42ad86af0b0900d6026800a802f006c11f82c7047208fc0058017006a000412a40358016005c11c823f006a0eac1d383fd035a066a01ac0910016172400b80350bc21ddc4ce89ad057a0b340fc850d085e2bec3bf87330eea1b5411f8cf5047210042108a970cea01540ff80490bea26341b083ab031e1a442e2826706f62fa415c4035847208fc0058091090a127400083fd107a00d44004017847e002c67a80f5023a005c0d68075844e218a026ccf5023a073401a8862802f002c67a87e7096e08e441180a9029a0df44ab8017108200d417789111362099c1904035896e2a9c023803502ca215404e87da8037042c00d402b87a209ac13d828104c9006e026802b11d60e8c00580910bd223ac285807d014600c453383d70f0e1e343c7873b074e02f400d806517c2112c17c8b8107e2030a032c7950016024421884330e721a4434681b70321013601588eb0746002c30783d71322047a015c10b0056024403e80a30062002c66b8aed123a23ac01c809f0012096c21788590bea0134244898f017a0e6447c83f105d60aac152836300ca13e43b8817b02761aa41a24065801617d40488aef0e6e1d0436a86b90d92065c34681d702f20cfc13b855a809b00ac0058cd715da00e412d885911d6002c08c827319ae2bb448e85f501220024217809f00fa028c01883a7017a121c026850d09f2063c36c870f073223e41758c190581013600585f5012210bc03a8b4b0e6e1cec36a8247031e0324167804c80770e6435688f88073247447586750391006608888ea801f0adc159839103e21ffa005c03b047e00ec0488019055e0f5c005849b09fa1864516878d0ebe1cec588848f088e167c00783a9075e1f04455834d00c9003e048849b003213f415783d70c321e3439d84470b3e2c8c633848f162228b43af87d70d2a1bdc00782f500720d2c032cb390362029a007c7d70122126c00c84fd055e0f5c30c878d0e76111c2cf848f1622183c45b8171069a07540538b388017042c007800b123a0f6c0e28065083a2abc146809706ad0196005891d07b605641578aaf051a018e0aa824900ca0d5c0688468807700ec00c800f00160abc04883d7011a018c163408d80fa0a62031c07d07ae0f6c18180490bde145403184850d89018e06383fc8077002c00c800f055e024401d808d0ace0064307800f001607c40318859050e070c18183330722041c25c810111d606a40c081bb0b720844126831d017e07a400e40638016003c157801907ae024427e86190f221ccc3c787130c1e0a8405983910fae23ac031898f116e095c1a681b10206107a053c4fd09e2029c22340b3803217bc005800f03e20abc1eb809109fa18643c887330f1e1c4c3c386d5016a0ea41d787c1115612641a680b3171102d600c85ef0016003c0f882af07ae024427e86190f221ccc3c787130f0e1b5430787d711d6018c4c788b704ae0d34059c1b10ade14e405982b908d203e420d40b38542099c0a9824700da02cc38640638ace0e9c192403b88520b1c21f8119002a23ac1ed81c500c60c0c42c80b5020e12e408082a7089e11a401d8481096e133c06584ef0b260d7c18580d2819710bc2f783d7167d00ee2c785950652067c01d835e816b0f6c18188590bde018c0e288eb014600c403e83d70572099c0a9806d0082032c24084b7099e10bc05e80df09ee142405a8737127e0e6404988f905d6086c16d813f020902d621785ef0daa253468c8247048a02d4059817f0e0e0d940a0895e81bf17bc59f40cb825205d40cf83928033037c11f80df0032032c005810f8446200206fc01901960ea449140cb801e002c1d081a706b60ea40f180cb152e0e7200cc01911d901e61dc82e480330064005800f0742078c0658a968033002c1d0800f03c601e4007800b034e0d6c1d080cb0ffe094c00c85bd028a0bdc31883b9092a11d4228829109720aea065c3a1087a0d4c0838152818f10740e2818c8057248c003891e801f031c03e800f0056002c1578091021a058c06f80ca821b0f6c20e80e104ca018a070c36d0719032e1198420818f003c015800b00120d6c1d0823f02c6024403e800b05420abc16385010472178420087810eee1dfc3be86c9133a1ccc38982c30286111c0b084330d12031c07d80cb0d42074c0cc40c7896a131a007c00f018e04340038159055e0ea41d7811101c223b426888aa821b031c1ad800b0722001c007802b055e0ea41cf8a45046e20bc146835700fe11cc06c822b081610941ff810c818f003c0878923155e0abc1eb80910a161f5c015800b026624740ec849b0d6e23ac3c387930f1a05c417883950d921cec1a588f9088e1ce40cc83ed0b3e168c06386c082670f6c20e806306fe0992087c02b0016)))) (q (q (ReplayFast.packedGroup 6 0x11e2e1800080570b5c000401f8b7e000200ec5c70001004600084390b8e016c05083bd04c2116417783f312b228344b4809b13160f1400840198002171c1b48402802f000402d8c548017110c000c00b110a00041d4889c8017002c0008073002e007400f88eb008e00ac0488001003e002c5db801880570074000801f11d6002c03980170056011e476813103c500ae00b8001003e01f404882af00d2006424d800b0f82007403985e907ae299c0c283150f0e168c21884330086027c024802b0e721a441f386be803f0ea400f801d00020154491800b002e000403981a7007214fc15787d70122011c24481df009217d41cc88f907e22cec10387990f3a26743888aef09e207ac27f82c080ab007c048800100160074023807d055e17a41eb8a6708921e1c3c68791026e253439d873315de14241d388b7073223e41f883451555007e1d480910002005c0058073003a011c0ac82af0086012400f89230732069c01c800911f20fc41d388b700aa1e7c3998ab108c5015617784d9000223e400585f500e60abc00b8b3b15ce14e413380c108fa16dc0a8855f0972079a00fc001002e002c039801d0122010c02485f50fae011c03e82af14ce1e1c3c786d50f2a1c4c0d98af9003e126c18a84fd086606bc262401f8002005c0058073003a0244023804300920abc533878d0e761e1c3ca85f50fae01f400f88b7022a00ac0328447131a13dc348830506c6030a023c0010821007600e882f00020abc11b8068803b000404b83a9046e0074000800b00e60abc00b8047034e00e400f88b7009b30bc061404780021ffc3eb8091003a002c03e82af124617a453387870f221e5439983a7116e121c02380490ab2137c2a2802b0d21011e00082af12460f5c00585e900e6005c0f88046803b000404b82370752002c0008091003a012413985f5009a0d9c03982af002e248c0d38039073223e41f88c010f421e7c36f8733048e007c0388035018a2dea00fc001132100761d4800b000201cc00b81c3009a0abc3ff892303e2002430080271322030c1ae837d003e09441cb87a7030e03c449f801c803f002c0008073002e070c00f82e703460cda026c0910016000415785e907ae299c3c387910f2a1ccc11b83a90ffe01340248c0101850136005800100e6005c0f882af008f070c1cc830711f10006030800110be011c001823f0fd1011e030800104722092000c001055e08fc02a4001855e002c04885dd002e011c10a804d016a1214051860f014e08fc42087e7015206b41418873132a0002051c2af0016028c057c3d7015d02d602680470f620854157800b0b92177400b80b5014e08fc42087e7015217d40a6812306fa0fc443182ef1222178412f87750efe1df429c87950e661c4c06b812f10e502d600585c9055e005c04880a30bd20f5c0e685150246218a026c047055e002c0488017000601341cc80b503be078c11f804900ae1fd42fa82c707e20ac205ac091090a000c157800b0b9217843bb895314ce07da059c23f033501360238003042a0abc00585c90122005c021823f00921004059880100120e640b182c70fea0fc41908a7b04ea09dc3ba877f0efa04dc3ca87330e2604bc02640b38122005c0218049001617d4157823f000617241eb8515074e1fb2026ca1b001601341574047808e0472053c5c5055e005c053800a808f08fc00b8a97047202d441e8047058e002c2e482af002e011c0b185e10efa1c4c3bf87330eea1e5405940b5855e002c2e480910bd20f5c28a808c81671ea41d38829025e0e6441840a787de10ac0df40a3801633d443b4071854201c43f686bd116d025e41783a9107501d611c840080571424015407399ae2bb2030ccf50015015607f84fb00d1011e0e281a705e60152000c01700160184001883d105219d40008353008e133c09440618016024400b887710c6208c05482f300ae011c26783f1021201840b98539090a04e406e825e80d3002c03985e9002e01a404888eb085213f41d787c1115612641a68a6707ae2ce45c487910a86040c399841e80e71fcc03988eb086a04c435e4073813e002c475813508510156197867500aa071c1a9843d020e039c00e407183ea22da00bc07500e208fc0398017012e036a00bc091002e002c03885c919ea159c0b1850119ee0d341fb87750eee1dfc3be8795133a1ccc3898b11028613c40b081b1059e01cc1a6840113ee2dec06a826c812f0e8c1d5408587c60ae203ac075047e01c203ac07500e6059c0398075074e0eaa03ac00b19ea01d2039c23900e3021403883a900e2005c03981d90122002c280809f069a0a4c3b487670d921ccc0cc839f178e033c231407380e20dd403883a9012e002c66b8aed0756024400b8501001627d43c6873b1932027c24c87c100e5027e4c888aa812f01c41d4808511da01c44c8800b19ae2bb400b80910ce216f4455834d13da1af43f9408586ea01c2039c017069a002c2f480910a022f844fa8b8908661e1c0e981dd0f2a1a2413c407191d60e8c04880170a02264445b834d0ace0c9403881d9001615dc3af899d0eba056426c88eb18c60d04216859f0b46030c1f882e880e323ac1d18991116e005c08c88eb0ace0c943eb80910a0201c42268447059e167c2d180c300e60f3c39c407380160fc42ea8017006a118c39581370432) (q (ReplayFast.packedGroup 6 0x10c1cc806b00420e84017801d02460e9c177805b01460314109836907be0dec05f804588f60114047405b802200bc00e81230c5a1034038811b07ca0c62010c3a1005e007412d828701c20794010805a80d700441d08009002600bc00e8123074e04a4064811305de044423d805308ee0d740e5856908ba054c0358213080e11d2038c013002200bc00e81230c5a103431783e504261174202828909d9016e531823f0e51010e1d18a970022002416a83a70b920e6411c87a9104a20c441484a3043a18dc3ba401b824604a412d802f003a18d41bc810480270044009801b0112055c43c401b8022056c09a8013003200bc00e812300ee0e640a280cd07960f7c1f2800100d2049c1d289e918de08a4579401980ae04f2009c01102ae2a440ab8a9680230044053801a80230e8c00d8017041e004400d804300320a34009805b002a247442c80230bde03c202dc07d002e012c11f87e505fa0232025c23f058d004e091841d00b602840094019851a0e64091820900320db41b889d30136027402580ea8087006c00b820f0036004414683a70182010c0918071002a247442c88b700460d341eb8a690f1e1e443898733082a0fac045815109de05542b7838f0675022e571814e80e30e9c0608017012e010c03e823f06721f9200dc3a3003600440718923107601c442c80a5123a02ec3c386d11962048c11b87ff025203241d3807d00220074016809f08a202f409f84b907320b24177810f0272057c05880930116026410f85bb00d6099c1e98a1e805b04a41d38123005902961d380b880e3006c071883b0022029403883be81c703b408e40b98246107402d802c80e30db400e81230252032405c809f08ba02f416485bb10c2084406e8309061e01c2052c36d003a048c20e805b08ee11e405c80a506d2038c26a83a71a2a0cf205cc12308ee00741d380c9125e02e417740ed8842006c008810d152e01f41d382d50d6e1e344b5821d07f9006e076883b002232c400d8a9081db004408e801b152d02e66748a84811f048c2b0401b803a048c09480c9025607c400d817502de0da41c780410296051c2dd815300d612e4189808f0116101c07b40a7802e24ea052c01d0246016c05080b8802f0e9c0524011802e00441d380a519ea0732008c017014e248c00883a3002a008c2f480ed123a03c6598834d065903b62f4801d073223e4001812300b60e9c177847701ca14e427789d7167500461d180a71246005c1cc8011123a23e453387910e660f5c231832c814f005c12e8017014e03b427789f50f0e1e344b583a30f2a0e64001823f0fea17a40918b3b0de614e42408477074e0bba076c01d0732000c11f85c9026a0bbc0728097058e17842828bd881cb040c19a80f0814f005c1cc80030246004407284ef047e029c3fa87870f1a1e544b583a3047e0b1c2f486f316760fc42b58b8281cb005c1cc8011008617240018135012e08fc3f283390745022601780890399031e05180c50631030600e812307b61074030814d02cd029e27780a7018e24dc39480190fc902e609783cd026102de0918129019200741b482c901ae0452015c02b026a094406b4077874201da02ac05505a9005e00b811d00e5005e00b84211245005e00b83a2813f04a4091801d024a0304272809f061d005e00b80b7155e1ffc1d388b70246007448e812902e227d43c8873307ae118c06140b7802e048c00e8aaf152e08e41638129074e05c441483a3094601f41eb80e4812f12940bd82c68037007406080ed01b9005e091801d0ace016c05080b710760e8c00b8aaf0ffe050c0ff813f06d6299c3c387910f2a1ccc00d809704420fa204bc3d70bd201f400e839906f6025c47c4017846e005c3ff40b785422abc11c840107462a5c11c83a7105200740a181ff0bd20a8403e8a6707ae1e1c3c887950e660fd41cc8831129e0fc41838aa50dc60994121827c812f025c1f88b5f068e2b4a00bc1ff003a050c091805b0192028400b8131018205bc0ba86f506d2051c02084b9058a01ac05b80b90b660de41e482650831038e30580e282f712943334001854600020b9c1b5000105c622d8000827b04f4000416d89c60002093c1270001059e26080008143028400040f381e600020b2cc5f0001008e0118000814b0294000400d801a0002044c089000104ae095800082c70d44000415b85c600020abc385000101de03b800082ab1c84000400b801609620a8c3f3000105361318000828b06f4000414387020002041c083000100ce0198000827f29c400040e381c60002014c029000102060408000826b12bc000413380160682017c02f000104c63428000825f0b64000412d97360002094c4b1000104964e08000824710e4000411f8f4a000208ac555000104461258000821f1f1c000405b80b60002084c4ad000104165e5800082071dcc00040f192b20002076c3870001039e5b4800081bf314400040dd980a000206dc8d70001035e4e2800081ab1d3c00040d395ea0002068c00b13c5033e2f98000819721f400040c994220002063c2ff0001031628b80008183117c00040bf88aa000205ec125000102d60968000814f0bec00040a38a52000204fc2dd0001025e22b800081230b84000407188b20002034c4610001019621d800080c30984000405589860002024c51d0001) (ReplayFast.packedGroup 6 0x29fc09983d5125a019c07d80250d3a1a7c349826f03a605e42a0866f028206e43b4400f8012008c00c8003116e0d34246800d12460f5c00786b705e2007a007c00912460f5c00c88b7069a1f5c150800f02b22abc11b801b10b229a42f787870f1e1e4436a87130e662e5420f806701f60164372827f1731003e4918019116e003c42c8a69003f1e1c3c6878f0f22253437f87130e6600241eb834d091a01f43eb841f082a019c07d8ca905d62e1401f83ed0a7604cc01285030d3a06c4349400f8ffe07c4095828706da070c0078359097206a40c08211034a09343b68155007a0f0c0e0400b874200bc023825b12e6190c00f80d680070024011800d0b96122c005828d000600bc1d0847506ae0fac29c8027069a08743bf877d0e661c4c5bd81ef0ae9000e004800b0046122c2e5800d0006009c10e87750eee254c0148ccf00360cac0ae40298012172c10e877712a607dc5348bc28007000c005ca970012003401480770742008c2e58113004e08744b58239104207cc005815300da002401388210b9608744b581f309160d343be87130cde0a840ac877500ea1dfc3998703026e0eb41cc883105d600fc0198b848017002400c85cb043a1dfc38182bf0e661dd409b83a1005620c4175800b006229fc33e400b80121dfc3998703069a0e84245802b10620bac018800a806b009434e869f0d260254168403394fe0094099869d125a03ec349403180121df4389877f0e661c0c1a6848b063e24b40f7857680570e84017814908ea0ae41f5816a8053008c0068a9700320a840ac802700ea00242e5821d0efe1c0c15f87330eee254c3ba894d069a122c11783d7175e13cc5d88d0d00ce107c20a86f10b3e03ec393870705a62f4c5a64023801a00a448e802b00462a42014c00d0052012c015c009051a000c1ed8062805328040068a97004700241ed801900aa07fc0118201089e12e2011c00907b6006402a81ff057208042118176801b003410a8023075a23aa011c0090046003410a801900060e6401487d7113a22dc08c88f912ca30bc17583f1123a00e40b6825b034e0e9442c83b7005614e42f586df005a1bec01b8031067e1a2413b86a08063002409d8437009d00b60048137129a174c2d1829c8057002401781ab02da012433a8003003203cc3e680d90fe2164c1af805f06f2062408b80de8053002401381ad0165009e00c83fc8047008c3398023001a002400c83990ba2009c3eb889d124622dc47c85e912ca0bac1f88a150a8e15141eb8ad303b62ea407e80fb0761009e00480190732009c45c81ad11f5009e0048493015d008e001800d804600345488023152e00360048019004e003445b804d11d50036006861a804f002400c82d500aa19d4024816d03fe165c19381fa801b00242e88019001a14fc2458027047220a441287a90bc20d343ba877f0efa1e543998713032200aa013c009005e056c0d3802703e204ac01480db034a01442598032801b0024017801905aa015433a8049001900ae5c785750cde141c27a81dd13ee1c1c07d8b7a801b07fc0d581fb0019008e1f080231076006445b8923018600245338787026e0bac4a782190b09008e21080090ba20064533878d07fa25ac3b54019875e0062010c1010109007e004831700f1006600c898e80370024146836d0386242a00cc23f01de000c1d387f2802316bc2db80650631002600884bf0022042400f80090246179400c83af00210066521847704d20c3427280e68023002400888ea8027129c2664011801203fc00880030025005e2d6820d02c601a2009c009078d004600488eb0c3600261d483a30012006400b801100863282008c0090022006401588b7003a005c009802f07320bbc04780d701ca24741a688f900fa048c22283f1003621642fa8023079600041d28985006a01a429c82671a160082011c0090fae2274008802f00320e6447c8015004600ac45b807d003a005c00982ef011e035c072891d088a089431686350552022c048816506f608b41b080930075006e0048011003200bc04780d7003a082412d808106e618d200cc3a30012006400d8a910012004406b8013005e00740918129016e049408f8081027e0374108845d00b613b200dc019074e0044009802f003a0da41ef839901020bbc0b2886100360114016840d0c6a0e843bc402d80e2004200dc00900320e6441d806b19610066004883b005a0efc0088009088a035c1d38019123a22dc44e87d7002604a408f80dd0732136c47c801b07e221642fa8273180200d43d0879f07aa1b7c3998aa502d100b6004883b07320efc1d382ef062e004400c810f006200b2004c0090745008627681ed08fd00260108009014e010e008808f002e004c0178399074201fc20580e900ba0f02004c0110042002400b8879011100261d380210732005c008802f011e002400080d50796012c11f83fd04521fd2004c021003a00242dc820b041a0594162837a80130044010808f003a004c00b83a7005e0e6417780430012025c2e48081011a0d8404c862d055208b4049823f0bc21fd43ba81370515026601780c6808700bc021862d01ca10aa047c02f003a0da41ef895b010208340b28312811b00bc31a80d301460c62038c0bf04a10116091804480b7048c09481150325010e05180c50c3d008608e83a30022))) (q (q (ReplayFast.packedGroup 4 0xe440968007001e0084009807f06ae102c18b84ab08ca072c15c80ab0461003e007800280270e7c001400f87520014005807711d90016004800300160e4400383d7001a0a34085800f002a0d34009830316b229a43c88733083e105407c83eb000a0ae200ac00307520064455400f80060ea40058391025a1fca006c00300160e4409683a904e1002e004800306ea0ea400c84270215000e0018cc700060e8c1ee400588d20e2403f40038012006400680230ace000c45b848d069a003c01783a100ee00140ac81d9002a23e4475823710760a3403f835700420fac205853906ee00b4277800a802b000c59e400b8eba15ca002c003001e0034011807d004e00242b3800b10b201dc00c88b7091a0bac0378119002a1ffc1a6889d0fae23ac002872b0e5e1cc409b86ff0e2629fc5c2803f0cde04cc2838161006900160048077091a0bac03783a1069a159c00c801b0ece19bc00f802904ce0a440a988df0082041c002802b004a10545b9831b06ba014c043402b812a191200fc02f008e007a014c009091a0d343b3866f00de00a429c846907d610545bd83cf07aa03ec383402980121d9c36e874b00de119c236856f0b3e085c2838168804f000c6544025879e0f54383401f82c2271c033401b80121234175806f069a1c0c38e8b85007e) (ReplayFast.packedGroup 3 0x154248800101a200141f2807b033614e450a400780060b7c11e8003001e002c43b8057000d003e00184be8017002c0078003197d003e11f800a801b000c25e400b801608f4265400b80060024005887507360e9c43184910bc21dd43bb895314d2210407a832b0239002e67a8003001217a403985d1074e218c2488d0c8003000c4398caf10ea00bc5848049019e0ddc53e89870002108c0c180df06fe03cc08b8188800f000c0308caf10ea00bc00280cf06ee261c000806502e6005c065400594fa000e00183750006002c1c88005001a0a3400780070b6600bc4ef8ac3045a099405640078012002c006828d0006)) (q (ReplayFast.packedGroup 2 0x122c2e5800f001600743f3800d10ee00bc10e87750efe04dc4a6870301ea08e408e82eb007e001453f853b059a04cc05e80b504a20c6c1648bfd002216ea002c00900060034007800b10ee02a4175803f14fe14ec166813304a2037c0904001847a000c004800705be003c00587e7001a21dc0418057074e) (ReplayFast.packedGroup 1 0x800301fd00061d18003001e000443a823b0006003c1d98001847e08f400480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h10 h14 h26 h28 h58 h64 h76 h108 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u25 := (R u28 (R u26 (R u10 Z1291 10) 26) 28)
  have u30 := (R u28 (R u26 (R u10 Z1300 10) 26) 28)
  have u18 := (R u28 (R u26 (R u10 Z1302 10) 26) 28)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z3997,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1227,Z2414,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z368 71),Z4083,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1580,Z2647,Z3311⟩,⟨⟨(R u76 Z790 76),Z4148,(R u76 Z790 76),(R u76 Z790 76)⟩,(R Z1844 u44 44),Z2766,Z3656⟩,⟨Z1051,(R Z2191 u44 44),Z2892,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1378,(R u108 Z2462 108),Z3193⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,Z1606,Z2663,Z3382⟩,⟨⟨Z859,Z4164,Z859,Z859⟩,(R u37 Z1911 37),Z2792,Z3733⟩,⟨Z1122,(R u108 Z2260 108),(R u57 Z2924 57),Z3886⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4050,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u28 Z1412 28),(R u121 Z2529 121),(R Z3234 u64 64)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4116,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R u37 (R u1 Z1677 1) 37),Z2685,Z3486⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),Z2813,Z3783⟩,⟨(R u71 Z1165 71),(R u101 Z2316 101),(R u121 Z2975 121),(R Z3921 u42 42)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4066,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1547 u78 78) u90 90),Z2592,Z3295⟩,⟨⟨Z728,(R Z4132 u42 42),Z728,Z728⟩,Z1758,(R u37 Z2716 37),Z3609⟩,⟨Z1000,Z2064,Z2855,Z3828⟩,⟨Z1203,Z2367,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1274 121),Z2427,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z424 65),Z4087,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1584,Z2651,Z3319⟩,⟨⟨(R u76 Z802 76),Z4152,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u101 Z1890 101),Z2770,Z3666⟩,⟨(R Z1070 u69 69),(R u108 Z2198 108),Z2902,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1388 u92 92),(R u108 Z2479 108),Z3202⟩,⟨⟨(R u76 Z577 76),Z4104,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1636,Z2667,Z3388⟩,⟨Z902,(R u101 Z1934 101),Z2796,Z3756⟩,⟨Z1126,(R u108 (R u76 Z2265 76) 108),(R u121 Z2932 121),Z3905⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,(R (R Z1472 u25 25) u30 30),(R (R Z2565 u18 18) u58 58),Z3239⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4120,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,(R u101 (R u65 Z1703 65) 101),Z2689,Z3534⟩,⟨Z948,Z2022,Z2829,Z3789⟩,⟨(R u71 Z1172 71),Z2325,(R u57 Z3000 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4070 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1557,Z2616,Z3299⟩,⟨⟨(R u71 Z740 71),(R Z4136 u42 42),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1765,(R u101 Z2740 101),Z3614⟩,⟨Z1009,(R u121 Z2096 121),Z2862,Z3832⟩,⟨Z1212,(R Z2379 u78 78),(R u57 Z3106 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),Z2435,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z436 u74 74),Z4091,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1589,Z2655,Z3324⟩,⟨⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1896 101),Z2780,Z3701⟩,⟨(R Z1075 u69 69),(R Z2222 u123 123),Z2908,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2493 57),Z3207⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z4108,(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,Z1648,Z2677,Z3427⟩,⟨(R Z911 u90 90),(R u101 Z1939 101),Z2800,Z3761⟩,⟨(R u7 Z1139 7),(R u108 Z2270 108),(R u121 Z2940 121),Z3909⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4058,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1496,Z2574,(R Z3259 u123 123)⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4124,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,(R (R Z1734 u2 2) u42 42),Z2694,Z3572⟩,⟨Z961,Z2031,Z2834,Z3809⟩,⟨Z1182,(R u14 Z2339 14),(R u57 Z3010 57),Z3930⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4074,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1565,Z2624,Z3303⟩,⟨⟨(R u71 Z748 71),Z4140,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1814,Z2754,Z3620⟩,⟨(R Z1020 u92 92),(R u121 Z2109 121),(R Z2881 u64 64),Z3840⟩,⟨Z1219,Z2388,(R u57 Z3116 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1347 28),(R (R Z2458 u44 44) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u76 Z520 76),Z4095,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1597,Z2659,Z3331⟩,⟨⟨(R u65 Z845 65),Z4160,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R Z1904 u69 69) 101),Z2786,Z3719⟩,⟨(R (R Z1102 u18 18) u30 30),(R u108 (R u76 Z2253 76) 108),(R u57 Z2919 57),Z3882⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4046,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R u28 (R u26 Z1398 26) 28),(R u121 Z2516 121),Z3211⟩,⟨⟨Z638,Z4112,Z638,Z638⟩,(R Z1657 u92 92),Z2681,Z3467⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z2806,Z3776⟩,⟨Z1151,(R u101 Z2304 101),(R u121 Z2944 121),Z3916⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4062,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1528,Z2588,Z3291⟩,⟨⟨(R u7 Z719 7),Z4128,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1753,Z2699,Z3593⟩,⟨Z970,Z2056,Z2843,Z3824⟩,⟨Z1195,(R u14 Z2349 14),(R u57 Z3014 57),Z3934⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4078,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1571,(R Z2642 u123 123),Z3307⟩,⟨⟨Z758,Z4144,Z758,Z758⟩,Z1830,Z2760,Z3645⟩,⟨Z1025,(R u108 Z2154 108),Z2887,Z3860⟩,⟨Z1223,Z2401,(R u57 Z3124 57),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1228,Z2418,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1581,Z2648,Z3315⟩,⟨⟨(R u76 Z791 76),Z4149,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1867,Z2767,Z3658⟩,⟨Z1053,(R Z2193 u44 44),Z2894,Z3866⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4035,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1379,Z2463,Z3194⟩,⟨⟨Z535,Z4101,Z535,Z535⟩,(R (R Z1630 u30 30) u64 64),Z2664,Z3384⟩,⟨⟨Z891,Z4165,Z891,Z891⟩,Z1931,Z2793,Z3737⟩,⟨Z1123,(R u108 (R u76 Z2262 76) 108),(R u57 Z2926 57),Z3899⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4051,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1447,Z2541,(R Z3235 u64 64)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4117,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,(R u37 (R u1 Z1678 1) 37),Z2686,Z3498⟩,⟨Z938,(R u101 (R u71 Z1999 71) 101),Z2815,Z3784⟩,⟨(R u71 Z1167 71),(R u101 Z2317 101),(R u121 Z2977 121),(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1549 u78 78) u90 90),Z2593,Z3296⟩,⟨⟨(R u71 Z733 71),(R Z4133 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1759,Z2722,Z3610⟩,⟨Z1002,(R u57 Z2076 57),Z2856,Z3829⟩,⟨Z1207,Z2369,(R u108 Z3095 108),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1276 121),Z2430,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z427 65),Z4088,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1585,Z2652,Z3320⟩,⟨⟨(R u76 Z803 76),Z4153,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u101 Z1891 101),Z2771,Z3670⟩,⟨(R Z1072 u69 69),(R u108 Z2201 108),Z2903,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1389 u92 92) u123 123),Z2485,Z3204⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4105 u42 42),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,Z1641,Z2674,Z3390⟩,⟨Z903,(R u101 Z1936 101),Z2797,Z3758⟩,⟨Z1128,(R u108 (R u76 Z2267 76) 108),(R u121 Z2933 121),Z3906⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4055,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1475,(R (R Z2566 u18 18) u58 58),Z3246⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4121,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,(R u101 (R u65 Z1704 65) 101),Z2690,Z3543⟩,⟨Z950,Z2025,Z2830,Z3791⟩,⟨(R u71 Z1174 71),Z2329,(R u57 Z3001 57),Z3926⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4071,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1562,Z2618,Z3300⟩,⟨⟨(R u71 Z742 71),(R Z4137 u42 42),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1773,(R u101 Z2742 101),Z3615⟩,⟨Z1012,(R u121 Z2100 121),Z2865,Z3833⟩,⟨Z1213,Z2382,(R u57 Z3110 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4008 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1282 u90 90),Z2444,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,Z1590,Z2656,Z3325⟩,⟨⟨(R (R Z833 u18 18) u25 25),Z4157,(R (R Z833 u18 18) u25 25),(R (R Z833 u18 18) u25 25)⟩,(R u101 Z1898 101),Z2781,Z3703⟩,⟨Z1076,(R u108 Z2250 108),Z2909,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1393 u123 123),(R u57 Z2497 57),Z3208⟩,⟨⟨(R u14 Z602 14),Z4109,(R u14 Z602 14),(R u14 Z602 14)⟩,(R Z1653 u92 92),Z2678,Z3430⟩,⟨(R Z912 u90 90),(R u101 Z1940 101),Z2802,Z3762⟩,⟨(R u7 Z1145 7),Z2276,(R u121 Z2941 121),Z3910⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4059,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1497,Z2578,(R Z3260 u123 123)⟩,⟨⟨Z705,Z4125,Z705,Z705⟩,(R (R Z1737 u2 2) u42 42),Z2696,Z3577⟩,⟨Z964,Z2051,Z2837,Z3820⟩,⟨Z1186,Z2343,(R u57 Z3011 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4075,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1566,Z2627,Z3304⟩,⟨⟨(R u71 Z749 71),Z4141,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1817,Z2755,Z3632⟩,⟨(R Z1021 u92 92),(R u108 Z2144 108),Z2882,Z3854⟩,⟨Z1220,Z2389,(R u57 Z3117 57),(R Z3990 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1349 28),(R Z2459 u64 64),Z3187⟩,⟨⟨(R u76 Z522 76),Z4096,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1598,Z2660,Z3339⟩,⟨⟨(R u65 Z849 65),Z4161,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1905,Z2788,Z3721⟩,⟨Z1107,(R u108 (R u76 Z2256 76) 108),(R u57 Z2920 57),Z3883⟩⟩,⟨⟨⟨Z179,Z4047,Z179,Z179⟩,(R u28 (R u26 Z1405 26) 28),(R u121 Z2519 121),Z3231⟩,⟨⟨Z644,Z4113,Z644,Z644⟩,(R Z1658 u92 92),Z2682,Z3477⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),Z2807,Z3778⟩,⟨(R u71 Z1158 71),(R u101 Z2310 101),(R (R u121 Z2945 121) u123 123),Z3917⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4063,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1530,Z2589,Z3292⟩,⟨⟨(R u7 Z720 7),Z4129,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1754,Z2700,Z3594⟩,⟨(R u28 Z978 28),Z2057,Z2845,Z3825⟩,⟨Z1197,Z2356,(R u57 Z3015 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4079,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1572,(R Z2644 u123 123),Z3308⟩,⟨⟨(R u14 Z762 14),Z4145,(R u14 Z762 14),(R u14 Z762 14)⟩,(R Z1839 u44 44),Z2762,Z3652⟩,⟨Z1028,(R Z2168 u74 74),Z2888,Z3861⟩,⟨Z1224,Z2408,(R u121 Z3132 121),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1231,Z2420,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z370 71),(R Z4085 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1582,Z2649,Z3316⟩,⟨⟨Z794,Z4150,Z794,Z794⟩,(R u37 (R Z1888 u5 5) 37),Z2768,Z3663⟩,⟨Z1054,(R Z2194 u44 44),Z2896,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1381,(R u108 Z2472 108),Z3199⟩,⟨⟨Z538,Z4102,Z538,Z538⟩,Z1634,Z2665,Z3385⟩,⟨⟨Z894,Z4166,Z894,Z894⟩,(R u101 Z1932 101),Z2794,Z3739⟩,⟨Z1124,(R u108 Z2263 108),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3900⟩⟩,⟨⟨⟨Z186,Z4052,Z186,Z186⟩,(R (R Z1469 u25 25) u30 30),(R Z2562 u58 58),(R Z3236 u64 64)⟩,⟨⟨(R u14 Z656 14),Z4118,(R u14 Z656 14),(R u14 Z656 14)⟩,(R u101 (R u65 Z1692 65) 101),Z2687,Z3500⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),Z2817,Z3786⟩,⟨(R u71 Z1169 71),(R u101 Z2320 101),(R u121 Z2978 121),Z3923⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1551 u78 78) u90 90),Z2594,Z3297⟩,⟨⟨(R u71 Z736 71),(R Z4134 u42 42),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1760,(R u101 Z2729 101),Z3611⟩,⟨Z1006,(R (R Z2086 u9 9) u42 42),Z2858,Z3830⟩,⟨Z1209,Z2372,(R (R Z3100 u92 92) u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1277 121),Z2432,Z3155⟩,⟨⟨(R u65 Z428 65),Z4089,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1586,Z2653,Z3321⟩,⟨⟨Z804,Z4154,Z804,Z804⟩,(R u101 Z1892 101),Z2772,Z3674⟩,⟨(R Z1073 u69 69),(R u108 Z2203 108),Z2906,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4040,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1390 u92 92) u123 123),Z2488,Z3205⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4106,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,Z1642,Z2675,Z3424⟩,⟨Z906,(R u101 Z1937 101),Z2798,Z3759⟩,⟨(R u7 Z1135 7),(R u108 (R u76 Z2268 76) 108),(R u121 Z2934 121),Z3907⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4056 u42 42),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1494,(R (R Z2567 u18 18) u58 58),Z3257⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4122,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1712,Z2691,Z3545⟩,⟨Z952,Z2028,Z2832,Z3792⟩,⟨(R u71 Z1175 71),Z2332,(R u57 Z3002 57),Z3928⟩⟩,⟨⟨⟨Z334,Z4072,Z334,Z334⟩,Z1563,Z2619,Z3301⟩,⟨⟨(R u71 Z745 71),(R Z4138 u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1788,Z2748,Z3618⟩,⟨(R Z1017 u92 92),(R u121 Z2102 121),Z2869,Z3835⟩,⟨Z1215,Z2383,(R u57 Z3111 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1341,(R (R Z2456 u44 44) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1592,Z2657,Z3327⟩,⟨⟨(R u65 Z840 65),Z4158,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1899 101),Z2783,Z3716⟩,⟨(R (R Z1098 u18 18) u30 30),(R u108 Z2251 108),Z2910,Z3880⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u28 (R u26 Z1395 26) 28),(R u57 Z2499 57),Z3209⟩,⟨⟨(R u14 Z609 14),Z4110,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1654 u92 92),Z2679,Z3458⟩,⟨(R Z915 u90 90),(R u101 Z1941 101),Z2803,Z3763⟩,⟨(R u7 Z1148 7),(R u37 Z2290 37),(R u121 Z2942 121),Z3914⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1498,Z2579,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4126,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1749,Z2697,Z3589⟩,⟨Z966,Z2052,Z2839,Z3821⟩,⟨Z1189,(R u14 Z2344 14),(R u57 Z3012 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4076,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1568,Z2632,Z3305⟩,⟨⟨(R u71 Z751 71),Z4142,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1818,Z2757,Z3635⟩,⟨(R Z1022 u92 92),(R u108 Z2145 108),(R Z2884 u64 64),Z3858⟩,⟨Z1221,Z2392,(R u57 Z3118 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1358,(R (R Z2460 u44 44) u64 64),Z3188⟩,⟨⟨(R u76 Z525 76),Z4097,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1600,Z2661,Z3351⟩,⟨⟨(R u65 Z851 65),Z4162,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 Z1907 37),Z2790,Z3722⟩,⟨Z1119,(R u108 (R u76 Z2258 76) 108),(R u57 Z2921 57),Z3884⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4048,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u28 (R u26 Z1407 26) 28),(R u121 Z2523 121),(R Z3232 u64 64)⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4114 u42 42),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u37 (R u1 Z1666 1) 37),Z2683,Z3479⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),Z2808,Z3780⟩,⟨(R u71 Z1161 71),(R u101 Z2311 101),(R u121 Z2973 121),Z3919⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4064,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1535,Z2590,Z3293⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1755,(R u37 Z2703 37),Z3595⟩,⟨Z997,Z2058,Z2847,Z3826⟩,⟨Z1198,Z2358,Z3052,Z3937⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4080,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1574,(R Z2645 u123 123),Z3309⟩,⟨⟨(R u14 Z773 14),Z4146,(R u14 Z773 14),(R u14 Z773 14)⟩,(R Z1842 u44 44),Z2764,Z3653⟩,⟨Z1032,Z2170,Z2889,Z3862⟩,⟨Z1225,Z2411,(R u121 Z3136 121),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1232,Z2424,(R u121 Z3144 121)⟩,⟨⟨Z386,(R Z4086 u42 42),Z386,Z386⟩,Z1583,Z2650,Z3317⟩,⟨⟨(R u76 Z801 76),Z4151,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u101 Z1889 101),Z2769,Z3665⟩,⟨Z1058,(R Z2195 u44 44),Z2900,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4037,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1384,(R u108 Z2478 108),Z3200⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,Z1635,Z2666,Z3386⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,(R u101 Z1933 101),Z2795,Z3752⟩,⟨Z1125,(R u108 (R u76 Z2264 76) 108),(R u121 Z2931 121),Z3902⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4053,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1470 u25 25) u30 30),(R (R Z2563 u18 18) u58 58),Z3237⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4119,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,(R u101 (R u65 Z1698 65) 101),Z2688,Z3501⟩,⟨Z947,Z2011,Z2824,Z3787⟩,⟨(R u71 Z1171 71),(R u101 Z2322 101),(R u121 Z2980 121),Z3924⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1553,Z2615,Z3298⟩,⟨⟨(R u71 Z739 71),(R Z4135 u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1761,(R u101 Z2736 101),Z3613⟩,⟨Z1008,(R u121 Z2093 121),Z2859,Z3831⟩,⟨Z1210,(R Z2377 u78 78),Z3105,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1279 121),Z2434,Z3158⟩,⟨⟨(R u65 Z430 65),Z4090,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1588,Z2654,Z3322⟩,⟨⟨Z811,Z4155,Z811,Z811⟩,(R u101 Z1895 101),Z2773,Z3675⟩,⟨(R Z1074 u69 69),(R u108 Z2205 108),Z2907,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4041 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1391 u92 92) u123 123),(R u57 Z2490 57),Z3206⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4107,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1647,Z2676,Z3425⟩,⟨Z909,(R u101 Z1938 101),Z2799,Z3760⟩,⟨(R u7 Z1137 7),(R u108 (R u76 Z2269 76) 108),(R u121 Z2939 121),Z3908⟩⟩,⟨⟨⟨Z285,Z4057,Z285,Z285⟩,Z1495,Z2568,(R Z3258 u123 123)⟩,⟨⟨(R u14 (R u10 Z670 10) 14),Z4123,(R u14 (R u10 Z670 10) 14),(R u14 (R u10 Z670 10) 14)⟩,Z1724,Z2692,Z3550⟩,⟨Z958,Z2029,Z2833,Z3805⟩,⟨Z1177,(R u14 Z2333 14),(R u57 Z3003 57),Z3929⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4073,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1564,Z2620,Z3302⟩,⟨⟨(R u71 Z746 71),(R Z4139 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1813,Z2753,Z3619⟩,⟨(R Z1018 u92 92),(R u121 Z2106 121),(R Z2880 u64 64),Z3837⟩,⟨Z1217,Z2385,(R u57 Z3112 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1346 28),(R Z2457 u44 44),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4094,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1594,Z2658,Z3328⟩,⟨⟨(R u65 Z843 65),Z4159,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1901 101),Z2784,Z3718⟩,⟨(R (R Z1101 u18 18) u30 30),(R u108 Z2252 108),Z2911,Z3881⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,(R u28 (R u26 Z1396 26) 28),(R u57 Z2503 57),Z3210⟩,⟨⟨Z637,Z4111,Z637,Z637⟩,(R Z1655 u92 92),Z2680,Z3463⟩,⟨(R Z916 u90 90),(R u37 (R u7 Z1962 7) 37),Z2804,Z3775⟩,⟨(R u7 Z1149 7),Z2299,(R u121 Z2943 121),Z3915⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4061,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1499,Z2586,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z714 7),Z4127,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1752,Z2698,Z3591⟩,⟨Z969,Z2053,Z2841,Z3823⟩,⟨Z1194,(R u14 Z2345 14),(R u57 Z3013 57),Z3933⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4077,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1569,(R Z2641 u123 123),Z3306⟩,⟨⟨Z754,Z4143,Z754,Z754⟩,Z1819,Z2758,Z3641⟩,⟨Z1023,Z2148,(R Z2885 u64 64),Z3859⟩,⟨Z1222,Z2394,(R u57 Z3123 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1367 u25 25),(R (R Z2461 u44 44) u64 64),Z3192⟩,⟨⟨(R u76 Z529 76),Z4098,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1605,Z2662,Z3353⟩,⟨⟨(R u65 Z854 65),Z4163,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 Z1908 37),Z2791,Z3724⟩,⟨Z1120,(R u108 (R u76 Z2259 76) 108),(R u57 Z2923 57),Z3885⟩⟩,⟨⟨⟨Z183,Z4049,Z183,Z183⟩,(R u28 (R u26 Z1409 26) 28),(R u121 Z2525 121),(R Z3233 u64 64)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4115 u42 42),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u37 (R u1 Z1672 1) 37),Z2684,Z3483⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2811,Z3782⟩,⟨(R u71 Z1163 71),(R u101 Z2313 101),(R u121 Z2974 121),Z3920⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4065,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1541,Z2591,Z3294⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1756,(R u37 Z2712 37),Z3596⟩,⟨Z999,Z2059,Z2850,Z3827⟩,⟨Z1201,Z2361,(R u28 Z3061 28),Z3938⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4081,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1578,(R Z2646 u123 123),Z3310⟩,⟨⟨(R u14 Z774 14),Z4147,(R u14 Z774 14),(R u14 Z774 14)⟩,(R Z1843 u44 44),Z2765,Z3654⟩,⟨Z1038,Z2187,Z2890,Z3863⟩,⟨Z1226,Z2412,(R u121 Z3137 121),Z3996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
