import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2462620 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 33539064438813) (lf 1062977070778040516) (lf 3178845)) (node (lf 46731190542357) (lf 12101532530700077023300) (lf 132507057873125) (lf 524312)) (node (lf 1318945) (lf 14430150867) (lf 17114816731) (lf 117660227125306)) (node (lf 90673421238059478307651620) (lf 139103053766869) (lf 3227927) (lf 138552827412566))) (node (node (lf 40134926082057) (lf 1135011022429847708) (lf 1044962122311188646) (lf 3539301)) (node (lf 1261025489527668744) (lf 745551) (lf 9298240007368015970476) (lf 10469507100)) (node (lf 123705863938193) (lf 972894631594852500) (lf 1153060609606910140) (lf 15435874368)) (node (lf 11879702699) (lf 53332690034775) (lf 3359011) (lf 16107110512))) (node (node (lf 647215) (lf 35738356260897) (lf 57731139051561) (lf 3252619)) (node (lf 15944730714125) (lf 5167947789) (lf 140203773485231) (lf 524328)) (node (lf 15302230181) (lf 123159866687700) (lf 141304358904033) (lf 131954818023496)) (node (lf 62126769446957) (lf 8265145767599913156766) (lf 3277117) (lf 62126769446957))) (node (node (lf 10805715085) (lf 125908377215173) (lf 15906726115) (lf 3441023)) (node (lf 1302559) (lf 1712209) (lf 2056419) (lf 109962706092076)) (node (lf 10920940892388331913224) (lf 1810525) (lf 3547567) (lf 16912449615)) (node (lf 1564839) (lf 9445746397716005126304) (lf 3457353) (lf 1564839)))) (node (node (node (lf 2483134469) (lf 68723570745373) (lf 1062977070777794724) (lf 3342687)) (node (lf 1745045) (lf 114912455614661) (lf 130307900350637) (lf 1695768)) (node (lf 53330676293663) (lf 1761491) (lf 2072701) (lf 131953878499386)) (node (lf 130303739076749) (lf 139103322218709) (lf 3408153) (lf 15033368672))) (node (node (lf 24740152582149) (lf 69823350956091) (lf 62129454243941) (lf 3539303)) (node (lf 1270064574955225115) (lf 1695949) (lf 69826572574823) (lf 13892812828)) (node (lf 123156108116112) (lf 188022797295686) (lf 2089087) (lf 17046683712)) (node (lf 16040452267) (lf 69825498701855) (lf 3408169) (lf 17046683768))) (node (node (lf 1695889) (lf 11806208975238779502624) (lf 66527500509225) (lf 3449251)) (node (lf 51131384569877) (lf 13758931085) (lf 13577312605488510992432) (lf 1695784)) (node (lf 56628003282983) (lf 1794139) (lf 141304157569248) (lf 14227767375)) (node (lf 62126769446929) (lf 1843297) (lf 3408193) (lf 62126769446929))) (node (node (lf 11879587985) (lf 125358554316997) (lf 16040943787) (lf 10469212167)) (node (lf 4228112411) (lf 62128917192777) (lf 1024121) (lf 117659287601196)) (node (lf 32438613270563) (lf 51133398294557) (lf 3195149) (lf 117661971955796)) (node (lf 1531963) (lf 15772475619) (lf 3195211) (lf 1531963)))) (node (node (node (lf 188423) (lf 16980091067) (lf 1612349146718330918) (lf 3473761)) (node (lf 1252047977422446598) (lf 128107668906181) (lf 132507057823917) (lf 15435874328)) (node (lf 35736342732817) (lf 1531274456545656852) (lf 141304224768189) (lf 548928)) (node (lf 8707709976289488437388) (lf 139103322218653) (lf 3522841) (lf 131956697071716))) (node (node (lf 9887797112474236461060) (lf 69823216705567) (lf 62129454243881) (lf 3162479)) (node (lf 120407194837147) (lf 1925327) (lf 69826438324271) (lf 125354795368476)) (node (lf 1306066984232058915) (lf 999917878962176150) (lf 210015244501054) (lf 16912449603)) (node (lf 1450033) (lf 105785658223678075989245982) (lf 3522857) (lf 1450033))) (node (node (lf 1187857) (lf 581699) (lf 132506789388489) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 663631) (lf 132507192107241) (lf 15301640232)) (node (lf 22542605918217) (lf 16846135515) (lf 3227907) (lf 15034081376)) (node (lf 97318457409680) (lf 1585320401457250336) (lf 3522881) (lf 97318457409680))) (node (node (lf 1237141) (lf 98531217785703672605851654) (lf 62129722712109) (lf 14227767303)) (node (lf 6375858207) (lf 101553310987325458780586000) (lf 1024085) (lf 131952938975276)) (node (lf 129205167038635) (lf 53332555702301) (lf 3244303) (lf 131955623329876)) (node (lf 105016045559979) (lf 130307766132963) (lf 3211601) (lf 105016045559979)))) (node (node (node (lf 22541666164741) (lf 12684992669) (lf 131407143526599) (lf 3391845)) (node (lf 18143619768341) (lf 8560262138234951729288) (lf 139104127590573) (lf 17046683672)) (node (lf 53328528744465) (lf 119311307415701) (lf 141304224653501) (lf 14227767360)) (node (lf 4228243495) (lf 139103053652125) (lf 3326235) (lf 131956831289446))) (node (node (lf 112711552966797) (lf 17114325179) (lf 62129454227529) (lf 3441009)) (node (lf 12550660251) (lf 5436448837) (lf 140203907735787) (lf 138548935098396)) (node (lf 55528357437477) (lf 123709622509781) (lf 1153061709118423230) (lf 117661166649416)) (node (lf 35737416605737) (lf 140202833862815) (lf 3457327) (lf 35737416605737))) (node (node (lf 3288473609) (lf 97926090784102505085681668) (lf 7449976939) (lf 3539325)) (node (lf 8117414157133615939732) (lf 1712335) (lf 9445818464107210014896) (lf 16912449576)) (node (lf 10920688686960707141640) (lf 14967070875) (lf 3326211) (lf 16107044943)) (node (lf 1548437) (lf 141302345441441) (lf 3227975) (lf 1548437))) (node (node (lf 1728667) (lf 126458200178887) (lf 62129722466349) (lf 10469212184)) (node (lf 12819095707) (lf 132506252353741) (lf 16980599019) (lf 12482773050)) (node (lf 1417261) (lf 68725718491165) (lf 3490065) (lf 125358687682646)) (node (lf 1548349) (lf 130307497681061) (lf 3539285) (lf 1548349))))) (node (node (node (node (lf 872488965) (lf 35738221912093) (lf 1062977070778040484) (lf 3195229)) (node (lf 46730922074117) (lf 12101532526851584983048) (lf 139104396091627) (lf 548888)) (node (lf 18144022470681) (lf 14698586323) (lf 17114816699) (lf 123157785346106)) (node (lf 90673421238059478307651596) (lf 121510733455517) (lf 3277079) (lf 125359358771296))) (node (node (lf 79791760605864921497911300) (lf 1564735) (lf 1071984270166769830) (lf 3359079)) (node (lf 1269787) (lf 876623) (lf 1957999) (lf 10469531676)) (node (lf 88521290514576) (lf 990909030104334484) (lf 1153060609606779068) (lf 16107044928)) (node (lf 12819243183) (lf 69825498701915) (lf 3178789) (lf 138554572243056))) (node (node (lf 9961593105864873607174) (lf 11806208975238779502624) (lf 66528037642313) (lf 3375481)) (node (lf 51129237069845) (lf 14027432133) (lf 8855513644349823500462) (lf 548904)) (node (lf 1368103) (lf 119311374647496) (lf 141304224686305) (lf 13422755912)) (node (lf 35737416572945) (lf 9371954918371161129118) (lf 3277119) (lf 35737416572945))) (node (node (lf 10805715081) (lf 125908377247941) (lf 16846266603) (lf 3506559)) (node (lf 2214846487) (lf 53331750395977) (lf 2056403) (lf 11543371820)) (node (lf 1400875) (lf 53332555817045) (lf 3178761) (lf 16913129596)) (node (lf 1564823) (lf 9445746396616225063072) (lf 3490121) (lf 1564823)))) (node (node (node (lf 4630618117) (lf 11658900734477227884572) (lf 1892455) (lf 3375457)) (node (lf 14295474325) (lf 119310502125765) (lf 139104127639725) (lf 14227767320)) (node (lf 18143888220177) (lf 1794259) (lf 1711436585126035516) (lf 12483231802)) (node (lf 8707709976289488486564) (lf 123709890928797) (lf 3424537) (lf 138553498501216))) (node (node (lf 24740957921293) (lf 69823350956079) (lf 66527500755045) (lf 3441003)) (node (lf 1270064576834289691) (lf 1794253) (lf 62129856897071) (lf 116558702215196)) (node (lf 2617548835) (lf 188022797295638) (lf 69826438225983) (lf 14227767363)) (node (lf 12819226791) (lf 69825364451415) (lf 3424553) (lf 139654889193596))) (node (node (lf 1433759) (lf 1441187619047604256) (lf 132506789404901) (lf 3473785)) (node (lf 85835946946058649289785356) (lf 15906611405) (lf 13577312605488510795824) (lf 14227767336)) (node (lf 10847144907794593103878) (lf 6376087579) (lf 3162371) (lf 14228774996)) (node (lf 91882494582086001678942224) (lf 53332690051153) (lf 3440961) (lf 91882494582086001678942224))) (node (node (lf 14027071633) (lf 1630279) (lf 15772442795) (lf 327687)) (node (lf 6375596059) (lf 53331750363153) (lf 991333) (lf 123156845821996)) (node (lf 58827831877675) (lf 53332555767885) (lf 3244301) (lf 123159530176596)) (node (lf 34638576050203) (lf 128658297356515) (lf 3244363) (lf 34638576050203)))) (node (node (node (lf 319495) (lf 103916399599773) (lf 1612345848116068390) (lf 3490145)) (node (lf 1302679) (lf 8560262142083443769540) (lf 139104396091597) (lf 16107044888)) (node (lf 53328528777233) (lf 121510599237843) (lf 139105067180221) (lf 13422362688)) (node (lf 4228259887) (lf 139103053717709) (lf 3195163) (lf 15301804132))) (node (node (lf 9887797121270329483268) (lf 11732696719070832476190) (lf 66527500755017) (lf 3285391)) (node (lf 12550643867) (lf 1925339) (lf 69826438291503) (lf 126454307012636)) (node (lf 1351717) (lf 972895731106496662) (lf 1720444884026638398) (lf 13422420040)) (node (lf 35737416622125) (lf 123710025195735) (lf 3391789) (lf 35737416622125))) (node (node (lf 1140957193) (lf 1613893) (lf 128108541542600) (lf 3219847)) (node (lf 85837127663781805736230924) (lf 647239) (lf 132507192107217) (lf 15435874344)) (node (lf 26940786647049) (lf 14832853147) (lf 3252619) (lf 15301640271)) (node (lf 131953275027628) (lf 1585320401323032608) (lf 3547567) (lf 131953275027628))) (node (node (lf 1269909) (lf 127008023060679) (lf 68726792478765) (lf 15301640199)) (node (lf 10805829787) (lf 101553901283135817486237712) (lf 827477) (lf 11543707692)) (node (lf 102266259734699) (lf 68725987057693) (lf 3260687) (lf 14228062292)) (node (lf 1126004373065261226) (lf 128108474425541) (lf 3244369) (lf 1126004373065261226)))) (node (node (node (lf 22541666230281) (lf 16980091053) (lf 131407143297191) (lf 3424613)) (node (lf 1261025489527685140) (lf 8560262142083443769480) (lf 130307497500845) (lf 10469310492)) (node (lf 53330676293657) (lf 121510330671253) (lf 141304224522429) (lf 14362001472)) (node (lf 7449468967) (lf 8265136760400524181660) (lf 3391773) (lf 15436021862))) (node (node (lf 112161729937549) (lf 17114325167) (lf 62129454227497) (lf 3457393)) (node (lf 14698373275) (lf 6241787981) (lf 140203907735783) (lf 139648446742556)) (node (lf 55528088969221) (lf 119311441764553) (lf 1148555359906676926) (lf 123158724870216)) (node (lf 26941055115281) (lf 140202699612375) (lf 3178801) (lf 26941055115281))) (node (node (lf 5435957257) (lf 97926681115943859833552900) (lf 7449960491) (lf 3359103)) (node (lf 8117414157133615939724) (lf 1695943) (lf 8892402629997261095088) (lf 17046683688)) (node (lf 10920940892388331929636) (lf 14698569883) (lf 3350935) (lf 16107823216)) (node (lf 1351829) (lf 9445746397716005191888) (lf 3342663) (lf 1351829))) (node (node (lf 115459056910484) (lf 1646665) (lf 59930162339885) (lf 327704)) (node (lf 14966579355) (lf 132506252353737) (lf 16980599003) (lf 109963645616186)) (node (lf 33538393350181) (lf 105181121517887267174711324) (lf 3178773) (lf 126458199326806)) (node (lf 35738222026797) (lf 130307766132933) (lf 3359063) (lf 35738222026797))))) (node (node (node (node (lf 4630585349) (lf 68723839311917) (lf 1044961022799544484) (lf 3277151)) (node (lf 1243039678521843716) (lf 12101532530700077023240) (lf 132507057873069) (lf 13422362648)) (node (lf 35736342749213) (lf 1745107) (lf 16846250171) (lf 125356808634426)) (node (lf 90673421238059478307602444) (lf 139103053766813) (lf 3326231) (lf 126458870415456))) (node (node (lf 1179785) (lf 35738356244527) (lf 1071983720075411622) (lf 3424615)) (node (lf 32437673631771) (lf 876635) (lf 62129856929895) (lf 109961632350236)) (node (lf 123156108132508) (lf 990910679573102740) (lf 1139548160517701820) (lf 983104)) (node (lf 11745452199) (lf 69825498701911) (lf 3227943) (lf 139654083887216))) (node (node (lf 1302673) (lf 1441187619047702576) (lf 66528037642281) (lf 3408249)) (node (lf 33537319477269) (lf 14832738501) (lf 9372026984762365821102) (lf 13422362664)) (node (lf 25841275035683) (lf 123159866687688) (lf 141304291885280) (lf 138551887888456)) (node (lf 62126769446953) (lf 9371954918370892693662) (lf 3350935) (lf 62126769446953))) (node (node (lf 11879456905) (lf 116561924391109) (lf 15906726059) (lf 3539327)) (node (lf 4228128799) (lf 62127843418185) (lf 1859795) (lf 13892943916)) (node (lf 25841543503907) (lf 68725987057755) (lf 3326217) (lf 17046683727)) (node (lf 1368215) (lf 15504023779) (lf 3539273) (lf 1368215)))) (node (node (node (lf 2483200005) (lf 12685107373) (lf 61029808136231) (lf 3408225)) (node (lf 1237015) (lf 128106595147973) (lf 139104396091621) (lf 15033171992)) (node (lf 35736342732825) (lf 1744981) (lf 141304224768237) (lf 138550948364346)) (node (lf 8707709976289488486540) (lf 139103322218701) (lf 3473689) (lf 139653010145376))) (node (node (lf 24740957888517) (lf 69823350956063) (lf 66528037642343) (lf 3539307)) (node (lf 10671595675) (lf 1925325) (lf 69826572574767) (lf 117658213859356)) (node (lf 2885984291) (lf 1540282755446259734) (lf 210015244632158) (lf 15301640259)) (node (lf 16040452263) (lf 69825364418591) (lf 3457321) (lf 16040452263))) (node (node (lf 1695919) (lf 1441187618913386528) (lf 128108608659657) (lf 3506553)) (node (lf 85837127537679366701088780) (lf 8707854109071898083468) (lf 13577312605488242360368) (lf 14362001448)) (node (lf 15503581351) (lf 14967087323) (lf 3187075) (lf 14362001487)) (node (lf 132503030849709) (lf 1585320401457348688) (lf 3473729) (lf 132503030849709))) (node (node (lf 14027202705) (lf 56630687899719) (lf 9224444023324234498218) (lf 524295)) (node (lf 4228112407) (lf 62127843385361) (lf 991317) (lf 125355869110316)) (node (lf 32438747488291) (lf 53332555767837) (lf 3162383) (lf 125358553464916)) (node (lf 1414164371881812010) (lf 1876069) (lf 3342667) (lf 1414164371881812010)))) (node (node (node (lf 581639) (lf 139100906021037) (lf 13208364209916567142438) (lf 3514795)) (node (lf 1761431) (lf 7969930299079227113608) (lf 139104396091565) (lf 983064)) (node (lf 53330676293661) (lf 121510599237829) (lf 139105067049149) (lf 647232)) (node (lf 7449485359) (lf 121510330736797) (lf 3244315) (lf 138553766936676))) (node (node (lf 95118293082253) (lf 12819325103) (lf 66527500754985) (lf 3375473)) (node (lf 14698127515) (lf 128657491869900) (lf 110621361574202983892762670) (lf 131951865233436)) (node (lf 24741763391523) (lf 999917878962077846) (lf 1153061709118554334) (lf 13893173320)) (node (lf 35737416622121) (lf 140202833862875) (lf 3522861) (lf 35737416622121))) (node (node (lf 5435957261) (lf 55531042054213) (lf 131957033566408) (lf 3391869)) (node (lf 121506572230797) (lf 778319) (lf 141303419314385) (lf 16107044904)) (node (lf 57727112224777) (lf 14967070931) (lf 3260675) (lf 15302516836)) (node (lf 131953275011216) (lf 123710025212121) (lf 3178821) (lf 131953275011216))) (node (node (lf 1728661) (lf 117661570236615) (lf 62129722662957) (lf 983047)) (node (lf 12819112095) (lf 101553901350691461298487312) (lf 25233924200) (lf 138550008840236)) (node (lf 128654538801323) (lf 51132995575837) (lf 3293455) (lf 138552693194836)) (node (lf 1126004373065261210) (lf 128108474425509) (lf 3342673) (lf 1126004373065261210)))) (node (node (node (lf 40133852274697) (lf 16980091037) (lf 1071984270166999238) (lf 3457381)) (node (lf 1261021641035644936) (lf 647245) (lf 139104127393965) (lf 94568469331996)) (node (lf 53330676293649) (lf 990910679573217476) (lf 139104127525053) (lf 15033172032)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 3440925) (lf 138553901154406))) (node (node (lf 647185) (lf 17114325151) (lf 66527500738633) (lf 3482023)) (node (lf 981886983952629915) (lf 7315529805) (lf 140203907735727) (lf 11543085096)) (node (lf 10773348923200854310916) (lf 123709622509769) (lf 141304359002353) (lf 125357748158536)) (node (lf 62125695672361) (lf 140202699612319) (lf 3359035) (lf 62125695672361))) (node (node (lf 5436219409) (lf 117111747322053) (lf 1630363545496281130) (lf 3383707)) (node (lf 8117414155484147122316) (lf 1827023) (lf 9445818464107209818288) (lf 102266124582956)) (node (lf 10920940888539839889416) (lf 16846119067) (lf 3449251) (lf 983119)) (node (lf 12684927125) (lf 8302034753247350751392) (lf 3375433) (lf 12684927125))) (node (node (lf 1220629) (lf 40136939708425) (lf 68726792233005) (lf 11543085080)) (node (lf 14966579351) (lf 132506252353681) (lf 16980598971) (lf 13893058618)) (node (lf 59927477723173) (lf 123709890978005) (lf 3277077) (lf 131955757547606)) (node (lf 35738222026781) (lf 128108474179749) (lf 3424599) (lf 35738222026781))))) (node (node (node (node (lf 1409392645) (lf 68723839311901) (lf 1062975421309026468) (lf 3318163)) (node (lf 1286293) (lf 12101532530700077006856) (lf 139104127639781) (lf 647192)) (node (lf 35736342749209) (lf 14698602707) (lf 16846119099) (lf 126456320278586)) (node (lf 130303739125925) (lf 123709890928845) (lf 3375385) (lf 131956428636256))) (node (node (lf 1155085) (lf 35738356244511) (lf 1908841) (lf 3506535)) (node (lf 50031738724379) (lf 12175328519692063703106) (lf 69826572574827) (lf 10469629980)) (node (lf 123156108132496) (lf 1761367) (lf 1153060608667254972) (lf 16912449600)) (node (lf 12819226795) (lf 53332690001951) (lf 3309863) (lf 16912449656))) (node (node (lf 1433745) (lf 1441187619047702560) (lf 62129453998121) (lf 3424633)) (node (lf 51129237020685) (lf 15906480325) (lf 1974385) (lf 647208)) (node (lf 56627600613411) (lf 123159866671304) (lf 141304291786976) (lf 139651399532616)) (node (lf 62125695639569) (lf 9371950412022486253726) (lf 3375425) (lf 62125695639569))) (node (node (lf 14026940553) (lf 125358017413317) (lf 16040943843) (lf 196615)) (node (lf 2080595991) (lf 62128917192781) (lf 16779067602) (lf 116559775957036)) (node (lf 32438747504683) (lf 53332555816989) (lf 3178765) (lf 17047347326)) (node (lf 12752044182) (lf 15772459235) (lf 3162443) (lf 12752044182)))) (node (node (node (lf 73735) (lf 12685107357) (lf 1612349146718330950) (lf 3440993)) (node (lf 47830836387863) (lf 119311039013063) (lf 132507057823949) (lf 15301640216)) (node (lf 53328528777241) (lf 51132995510293) (lf 141304224768221) (lf 139650460008506)) (node (lf 8707709974640019669132) (lf 123709890863261) (lf 3490073) (lf 126459138850916))) (node (node (lf 42334217805837) (lf 69823216705583) (lf 62129454243913) (lf 3309933)) (node (lf 102815008792731) (lf 1794255) (lf 69826438324327) (lf 123155772080156)) (node (lf 2886000675) (lf 999917878962176198) (lf 210015244632126) (lf 983107)) (node (lf 16040583343) (lf 105784551419033653416149022) (lf 3506473) (lf 16040583343))) (node (node (lf 113261375897744) (lf 565315) (lf 132506789404873) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 1695823) (lf 13577312604388730732592) (lf 15033172008)) (node (lf 15436464295) (lf 14832853203) (lf 3195139) (lf 14362992726)) (node (lf 132503030833297) (lf 1585320401457348640) (lf 3506497) (lf 132503030833297))) (node (node (lf 7674638256168252833928) (lf 98530627489893313900199942) (lf 1941613) (lf 1695751)) (node (lf 6375596055) (lf 62128917192721) (lf 1024101) (lf 126455380754476)) (node (lf 58827831861283) (lf 68725987057741) (lf 3211535) (lf 126458065109076)) (node (lf 1414164371881811994) (lf 13134568226422339960868) (lf 3178833) (lf 1414164371881811994)))) (node (node (node (lf 1122313) (lf 139100906021021) (lf 131407277777063) (lf 3539297)) (node (lf 14429708439) (lf 8560226109437932765320) (lf 139104127590605) (lf 16912449560)) (node (lf 35736342700049) (lf 121510599237781) (lf 141304224653533) (lf 1695808)) (node (lf 7449468971) (lf 139103053717661) (lf 3277083) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 12819325087) (lf 57731273269289) (lf 3408241)) (node (lf 120409073885339) (lf 1679437) (lf 132507192090855) (lf 10469965852)) (node (lf 24741763391493) (lf 999917328870719638) (lf 1153061709118554302) (lf 116561655005256)) (node (lf 62126769446959) (lf 140202833862871) (lf 3359023) (lf 62126769446959))) (node (node (lf 2214731785) (lf 55531042086981) (lf 1925227) (lf 3416479)) (node (lf 121508719730843) (lf 909391) (lf 9445818464107210014928) (lf 983080)) (node (lf 57727649128457) (lf 16846151899) (lf 3293443) (lf 15436734566)) (node (lf 1548453) (lf 123710025212113) (lf 3227973) (lf 1548453))) (node (node (lf 1269911) (lf 126457663258823) (lf 68727060930605) (lf 16912449543)) (node (lf 14966595743) (lf 132505178579145) (lf 17114833147) (lf 139649520484396)) (node (lf 128655344124075) (lf 68725718556701) (lf 3326223) (lf 139652204838996)) (node (lf 1126003273486385306) (lf 130307497681093) (lf 3391829) (lf 1126003273486385306)))) (node (node (node (lf 40134926016521) (lf 139100905906333) (lf 1071984270166999206) (lf 3506533)) (node (lf 1261025489527685128) (lf 745549) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 123705863954589) (lf 990910679573217428) (lf 1153060609606910172) (lf 15301640256)) (node (lf 91277957943850287122169894) (lf 1826911) (lf 3522845) (lf 139653412798566))) (node (node (lf 647199) (lf 35738356260913) (lf 66527500738601) (lf 3539313)) (node (lf 1286173) (lf 5436448781) (lf 140203773485287) (lf 12482723880)) (node (lf 15369347237) (lf 123709622493385) (lf 141304359002337) (lf 126457259802696)) (node (lf 35737416605713) (lf 140202699579551) (lf 3195197) (lf 35737416605713))) (node (node (lf 82209907429036952849055752) (lf 125907840344261) (lf 16040960235) (lf 3408255)) (node (lf 8117414157133615890572) (lf 1958095) (lf 9445818463007429755056) (lf 11543248940)) (node (lf 10920940892388331929608) (lf 9224371956933029675162) (lf 3482023) (lf 1695864)) (node (lf 12617810068) (lf 9445746397716005191840) (lf 3424585) (lf 12617810068))) (node (node (lf 15944596496389) (lf 44535120437257) (lf 110016382146554406048989228) (lf 12482723864)) (node (lf 14966841503) (lf 8265082710607389065360) (lf 17114816747) (lf 116560715481146)) (node (lf 90671650296583557193433100) (lf 139103322218715) (lf 3211543) (lf 14362280022)) (node (lf 68723839311931) (lf 130307497435301) (lf 3490135) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a3d6c2610639 0xf4a3d7c3670742 0x13a1b8c2e706e2 0x16ea08fc121023e) (w 0x17aa2ddc56d0ca2 0x415385510c82 0x1ec603e81de8bd7 0x1ece1bf838d0569)) (q (w 0x1b122fbc6570bed 0xad23dac73f086a 0x17423dbc3810726 0x18f430e47b98ac2) (w 0x15462a985508c3b 0xcc2b585538002 0x194c2b747bb81a6 0x1ef600080430a9e))) (q (q (w 0x34c067802d014a 0x1f0632485ca8f7f 0x1f1612387c38c8e 0x188a3e3c4ed0e85) (w 0x195c32a47c98cba 0x17223e5c5c90cab 0x5dc0c647cd8cae 0x124409f84028f9f)) (q (w 0x1f4e1b983ce8fa3 0x156e021855b0aed 0x22c0ef45778bb6 0x15b432885628fab) (w 0xc7a2b1c0430046 0xc0419747d7860a 0x1f6e32e85c68fb3 0x139a3eec46f0a41)))) (q (q (q (w 0x125c15a47df8606 0x1f8e1cb85248fc3 0x19923f2c3010661 0x2240ef47e78ac2) (w 0x157432384f48fd3 0x1fb6086824c8fd7 0xc1427347ef8372 0x1fce1d283ce8fe3)) (q (w 0x139a3fac6490c8d 0x192433047f789fa 0x197432d46258c4a 0x1ec05181ee8cc3) (w 0xdb408a83ce8ff3 0x1ff63f585ca8ff7 0x20060fc87ff848a 0x17462e887e70a61))) (q (q (w 0x7d232dc7db0cb5 0x196c29747db80e6 0x92a3f3c4a90492 0x18d2401c1c50ffa) (w 0x195431b48058cc2 0x185430946378a16 0xf3c403c5cf0c27 0x202e046807a9013)) (q (w 0x148a406c4f70a41 0xe2c18f480f872e 0x15bc32985e89023 0x1294409c043054e) (w 0x197431a48158956 0x205e330860a8c6b 0x92203ac07509cd 0x121c3f048198cb6))))) (q (q (q (q (w 0x206e29f871c8fc3 0x1ea30dc6490c35 0x1f342cd481d860a 0x207e24c85208f9b) (w 0x17242d9c6570b65 0x164e32985929043 0x13e43db48238afe 0x183a412c5210a4e)) (q (w 0x1254290455d8aba 0x186632b8618904f 0x14ea2cfc5610b3d 0xc14190441b8836) (w 0x20ae3e1824c9053 0x192a416c2730665 0x12ec29b482f8abe 0x20ce27b851e9063))) (q (q (w 0x20d616382c50a3d 0x100a2cdc6570b35 0x100232bc13f0932 0x69c027483787ca) (w 0x188e31a86229073 0x13e431ac4fb0569 0x20f6272831e9077 0x20e241fc2170a45)) (q (w 0x3d60fa81f701ea 0xc7a41cc3a50a61 0x14e2420c3970602 0x211629f8843876e) (w 0x211e38f848d0e45 0x7d2424c1fb0e19 0x17a4153484b841a 0x2136059881c8bd3)))) (q (q (q (w 0x1492427c273066d 0x984200485189c2 0x2bc11b81f490a7 0x1dc42a1876a815f) (w 0x3ec1ac83c290ab 0x16402b824a90af 0xb6416f84da80af 0x494022812880b3)) (q (w 0x120c2498634824b 0x7ca094c5270a46 0x117c26281af0352 0x7d41ac853a8c6b) (w 0x72417784ce90b3 0x153e329854e90b7 0x15362a685e7054d 0x120c42ec4930569))) (q (q (w 0x218612e831c90bf 0x14da418c4f71061 0xf9c200486389c2 0xc1c19748658902) (w 0xfa420e43b38766 0x120c26b4867896e 0xad2435c4b910d3 0x21b627d840104be)) (q (w 0x21be27d82630569 0xf94130844d0809 0x21ce22484f490e3 0x1ac434d82610d4a) (w 0x21d627686ab09d6 0xc8c3db84f909cd 0x1aa4182808910ea 0x13b435584e90d72)))))) (q (q (q (q (q (w 0x21d627586b107ca 0xc8a43bc3030645 0x10d427a48798112 0x21d643a86b30d36) (w 0x170a43dc2630639 0x10c11985730c66 0x170e32e85fa8467 0x159a2fdc38110ed)) (q (w 0xa9c01885e70ca2 0x20ea2f3c2e705de 0x21de0948521058a 0xf94139844d0841) (w 0x111c17482848843 0x21fe3e0858a90fb 0x13841f387b30a3d 0x163e30a858e8f67))) (q (q (w 0x13d404d88818c9a 0x221601c81909107 0x582443c1fb0489 0xe406f4889826e) (w 0x223601080a09117 0x2232447c2530621 0x9541884891821e 0x22560e2824c9127)) (q (w 0x163244bc11b0135 0x28444cc5ad0c7a 0x226e0e2802102c2 0x22760fe810d048d) (w 0x16aa44fc2e907a5 0x58412587c18f82 0x228e04088909143 0x13dc452c4ed0f51)))) (q (q (q (w 0x22a62258402914f 0x16aa455c13f03bd 0x1f040b045ab8c92 0x22be02387ce915b) (w 0x454415c82b09e9 0x157e2af85ac9163 0x79a2d6c82f0b59 0x63403b81a5034e)) (q (w 0x20be01c80dd0f9e 0x22ce06d807301bd 0x103a45ac4eb0f2d 0x77420348b784da) (w 0x125c13188250646 0x1edc41d84e309c2 0x1d9c27c88a70eee 0x209627b88b509ee))) (q (q (w 0x1ea245cc1c11161 0x10a412c4f7104a 0x704415456f8ade 0x15862b085909177) (w 0xc7a2c8c4eb0f51 0x98c43c48bd8112 0x1ddc3db883b09c6 0x13dc3b384f9114e)) (q (w 0x162e324858a8f6f 0x10a41dc10f07a5 0xe7c19b45bb8b76 0x23060dc882a917f) (w 0xc7a461c38106bd 0x1492462c3010676 0x21fc12648c788de 0x8340ef48c9813e))))) (q (q (q (q (w 0xa9e2f682a69197 0xc8c19283010689 0x15762ae85fc8bdb 0x12ec20e45fd879e) (w 0x233e11c8536919b 0x191e32386490c71 0x22ebc6410bad 0xca22a5c6510a96)) (q (w 0x11a40ba48d18742 0x2341cf833091a7 0x235e1f288cc91ab 0x100246cc4bb0a69) (w 0xba426748db88a2 0x8ec11e804e91bb 0x112421986d291bf 0x128c29747b58f6a))) (q (q (w 0xa6e00b829a91c3 0x238e1a8835303e9 0x218e25d88631199 0xcd22b9c6330ae5) (w 0x12fc29b433584e6 0x23962488408919b 0x7ca473c4b90a6d 0x14e2474c50502e2)) (q (w 0x1652475c351069a 0x154605480010aa2 0x13a2cac50503e5 0xf6a0e6c1cf039a) (w 0x73e1db82fb067a 0x16f220dc41b03cd 0x112c20e45bd8cba 0x23be1cf853a91db)))) (q (q (q (w 0x23c621f84450f21 0x15fa479c5030a75 0x10a2a7c0010a9e 0x9cc20e45738ae6) (w 0x215e16e885691eb 0xf12469c1a911a5 0xb741e043c585ba 0xf1e16e83c68783)) (q (w 0xf0a262c2df0989 0xb7c26143c385ba 0xbfe16c82fe8987 0x242479c23911e5) (w 0xb4417a40918022 0xbc616882f085eb 0x9c2137c01504dd 0x3c0114271802a))) (q (q (w 0x96612782588047 0xeba12dc24f04b5 0xb541d843af85aa 0x12d616b84b48763) (w 0x52a179c2d105e5 0x14f4435414b8026 0x230e18188c290d7 0x21622b1c00f0ac5)) (q (w 0xb7c31a48598a0e 0x22e610188b88c6b 0x226a2f3c2d10bcd 0x8043df489b888e) (w 0x15662ac80008f7f 0x22aac5550001 0x15c402140018aae 0x15b62b680428aaf))))))) (q (q (q (q (q (q (w 0x17a021c5750085 0x1684098405f8af2 0x15c62dc819e8263 0x11720cfc5b7033d) (w 0x18ac22e45758c5a 0x4c632e813088bb 0x17820cfc65d033d 0x18f431d45798c7a)) (q (w 0x15c631e85708b43 0x17fa2dbc6150bc5 0x185402f45b98c2a 0x177e32485de80bf) (w 0x16c22dac5d30b69 0x194431845b18ba6 0x15b6328856c8ba7 0x16fa2b4c6530ad1))) (q (q (w 0x194c30145bf8ca6 0x178e32985e88bc3 0x16022ecc6410bb1 0x19042d245818c82) (w 0x155631985548b4b 0x10a000c6070001 0x17142b240438c0e 0x16162e285848acb)) (q (w 0x15622ccc5c50b31 0x94413745598b8a 0x946128827084df 0x942137c2d304dd) (w 0xb6c13b425185a6 0x9d616d827484e3 0x230a13bc2db04f1 0x2ec0fb427989f6)))) (q (q (q (w 0x140c0f945c58a0e 0x2ec0fa45e98472 0xb1c19145ff8a0e 0xf9c27342c78596) (w 0x181e283835e8c07 0x2cc15a850503e9 0x11b230ac8e3072a 0x1822315c4bf07d2)) (q (w 0x138c18f46098ab6 0x1e0c21f86ce8c5b 0x18ce09c81608c63 0x18ee01582eb00bd) (w 0x1b7231ec87f0141 0x1a7a320c1fd0406 0x1926320869d03f6 0x18e2328c1c1099d))) (q (q (w 0x133a329c4cf0b56 0x127415a465d837a 0x148c29384f909f6 0x21f6010887c9187) (w 0x1ec2443c1b9110d 0xc3c1e947b18266 0x111c174888d050e 0x1394197430f8042)) (q (w 0xc3e08d830e91ef 0xa1a47cc2e71025 0x15e42c6428785ca 0x23ee38b82b485cb) (w 0x23f60b085b10bc9 0x23fe372885d0de1 0x24060dd802b0309 0x4c2481c36d079d))))) (q (q (q (q (w 0x111c0b0490582d2 0x46405049078042 0xea440949098036 0x1d7c461490b8746) (w 0x243624a85269187 0x17662ab85d904a1 0x139a487c4a90a5d 0xb8c48549118612)) (q (w 0x196c487491385d6 0x245e1148245122b 0xc4248cc3091059 0x162c187491b86da) (w 0x173c30985cb0bbe 0x25c1e1832e861f 0x24762e18586812f 0x92a48fc613079d))) (q (q (w 0x24860e2811b061e 0x248e08d810d0d5d 0x20e2492c45f0985 0x17dc44949278452) (w 0x1d6c15a48938b12 0x24ae24a849d1253 0x224c45148ff91fe 0x17ba449c08106da)) (q (w 0x22ca2a6c2f30a9a 0x13ec15a892d8072 0x25c199492f89f2 0x15ae2eb856a812f) (w 0x24c60a1808d03cd 0x2272499c21d0a45 0x6840bb49358452 0xad4164818f0322)))) (q (q (q (w 0x138427c84fb080e 0x86c09f84990a4a 0x14fc3c441778ebe 0x934114811b0f52) (w 0x156a0c7c1fb110e 0xbc04d82a7011e 0x1adc08680811202 0xc1c1ad877f01b6)) (q (w 0x9c3ae86750e5e 0xdb43df40db8692 0x14fc08681a18f12 0x5843d486b70036) (w 0x10c448b807d010e 0xf941fc879b03be 0x59c0b580db09ce 0x6140c082b502d2))) (q (q (w 0x11bc2868497090e 0x1d7c3ae86750e5e 0x17242d9859b03f6 0x63c2e585ab0b16) (w 0x13e443640db838a 0x1d7c06d852509c2 0x172c2d589070e86 0x100a1fcc1c5031e)) (q (w 0x14fc0d0486d83ae 0x1ea400d8149028e 0x10c448b816102b6 0x7ec3ae86750e5e) (w 0x172c2d585c90b36 0x20408681c5031e 0x1e6c1f2886c8343 0x146410e86b70342)))))) (q (q (q (q (q (w 0x36c29243f987f2 0x68445386b7043a 0xfe4226879b122e 0x172c2d589070e86) (w 0x36e0e281fb031e 0x1d20d0c1630305 0x77c1f284030a1a 0x12941a485ea80eb)) (q (w 0x133c26482b505ce 0x1e242378497090e 0x1ea4453853f0a4a 0x1d43cd8431122e) (w 0x1d7c3ae86750e5e 0x7ec0c785cd0b42 0x4dc09a8133038a 0x1d63b9869501b6))) (q (q (w 0x1ea429f891b0f11 0x94c040879b122e 0x100c20486b707ca 0x7ec03a8519043a) (w 0x7140c785c90bee 0x1dcc34a80db0266 0x13e4243852480eb 0xc3c1ee878887f3)) (q (w 0x1a543b987430686 0xa5400b80a08a33 0x14fc3c483410236 0x1e6c13b89170f52) (w 0xc1c1aa8519089a 0x133c27382b505c2 0x143424b83f107f6 0x71434a875f08de)))) (q (q (q (w 0x17342d085cb0b16 0x6bc2624341884e 0x50c04681e7084a 0xa0c0af809d04d6) (w 0x97c3cd87430042 0x101c15a891704a6 0x138427b84fb114e 0x1f41fc83410a4a)) (q (w 0x131c3af877303be 0x172c2ef85ab0b16 0x2762138695038a 0x59c11284ab033d) (w 0xdb405087bf02a2 0x1ea429f87891212 0x1d0c226879b122e 0x1adc0868081111a))) (q (q (w 0x4d403a809d043a 0x166c2c580db0266 0x63c2e385c90b96 0x1cbc0bb86f303f6) (w 0x1c2c3ae86750ee6 0x132203ac1c50d2a 0x276254890f100a 0x1e4a06dc75f125d)) (q (w 0x1dcc03a815189e6 0x86c06d852480eb 0x94c17082cc81b7 0x34c18883d3004e) (w 0x173c2cd85f70c26 0x2041b6889d0b92 0xad406d86b703fa 0x125429284f909f6))))) (q (q (q (q (w 0x46c385875f0436 0x5de246815081b7 0xbcc04885850be9 0x34c1e980a5005e) (w 0x228c44b8909019e 0x7ec08d808106da 0x5de0bb8524833f 0xd0620082c91165)) (q (w 0x11441388347012d 0x77a1a0c3410896 0xd0404383f18282 0x13e427d850d056a) (w 0x8740bb84e109c6 0x249c3bf819f0d6e 0x19842cd858b0c26 0x171c2e485cb0b9e))) (q (q (w 0x36c37981b9031e 0x14f43c487a90452 0x1dcc03a87a10a86 0x1d6385875f0d2a) (w 0x36e12f844d0801 0x107203ac0750e49 0x128c1ef83e1051e 0x8a4493852f0f12)) (q (w 0x614013806e82ef 0x1324265815505c2 0x8ec46f84a303a6 0x5dc3d485390a6a) (w 0xd543bf80a1002e 0xf9422684e7060e 0x198437984c70ebe 0x16842e485b30b8e)))) (q (q (q (w 0x162c44687430b9a 0x1c940e2824d0b96 0xed4481878882ab 0x1ea42518535073e) (w 0x1e6c21889170992 0x125c24382b502aa 0x20428f846f0ebe 0x173c30985cd0b42)) (q (w 0x148c0fc810d049a 0x1adc0a88725038a 0x556291821b043a 0xad4293849702a1) (w 0x55427c875f09f6 0x1dcc34a870b00ea 0x1d0c06d815082ef 0x1e6c2e5858b111a))) (q (q (w 0x245c0868081113a 0x1c9435b81c50452 0x5dc0fc821d0a26 0x13e427d8825056a) (w 0x1a543b9815509c2 0x55603a870b0ebe 0x17aa094c75f0251 0xb40bbc16902d6)) (q (w 0xd240c28181005e 0x124c3c982b50272 0x147c237848d0906 0x1d7c3ae86750e5e) (w 0x236a0c7c12903f2 0xad40a8819f84be 0x138427c84fb0a26 0x162c4468743031e)))))))) (q (q (q (q (q (q (q (w 0x9342e485cb0b66 0x1adc0dc810d0102 0x86c10e87250de6 0x5543d0812903f2) (w 0x1d7c34a877300ea 0x8c429840758e16 0x63e04386b882ab 0x71408d830f0499)) (q (w 0x1d603a87a68463 0x14c2147c229121d 0x1b2415a430f8452 0x1d603a86d68683) (w 0x14ba1aac851080d 0x552117c22f095a 0x160c04841558752 0xb5429643fb8ae6))) (q (q (w 0x153c04844c585ae 0x70c08b824a89e7 0x146624c85248a27 0x153e394853d0e45) (w 0x160e0da82250489 0x21460838227048d 0x21b616882d507a1 0x1e42401c4451005)) (q (w 0x87434e48978932 0xae418848a38436 0xb5c26648b38576 0x206c39448db85a2) (w 0x44007809e9037 0x246e1b183ce9207 0x221a497c02102b9 0x4fc3c149378452)))) (q (q (q (w 0x42440149398dd6 0x7f4458493b844e 0x7f408a8246927b 0x250608983d2927f) (w 0x2824a1c4ed00e9 0x1b7a4a2c01b022e 0x20aa4a3c1bd038a 0x11140e289498236)) (q (w 0x1bc424686ec9297 0x253e17d83e0929b 0x217244bc495112d 0x24a242ec7910eaa) (w 0x282494c48d092e 0x582085c01b0216 0x24a442e49518376 0x254e086882a90bb))) (q (q (w 0x123428f49558372 0x2566453852292af 0xf3c1bd83490569 0x128c2f0853b073e) (w 0x133c264856f05ce 0x11bc24e848b10b6 0x89430985a10a4a 0x193432586e70446)) (q (w 0x13d40fd81fd1006 0x7144a5811b1276 0x14f438c876b0ee2 0x1d2c33884f70a7e) (w 0x1d2c15a45e18e92 0x256e3fe89369277 0x12644aec6e70e32 0x17843bb84eb0eda))))) (q (q (q (q (w 0x24b6496893a92bf 0x24b4355810d1005 0x13ec38c86ff0452 0x1dda496c52509f2) (w 0x24b4373871912b6 0x37a496c7770dfe 0x6c401c888503b6 0x24d412586e70d56)) (q (w 0x46c32787b9126e 0x215438c84f50452 0x13e427d893b125a 0x17843bb895f0a4a) (w 0x46c12341db8dfe 0x1dac4a587708bc3 0x221629f853d0e32 0x22143bb821b12b9))) (q (q (w 0x76e37f81db03f2 0xfe429284fb1275 0x1da425188f4910b 0x171c33089270a5e) (w 0x46c44281f9048e 0x14f438c87770452 0x215424683e501b6 0x1db439b876f0ee2)) (q (w 0x10fc2248435088a 0x76e37f81db084e 0x125c442c4eb0ed9 0x148c27c84fb1276) (w 0x43445d492d8a4e 0x1b9c3f786aa92bb 0x7e410d821d0e32 0x24b427a864f0f72)))) (q (q (q (w 0x36c49d47ef8d16 0x12341f284f909f6 0x1cdc3b7877112ae 0x112421a84450eda) (w 0x1a2c0ed87ef087e 0x77a0edc0751286 0x1d8c15a47ef810e 0x250e498815e925b)) (q (w 0x57a4afc07703cd 0x4ac0af49618296 0x13b43ba496382c2 0x76e03a81db12cb) (w 0x4ee00c813b02c1 0x155a4a1c943013d 0x168c09e4967822e 0x168e00c8888827b))) (q (q (w 0x139a444c4ed0d95 0x70435e4969860e 0x25b63e1824492d7 0x1d603a81db1111) (w 0x1d4c39686731025 0x4fc10c87ee9113 0x70c08b824c92df 0x12c6258852e92e3)) (q (w 0x9124b9c4e900e9 0x9324bac1b50456 0x25e60dc89778236 0x25ee33486a31025) (w 0x25f625c84ff0a69 0xf3a09ec54b0279 0x22aa071c0e301de 0xd406f497f80fa)))))) (q (q (q (q (q (w 0x26061f287d0806b 0x139a4c1c28909ad 0xb9c40a49858616 0x205626784c905de) (w 0x40e0528103019d 0x24623f6c1c50fd9 0x4344464919812a 0x4fc47249878102)) (q (w 0x26261d2852c91cb 0xb8426b84a3081d 0x262e21b826d050a 0xc824c6c4c10a6d) (w 0x8e4473498f89ca 0x1ef2473c5050a82 0x1fc05047bd811e 0x6b426149918032))) (q (q (w 0x9be2bb826e9327 0x184c04d88d5079d 0x52413745778b1e 0x15ba137c411081e) (w 0x34c07480330ad2 0x2cc0fa40e9819e 0x163e0d281748823 0x14da166c2f70599)) (q (w 0x17320d5c1ab035a 0x42412348d58b42 0xc8c1ff8524932b 0x12341308836932f) (w 0x10d438486fb0e0e 0x22c44a584270892 0x265c43783229297 0x1c0c1c483f910df)))) (q (q (q (w 0x19240dc83051296 0x1bf445581df0dba 0x1afc33f86f90d3e 0x11244a9867e9297) (w 0x1afc13086fb0372 0xe4c30182b492a7 0x17ec18283230a2a 0x7e410d86dd12a6)) (q (w 0x1bf434f86f91296 0x13ac38284e90e1a 0x77c182886e8a2b 0x14541cb821d07f2) (w 0x13a4275870d0e0a 0x22b412645158dfa 0xc7c162826690df 0x252e0e28906915b))) (q (q (w 0x1c2a2bcc5790c21 0x226404f45158a2a 0x1846220802102c2 0x100244cc5cb0485) (w 0x1234290887709c2 0x1bfc276870a90ef 0xc0427345158a2a 0xcac48e809a92a7)) (q (w 0x92c29583d0923b 0x16842e5860f099a 0x111c050858d0b16 0x46c0e2802105d2) (w 0x2576324895c9333 0x145427680890dfd 0x266e1a784e68a2b 0x130a28ac5150e15))))) (q (q (q (q (w 0x13e4290499d835e 0x189c2dc8328933f 0x46c12545b9881e 0x268610d86dc8c4f) (w 0x268e27d83810a45 0x269617484470999 0x23e24d3c8070495 0xe0418f48f985de)) (q (w 0x26ae1f484e69353 0x92a4d6c3010639 0xc20dbc22b036e 0x9a24d7c56d0ace) (w 0xba41e849b1858a 0x26d610282449367 0x22da4dbc11b1129 0x157419449b98952))) (q (q (w 0x26ee099894a8abb 0x15de1b0807d0aed 0x27a4dec10f0fa5 0x204a4dfc24710fe) (w 0xcaa253c4ad094e 0xe8440949c1811e 0x47412649c3874e 0x8643ea49c58386)) (q (w 0x14c440b83ce938f 0x204618288109393 0x1782202c1330809 0x12bc40949cb8cb6) (w 0x2c6058835e939b 0x14d24b9c33f12e5 0x235a4e7c3b70a82 0x1412d48d78896)))) (q (q (q (w 0x273e25d89ce93a3 0x274e1cc84930a49 0x20da4c0c44b1301 0x14f441849d58896) (w 0x275e2d285569063 0x27662a585d504b1 0xd9e1b383a3079d 0x25a24edc20103dd)) (q (w 0x141c49649698a02 0x1d7c42f49dd89fa 0x1f863af87e090bf 0x16e613683a50b71) (w 0x14e2354c6a90569 0x22324efc3b50a02 0x8a439249e18236 0x14d2385c2110e16))) (q (q (w 0x5d24f1c2df05ba 0x70437349e5834e 0xd8429149e78e32 0x13f410881f493d3) (w 0x8ac259852e93d7 0x188e31184c893db 0x27be18280710645 0x1172456c8ad0641)) (q (w 0x233a22ec4a502d6 0x2cc06e48cf8a06 0x4741e949f18426 0x25419b49f385d6) (w 0x99c19143378612 0x1c6038831e93eb 0x7da4fbc4870a41 0x2ec15985ff13ca))))))) (q (q (q (q (q (q (w 0x1dcc180877e8bff 0x27e62e5824a93cb 0x26a4fdc7670569 0x122c29049fd90fe) (w 0x2806130832093ff 0x7da033c0670049 0xb9404f4a0382e2 0x10c40e2815a85cb)) (q (w 0x277628289dc940b 0xad2503c75f0569 0x1b9415a4a098dfa 0x18ae27f862a9417) (w 0x24a244bc8971299 0x122c4954929890e 0x253624689d49257 0x36a0cfc48f033d))) (q (q (w 0xf9445440db87ca 0x17fe28385fe9153 0x18ea214c4291371 0x1a9c4bd41138226) (w 0x1a9e12789d88c77 0x242a038c4e500e1 0x443de490b85aa 0x25ee16a89c28f7b)) (q (w 0x129a47cc2d111f1 0xb5448944a785ae 0x257605f895c9227 0x75240ac8db1029) (w 0x25720e9c1d3008e 0xe0428f41d582f2 0x263c200495d904a 0x270e27284009373)))) (q (q (q (w 0x11b2303c0b70c0d 0x12160b88485096e 0x2262319c4410c65 0x120449648998b56) (w 0xe944e449d5891e 0x17462e885e093b3 0x1482506c3051179 0x11942ca4a0f8906)) (q (w 0x284605b81f48b2b 0x6c04f4a138a0e 0x4fc4e34a158232 0x17b422889c2942f) (w 0xe444ac49c38646 0x13d42d6890692b3 0x18401d45ad888a 0x1e8201dc0d901ba))) (q (q (w 0x28663d487890a82 0xb2e29082cb0a45 0x1dca50dc4fd101d 0x2876365876d087e) (w 0x278a50fc0ed0135 0x1d8a4f1c4f70a7a 0xac427484eb10ba 0x53c0f3485d855e)) (q (w 0x288e18283229443 0x1d3a42ec85d0ebd 0xa44133474f866e 0xff6191831f07fa) (w 0x2cc20881e300f5 0x23de47b8424944b 0x7ca513c13f1195 0x28a602682b102ea))))) (q (q (q (q (w 0x1d3a515c11b0d11 0xd8451583cf074a 0xb6c16e84fd0a4a 0x28ae10d875110ba) (w 0x28ac37e89270e9d 0x1d9c3a882db05ba 0xb6e3ad876313c6 0x289a3a7c07303bd)) (q (w 0x24f435449e3810e 0x6c41c483970ea2 0xaa416f84dd0a4e 0x217415782b105b2) (w 0x13a43b184ed0e96 0x1d7c3ad84270e2e 0x24dc16d86e49457 0x193433087b90c26))) (q (q (w 0x150c27a86430c9e 0x1bf43ad84271456 0x1d8c3db871709fa 0x1d7c275875509d2) (w 0x136c32b81d085b7 0xb6416f86c905b6 0x21743ad804d0092 0x13ac3aa84e90ec6)) (q (w 0x22c216dc4e10ebe 0x6e41018059084e 0x1fa409f86e503a2 0xe5c3a886a90d92) (w 0xb6c29085250a86 0x13402482b10552 0x1d2c42e875b055e 0x1d54274876309da)))) (q (q (q (w 0xb6e38b875f09d6 0x1374182851b07f9 0xb7c0ee81d100b2 0x13402482d90552) (w 0x13b43a5885d0eb6 0x1d7c27487630436 0x6e421a88b080b3 0x1aa40fc87170d92)) (q (w 0xaa415782b1043a 0x13a43b1821b0dca 0xb6c02c88a90eae 0x1d7c27587550eb6) (w 0x1d8c2a1875110ba 0x1663af875b09d2 0x86c02c81d109b9 0x12416c82df05b6))) (q (q (w 0x1d8c42e875b009a 0x21ba024c75f09d2 0x61c46540598266 0x13f42908a2900e6) (w 0x282427e81f503e6 0xaa43b385470452 0x88c26382af0562 0x13d432787b90c4e)) (q (w 0x1a2408d882b03f2 0x1240e284450ea2 0x13dc29d42db8ebe 0x189c11182db07fb) (w 0x71416e82df0d12 0x13d432787b90ea2 0xb6e3af8049088a 0xff616e82df07f9)))))) (q (q (q (q (q (w 0x76c4a58133138d 0xf744b987350d12 0x7f437286a90722 0x1ee42d88245110e) (w 0x13d4401864f0202 0xac416c82dd0552 0x1240e28445055e 0x1bf43b182db0ebe)) (q (w 0x1bf6276875e8dcb 0x12b40a5c9d70295 0x13240af89630952 0x149439a846f0042) (w 0x16c433782cf067e 0x13d432585a10c9e 0xb3e3af8049088a 0xb3c256c6fd0e95))) (q (q (w 0x434354839107ba 0x200c0808107022e 0x13f447987670d12 0xb7415482df0dca) (w 0x71415782b105b2 0x1d8c16d875f0092 0x1240e284451002 0x84450440498ebe)) (q (w 0xac415782a90452 0x5d40c387e8859f 0x13415883890a4a 0xb3c25684fd03e6) (w 0xff43b382291412 0x88c15882af0552 0x1c5c3b1804905b6 0x32406283ce8093)))) (q (q (q (w 0x31622284f4809b 0x3262aa857d0109 0x1263af84e90091 0x1b22154c1c50489) (w 0x15642ed40498092 0xac63ee84c8855f 0x932167c2ef1281 0x22ea0e4c11d0392)) (q (w 0x142b142d98236 0xb7610a852485b7 0x1f6404b834d00e1 0x1394139833b105a) (w 0xb7e1848a2480e3 0x1e8427e84950a49 0x1aa21eec7a70de6 0xff61cb83810726))) (q (q (w 0x1ae41ca83831259 0xaec1e844ad8eea 0xe5c3d342bb879e 0x1e4a2aac7730d6e) (w 0x1e6c3bf87430842 0xf0c07f81f48843 0x158e28282b310ae 0x1f6404b835709cd)) (q (w 0x1dcc3a1827300e2 0x1c63cd877f13ca 0x25e05488230121 0x281c1abc4f913fd) (w 0x15f6461838d06fe 0x281a2edc3070c0d 0x1eb2337c4f909f6 0x141424246898676))))) (q (q (q (q (w 0xe4c50343e987d2 0x85c50d44858702 0x15f62be86f28d93 0x139c2828507140d) (w 0xad2372c3e504c6 0xcc237ec04911c6 0x12408f471790ae 0x13e024804e823f)) (q (w 0x1eca07ac04901e9 0x1240e647358092 0x1d2e02488de839b 0xad230ac0490c29) (w 0x12443b42b58092 0x1d4618086888093 0x218c25d81e10845 0x10041f382b483c3))) (q (q (w 0xe4c47d4755862a 0x1d6e27f82b48eaf 0x25da3afc4bb083d 0x88c47747638382) (w 0x1ece076809e8ecf 0x1f763b583910d55 0x53a400c825101d 0x9c419748238356)) (q (w 0x12f625e804e90bb 0x1d2c29c8537077e 0x218e222882a877f 0x146243bc53d12ad) (w 0x140c27348cb843e 0x218e0e2886291bf 0x135a0abc1570499 0x1e8a477c4bb089e)))) (q (q (q (w 0x281a4a0c53f0a82 0x25ce29182cb0702 0x1a224e3c19f140d 0x1df449483010702) (w 0xf94226894d10a6 0x125c419468984c2 0xad24ebc3931253 0x10fc39e4a0984c6)) (q (w 0xe344944a1b8892 0xce450489ac9253 0xe4c1c089fa944b 0x28ae24b82b49453) (w 0xff42564a2d890e 0xe4c15a43fd861a 0x28c629e8522945f 0xa2e18f828b0645))) (q (q (w 0x101a519c4ff0c05 0xe645034a35890e 0x39c04b4a37870a 0x28e62458a06812f) (w 0x28ee27b853f0a69 0x96251ec9df140d 0x8a428a456b8ad6 0x26960e289a4947f)) (q (w 0x932520c3c10a75 0x115c4bd4a43900e 0x291e3018a08948b 0x253413a828911dd) (w 0x281a144c8d7091a 0x1b426c48ef870e 0x8542904a4989ae 0x20d403682fe9497))))))))) (q (q (q (q (q (q (q (q (w 0x253447a84d709b2 0x281a036c3e50896 0x1042526c48f0902 0xeec29d4a4f8a06) (w 0x13fc4664a518a02 0x294e2448406919b 0xa22036c48d00d9 0x4c0a542898a7a)) (q (w 0x52e059807a8027 0x26aa420c08b1081 0x1c5c03d49ab89f2 0xcda38bc309012a) (w 0xc2404a807b10ae 0x295e42f852494ab 0x24fc32dc65b124d 0x13c43d34a598452))) (q (q (w 0x6e440c892694b7 0x86c10886f30a2a 0x253240cc1f90e16 0x4241e74a5d84ca) (w 0x149424a854694bf 0xb1452e4a618a46 0x29960dc88b094c7 0x26522ecc2d30bb1)) (q (w 0xd8c2f14a67845a 0x14621b1c3cf0576 0x13a43d54a69842a 0x29b6274872694d7) (w 0x2592537c4e90db1 0x13b43b5496589d2 0x29ce0dc824c94e3 0x7cc0d2c1a5029d)))) (q (q (q (w 0xe1406c4a7583ce 0x1234228840294ef 0x4400a832c94f3 0x29961018a64865b) (w 0x1494291848d0a8d 0x14c412083ce94f7 0x292e27e8a4a8483 0x64624881cd0321)) (q (w 0x242a53ec3850569 0x29fe29789ed095e 0x2a0627484eb0f29 0x104a541c6130c99) (w 0xe8c48d412b8256 0x246e17083d28827 0x20a2542c20314e5 0x13a43ba482984c2))) (q (q (w 0x2a2610686f4950f 0x11b23abc3810ead 0x165451b4a8b87ce 0x2a3610b85230a42) (w 0x1bca547c4ed1109 0x52a548c1b91156 0x5443b9414b8612 0x2a5610d88aa9527)) (q (w 0x2cc20884e300f5 0x108e0a18422952f 0x2dc53b4a998946 0x26d60dc89b494ef) (w 0x1ed43cd84370e85 0x94615782509537 0x13ec157ca090645 0x29ec1fc84e3153b))))) (q (q (q (q (w 0x100416182fe953f 0x6e4101824485ff 0x11341f286569543 0x70c088824a8caf) (w 0x7144d389b29547 0x2a961c08a2e934f 0x151a553c05b07a5 0xe943fd4aa990be)) (q (w 0xf4c02a80cc9557 0xe14241893a80ab 0x2ab629182cb0a42 0xad2557c4a70a5d) (w 0x18b45304ab18906 0x45410182469567 0x29de10b8a76956b 0x14ce16b82d50a65))) (q (q (w 0x474125805d07a5 0x297e1d48a5e80bb 0x10e423a82e90ca1 0x194618189a88873) (w 0x2ac24d4c3e71469 0x14141574a358926 0x902157c4e30a0e 0xe8c29842418746)) (q (w 0x13f410b84108747 0x2ae630b83d2956f 0xe6455dc49d0a49 0x2afe1f38402957b) (w 0x129a53ec39914f9 0xb9c1e94ac18752 0x16ec0e542e786d6 0x122c0b8818a8397)))) (q (q (q (w 0x255c531894c8317 0x13f410b8aac8b77 0x2ab600c80a094c7 0x2b062978ac10a61) (w 0x17d241fc4fd107d 0x9fc17980230aca 0xf4c050805b1166 0x125c29240238622)) (q (w 0x2b0e27686948acb 0xb2c1a985950569 0x8444f585210a46 0x143e28781da958b) (w 0x2c16081b901d1 0x934123897512e2 0x17dc2e580d30622 0x2042c4858b0b36))) (q (q (w 0x176e1c285da92eb 0x1e6a563c4ed0ce9 0x112c276872f14fe 0x2b1c29784a309b6) (w 0x13b403e8a909593 0x19942b080a11597 0x13b43bf4acd8236 0x12345668ac8959f)) (q (w 0x46c12581c30362 0x2b4e27686f295a3 0x2b4456ac4ed1525 0x2b5e170802105c6) (w 0x197c2fb8acb0621 0x114426d84a30a5e 0x2b540d8848d0f8e 0x17bc56b82f30572)))))) (q (q (q (q (q (w 0xf3c1e9856d05c2 0x21b456384c714be 0x46c12581c3036a 0x135403582fe8f8f) (w 0x13f42988ad103b6 0x29ec566852709c2 0x46c1258509091a 0xd8456a827b0042)) (q (w 0xbfe56187c706d6 0xd8c24a84570f9d 0x184276872f0de6 0x7a40ed8127008e) (w 0x16fc2b6820b01c2 0xf4417985f10bde 0x38643684c70a12 0x1b8439c898110b9))) (q (q (w 0x1f445054363868e 0x13ec1b18451033e 0x29ec1fc84e109c6 0x281c043882e86c7) (w 0x1254530845709f6 0x13b439786f31216 0x15cc2e0820b03d2 0xdac17f80e10752)) (q (w 0x6d40e187c706c2 0x178412581b10372 0x21b456380bf0a12 0xcc2070cac30236) (w 0xe7c1d2877f0612 0xd1c04f808d0a62 0x82e08d827b0042 0xd8c3e883e7146d)))) (q (q (q (w 0xbfe3a184510de6 0x17bc2f184b10ad9 0xb7a1a3c2f30be2 0x1f40fd851509fa) (w 0xafc15e88b3030a 0x10840a384f285bf 0x285404181590286 0xb7c1a389090036)) (q (w 0x2b1c26383ed05fe 0x17dc2d9841310da 0x16ac105872f0b92 0x297c2e386610b16) (w 0xe943bf839f07a6 0x172c276811b079e 0x13b45498ac301c2 0xbfe17f8a9285bf))) (q (q (w 0xe7c1d282df0372 0x13b4105811b079e 0x171c33085cb0b16 0x271a16fcac301c2) (w 0x29ec1fc84e109f6 0x1d0c16f83611526 0x19842c584ed0416 0x2b0c07085c70b96)) (q (w 0x1f45488a9281c3 0x92c276856113c2 0x46c07086170f72 0xe9417f420b9586) (w 0x6e41058531073e 0x19843dc824b09da 0x46c070860b0c2e 0x13b436b40e19586))))) (q (q (q (q (w 0x295a070c0e10417 0x5da16fc4fd0bb6 0xa60c281810052 0xbfe4618357146d) (w 0x297c1e982ef155d 0xb9c20985c70cc2 0xd5e08d85cf0c26 0x11bc56081fb0051)) (q (w 0xd8441f85270a2a 0x184c20982e706ae 0x17242e786610b66 0x70408d824b0b8e) (w 0x19d43d082ff0de6 0x151c276875d0e5e 0xd1a014cac301c2 0x2b243c940e184fe))) (q (q (w 0xd1c36b81b11126 0x131c33a872f0eba 0x104c12586f3092a 0xb8402e8a5f0ff6) (w 0xd5e08d836d07a6 0x165c3cd89ed0ae5 0x33404680ab109e 0xd3c2b0859f0136)) (q (w 0x22cc1cd87430bf2 0xd5c15b82e3057e 0xf4c02e839f0efe 0x104c3fd8aab14be) (w 0xdb404086750eba 0x2ae35b89350236 0x29fc3cd89811525 0x239215fc6750e5e)))) (q (q (q (w 0x1d0c12b879308a2 0x6540e58021057e 0x94c4e4852f0752 0x17dc050831100ae) (w 0x2ac30b860d0ac2 0x24d428a84fd14c2 0x19d43ae811b0496 0x1adc1b68ac30102)) (q (w 0x131c27686f30052 0x16c45980e080af 0x2842098a5f07a6 0x17dc2c586130622) (w 0x15c2e485cb0b9e 0x19d4397875d0236 0x1adc1b68ac30102 0x15e263802909da))) (q (q (w 0x8c2f781b50ad9 0x14459827f05e6 0xc4452f83d300ba 0x17dc309824b0142) (w 0x197c33187b90ac2 0x46c26380570cca 0x2b0c04086750eba 0xa427686b706da)) (q (w 0x8e0e286d6800b 0x129a02bc11b0496 0xf4c173852f00b6 0x184c050841314be) (w 0x15c2e585cf0b16 0x20433a872f0236 0xa435b836d1586 0x15e27680050f42))))))) (q (q (q (q (q (q (w 0x17444f81c505b5 0x6dc050831114be 0x15842fb86130496 0x199432f86630f72) (w 0x46c00287a100ae 0xdb456180810eba 0x1601484ed0d6e 0x15e13f8ac1068d)) (q (w 0x297c1e982c10056 0x34c18880a10826 0x166c2fb858b0c26 0x17242e585cf0cc2) (w 0x141018ab50b8e 0x19d4397875d0236 0x1adc1b68ac30102 0x582002c02909da))) (q (q (w 0x1e4c2af89811536 0x844f088930b1a 0x332014c27b0102 0x15842cf89910066) (w 0xa411f89748067 0x2043ae811b13c2 0xbcc0198ab88053 0x156c2b685f50ace)) (q (w 0x166c30780548067 0xcc08585890b16 0x151c26386d70052 0x1adc15b82cb0102) (w 0x28c1a98a370736 0x23a427e89eb14c2 0x13b43ae85150de6 0x8ac11682290446)))) (q (q (q (w 0x2b0c08d8ac7000a 0x145455b86b68053 0x88c014836d09da 0x7ca014c0050452) (w 0x104435b403389fa 0x16e27e808100ab 0x80c12687cd019d 0x28c08d805b00aa)) (q (w 0x1b5c0dc84fd13d6 0x8a411184ed0a2a 0xa60148ac3000a 0x2aa202ac003135d) (w 0x27ac5468525016e 0x13b428a86b709fa 0x88c014836106da 0x15a002c0050452))) (q (q (w 0x28418888b3049e 0x17dc2c589030a66 0x171c2e485cb0cc2 0x2722014c3d30826) (w 0x2a9c05040578752 0x172c2e7858b0c26 0x70c2c589f880b7 0xa202ec11b1212)) (q (w 0x173c309811b00ae 0x2ae55a805b0053 0x2aa070c4ed0d6d 0x2ae1b680810236) (w 0x38410d8ad3147e 0x14561821d0422 0x65630483ae800b 0x140dbc4ed0f11))))) (q (q (q (q (w 0x72e4fe824a800b 0x137211fc3990ac9 0x259452d42579236 0xafe27687a684ff) (w 0x1ae416dc4e90d6d 0xd5e27882be869f 0x582002c00504fd 0xcc213fc0210892)) (q (w 0x2ab21b1c309012a 0x441fd40838106 0x14a4186800486d7 0x54c0148626800b) (w 0x21c35b415380ba 0x8443a789ea8733 0x13c411182bf0266 0xebe1148515000a))) (q (q (w 0x9543cd89810f25 0xd1c37987a114fe 0xf3c276824f1166 0x14cc120831107a6) (w 0x71433085f70c1e 0x161c2c4858b02f6 0xa405085e10c4e 0x46c563815300ae)) (q (w 0x13b41cc402980ba 0x77c03e802906da 0x141d78ac30266 0x1bcc05580e0800b) (w 0x1410d821d09da 0x2b0c1d784f1057e 0x15ba002c4ed0dae 0x140db4029822e)))) (q (q (q (w 0x1761088a8880af 0x17602e89a10e19 0x2ae21984370dad 0xdfc503885f133d) (w 0x147a0a9c129071a 0x217c503817b871a 0x24c056807a8483 0x8a40fe87e680f7)) (q (w 0x2b641a82688127 0x7608b801d1191 0x45e262880511b5 0x93e4ee8a111259) (w 0x261a12ac02102bd 0x9a6086837712ea 0x259a15fc96312c1 0xdfc15a4347820e))) (q (q (w 0x24d21d7c48306ef 0xad21fdc98710fe 0x124c15a441389f6 0x243c31284288843) (w 0xa608380288963 0x72a083c46107d5 0x212a262c10d0102 0x289a26aca7500ee)) (q (w 0x14ce37985150732 0x8140ff855f840e 0x159e01c89f08acb 0x27a2c6c96f0de5) (w 0xe3c44545979262 0x83c474818f049e 0x20404d418f8d72 0x444126424f821a)))))) (q (q (q (q (q (w 0x170605d82b48b7f 0x19ea2fcc44502bd 0x9d2304c695088a 0xb24133460f889a) (w 0x197e24689d48c4b 0x28c2331c53f1251 0x542ec474f89ee 0x62e10a818a802b)) (q (w 0x298a10ac21f1579 0x87c17f45d98d92 0x54e2a1815285ff 0x2a32029c05300a9) (w 0x46402d405589fa 0x85e10b82de80b7 0x14a16fc47108b9 0xdd45574053801e))) (q (q (w 0x17fc3f0436986d2 0x1176108883706eb 0x14940fb846f0341 0x34c06583610146) (w 0x28c06840cb89fa 0x58c29281f706c2 0x4cc480817f08de 0xac065807d03be)) (q (w 0xae10884fd0222 0x52a065c3e51221 0x257c4f540d1812a 0x84427e81f3034a) (w 0x8a428a822306ae 0x139c1f281508223 0x88c0a5c9eb00f2 0x13b4088835709fa)))) (q (q (q (w 0xf9418487f68223 0x16941a341a182a2 0x14520d2c943057e 0x92a088c2290222) (w 0x2b0c0e2810d122a 0x1bcc1cc80348f8f 0x11bc04e40358d6e 0x1f1c35b83910a4a)) (q (w 0x10c40888057038a 0xd5c10884fd0f36 0xe4408081da813b 0x7f43dc86b70496) (w 0x145414789170cca 0x1424186879b013a 0x44402b81c506ae 0x1f1e1f28a92813b))) (q (q (w 0xd5c27e814b0139 0x94c1b483108297 0x54432b844d08ba 0x17dc2c589870e86) (w 0x17242e5808f0cc2 0x20412581cb0b8e 0x1cbc33a81c5021a 0x127a22ecac306ae)) (q (w 0x36401b80791356 0x1494263808701be 0xde0bc84fd0422 0xdc3f0808714ed) (w 0xe4408f8525006a 0x13c028845d0d6e 0x1dfc0a58237046a 0x13f404e811100ae))))) (q (q (q (q (w 0xd5c0d083570422 0xb040694035813a 0xeac1b484a70622 0x162c298852f0216) (w 0x23c330859b0bee 0x72c2e385c90b96 0x43444e81fd0102 0x107a01bcac3038a)) (q (w 0x5441f284250c1e 0x171c330852f0946 0x40408f824b029a 0xdc35b839103b6) (w 0xd5c284830d0efe 0x1cbc33a8057038a 0x79421240378a2a 0x128c19a832f09ca))) (q (q (w 0xcf4298852f073e 0x171c3a1866104e6 0x15c561889d07f6 0x27401a80370a2a) (w 0xcf447b414b8222 0x1ec4483415184e6 0x128c0a88743111a 0x16ac298852f073e)) (q (w 0x171c2e586610b16 0x40408f824b029a 0x1adc10e839103b6 0x27401a80370296) (w 0x7141ab8509061a 0x13b408880571586 0x11ac1f540358dae 0x2762768034806f)))) (q (q (q (w 0x4343f6896b0499 0x39e073836a8223 0x141c08fca090639 0x103a0a5c4e30a0a) (w 0x1b94138414d8a56 0x6860e185be82a3 0x29a20e5c54312ad 0x13f416e41e589fa)) (q (w 0xcd61be88ee85bb 0xa1219ec08b1021 0x17f21b4c3d10af2 0x21ba20fc8d106ca) (w 0x534194445d8372 0xecc3018a24829b 0x205c4de43b38602 0x2732253c3a51312))) (q (q (w 0xda42dc82e305d6 0xe941368437083e 0x141e2478400883f 0x159a0a5c14b0765) (w 0x84c5098a07071e 0xece27787a68427 0xbd62b685ef05e9 0x1e4a295c6250645)) (q (w 0x23a410943b38766 0x81c37986b70732 0x1172109c1f9040a 0xc14295445d8272) (w 0x8641c5808b01be 0x159e080810d0d6e 0x2a5a2bcc3391179 0x2342c5888d00fa)))))))) (q (q (q (q (q (q (q (w 0x8412688c90b96 0x281a2dfc20f0dae 0x104406c8505071e 0x404043820f0166) (w 0x83c0dc8a130b7e 0x84c13486b70a66 0x1b5c1d9875d0cea 0x1dcc3d3822303d2)) (q (w 0x1e22134c7430d2a 0x9a63b98269000a 0x1e6c54d826d0299 0xc0c372414d8e86) (w 0x56425b84051412 0x111c0a1841d0f42 0xf940d281e7084e 0x162c2d5814d0816))) (q (q (w 0x171c2e585c30f92 0x434464824d011a 0x88c010875d0cea 0x1dfc13a83b30456) (w 0x5360dc87430d2a 0x27bc20885051411 0x22c1078a13152e 0x22451341a58716)) (q (w 0x26b40a8814a871f 0x180a0a5c3390602 0x52c19a81518a0a 0x1adc0a6814b8602) (w 0x1bcc3d38213034a 0x5361d98223071e 0x128c3d083e511d9 0x107c4c489b30f36)))) (q (q (q (w 0x1cbc3bf8275074a 0x84e3a1875d0cea 0x2a6c1b086e50bd9 0xc041b5894313e6) (w 0x278403e8213064e 0x19842c585ab0c26 0x23242e385cb0b9e 0x8143c4811b12ee)) (q (w 0xe3c37981b9029a 0x1a5401087a70eba 0x8ac11682230e86 0x53636b82690766) (w 0x84e3d384f10ee5 0x56421384231535 0xa9a0acc13512c6 0x60a134c47d08e6))) (q (q (w 0xde406382a708b6 0x2842ac82690a16 0x31e0dc810d1322 0x22c0d281e31099) (w 0x128c0ac80c70d6e 0x14c429787890756 0x19542c585ab1072 0x17242e586610b66)) (q (w 0x1cbc0dc89b50b8e 0xecc3d3875d0cea 0x1a543bf82750042 0x18f412341a58e86) (w 0x14cc513810d00fa 0x841d981a50de6 0x6963a1869503d2 0x142a153c2050abd))))) (q (q (q (q (w 0x1e241b9836704d2 0xcc404883390b0a 0x234298839f01de 0x843ae872f137e) (w 0x198418083270e86 0x184c2e486550b8e 0x4343d389b50b9e 0x34435b43318d2a)) (q (w 0x162c4f0833100fa 0x52c3c489b50b96 0x1e9c0f482a7034a 0xcd634a87430766) (w 0x289c2c5807d13c1 0xcd42f086f30b96 0xa9c0d2814b0f12 0x1a541d987a70e86))) (q (q (w 0x1b5c0a6821303d2 0x1c13481848297 0x2a42a88599001a 0x164c05440078142) (w 0x7b40b380070052 0x128c0ac80c703de 0x14c429783ad0756 0x16cc32a858b0b56)) (q (w 0x17242e585bd0cc2 0x8a40dc89370b8e 0x28c40e400783fe 0x162c050807d03de) (w 0x171c2e5808d0b7a 0x84086889d137e 0x3634a81ff0452 0x34014ca170d6d)))) (q (q (q (w 0x1dfc13a80070de6 0xecc3ae86750e5e 0x1d0c34a86d70042 0x84c3d3814b0a2a) (w 0x7fc1148330800f 0x145436b8213000e 0x652006c7a70296 0x59c4df801d0236)) (q (w 0x7b41a5809701d6 0x1984006853103de 0x6e449b85c70b7a 0x1b5c010875d0cea) (w 0x7fc11487430d2a 0xc9c3d3814b0a2a 0xaf42f1400d800e 0x70c02f857f0a16))) (q (q (w 0xdac04880c30182 0x116c08689bf0142 0x7b405280a7032e 0x19542c5852f03de) (w 0x172c2e785bd0cc2 0x1cbc44e85c70b92 0x1d0c34a80210eba 0xc9c3d381ff0452)) (q (w 0x1c00686f30052 0x1b5c0a585150426 0x226431940078766 0x86c486400d8372) (w 0xa64e58926803b 0x138c27c84fb023d 0x25e0fd800c80bf 0x2a621484a90c45)))))) (q (q (q (q (q (w 0xc8c060c2c704cd 0x107404484e50187 0x11bc0e280a90f36 0x149431a87a108aa) (w 0x9d43bf821102a6 0x1e4c3a186d70882 0x13f42948a930712 0x2a640af40a9800e)) (q (w 0x172c33085ab0a5e 0x159c37940c78b8e 0x1e6c06388870496 0x1e8422a81c50962) (w 0x1a5401082750efe 0x1e4c3a186d70882 0x2a428a82291526 0x1adc086800c818f))) (q (q (w 0x8400e821d0de6 0x31c2a1815303f2 0xe2405485150452 0x1d0c34a86d70f26) (w 0x26ea006c0071526 0x185c38581df0b62 0x26644d989a700fa 0x46c36b8743000e)) (q (w 0xd8448f40a98d2a 0x217c0ae85250b5e 0x50c0ef86510266 0x27ac03b81e70112) (w 0x2a43d080210446 0x1dfc40c8743074a 0x13f436b86950236 0x4e445040c7800e)))) (q (q (q (w 0x8dc0e640eb8372 0x128c17084db11d2 0x114c13685b906d2 0x1b5c22080210f36) (w 0xfa41d287930e86 0x1bcc1ee8495090a 0x8428480c701d6 0x1e841a287930882)) (q (w 0x1d0c54983a50152 0x1a5408d877f1032 0x1b5c0068789000e 0x1bcc0458ab28153) (w 0x296404b86b70aaa 0x206405485150452 0x843c9877f0a12 0x2a4c18687430dae))) (q (q (w 0x46c1a280070a52 0x3634a800d0f12 0xe240f283750a49 0x54c3d080350ee6) (w 0x1c27e800d0422 0x31e10880068153 0x93408fc1b90dad 0x88c47486f30406)) (q (w 0xe941e786170f72 0x62a0a5c6950236 0x2ad40d886f3027e 0x185c3dc814b0496) (w 0xd842428555079e 0xe943b980c714f6 0x2a43c480050236 0x14a4003850909fa))))) (q (q (q (q (w 0x2a600686950efe 0x243c1178447057d 0x138c27c8a9c818f 0x169c06387a10396) (w 0x1dcc03e83890002 0x261c4c881590142 0x19d439780210372 0x1c006874304ea)) (q (w 0x128c2e585ab0b16 0x91c2e386610a5e 0x14541148695021a 0x7e4000c6d70152) (w 0x87435b821b0de6 0x7ec00040c7800e 0x77a000c0a90a2a 0x1adc04586d71376))) (q (q (w 0x9142e585ab0002 0x1d0c34a81fb0382 0x1dcc05485150452 0x31c0a987a1006a) (w 0xc6402f4001800e 0x4fc28c81df06aa 0xe2400086f30932 0x54c3d080350ee6)) (q (w 0x6003800d018e 0x87401ac08b153d 0x29643b986b70aaa 0x14240008789000a) (w 0x34294877f000e 0xa2000c0a90a2a 0xfec36b40058452 0x84428a87430d2a)))) (q (q (q (w 0x36003821d0d6e 0x1dcc4f283890af1 0x4193800d0053 0x8404b400d800e) (w 0x1e8404e802880bf 0x4193800d02a6 0x59c0f6400d800e 0x2944ed402986d6)) (q (w 0x44c01488c8812f 0x173c08d80210372 0x2ad42e385bd012e 0x1bcc35b86d70053) (w 0x1c2c10d821d0a2a 0xc9c3ae81f90422 0x343c480070002 0x1dca04bc6950e86))) (q (q (w 0x151a054c00d00ae 0x27ac02a8857042e 0x88c28a86b70aaa 0x117407581fb0406) (w 0x9c452a40558a12 0x7dc2a3807307d2 0x121424581711496 0x1fe2063c4fd14c2)) (q (w 0x16f42c5888d00fa 0x26fc2e385cb011a 0x8a418081fd126a 0x15437980c70a2a) (w 0x1d0c010830d0882 0x2a43c4811b0dae 0x1c000800d012e 0x22ba075c5290d2a))))))) (q (q (q (q (q (w 0x228403d81270362 0x1434312813301be 0x29842f681df09f2 0x1adc2aa808b05fe) (w 0x31c28a822901d6 0x1e4c22080550de6 0x46c00385090a52 0x8404b800d0f12)) (q (w 0xc343a186950dae 0x15600080a90602 0x13f453d81510909 0x155401a40c78602) (w 0xd618685090d6e 0x162c379897f1119 0x22740fe85cb0052 0x31c28a8229006a))) (q (q (w 0x14a436b80a900aa 0xc9c3a1875d000e 0x1e2434a811b0002 0x1b52000c097001a) (w 0x1428a40078382 0xa627288bc801b 0x98414c80670525 0x19e12e82b480ab)) (q (w 0x20840c04097863a 0x14144e340a992ee 0x83c509841109c2 0xd8c1cf8530818f) (w 0x53619e86b681d7 0xd840acc3050f59 0x20a20b3c4770a16 0x84c19f818b8112)))) (q (q (q (w 0x281a0cac3b30002 0x20741f382f70176 0x114420084d70112 0x23423784770f42) (w 0x170c32a832b0a16 0x129c305860d0946 0x46c2a283730fa6 0x9843d385650d2a)) (q (w 0x1dfc1d285290766 0x1e2410980010676 0x185419140bb832a 0x1adc045820f060a) (w 0x14541c786f30176 0xecc13082230452 0xe942e882130002 0x1e24000833b0efe))) (q (q (w 0x1e9c2b28695032a 0x26e205dc2130766 0xdcc285846f0112 0x1e8422880c70d6e) (w 0x25dc2e4865502ce 0x14541c786f30372 0x6543c482230452 0x1b5c13087a70aca)) (q (w 0x410983b30176 0x22419040c78d2a 0x171c330883913ca 0x1a5405d80c70bc2) (w 0x15940ca8789061a 0x41d982610f4e 0x75c0a940bb8426 0x12342a1873514f2))))) (q (q (q (q (w 0x43b9809d0f42 0x1dcc02b80bb1526 0x13f41088524813b 0x138c430866e818f) (w 0x59e19f838902a7 0xcfc1c480290fe1 0x405d809d02ce 0x65618188bc82cf)) (q (w 0x844124865b0a29 0xf3a0cbc0bb0e16 0x145430984fd13d2 0x65c08880050b9e) (w 0x1a5408681790406 0x1dfc1d280bb0046 0x69604e80010676 0x121428a848b1495))) (q (q (w 0x1bcc10d88c314b2 0x419d877f034a 0x1c20d2c0bb013a 0x8440cb85150126) (w 0x274186800104f6 0x2ec0118695021a 0x1e842948547034a 0xbc35340718f12)) (q (w 0xfbc0ad85a3025e 0x18642d580a9030a 0x172c09c843b0b66 0x11d43b186d70b92) (w 0x413d86950406 0x8c04e830d0cea 0x27fa049c7890f42 0x230c1c984850cde)))) (q (q (q (w 0x151c04986f30436 0x24e05d809d0a52 0x11bc0c0845b0a59 0xd842f880c70bc6) (w 0xd9c15d83cf05e6 0x16cc309802b07a2 0x17242e786610b36 0x6e409c824d0b8e)) (q (w 0xe9452c85150dae 0x413d833b0efe 0x2ec04e875d0e5e 0x80c2638695021a) (w 0x1984075877e8057 0x91c28a85c7000a 0x2ec34a870b0422 0x65442f40a98f12))) (q (q (w 0x3ac0a9852481d7 0x1dfc044871681d7 0x3ac1b087f3032b 0x6e412685cf0c26) (w 0x80c01580a90dae 0x2ec04e80010a52 0x24c3c48695021a 0x12140a589c88057)) (q (w 0x296428a83dd06c2 0x419d877f074a 0x1a54086809d0a12 0x2ec379821b098e) (w 0x153 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,109959686586433),(2,38386973832963681686085657),(3,1080899647985524776),(6,56219736521971975823261721),(9,30830486299435568262791184),(10,3763460089245669244944),(14,1153060609002799277),(17,65978281500721),(20,124809335472341),(21,67704531911901440993763357),(25,1139515171947372714),(26,628950012964681514130166710300),(27,126459139874987),(29,66498447197157976588894356),(33,14942214005766452543494),(36,9445872508951737442492),(38,12986944728736519659541),(39,11678236816),(41,23576857594766550171230217),(42,8560320693277451428038),(43,123153825833025),(44,408551647433832443026168086536),(45,11843246595064599838737),(46,103912170799148),(47,2048704128861886609078791503609881),(51,1053962173867958469),(54,5192923331761462159491166986043607),(56,594278925676322234175309971485),(58,990908478737612924),(61,115459392512148),(65,10330559509787811454981),(72,152837887868951),(73,72543813890245902513741853),(75,70730277996751719241498825),(78,116556756353089),(84,596752687847280866142292639773),(85,7047274569),(86,9445872513899271192773),(87,1126003273486295197),(88,75566055071195379098968221),(93,138546988908609),(96,71637267486846572931096724),(97,71637267518373420261245076),(98,206716307120169),(99,139104060407995),(100,25389877335262724232364036),(101,137454457495767),(104,118210050629780),(109,1062976521022054601),(112,10469679132),(113,1585320401322631191),(115,3173191286739557343248),(116,212522434585259103273066868442397856799337966311882756),(122,9224218816399864447120),(129,703177749821822150881258446868),(131,130307564798179),(133,10330361344806667583505),(136,96720411758074186109788185),(137,1062181872851422762905601449992),(139,572019282062991408),(143,65975060144173),(146,15033704604),(148,9445872508950931800184),(149,13208337187766832242723),(152,1860009738398629923),(157,89464348029139843910148101),(158,30225580658762185879633924),(166,1013428677709332508),(168,129207985914043),(169,76473819347060977068220536),(170,1720444883153936415),(171,96717939678192776861974537),(172,1031445275444158665),(179,123703581933633),(187,1825610005946804666110940771565572),(189,9445872513899808170189),(197,125908578640073),(199,623989788887789997698677964828),(200,72846230087339015459291276),(202,9371954914522534182998),(207,1085493419445952713),(208,11806208974137992650769),(213,1153061709118038183),(219,15033172053),(228,11806425167262682415121),(229,9335178533710396661980),(230,132503030833310),(231,77380661380305079072645321),(233,16107577516),(234,460550268789637375551762309145),(237,8117522257818525073449),(240,9445881516150992199878),(242,1139536614571597997),(261,696360),(266,1139548158436941981),(280,279803768465896887926265290777),(281,311984466277949301900057903110),(287,9335178527111715979421),(288,633901773896662859066585596024),(295,10330559522981749661718),(296,30830265051111517839212548),(298,89464347903039054343880729),(299,7140042078632064448836949919891488),(300,11953868503918762827780),(301,11953940565911115702276),(311,487302628425351562695454515688255405555718),(312,15436677319),(314,14362935495),(315,15436792007),(316,1139532766214004890),(319,89464975092337560468619289),(323,99136086640976948028276744),(324,9408979020804251230422),(325,8117526774615044055188),(327,14093884491596093202491),(333,8560262142083443769353),(340,11806425149670295044137),(343,9261296970277437530260),(344,7464560635917711140114346636279856),(346,15705260236),(349,1585320401457225760),(351,732949363142068958869567381512),(355,1067470223769706644),(357,1153060609606656188),(358,72846488485888830138253452),(359,12987016787981905403921),(364,299615645498825792033369989145),(365,10470006812),(366,1139540462862295213),(367,15495773987504701005869),(370,1481701871268839432),(371,12987016787981436035104),(376,12396644407632368042000),(377,12396716465226405969936),(378,2271867584580155762065474714730502),(383,1153060604438880376),(391,1720444882952659003),(406,188022797295623),(411,14899929286),(416,128657491853352),(419,119686534126683053747281926),(423,16912711708),(426,76473265985273360310304932),(427,2064469),(433,14899937495),(435,12987079838376621506589),(437,3173191286739758669840),(440,12987016787980898795549),(443,1139539363686490316),(455,125908377100461),(460,10000203804),(465,1720444883154198590),(471,9335137999114458603724),(472,12913288357382577635358),(473,16913301624),(479,9445881521099398373520),(480,1008928926708973726),(481,1144037465621479582),(482,1144037465621446814),(483,1144036915530088606),(500,1085496718316232877),(504,125356943442068),(508,1139539913710731452),(510,1053963823134769180),(520,1126004373065261213),(521,139105067155660),(525,77078245412923037732814998),(528,1139543212782600410),(540,111225344823623436009480237),(558,257522055946651336867326459912),(578,1139539363417989240),(598,9298212976966775767068),(602,13503584176538450182190),(606,1148550412170936464),(609,1080995317913796782),(610,25692072022790019326615574),(618,9224407969235293659309),(633,25994340245071138465562628),(643,8892375604550803497156),(647,636377654011996476981967290409),(649,11806208975237504245777),(650,1523770),(652,9335178527112722612397),(661,68916889244808477934780557),(677,1751936541212590084),(678,2271892346101135253292025345753104),(679,1157564200911765568),(681,1787965338231554052),(682,995363695423553564),(683,14610172612439680614406),(685,15089787958356128956422),(686,194070111248454),(688,3547417),(689,9372004458517153415355),(690,1031393042198175805),(692,3219725),(693,9924726655810712150020),(694,14351918195407746891782),(695,14462598659850004201478),(696,128452426897000134244384806),(697,14794640053176776130566),(698,1945615519412215850),(699,8701700954753858054934388629831705),(702,9445872500152690737196),(704,3252503),(705,11806208974139200757801),(709,3449113),(710,125904618455084),(711,128654404575399),(712,17046683749),(714,1067482317055295675),(715,10331032386649173729288),(717,3416349),(719,3547421),(720,3481969),(721,89464347790447414392070149),(722,3252519),(725,3449129),(726,36574175336292354722398233),(728,3547433),(729,3416365),(730,3547437),(731,3514697),(733,633901773896662857417586540744),(734,3383611),(736,128656552190107),(737,3383639),(738,120409141239978),(745,3187055),(747,3252549),(748,9445872508948716953684),(749,9335052420825262547101),(751,3449161),(752,11806353092076257116185),(755,2292174757820739162940198795452420),(756,140200350539946),(757,262470492037476332791580901380),(763,3416405),(764,89464975272481545563455496),(765,1139531116543770772),(767,120409141239980),(769,137454725931218),(771,8191345281055680061597),(772,7584161816),(776,250085952602926880966257614870),(777,3514721),(780,3416421),(781,3449189),(782,3481957),(786,125357748953229),(787,11806353092076257017881),(789,1148547663124029610),(790,1130524467246309524),(792,1026943868463816800),(795,1661896989224960060),(797,386269332112014665571836854288),(800,837764093053476893),(803,3088753),(804,837764099160416317),(808,1139531116745236628),(809,10957874945921974403120),(810,3416445),(811,1139537714687320237),(814,111225344855152482161369129),(815,1085497817693896828),(816,3383679),(817,1148557008570163405),(823,139105066909816),(836,76473081517828775259013206),(851,25390246441303525124259844),(852,1053962173263609884),(868,1153060607123480733),(894,8634071634176657293499),(907,1144037465151692948),(933,17114325136),(935,1148557009375428796),(936,1031445275377049801),(938,584377824689841339382474907852),(939,1139539363417989184),(941,140204578652364),(943,9408924972660920434854),(945,96718234970215894344900633),(947,1148555359905636415),(982,8449599696438547857609),(983,12986944727088997072925),(985,10330460425648139870216),(986,126457259958377),(987,139105067114622),(988,3547457),(989,25942680000359466098763960092179430352503907074052),(990,1764762774112797123438590556241924),(991,25942680003081725013854013281011702741382419578886),(992,2629929),(993,3088705),(994,1697892797807820832),(995,127008828457080),(996,3383655),(997,3121473),(999,584378427639960483573290868876),(1002,117110606168221),(1003,120960776315028),(1004,999917878962200774),(1005,1126004373065261205),(1006,9335047913369357680668),(1007,137454121869525),(1008,1139541013222342776),(1009,9335178530960543547549),(1010,999917878962200726),(1012,14295728292),(1013,28253823080),(1014,96718234826097956214775833),(1015,12617810077),(1016,16779067605),(1017,12987079838376689066016),(1018,3449209),(1019,139103389237435),(1021,12986944728738130567197),(1022,21542936680),(1023,4464580475937247166512),(1024,9445872493555621273726),(1025,4464621008333893345312),(1027,2892097),(1028,1445708813008863264),(1029,115459056893975),(1030,1153061709319864508),(1031,9445872513898264363165),(1033,2150158270771006118235229424582662),(1034,500914421643819640010762882085025894088710),(1037,1157564200911634496),(1038,117108324352148),(1039,9445872513899338105005),(1041,1153061709118488743),(1042,140754468954238),(1043,9445872513900143411373),(1045,4464580475937112850464),(1046,8523368657784919367830),(1048,1148557009375518910),(1049,1153061709319864540),(1050,1153060609606656197),(1051,1062977070912282820),(1052,1720444883154165822),(1053,12986944727638283100185),(1054,1022438076189417620),(1056,1139529467410686109),(1057,9445881521098324631742),(1058,9408979025751650787518),(1059,1139541005369638976),(1060,9297996750854388424749),(1063,8523395679382683590806),(1064,11806208974139200626713),(1065,8707908163813708046537),(1066,9482765981148183789652),(1068,9408911454712460968123),(1069,111225344855152483302383633),(1071,1139543212782469240),(1073,4464621008333759127584),(1074,1085496718383685828),(1075,1085496718383702214),(1076,77380587593335932066791632),(1077,9408979020804519690448),(1078,193520556695584),(1079,257511175429753319072771342344),(1080,1040457422299799716),(1081,206716306792489),(1082,206718655995932),(1083,9408979025752724644060),(1084,120960574963908),(1085,8449599696438547857613),(1086,99136086609449551411879961),(1088,3088665),(1089,4464580457792821968916),(1090,125358553636948),(1092,564532698138107373520033136656),(1094,10330505466592283009044),(1095,1531332181376016404),(1096,84628386370159656615223316),(1098,11806425149670160670752),(1099,1139541005369638956),(1101,279796514172965306069961351188),(1103,12987016787981905764384),(1105,139100904849436),(1106,17046683733),(1107,139105066270805),(1108,1085497268072390820),(1109,125906699264148),(1110,8412688192243150422164),(1112,36573843402994766131363869),(1114,139653278580857),(1115,13208364209916567281737),(1116,36574175475930882816450589),(1117,36574175475913290294861856),(1118,120960776315090),(1119,968389381894357087),(1120,36573843258876828269748256),(1122,990910129817329812),(1123,1139548159443697773),(1124,19647258394216945212899336),(1125,9335178527112722489501),(1126,1153061708111863998),(1127,140754603065531),(1129,16040427691),(1130,3023169),(1131,1148550411634647238),(1132,9445881521099398504670),(1133,1657386792259280944),(1134,111225344855152483302449200),(1135,140202900865211),(1136,210022760964158),(1137,995415926924345531),(1138,1085495068914647213),(1139,1148550411903049915),(1140,1058450378654703789),(1141,1153061707172241598),(1144,1080989263015518249),(1145,140203706269883),(1146,8781695141208057897161),(1148,2292174757820739162940200003551238),(1149,128657491853376),(1150,12138426001253162319880),(1151,9335119983066211024940),(1152,742796666782169733297973993489),(1153,153933775577095),(1154,15237276342003666550819),(1155,89464679944432381115793433),(1160,16779067607),(1161,2576128492272047016320048250077190),(1163,38387564200831634429665328),(1164,127008090284233),(1166,3468379716618840883220),(1168,279803768465896887926399508505),(1169,1008892082800304153),(1170,1080995318115123374),(1171,14093884482798926438459),(1173,1139541012483776624),(1174,1135035763589218428),(1175,89464347903035205851840537),(1177,1153060609606779037),(1178,11806488200064876650521),(1179,11806488200064876781609),(1180,1008897032951955500),(1181,1053962173800874068),(1182,36573843402994766064255005),(1183,11806353092076257107997),(1184,1157565307067269232),(1186,10330469437794794242065),(1187,94565583691817),(1188,36573843402994766131363865),(1189,89464679944441726964629529),(1190,1139543212379906244),(1191,77380144799411771899715744),(1192,89464347776934416151093256),(1193,137454121836757),(1194,299612923976718977185777688601),(1195,9445872513900143747292),(1196,77380587521250845002809429),(1197,38387859353240413342638121),(1198,9445872506202085826686),(1199,12752044187),(1201,10920940892388331905032),(1204,140202900938967),(1206,1697892797807820848),(1207,15369347229),(1208,11806208974137992618001),(1209,77380587633866128213115000),(1211,11806353092076122800153),(1212,96717644530287597777657881),(1213,2150175607069896720337866078683142),(1214,1153061708514549982),(1216,132506655170733),(1217,633898146676459638310772990149),(1218,16779067611),(1221,487338852971504678199287786186679093895176),(1222,9445881521098995515567),(1223,1022435876964696212),(1224,10330361346456203501573),(1225,1080995317913796775),(1226,11806353092076257116191),(1227,5132068668962636007108238560764052),(1229,137454121885915),(1230,1080995317913796799),(1233,1153060607526346940),(1234,111225344864155832655814697),(1236,1139539913710534820),(1237,139103993389266),(1240,125359158362309),(1241,12987016787982039982112),(1243,96718234970215894344867865),(1246,12987070831177568067609),(1248,1540282755445940249),(1249,596758434008528268658766020756),(1250,11806353092076122742801),(1255,9408965510005369086167),(1256,11953940565911115702281),(1257,9335178533708785746077),(1259,9445881522747860492493),(1260,4685909894469454905376),(1261,11584834533905108541466),(1262,138002401026172),(1263,1153061707440677054),(1264,84628386370172851560062996),(1265,125906632155293),(1266,116006530498644),(1267,954857686586523697),(1269,139100973129882),(1270,1720444883556638767),(1273,12986944727637813633041),(1274,68916889244808478203642004),(1275,9445872513899741094076),(1277,1144042962843959422),(1279,9445872513899740758189),(1280,8449581680390569533588),(1281,9224430486133851660442),(1282,89464680079549715785760804),(1283,128657491853432),(1284,1053968221517553861),(1285,1053962173263740972),(1286,14765719765),(1287,9445872513900143796412),(1289,986392784616775837),(1290,10330613552982870114321),(1292,1157494381520748640),(1293,1026930674324283433),(1294,125358553505876),(1295,10330460425648139870228),(1296,126456589303958),(1297,120960574849172),(1299,125906632155284),(1300,9372085528807870210174),(1301,1139541013557977306),(1302,139104127590618),(1303,1139539363418030293),(1305,140203505000658),(1306,139104396091610),(1307,1139539363417530488),(1308,9335119974269178978424),(1309,1148557009174143198),(1310,77380661348779880607105144),(1312,631424986680928959785380331678),(1313,1589806406616612896),(1314,4766606445940962205027061494579206),(1315,9224403481030506987717),(1316,9445818464107210014865),(1318,1085497817693896824),(1319,1148522371202113693),(1320,1148548761561784510),(1321,8671001163216125796516),(1322,1144037465084444820),(1324,4685909891719199416349),(1325,16912416853),(1326,76473450461726245536760008),(1327,12987079838376688885791),(1328,76776124724053316537385133),(1330,36573843402994765124673565),(1331,11806488217657465602079),(1333,139654889193593),(1334,16912425024),(1335,16912425000),(1336,123159530381408),(1337,11806208974138261184544),(1338,9224407969235293659286),(1341,76776124724056065585152188),(1342,139103926198429),(1344,16913301625),(1345,3088737),(1346,11806208965891655467037),(1347,138552693170260),(1349,9224444023324234522794),(1351,15302557817),(1353,15302557816),(1354,139103590260884),(1357,126457259827241),(1359,628950012964681517980135686292),(1360,11806208975237772812317),(1361,11806208975237504278545),(1362,139103926198485),(1368,1139543212782469324),(1373,9335178522163913654445),(1375,1062978720246833316),(1377,696344),(1378,1153060609606533307),(1383,14362001493),(1385,11543420972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462620,get4 s2462620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa075c15314c1 0x23a4111836313b2 0x1bcc3c485290ac6 0x7f400281948297) (w 0xd84242814b0a2a 0x1bcc10d80a901d6 0x429480930056 0x1a5408680bb013a)) (q (w 0xae3c981670f12 0x404e833f029a 0x2a610e80ba8127 0x1944303833b0789) (w 0x31c2a3885f0606 0x22c27e86c9015e 0x1dfc19d884081d7 0x3ac28a81fb000a))) (q (q (w 0x155400086950a52 0x2ec284809d061a 0x1adc04980a90f12 0xe416640058056) (w 0x151c286866f04ba 0x1bcc10f82ff14c2 0x1adc2aa8093000a 0x142400085290056)) (q (w 0x1605d809d061a 0xae1c4833f02b1 0x7741f384851385 0x1234228840910a6) (w 0x7e410e86b700e2 0x274002802b04c2 0x32038c0010176 0x1d4453d877f09fa)))) (q (q (q (w 0x1401587890a52 0x1a5400080bb013a 0x19bc4f28602801b 0xd841c984850fe6) (w 0x9342e78613001a 0xd410186d70372 0x46c186852900e2 0x274002802b0f12)) (q (w 0x3634a80010176 0x4fc4d4848506a9 0x3437984990436 0x2ec000800504c2) (w 0x13a434b4005813a 0x13a4002400d800a 0xd627680048057 0x2212038c4eb0009))) (q (q (w 0x72a049c005006a 0x148204ec4fb06fe 0x2122054c4fd0422 0x7340c640bb840a) (w 0x52e2828a0281d7 0x104a0a6c4830d51 0x24018415389f2 0x12f2004c1830302)) (q (w 0x150429c85370772 0x59e0e684dc82b3 0x520c1c0e5143d 0xca4027827d00a2) (w 0x1c3200ac39f0772 0x1d3a0cac4f70a06 0x8441658521075e 0x210c3c0877d0e02))))) (q (q (q (q (w 0xad20cbc1951282 0x238c55841a58972 0x8443a782cb0a42 0x65411183570a7a) (w 0x13d20e5c51509e2 0x1fd42e480a102ae 0x55e2ce859b0b16 0x293a109c36d019d)) (q (w 0x55c10942178422 0x1e8410b86b50102 0x27ac05187870236 0x72c3d187090daa) (w 0x55e11184f1032e 0x148c0f9846506ed 0x14fc10882cb0a42 0x63c46941978f02))) (q (q (w 0x1b644318101021a 0x218c36c418f83e6 0x83c35c810d0397 0x14fc29d87a7031e) (w 0x88c0cb8843076e 0x1e9a0c7c4f1032a 0x13c43c5811b0396 0x1e2443186ce832b)) (q (w 0x85e1118216832f 0x85c35b80810425 0x8c4bb85c90b36 0x85e11189eb0146) (w 0x6560ca819709da 0x63c0ca811b036d 0x176a0abc51502ae 0x51c482418f8776)))) (q (q (q (w 0x166c3df8195826a 0x23412785870b12 0x1bcc04086d71442 0x87410d83610d6e) (w 0xeec42f85211066 0x14e43cd8051008e 0x46c29e8831077e 0x1d7439786750f42)) (q (w 0xd445388450f12 0xd8449986b6832f 0x14e41cf83cf0ff6 0x10ec09c815a836f) (w 0x281c1f38910843f 0xc34549821d047e 0xc1c4278992845f 0x8bc15983bb14a2))) (q (q (w 0x1d0c04a84c703ce 0x21143c486d70462 0x39a117c035114e 0xdb412780cf0216) (w 0x1b5c11786b70102 0x17242e5859b0b16 0x1e243ae89770236 0x229c42281970046)) (q (w 0x23ac0d24197806a 0x14f44e9874f0a6e 0x8942768196845f 0x55e1ab81570446) (w 0x25620cbc21d045d 0x55c567422f8a7e 0x8c610e895882af 0x92608680811239)))))) (q (q (q (q (q (w 0x1e8429e88311045 0xe7c124425d83ce 0x14f40cb85390d6e 0x2343d08035114e) (w 0xd4453822304ba 0x148422f8a36832f 0x2a4a124c21d1266 0x53a134c30d0cc6)) (q (w 0x277c1348a07119a 0x6ae01a88a70356 0x4344bb8807036d 0x229c29b82490d6e) (w 0x6ac0f3427d806a 0x6ac046891c8357 0x20413e87890357 0xe7c12486b7021a))) (q (q (w 0x229c01185390a6e 0x9260cb8223006a 0x3dc057836103b5 0x3de1cf83c1079e) (w 0x2a4a0edc11b042d 0x9f65038217847e 0x6b413e84bf029d 0x184c3c480f70a76)) (q (w 0x37207bc6d70b9e 0xef409380610732 0x15d213ec0bf06b2 0xbbc47c87bd02de) (w 0x9f429d84a30996 0xe14292807508de 0x1d7410e80f70692 0x46c01186750e5e)))) (q (q (q (w 0x16843dc83270f12 0x145404681e70b9a 0x7ac09a813080eb 0x84c08580e90f7e) (w 0x1d435b808106da 0x20c0ed8515044a 0x3b40f381430dae 0x1cbc3ae84f1011a)) (q (w 0x17242cd85c70cea 0x184c17385cb0b16 0x46c01189770b9e 0x229c124853f0f12) (w 0xc341118197006a 0x28dc52283ce80eb 0x3a633a872f06c2 0x61437985191525))) (q (q (w 0x14c074852508de 0x285428a8225044e 0x77c36b81db0266 0x232435b807d043a) (w 0xb9c03a824f0136 0x173c2d9858b0c26 0x46c4bb85c90b96 0x8c124853f0f12)) (q (w 0x229c18681970eba 0x6a42614053806a 0x85415a407588d2 0x284c23481a902ea) (w 0xad204dc21d03e6 0x4fc36840ed88be 0x3b429040f78d7a 0x148c47580ed8596))))) (q (q (q (q (w 0x13b4029410b8a6e 0xad2029c15706ae 0x7e45274131847e 0x29020abc22300a6) (w 0x195c3c9409b8136 0x5be218843b0f36 0x4a4290838510bd 0xbbc1e941758a7a)) (q (w 0x372074c36101d2 0x21c0ef8189016a 0x65e292848b056a 0x1bcc186896f1525) (w 0x14c0ab851503f6 0x2bc509809a82af 0x2be27681568137 0x1e24101853f0af9))) (q (q (w 0x29d20abc1f90d6e 0x1dc03c88df0f8e 0x1adc0fe851513d6 0xd445381f9061a) (w 0x14c11180af09da 0x125c41b405386ae 0x20406740af906a 0x87429240cf821a)) (q (w 0x76e01a88a48353 0x874290405380a6 0x253c1a183de83d7 0x9f611c84108493) (w 0xa4e0e284450ffd 0xd0214cc4671221 0x140c13e42a78972 0xf9c0b9846c857b)))) (q (q (q (w 0xb9414142f78902 0x1d2c27f815885cb 0x15040e74159940e 0xbfe27586b0839f) (w 0xd5c29f823101c1 0x20243b14231806a 0x1e243d086f30236 0x120c2458535073e)) (q (w 0xd841c282b501da 0x229c49985210596 0x17aa076c21d006a 0x12942f38185026a) (w 0xc1e21884cf0992 0x1e6c18cc3e51309 0x231c3f08349060e 0x1cbc3ae87890a4a))) (q (q (w 0x1b5c29e87a10cea 0x1f44474307843a 0x5fa18ec1df1352 0xe842f385eb02ca) (w 0x4cc184877f01d2 0x115c1f384e7063a 0xd8451b83d3079e 0x19d4397875d060e)) (q (w 0xb9c10e86d70106 0x163429e87a10f12 0x85410e819682cb 0x65e10e87ee82ff) (w 0x2a4a0a2c1450bd5 0x162c2d0861302ca 0x17342e785b30bee 0x8c12385c90b96))))))) (q (q (q (q (q (q (w 0x14f43c487a10236 0x229c029830d01da 0x13b41ab8231006a 0x1adc3e2887481db) (w 0x14c11880ed1246 0x596249817a81db 0xcda0bdc4830c55 0x273c1db81cf04e2)) (q (w 0x47e08f86f2839f 0x85647382391479 0x25f4120837f039d 0x2b414b41cf876e) (w 0x134c03183db0686 0x92429a874b09a2 0x2741da89df1066 0x73c13b830d06fe))) (q (q (w 0x73417b8a9280c7 0x11c02282fd09ba 0x217c12081590972 0x229c0b28215061a) (w 0x2364031409d806a 0x296c453809d076a 0x25a2031c0350f42 0x127a04ec3370832)) (q (w 0x13b403140ad8632 0x8ec14c84c280c7 0x131c1db88450a6a 0xd40318357114e) (w 0x14e41cf81aa82b3 0xd5c4538081021a 0x5643bf803501da 0x596134835682b3)))) (q (q (q (w 0xc341da87e11525 0x6ac49285348357 0xd5c45384c71066 0x56411d803500c6) (w 0x7b40b68812839f 0x29c00582c10bd6 0x40c06780d30622 0x17242de859b0bee)) (q (w 0x115c01182430b8e 0xd841c6837f140e 0x1d2c28a8051039e 0x43402981590472) (w 0x3b403183570102 0x566397875d0cea 0x12fc134809d140d 0x20ca04ec3b70a6a))) (q (q (w 0x2b20d5c3570356 0x12fc0b28a070436 0x148c41981ab0a6a 0xd44538159098e) (w 0x52056c06306ae 0x7b416085eb02da 0xc4405080a70006 0x162c06780d30206)) (q (w 0x16f42e1859b0bee 0x90c2e385c90b96 0x8ec11c85150046 0x115c25f88cd0a6a) (w 0xd841c6837f140e 0x14c04e877f015a 0xd5c4538081021a 0x19d401a80ed00c6))))) (q (q (q (q (w 0x564205872f0eba 0x86c08f401589da 0x8e44f540638a42 0x296c4538062813b) (w 0x125408f4063806a 0x18e3d08a5b00c6 0x1bcc053817703d9 0x148411c821b0a2a)) (q (w 0x2a4c046848d04ba 0xc4412782c10016 0x17dc2c5821301a6 0x17242e585bd0b36) (w 0xc3403182430b8e 0x19d4040810d00a6 0x1e241b6872f0eba 0x3b400a8a5b114e))) (q (q (w 0xac2005c7a1006a 0x1b5c0e9821b02de 0x1d2c29a806f0946 0x5c3a1839f05c2) (w 0xf4c0138023036e 0x34c050889f0ff6 0x166c2c585a10c26 0x17242e585cd0b9e)) (q (w 0x229c00584c7048e 0xd43c4836d14b6 0x494040810d00a6 0x13b407680bf002a) (w 0x5629e8a5a8017 0x53a011c53f14b5 0x18e0f3853b035a 0x51c502812d03d9)))) (q (q (q (w 0x1bc0e981790f76 0x18c11c874b0a2a 0x1cbc33a879b0dae 0x172c2d585c70b7a) (w 0x34c0018027002e 0xb8412385c90b36 0x105c14b40038f42 0x18e0f3853b0836)) (q (w 0x1bc0e986571525 0x94c00180630e96 0xc44013874305c2 0xe7c069889f07a6) (w 0x16c453808d002e 0x2843fd837106da 0x4943c48a5b049e 0x162c30987a10046))) (q (q (w 0x173c2cd85f7002a 0xc3412385c90b96 0x43405f8053006a 0x13b400580ed0102) (w 0x2e40482468007 0x1ef200ac7cb0a15 0x8e4b1815f0292 0x13b400180350f51)) (q (w 0x7e413e86b68007 0x7fc28a8503040e 0x1be3d3800300b7 0x17a2053c53d104d) (w 0x23ca056c0c708ca 0xf3c1cf85e908d2 0x85c15a80ad06c2 0x92c2e78613061a)))))) (q (q (q (q (q (w 0x5d43d08053038a 0x1e2408d86d7114e 0xd400181f9045e 0x2a4a056c06f031e) (w 0x1bcc04381df027e 0xc34056851503f6 0x26a056c00303f2 0x5140ad409b8472)) (q (w 0xf3c09984570742 0xd840cb8a3701d2 0x7ec379816f02fe 0x2b43bf809b0a2a) (w 0x16ac309808305ce 0x1d0c2e585cf0b16 0x46c0e289210496 0x8bc0ba87890f42))) (q (q (w 0x229c00181f900a6 0x1d7433a803500de 0x1352041c6d70e5e 0xe7c170823900c6) (w 0x1fec1e98253002e 0x162c30983110142 0x17242e585cf0bee 0x13141258743011a)) (q (w 0x1e841b681c51242 0x145437980a702ae 0x4340fe80810406 0x14c36b80830d6e) (w 0x1bc453800303f2 0x120c3784003806a 0x36200bc92b11fe 0xa029c0dd00c2)))) (q (q (q (w 0xef4058400389da 0xe00181da80c3 0x1d8a031c4f710ed 0x25ca00ac477002a) (w 0x25743aa406f941e 0x275c294848d00c6 0x20e45f89b28103 0x25ca04dca090a0d)) (q (w 0xcec13840a193fe 0x2b624e8a38814f 0xad2058c489157d 0xe041a040cf8606) (w 0x3a607287b281a7 0x14ea076c50106bd 0x78c27f84e708ce 0x14a081c81d056a))) (q (q (w 0xad40308127016a 0x186275871e80a7 0x50208fca810765 0x6942a441258f9e) (w 0x14ec29c8397072a 0x50406a80ea825b 0x118404587d50206 0xc1427f84e708d6)) (q (w 0x3ae1ca8383056a 0x4b61c1838b0259 0x139c2a484670a69 0xe2c1cb830501d6) (w 0x3ae1ca8383056a 0x5161c1838b0782 0x5140a7c3050c05 0x5161c18395056a))))) (q (q (q (q (w 0x55e1ca83830eb5 0x4b407d80fd1039 0x22c0ab8145047a 0x16c08d800a81fb) (w 0x1c9434a87890f4e 0x152429b82231502 0x11ac1cf818d039a 0x50406a846108ce)) (q (w 0x180c40e84e701d6 0x1ec15a809509fe 0x22c3ea80fd0602 0xe0c1c5839706c2) (w 0x2541e0400b872a 0x22c03d881d0206 0x35c1ca83830716 0x1a005c3050016))) (q (q (w 0xed41a240078372 0x2d440e80ed012a 0xc7c51982611412 0x2c04583050646) (w 0x265a03dca8100b7 0x22c11f83f9019e 0x37a06ac21d0faa 0xc0c24f818900a6)) (q (w 0x1f543a7808b0556 0x24cc29f821d0a4a 0x14e00584f701aa 0x14940458305058d) (w 0x35e00584f7043a 0x1fc2029c0530569 0x149406b805308c2 0x2e00584f7043a)))) (q (q (q (w 0xeca029c74b0a71 0x2e02d800b00f6 0x87a02dc4f70351 0x13f4291407b837a) (w 0x3ae039814a81af 0x5ca07ec54f1001 0x2334081c1f1034e 0xc14519412d8c56)) (q (w 0x1ddc0018698828b 0xed451d4157800a 0x454101824c82b3 0x5644ce89de82cb) (w 0x5be01a868a82b3 0x142a0bac5d70be5 0x9520bbc4770412 0x52420a417f886e))) (q (q (w 0xb041f7418d8956 0x1c920c7c47b030a 0x13fc4c6419780c2 0x1bc27c8484834b) (w 0xdcc0bb406f8252 0x5de12883288253 0x1a420d3c4eb0f1d 0x1e720d4c7210006)) (q (w 0x7e43f441ab89d2 0x1e7429e879910c6 0x2c359811509d2 0xdc2f441ad8f36) (w 0x7f418287070fee 0x1bbc431821b027e 0x14f43cc84451172 0x2c35981150f36)))))))) (q (q (q (q (q (q (q (w 0x6a43b786d3035a 0x6b63cd81ab0e42 0x1e620dbc1ab0f35 0x88c15a88030906) (w 0x148c165810b0702 0x2244c7410b8a42 0x1234040826110a6 0x109c3da843f0f1e)) (q (w 0x1bbc3cc81b91162 0x42c0fc821b10c6 0x1acc08d879b0da6 0x1a44001876f0016) (w 0x6b40db88250f3e 0x69a040c7210f3e 0x14a410e8397153e 0x20402b876f0112))) (q (q (w 0x42e39083c90f36 0x29e52a80a70e2d 0x13ac3778a950f1d 0x1e6c30b87b9150a) (w 0x265c5308140835b 0x77c0d687f306c2 0x2964383821109fa 0x42c35980a70ef6)) (q (w 0x1dbc3698089060a 0xf24348811b00ae 0x6ac39080810a52 0x69c3cd40818f36) (w 0x4cc10881de814f 0x16c449b827f0e0e 0x1ed427a864f0f72 0x1bbc19f81b90e7e)))) (q (q (q (w 0x1e141c48a95063e 0xc143cd879f0102 0x1dbc04480a70da6 0x6ac39086910006) (w 0x56415a40a78f36 0x198c031851f090e 0x6dc1c4853f09ee 0x69c05380810f0a)) (q (w 0x6a43b740818f36 0x142428740818102 0x29605281ee814f 0x1972085c1bd0b45) (w 0x1144429415988ee 0x6a629e8832834f 0x2de15580b70075 0x227a0d5c381002d))) (q (q (w 0x234c0f941ad9486 0xf4a0dbc5030a6e 0xf9c52941198232 0x112c04041cf827e) (w 0x76e205827083a7 0x2020f1c40b04ed 0x102c1f541f187ca 0x84e25d80808413)) (q (w 0x130a10ac4250101 0x113c04042178816 0x8be2268080843f 0x202118c40b08a5) (w 0x9cc0404241896e 0x93e41680808493 0x1ed2128c8710101 0x36c04042558816))))) (q (q (q (q (w 0x97648c808081b7 0x202134c8d70101 0x20c40404271929a 0x9de454808084e7) (w 0x20213ec8f50101 0xfa404042999302 0x7860f080808563 0x202144c2890101)) (q (w 0x1a2404042c1906e 0x1b6036808085cf 0x20217bc9ab0101 0x195c04042fd94ba) (w 0xc462058a74860f 0x20218cc40b1535 0x102c083431d8b76 0x32e0658080820f))) (q (q (w 0x202195c8670101 0x5ec04040af815e 0xcc63af808082f7 0x1d2040c12d0101) (w 0x102c01b40758816 0x35e10880d6806f 0xcba02ac33b00a9 0x44279412d8676)) (q (w 0xcd604482c68023 0xa2219ec4871065 0x1d2a036c21300da 0x91a1a1c5371492) (w 0x9c2082c227020a 0x1b3c21a863104c2 0x25e55280968697 0x248c1aac2031175)))) (q (q (q (w 0x84c29a43578d5e 0x1abc4918a8486d3 0x1a34001876a86db 0x9da1bbc00b06eb) (w 0x14f40364379891a 0x7c4273406d89ee 0x1e1c22283568733 0x13ac3c186cf00da)) (q (w 0x1b61bb868d0f16 0x1e1c03181451549 0x1b421a83570f16 0x1e0c367868d06ee) (w 0x1cea036ca7109d6 0x1fd42a381a710e6 0x121c1f385cb0a42 0x29ec1cb8aa506da))) (q (q (w 0x1b3c3c584fd0422 0x1dac34684eb0f06 0x516036878d00ae 0x13d4149834b0f0d) (w 0x172c3fa88730e76 0x1c0c0fd8229126e 0x1e3402b876b028a 0x15e367878b00da)) (q (w 0x2240ef84eb1271 0xdd402b86eb0436 0x200202bc71d0f16 0x134429a406d843a) (w 0x15c3c441458352 0x74c0f8833080af 0x15c27487888663 0x9640ba82f080af)))))) (q (q (q (q (q (w 0x140427341758572 0xbc64f3877084b3 0xb5e16982d7081d 0x25a1a5c11b10d9) (w 0x25e27184f909f6 0x36a1abc0350e91 0x121c429436d892e 0x906120886886eb)) (q (w 0x15a19fc33f00ad 0x150c02b43778a7e 0xe261c480568757 0x15a1d6c3d500ad) (w 0x48402b43918722 0xe2e1c580568243 0x15a1d7c54100ad 0xe1c02b438d871a))) (q (q (w 0xbe617c8056870f 0x15a1dbc3b700ad 0xee402b43b5876a 0xeee1eb80568773) (w 0x15a17dc2fb00ad 0xce402b43bd87b2 0xdf61be80568673 0x15a1bfc37f00ad)) (q (w 0xf6c02b43bf87c6 0xf561ef8056878b 0xf0202bc3e100ad 0xf241e143c18792) (w 0xf5e1e485488787 0xd121ecc3c90a8d 0xf241cd43458792 0xe761e4839c8737)))) (q (q (q (w 0x1f72093c3c9024d 0xcfc04b43c98712 0xf6e1028978812f 0x4120c6c4310319) (w 0x81400a410583fa 0x26e155809a802b 0x2da06ac39701a9 0xe2429140b78706)) (q (w 0x121c275875287bb 0xf861bf82b487bf 0x1d221f1c5230596 0x15741a543e589da) (w 0xcec19f86870e9a 0x222216ac2d505a6 0xfc01e84eb0316 0xa8c150829d0082))) (q (q (w 0xb5638a875d05aa 0xb543a484ed0eb9 0xd2e504835685ab 0xd5e13881d30656) (w 0x45c1f4c1c50d8d 0xd5c3ac8443022f 0x1c5416a87330002 0xd2c18482f686af)) (q (w 0x112408b875904e2 0xd5c13a87330002 0xa74150803f1112 0xb54151803d0082) (w 0x2612000c6c70e2a 0x22240f8800109f6 0xa74020803f007a 0x1d7427582a30542))))) (q (q (q (q (w 0x1fd443986c68003 0x1c541f488db0c72 0x1d9429e87590886 0x45e16a87330002) (w 0x148c1c083df0569 0xf9408b82cb0a42 0x6000876509ee 0x1d7208bc1c50b59)) (q (w 0x23f414240018002 0xb4422480210372 0x75c000427185a6 0x4e41bc888885a3) (w 0x7e443182710eb2 0x1c54086821b0dc6 0xa84000821d0c76 0xf4020803f053a))) (q (q (w 0x1ccc3ae82d10546 0x634386c705aa 0xf600084350eb9 0x13d432187c905ad) (w 0x1b1c3ae8001007a 0x18fc3dc82448003 0xfe1c683e0807b 0x22f2020c3b712f9)) (q (w 0x1ac1e24271870e 0x924096406b87aa 0x8bc0f88852825b 0x62e19f818a845f) (w 0x600084e90ec1 0x1d7214ec33b04b9 0xd7427340018002 0x13e451542a186b6)))) (q (q (q (w 0xe4c43c42a389f6 0x138c27c8a0902a6 0x6f42d642d189f6 0xb56001816e85a7) (w 0x13b439b888d0d15 0x40427a864f0ac2 0x13f40ec8527014e 0x1b9a053c07d084e)) (q (w 0x1c64355868b12aa 0x97c16880a68203 0x125c2018407058a 0x1b2a053c4e102a6) (w 0x1b020ecc0a705a2 0x76405382d105aa 0x40436540a78f6e 0xb4410e81f909da))) (q (q (w 0x77c54a8403084e 0x29c0a984e1092e 0x4060028724814f 0x8ca053c7b7014e) (w 0x42ab41d98002 0x97e000856c8467 0x15ba021c0010085 0x42b942d58002)) (q (w 0xc26000855a85af 0x9ba1a5c0011025 0x43de426f8002 0xd6e000836a86af) (w 0x39a1a3c001068d 0x417a40e78002 0xd7600085ea85eb 0x1532011c0010045))))))) (q (q (q (q (q (q (w 0x4009436b8002 0x21cc3e189368003 0xd437f87370dce 0xa8c06d82d109fa) (w 0x29c09f87b7000a 0x4e27c84fb056a 0x5ba151c0350d95 0x67c0b087370042)) (q (w 0x245c2e587710b56 0x1b9c0dc81fb126e 0x10d409f80350dfe 0x138400282a30026) (w 0x29c09982d109fa 0x13e427d87b7056a 0x29e27687248027 0x4e00982d10e32))) (q (q (w 0x8ca151c4ed0e31 0xcf415a42d18aa6 0x1fca19ec9d70712 0xe4408d8627100e) (w 0x1da43bb84e90eea 0xd840dc80d10472 0x104411186cb010e 0x1a2c49d8505041e)) (q (w 0x22ac37387190ee6 0x2a12068c20f010e 0xa44a94379821a 0xf5621688b88053) (w 0xad2096c3010259 0xf7e13083750bf6 0xb4e36f82d30d81 0x4c600983f90261)))) (q (q (q (w 0x2dc41581fb0e1d 0x1e5c4fd81b9087e 0x125424684830dee 0x49205bc9d30fc6) (w 0x3cc093804700d2 0x27ec16480dd01be 0x13f427c84fb0646 0x2dc27180130a1a)) (q (w 0x3f41d581df0236 0x8741cb808b00da 0x1ea427687770f4a 0x6e4101882a80db) (w 0xc0c1be87ac816f 0x4961ac83c281fb 0x31c2ff80d10735 0x128c13e40d18422))) (q (q (w 0x198441c852f0ed2 0x1bfc11489370b8e 0x123418386e701a2 0x109c38c84e90eea) (w 0x1cdc2228771033e 0x10d450e81f10892 0xf861bf893a8593 0x4c1d589570482)) (q (w 0xb2417d8a870483 0x1dc439b81f1033e 0x10d42228449143a 0x2bc120419f884e) (w 0x13a43ba80130756 0xc72057c1d305f6 0x2bc54380130756 0x90610888c6815f))))) (q (q (q (q (w 0xa4a057c0af1109 0x24ea164c22903f6 0x1aaa1f2c535076a 0xb2c1f043e98bb2) (w 0xf8627b83770a46 0x1dca1f5c01312ad 0x22143b943fb89d2 0x101601587188803)) (q (w 0xfec3ba84990801 0x148400988848817 0x1b2a205c21b0816 0x102c543440f888a) (w 0x104610d880c8817 0xcba205c40b0ee5 0x89c4ca432f876e 0xb660fd82d88827))) (q (q (w 0x1a9a0cec19d03b1 0x9ac10a41d982d2 0xe3428f44158286 0x68e0d181a4882f) (w 0x7ec10183e90dfd 0xdfc1c6893a834b 0x74c4c182c087d3 0x252220cc21304d2)) (q (w 0x1ddc0ab80af033e 0xc740fc81b90832 0x123400980490e32 0x1b9c36583fb0eea) (w 0x12620081d30816 0x1a2a057c48d150d 0xc2c12c40498092 0x14057840082af)))) (q (q (q (w 0x10143ba430b8e32 0x256a185c30b0152 0x1420586e7033e 0x1b2c38c830b0dfe) (w 0xc763e0817e8617 0x7ae246801303d5 0x13dc202c3fb0ee9 0xfa220cc30b0eee)) (q (w 0x1b2c0dc84351162 0x69403181eb0d56 0x1dcc25c83fb0eea 0x100420586e70686) (w 0xc2c3bb87190092 0x40c29b40498832 0x24ec1f384b908da 0x7ac35588b106fe))) (q (q (w 0xc2c3bb81a50a42 0x6e43b984270832 0x1c6420080490d96 0x1dcc543840b0dce) (w 0x1aac458838c8207 0x69403181eb0206 0x1b2c0dc84e90eea 0x1b9c02484270ee6)) (q (w 0xc2c3bb84010816 0x1dcc20080af0e32 0x2be1c289328093 0x147c290821d0735) (w 0xfec3ba8013090e 0x40e20082ad0566 0x87438c88b10d55 0x102c37381bd03f2)))))) (q (q (q (q (q (w 0x1243b886cb088a 0x266c49d41a58ee6 0x4c0d285230596 0x2a1c081840103e2) (w 0x20429041038ee6 0x1dc2040c013090e 0x3163b98049018a 0x2a437f89370e31)) (q (w 0x1bfa0d2c40b0dce 0x148c38c8211126e 0x694243893b06fe 0x1004009840b0dce) (w 0x1ddc04083e4834b 0x168426484a3034a 0x314327864b0f72 0xfec3ba801306da))) (q (q (w 0x1b9c0de81030802 0x1243b884450816 0x8a414940c58ee6 0x24ec38c80810eee) (w 0x148437f837f03f2 0x1dd400980a90a3e 0x314237847701b6 0x102c37384010206)) (q (w 0x1b2c3b980490ee2 0x84416486fe818b 0x102c37385230e32 0x4c3b980490ee2) (w 0x1fd443940db8802 0x36c1c681a50b96 0x31439b81030d96 0x36e3b98a870ee6)))) (q (q (q (w 0x844054848707c1 0xf426440a98802 0x14d429c84a30446 0x11bc24b893b076a) (w 0x1c6417883e91066 0x2a404086ff0402 0x100420586e70026 0x1cdc22186ab0206)) (q (w 0x1dcc0248771018a 0x1dcc54380db0eee 0x4c1e48932807b 0x40c01e8a87017e) (w 0x1aaa01ec7730802 0xfa449d88b9015e 0x148c1658521090e 0x1b9c27487750026))) (q (q (w 0xf43b8842d0802 0x12420587190ee6 0x10b40ea86e68103 0x1c643b8803d0ee6) (w 0x1aac34580490816 0x2a1c040821d0422 0x5d4267403d8ee6 0x1262d0861d07de)) (q (w 0x1aac37389e30dfd 0x206103820503fe 0x99a054c3890a3d 0x22445e8323067e) (w 0x1b6c0368698815f 0xc6c455406d898e 0x86c2928a29039e 0x139a062c0130932))))) (q (q (q (q (w 0x123429240db8412 0x5d610886f88207 0x24a0d2c26b0651 0x7ae18688a70026) (w 0x1bb20ffc34d0781 0x8062758a810436 0xd7a164c8a30d71 0xce401442a18542)) (q (w 0xbc608384e68053 0xe4c1c082f71415 0x13a437a430b917a 0x8ac2b8431b8de6) (w 0x8ae2598149036a 0xcfc1d582fb0789 0xbee1cf83a50712 0xca634e88a30fa9))) (q (q (w 0x1482188c2390621 0x6ae29e874f0356 0x77c233851b0a69 0xe6e27c808909ce) (w 0x1bdc3f983630dd1 0x184c1e7839f0736 0xc2c21a84f50c9a 0xe241c983811416)) (q (w 0x1bcc18288bd06c2 0x802185c329021a 0xc5450581df1352 0x1bcc1c98381062e) (w 0xc5610887e88403 0xa2c104829103c1 0x18c24184e70646 0x1af418582010352)))) (q (q (q (w 0x78627b80890a7a 0xc0c18980170351 0x218c37b86f103c2 0xc5436e864914b2) (w 0xc2c19f833b0dd2 0x19f419480bf021a 0x1b9c18d86bd0de6 0x1bc20f0c6df15a6)) (q (w 0x9720d5c4f70356 0xf0403b833b0622 0x2164479837701f6 0x17a40db89eb11a6) (w 0x218c40186410446 0x13dc34e810d0356 0x6de35e86f30016 0xe0432485951415))) (q (q (w 0x203c29082cb0446 0x25dc1ec86270a46 0x8064a384c70dbe 0x8261c4833f1419) (w 0x80411484fd0db9 0x13d432787b90c4e 0x1bcc37b8445128e 0x4c0a042018dbe)) (q (w 0xa2e27586f284bb 0x282c145814f0dd9 0x5e00b85250726 0x5c1c081030281) (w 0x82410086f104ba 0x75c35e867d036e 0x2b4c373831b03c2 0x24d436e40178dbe))))))))) (q (q (q (q (q (q (q (q (w 0x6de27586ec829f 0x80637981e18732 0x27c07481b506b5 0x840d088b1048e) (w 0x4340ef86bd03f2 0x13d432785610f72 0x75c0d5425d8de6 0x1af409986f3022e)) (q (w 0xc9c005869d04ba 0x45e04486f30866 0x19f408b8339065d 0x45e370820103b6) (w 0x22408383f70645 0x139c1c483770152 0x194452388ac8357 0x6ac1a280890642))) (q (q (w 0x45e37981e1022e 0x1494063814f1145 0x1b7410883f0829f 0x53c1cb869d126a) (w 0x1ee456986e7020e 0x1b8421984f50c9e 0x53e37986df002e 0x265c2ff83931415)) (q (w 0x24d436e8211062a 0x53c06a86030d3a 0x13d432787b90112 0x1bdc37082010866) (w 0x1b7c3798017022e 0x19f456986e709ce 0x5e56986e7060a 0x5c00981b70de5)))) (q (q (q (w 0x10344d240178636 0x45e224892e81ab 0x275a0a7c0130a45 0x3ec09241b786ee) (w 0x25c009852a824b 0xcfc07e409789c6 0x1061d7804081fb 0x75e1808339063d)) (q (w 0x7861ac80fb0781 0x133a100c3731075 0x4c382425d85da 0x17ec098428b89fa) (w 0x194c4834131872e 0xec05a8a088523 0xfe411f808b0262 0x27da098c013072e))) (q (q (w 0x33c1cc42ed89f2 0xa1c1ae40cf8026 0x4dc09a85b705be 0xb4c010864d0fea) (w 0x291c1a4868109ea 0x98438987f103e2 0x1114182832304a6 0x1c4433680170d82)) (q (w 0xcdc092881c850f 0x7c40ed8345012a 0xc7c191826109ce 0x1c8c1d5853d060a) (w 0x146c0ba8089050e 0xa1e275871f0a22 0xb4e00983911195 0xb52185c2130685))))) (q (q (q (q (w 0x1f6208ec109023a 0x8441ee42d58672 0xc5e0a980a88627 0x6d40a4831d0b05) (w 0x46c0e281ac8637 0x11dc31b8158835b 0xca6009881e863b 0xad2197c0030d1d)) (q (w 0x27441404337870e 0xea41374281850a 0x12a417482ef074a 0x1f24330852d0862) (w 0xe4c0d4426f8952 0xd0e1c4852485df 0xd6619f838913e9 0x1a121cdc491002d))) (q (q (w 0x22c421a8449045e 0x5bc002867b0372 0x1a4c149867a8753 0x5bc1d480a90756) (w 0x5a1e0c0050026 0x7e41d483c58436 0xe5c33c8aa5090e 0x27b41a543e182de)) (q (w 0x297c1b3829905c6 0x184c00b89f307a6 0x190c32680b70cc2 0x69c34288730892) (w 0x4541f0852107b2 0x19e422b83e7090e 0x1a0c1b08397154a 0x1a64002816f0cce)))) (q (q (q (w 0xf6205bc67b0026 0xf86009814f0206 0x45433f86c90cf1 0xf6414988630452) (w 0x1a64002816f0d26 0x5c1d4867887cb 0xf94246821b043a 0x19ec05b83e103f2)) (q (w 0x146c12b40b78d32 0x73c00b425786c2 0x7600e8016839f 0x1fc21d4c3ab12ad) (w 0x8a41e043e183e2 0x87433f80170cf2 0xd0c06381f90436 0x5bc1c480710d1e))) (q (q (w 0x13243f586388783 0x110c1cc80050952 0x70418180fd0d0a 0x126424b8017056a) (w 0x141e0846f090e 0x1c434783a90d26 0x1a3a038c16f0712 0x14009816f89d6)) (q (w 0x1a3a006c00d00e2 0x1429484eb016e 0x1c60158697001a 0x19e4038800b0d31) (w 0x2de276868a8017 0x283c53e400b8016 0x26921e0c74f0a7a 0x5a1f2c8730c8e)))))) (q (q (q (q (q (w 0x87c13e413f827e 0xebc1db836884fb 0x9340d8825687d3 0x193c32687b90c26) (w 0xe2405b425783f2 0x124c41943f18d2a 0xeac1f883b5056a 0xeac27b83f1028a)) (q (w 0x5142418832828b 0x5ba0a2c3ab07e2 0x1a541d584f712ae 0x21ac1dd897c87e3) (w 0xeac0a283f1007e 0x360068680828b 0x5160a283f18d32 0x53e0a782ed007d))) (q (q (w 0xfc2029c06b00a5 0x122c1f1406b86ee 0x209434c84110436 0x5ba10dc06b001a) (w 0x53e0358695029e 0xad41da830301d9 0x1a3c0518497090e 0xe2405484eb03de)) (q (w 0x171c2de8ac30d16 0x344128699048a 0x1a54108867f03f2 0x1ac0a786810382) (w 0x514349821b002e 0x2dc34a40ed8446 0x51419e816e828b 0x1a640768539076a)))) (q (q (q (w 0x1ac34a800d104a 0x13dc10e83c080d7 0x2a941f381a681db 0x1a2c347848d07d6) (w 0x21cc34284ed09d6 0x6e40b285cb0fea 0x1ac03886990a7a 0x5c24a8410828b)) (q (w 0x14f40768679028a 0x22c2076c0710d32 0x3b434981c50406 0x61c063414580d6) (w 0x2dc00b8315154a 0x17a40a2801711d2 0x1a6433f82110472 0x3b4349860900e2))) (q (q (w 0x2c49e800b0cf6 0x3b43498609038a 0x2e340806b0cf6 0x1a5205bc0710d01) (w 0xdc0fb40ed8016 0xc242fa41458fee 0x12644a384c8829f 0x211c0d3416f88de)) (q (w 0xfb438987270e46 0x86e24680a883df 0xb02184c329002d 0x6bc10b42c18586) (w 0x85e2768770835f 0x5a161c01b12a1 0x83400b42198432 0xc5624c8016841b))))) (q (q (q (q (w 0x882194c495002d 0x127400b422182f2 0xf0624d8016867b 0x5a01cc039002d) (w 0x5e40b943e38f9e 0x7460bc81d082e7 0x127a0a0c1790281 0x61c00b43f182f2)) (q (w 0xfde2458016830f 0x12820c4c189002d 0x5c400b43f982f2 0x102e474801682e3) (w 0x19220e6c1cd002d 0x5e44a3440d82f2 0x106647280168823 0x5a20dc1790b1d))) (q (q (w 0x289c00b441d9156 0x6460c88016883f 0x5a16ec2dd002d 0x5e408841e583ca) (w 0x52e0a580168223 0x5a1c7c38f002d 0x2b400b40b18162 0x2860508016815b)) (q (w 0x5a01dc1790075 0xc1c00b40eb81d6 0xa6614c8016860f 0x5a158c2b1002d) (w 0x2aec00b40c5818a 0x3460bc80d08847 0x5a0b3c167002d 0x5e4098442593c6)))) (q (q (q (w 0x5e16980168263 0x1e820bcc179050d 0xcbc38f4287842e 0x3b434b42d38eda) (w 0x4fc18a8406865f 0x10a61bf88fa862b 0x110624b838d1065 0x1dd221bc437116d)) (q (w 0xad2225c6970006 0x1136294895d05de 0xb42199c0950665 0x22943bb444f828e) (w 0x11561028a7288a7 0x22d222dc3c507b9 0x1ea41d588250436 0x86e3d48a6b08a6))) (q (q (w 0x10d4224822f0e8d 0x1ddc10181b91162 0x13b4394848d0d76 0x1ea410d86db00da) (w 0x1ea453585910f2e 0x1eac06288b480db 0x1ddc27487a900da 0x22420e406d8f52)) (q (w 0x1ea4276806c8437 0x13ec517801c80db 0xca41e2852109f2 0x10040f580a688a7) (w 0xf14290830908a6 0x13ac35b40a78652 0xd340a641eb8d62 0xda43a785210596))))))) (q (q (q (q (q (q (w 0x53627e82110a7a 0x6e435b896d10e9 0xb2627482c88613 0x84352818b05fd) (w 0x25dc1a385a5057e 0x19a444a85830cf2 0x16c43dc80e10d56 0x1adc22288750c9e)) (q (w 0x86c35542bf838a 0xafc0fc82ff01c2 0xd3635086b70d3e 0xbfa0c3c18705b9) (w 0x1aac1a68089083e 0x1a6c35b86b501c2 0x7ec15f869a85bb 0x1aac1f08140857f))) (q (q (w 0x13f404481df01c2 0x1a7c16d86b90422 0x1a8435a82dd057e 0x1aea15fc0e10d56) (w 0x844139869f0452 0x7e41848223069e 0x1aea16dc2bf0d42 0xc24111822904e6)) (q (w 0xcaa139c69f081a 0xbec0f3841b034a 0x49409686ad00ee 0x9fc352821f0412) (w 0x16c432185c30cf2 0x38435588750c9e 0x1adc0a686bb0372 0x49634d827313d6)))) (q (q (q (w 0x9fc08d82090d49 0x1adc43a864f0b62 0xca0a6c0e10d56 0x9cc0ef8133024a) (w 0x38435580890d36 0x92c0a68678824b 0x77c09981250446 0x1adc43a864f0f72)) (q (w 0x6e407086ab0112 0x13bc35841258d36 0x9fc08d86a50316 0x11540ef86790266) (w 0x6e416d81250d72 0x193c2d887b90d36 0x22415f86b710ea 0x49607086ab0d42))) (q (q (w 0xafc092829903d5 0x5361bb80a8824b 0x1aa418180130355 0x1aac0a681b7090e) (w 0x62e092801301c2 0xa3c26482410d3d 0x190c32586610b42 0x62c35d84a910ea)) (q (w 0xea435a842d0382 0x38435b80130792 0x62e1a786a1024a 0x8cc2bd80850305) (w 0x189c2d185530a96 0x5240a386790586 0x1a8c334813302b6 0x15843dc818b01c2))))) (q (q (q (q (w 0x10d443a864f0b62 0x1a6c0dc81250d6e 0x7e44bc40858d42 0x1a6c04281df0cf2) (w 0x21d432787b90316 0x1aac04486b70d42 0x1dc188408581c2 0x27a03bc50303ea)) (q (w 0xb240ef412586b6 0x21604286b7027e 0x21407080890d55 0x2372042c6b705fe) (w 0x4bc35340e1888e 0x63c1f7807b0302 0x10ec23a84390276 0x16cc10180030272))) (q (q (w 0x172c2d585c90c32 0x6f40b285cd0b42 0x4be10e813080f7 0x1e5a098c8d511b9) (w 0x434042413b8b22 0x52603e808b111a 0x2140c5c10d06a9 0xc3bb80c5025e)) (q (w 0x1e94222813b0e52 0x1ea436d869900da 0x382036c7a914d6 0x212062c1bd08ee) (w 0xb8c1a540e18716 0x4ee1658340825f 0x110c36882690da9 0x696362843d04aa)))) (q (q (q (w 0x6920dbc4eb0da1 0xac03641a584ea 0x21410e8a6e83cf 0x9541c988c483d7) (w 0x180c1cc82b50112 0x1b44051801304f2 0x13d4275839f13b6 0x16f433087f5061e)) (q (w 0xc042e385cb078a 0x13a4366893f0db2 0x82c3658a590452 0xcec50040a383d6) (w 0x12e422641f58602 0x14f4031848d04ae 0x7e445884f5000e 0x7ac08a820b0d96))) (q (q (w 0x9061e280a300da 0x1b5429e848d0615 0x904221842704aa 0x1b3404481f50d8a) (w 0x1b427b820b0d96 0xa9c12b42418146 0x18c24682ef0702 0x7e445884f5000e)) (q (w 0x21940694007822a 0x18e031848d05de 0xdb40f881dd07bd 0x18c36a842d04a2) (w 0x1c21381a504c2 0x82c3658241064e 0xf14051806d03d6 0x6da003ca6f036e)))))) (q (q (q (q (q (w 0x19ea031c3ab07d6 0x28e36a844303aa 0xf1405182090d89 0x7ac0f4800714de) (w 0xe24031820b0d96 0x82c365800714de 0x1afc1088a6e800f 0x1e36b86c1000e)) (q (w 0x212031c7ef0109 0x29b4392408b8116 0x6e420887228147 0x120c1dd81a881a7) (w 0x75624181a8834b 0x68c0b388cf02e5 0x12e424181a509ba 0xa520b3c3b90756))) (q (q (w 0x78c1f382311362 0xeb40b3817b08da 0x68c027806503aa 0xee40d2886b09ba) (w 0x53425c80410756 0x12e429a84f70906 0x10a2020c4f70756 0x13dc1d583a90882)) (q (w 0xc0c0d540658082 0x124c15a84f7007a 0x13dc1d583690082 0x534226803c829b) (w 0x1aa0a6c0410756 0x65a0a6c14d0006 0x6a2032c14d00ca 0xed42108065075a)))) (q (q (q (w 0x14a032c04100ca 0xeac15a83b506fe 0x106032804109ee 0xe340d440538926) (w 0x1b42020c0530082 0x1c7a029c42b086a 0x13ac08040658126 0xf20a6c04100da)) (q (w 0xfac1c4810109da 0x59e1d5804100da 0x1b40b3814d00c9 0x2554030414d8082) (w 0x874003808503f2 0x109c2938167014e 0x137c0808389001a 0x28d40a6831705f2))) (q (q (w 0x361d5804100da 0x12c02281d10039 0xefc02b8339078e 0x5341c4831705f2) (w 0x340208a350756 0x7440258122803b 0x149c03480a7043a 0x28d40a683890756)) (q (w 0xd72006c00d003a 0x145200ec16902d6 0x29cc2e38661061e 0xaac18180ae8083) (w 0xeac006837f07d6 0x112c393400d829a 0x12e1c3887a808b 0x67a02bc01307c1))))) (q (q (q (q (w 0x1860028035806a 0x1422484e90e89 0x92402a406980da 0x10d4213806100d2) (w 0x1cf202ac06d000a 0x154034c065053a 0x1421a843f0892 0x1a4036405580da)) (q (w 0x1a400980ca80d3 0x10d421f844900aa 0xd202ac06d000a 0x1114224873905ce) (w 0x10d421f80550ef2 0x21201ac06d000a 0xac3c040698706 0xae0368055006a))) (q (q (w 0x1d1201ac2070109 0x15c3a24055801a 0xc8a02bc4350892 0xc1404484e706a2) (w 0x8bc130865f015f 0x1421a81f100ae 0x15e03681e700c2 0x1e8c1b68375019d)) (q (w 0x79c03080570e82 0x10d4224842703e2 0x15e0368005088a 0x2143dc89370071) (w 0x1c144938a590cca 0x19c1c982cd018e 0x28d40068065056a 0x18618282f68073)))) (q (q (q (w 0x21201cc0650072 0x1494382821d14b2 0x8440204067818e 0x225c0a081df03f2) (w 0x224005811b00ce 0xbec01c84fb0702 0x1943c88005001a 0x1b40028a810017)) (q (w 0x111401580570e7a 0x142248435087e 0xe14042402b80da 0xac21f871e8073) (w 0x15e28480a28083 0x7ba032c02b0545 0x10403281f100ae 0xac2248435088a))) (q (q (w 0x10401587248083 0x1d0c22387a08057 0x1960a782f28083 0x2a4a033c0df0109) (w 0xedc03640cb951e 0x27c170829a819f 0x93c1cf808d07a2 0xc0410f812d0492)) (q (w 0x139402540df8676 0x114443282b50136 0x12e07e833f04c2 0x48e14f82a508fd) (w 0x21520a6c3af00d9 0x53e12285e1038a 0xdec29282b702a5 0x244c39b415386c2)))))))) (q (q (q (q (q (q (w 0x2a3c0e98451095e 0x54c1e982e109b6 0x6c40da825f0c02 0xe8c28986270946) (w 0x184c187852f02aa 0x193c32686610f72 0xca408d84f50c86 0x1cac338821710aa)) (q (w 0xac3ba8229007a 0x7f40fd81f90a52 0x5c44241538dfe 0x2140a984c707b2) (w 0x14a401e81fd03f6 0x53a00bc7750dfe 0xf401580170ffa 0x1dd437f82290a52))) (q (q (w 0x140f480710d96 0xac5328004802f 0x53e3ba800d0a52 0x184c06687f301cd) (w 0x9c028822b0b3e 0x58c327864d0c96 0x13d44418191009e 0x1c411b823503ee)) (q (w 0xa6403e87db00e6 0x4540a7841f027e 0xd84294802b000a 0x13f41088103001a) (w 0x9e3ba80170dfe 0x214212823f01a1 0x13f4006848d004e 0x5c37f87750422)))) (q (q (q (w 0x2cc1c8803a804f 0x13f4212823f010e 0x2554035403b8422 0xec042802b0406) (w 0x14294802707b2 0x1dd400b86ff007a 0x107c075803e8077 0x1bfc108803b03ca)) (q (w 0x9c1ec8775002e 0x49200bc03d0a52 0x6c03240278042 0x19201dc27f02c2) (w 0x77c03e89e1128a 0x32a01dc03b0266 0x1427486cb002e 0xfe11c806c802f))) (q (q (w 0x196078804d0305 0x22039c3770079 0x4741a5856902d6 0x93408489c50b06) (w 0x10040098a868013 0x123c13b407d8ee6 0x34610e8084819b 0xb1429281f91162)) (q (w 0x3341eb8497080e 0x7c43b9815b0266 0x136a066c07d0802 0x85c1cd81d30582) (w 0x10040d881c50372 0x174c25a40e78ee6 0xa040cd84590baa 0x9ac17483e511ba))))) (q (q (q (q (w 0x50c1988215042e 0x7c400b806d07da 0x19342db84490802 0x1dcc439864b0b42) (w 0x3ac066803c81d7 0x193c2d8844901ce 0x33615b877310e6 0x128c10983e5042d)) (q (w 0x39e3b9801700da 0x10040f882650629 0x39c01e83d7019a 0x1d9c1e640f18e6e) (w 0x16c0be8361048a 0x11e404280eb02b6 0xf41eb80f102ca 0xba40e288dd08de))) (q (q (w 0x1f400b806d042e 0x193c2d887b90892 0x192c2d0864d0c26 0x1cdc073877310e6) (w 0x16c17e8a8680b7 0x1dcc20080e7019a 0x9d202dc6cb0e6e 0x1dca066c26907d2)) (q (w 0x66400040e789ea 0x844b885f912c6 0xaa407285b1038a 0x1ee42008081112a) (w 0x1dcc22180e70c9e 0x33410b86cb0d16 0x5c036840100fa 0x639b805b0ee6)))) (q (q (q (w 0x16c00080730ee9 0x2a1a000c01700da 0x1b4109827d0512 0x10040f88773002e) (w 0x1d8c345405b8002 0x5c036803d06ee 0x103c27a407383f6 0xc1c03985cb0fea)) (q (w 0x16c10b83fb0eea 0x43b984010dfe 0x139c03c809c8003 0x83c042405b83e2) (w 0x402d8a8680e7 0x100400b806d0ee6 0x21c20e400180fa 0xf41bb840480b7))) (q (q (w 0x1da03cc01700da 0x21203bc20d0472 0x7ec10186ff057a 0x1f600b806d03f2) (w 0x1f4040c9490d15 0x1b2c21a80790372 0x1e203ec7730002 0x71400084350102)) (q (w 0x1e63658773042e 0x7e40fe805b0109 0x5c036853d00f2 0xf437f807d0802) (w 0x1f403b8773150e 0x6000801700da 0x5e25284ab11f1 0x104c1a584710011)))))) (q (q (q (q (q (w 0x91411281650392 0x98418c40098382 0xf621382990832 0xfe202dc2ad0135) (w 0x22416383df1466 0x7c4117813f060a 0x1e84020843104a2 0x92020c02b084e)) (q (w 0xe8414b836b00a2 0xf3c239847d05c2 0x1954309850b07a6 0xf6c10285c90b9e) (w 0x12143d387250236 0x1dfc0f1832306c2 0xc640fa804b04c2 0x7c41f380890156))) (q (q (w 0x1a54213872f09ca 0x96020803d098e 0xf60d381571499 0x16c50384ff1221) (w 0x9a413a830104b2 0x104012803d0632 0x1b2012c02b084e 0xe4c211402b86ee)) (q (w 0x1061da806c807b 0x292028c2b905e9 0x11dc3a24077844e 0x1e626684c905d2) (w 0x142a03ec4871515 0xd61b0838b006a 0x1f2040c0010e31 0x13f4189407d89f2)))) (q (q (q (w 0x1de0fe80768137 0x51204ec2030221 0xcb40bb40a589fa 0x39627b806c819b) (w 0x1b2073c33b0fc9 0x13fc03640eb8a06 0x426280806c81e3 0x1b2088c53d00d9)) (q (w 0x12e4036411d8426 0x50e11e806c824b 0x1b20a2c23b00d9 0x14dc036414f8982) (w 0x55629c806c82a7 0x1b20abc53500d9 0x14a41e1406d8a76 0x59629483d882c7))) (q (q (w 0x212059c0b30109 0xe5404240b5816a 0x21e043808482cf 0x2120b5c3970109) (w 0x48404241778722 0x5ee10c80848243 0x21206cc0d90109 0x2fc05e408581ba)) (q (w 0x37605f839c817b 0x55205fc0bf0441 0x1b20aac157035e 0x7ca036c0eb007e) (w 0x1b601f806d00ea 0x55203ac03f02a5 0x9b4141417d8082 0x7c0dd81128307))))) (q (q (q (q (w 0x44e54187f2803f 0x64608480f10569 0x55a0ccc00d14d9 0x3408f414d829a) (w 0x33c16a404b8096 0x66e00686d8819f 0x20a2c14502a5 0x2cc06c40018006)) (q (w 0x67e03981de81b3 0x46c41581f90075 0x22c07087d68077 0x69654080048347) (w 0x24a0d4c4eb0e09 0x14c09641ab8412 0x1441c84f50ef2 0xc3c1cf82290126))) (q (q (w 0x34478882a825b 0x1fd42758705025a 0x2a142e385cb0cc2 0x344003810d0372) (w 0x140fc8211078a 0x2c3bc412d80e2 0x1114029829d0017 0x1b44002809309ea)) (q (w 0xa2c5628704835f 0x200c0b282230452 0x2a0ddc005098e 0x6ec3c8809301be) (w 0x8b401d400b8236 0x149419481b90c4e 0xf4415d828b06c2 0x24c17d89270fe6)))) (q (q (q (w 0x16c43dc8673025a 0x27b408d81bb0f22 0x184c0d5800b00a6 0x1c432785610c9a) (w 0x6bc3218661000a 0x58c1b1403b8da2 0x29401b85c50172 0x1de4180870509ce)) (q (w 0x5ac50640378126 0xa2c01b40a5926a 0xec3bc833b014a 0x158430981ab0016) (w 0x6bc327864d0f72 0x4b403880930da2 0x2e00281a509d6 0xde0108597022d))) (q (w 0x1201dc14900e1 0x1702052c2290352 0x13f44f5840b007a 0x24c0ef81410422) (w 0x22411180a50422 0x52c1a50126 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14227611673),(1,5704785945),(2,8523808833),(3,1548328),(4,29233378012221586520863055766766925443526841147398),(5,125357815488577),(6,16980516960),(8,3173137236947160457220),(9,16980599013),(10,37783101264017565820493849),(11,2292187139034779041122569016295430),(14,222852179097177082285734805508),(15,129660873150806793201623057),(17,3300651863962746514136990435403236947538280452),(18,1031441420710125609),(19,5679287636773818297199455648292880),(20,1126020867551830112),(21,141304223744096),(25,1139515171947372714),(26,114856107283605798574096449),(27,6004286546531335130988368602857497),(28,139103053766684),(29,84632666357105610864468009),(30,9335178518315622957100),(31,12819325054),(32,122610244370528),(33,1823983139865886726),(34,16913170556),(36,4739062180264293245549874890880678384057319428),(37,132505446981728),(38,12986944728736519659541),(39,11678236816),(40,277327586008279246283613536262),(41,125352446599271),(42,1085477469681352776),(43,1024064),(44,408551647433832443026168086536),(45,8892375604550803562701),(46,103912170799148),(47,2048704128861886609078791503609881),(48,139103993241702),(49,12617809948),(50,871594416043232848184575500313),(51,8117414157133011845148),(52,121510733455388),(53,16979329048),(54,75566719162972187923562599),(55,9445872508950462038136),(56,8523358232),(57,12685107228),(58,1153058959533760638),(59,1414166021081915421),(60,7464550716374074988016394851188781),(61,2292162378419423809790433913151494),(62,1139541563380900010),(64,1736788),(65,7139940558178191818770932753309728),(66,8117414153834476961820),(67,1220636),(69,14295408668),(72,152837887868951),(73,125358553686081),(75,76473819347059323438211168),(77,1153060607123480672),(78,11806425149669153939481),(80,77380587633854581662744620),(81,2064448),(82,125352848924735),(83,140754468872236),(84,9445872513899808071776),(85,7047274569),(86,1139541012483342380),(87,124259512524996),(88,1058473471150161964),(89,12550627356),(90,14698111004),(91,1040408),(93,1135009365041324077),(94,981886983952621597),(95,1135011022428807197),(96,71637267486846572931096724),(97,71637267518373420261245076),(98,111225787599524400567001129),(99,139104060407995),(100,25389877335262724232364036),(101,1867988),(102,846781817947980019686780977156),(103,968391031161602144),(104,16980090908),(105,131944684036137),(106,7464206539726112064183526400270375),(107,140754468700347),(108,8117414171977224192028),(109,1126028565005615207),(110,9298154428527721324573),(112,121510329843740),(113,1585320401322631191),(114,16980598910),(115,999917329072070806),(116,1261042532360593416),(117,16845856894),(118,2072600),(120,16846250110),(122,9224218816399864447120),(123,90716420538408),(126,1031444725486919776),(128,1040504),(129,9335178533710396620988),(130,1441187618846138397),(131,130307430572135),(132,16846119038),(133,89464680084042320296747013),(136,141304224686206),(137,13909417042062166646816),(140,12986944727638283067409),(142,132507191197798),(143,2064612),(144,88520417607708),(145,13429734148748914417708),(146,132507192090750),(147,88521290416225),(148,14020088508101597437981),(149,13208337187766832242723),(151,17614238560735380040744109782501294086),(152,97020466474680590499651632),(157,77380587633866128548659240),(158,30225580658762185879633924),(159,15369281580),(161,12819095678),(162,1153058959533662334),(165,1058449279075696684),(166,9224457535221755002976),(167,131407411535998),(168,129207985914043),(169,1153058959533785214),(170,77380476908365690285572199),(171,1153058959534047358),(172,111225787599528249327460393),(178,141303351337057),(179,121510330736668),(181,139103053717532),(183,911200342216918585003840700457),(184,129205167022124),(185,102266259726381),(186,139100905013306),(187,139103052759068),(188,77682818922111854107426861),(189,12683935772),(190,633900866833331733170140012640),(191,89464311009550906924777497),(193,99135754595085519187116040),(195,9335043396030868791340),(196,130303202009132),(197,36574175475913289288097817),(198,13208377720163478659113),(199,7221280614359363798183568682098724),(200,16845996158),(202,15237474508084322050083),(203,1867840),(204,132499272106048),(205,132499473432616),(206,38085258778803846898647046),(207,102815344263196),(208,11806208974137992650769),(209,118761550774300),(210,138553766961217),(211,8892393618949313044681),(214,279803768724151304958199013401),(219,15301812264),(229,76166901973249599656656928),(230,132503030710316),(231,129207985799212),(232,97318457180205),(233,132506789388390),(235,990910129816895584),(236,1703910595355922362895970749956100),(237,13423403111),(240,122609909063777),(248,15369789542),(250,1031442526463664276),(255,1004424227301081185),(256,12987070831176628543513),(269,125908377108524),(271,132506789159014),(279,1062975420436652134),(280,128108407095399),(281,1783450743219552262),(296,1031441426146426982),(298,109959283810407),(301,11953940565911115702276),(302,111225344855152481691631633),(311,1022576860013924956294701457414),(312,972894631594926176),(323,16107864176),(328,2292179711696147517866733505642521),(329,4464621008333893500969),(332,132506519912492),(336,9224389972431117967570),(343,9261296970277437530260),(344,1085496715362746412),(346,15705260236),(353,89464347776934416151158801),(357,1153060609606656188),(359,12987016787981905403921),(360,19948973277235043740205060),(361,15302557796),(363,1805968741356404742),(364,299615645498825792033302880281),(367,15495773987504701005869),(370,257513593650417496849318592520),(374,1153060608600219836),(376,1126030214273056871),(397,255037713387343281610289389593),(398,309519165813086324480763338793),(407,1015832),(409,118761685926086),(410,130306423800013),(411,1053963823471042656),(414,139104127393836),(415,119311307448416),(417,9335178530960543547488),(418,119311374549089),(419,14610114065644726198278),(427,215421515808933400127878594564),(428,626466576656966763134902763616),(430,32039854976030798694629380),(435,12987079838376621506589),(437,277330608654923735874344075280),(440,12987016787980898795549),(444,11806208965891655442457),(446,121510733455456),(451,121510330736736),(452,139103053717600),(455,125908377100332),(460,137454323122278),(461,132507057823788),(472,12913288357382577635358),(473,16913301624),(478,141301808111712),(480,130307497500716),(482,16980090924),(490,36574175471427283189080093),(491,141304157569121),(493,96718677692073662367473689),(494,9445872513898264363104),(497,584378427639960483573290598444),(501,1153060609002873052),(504,8855504637150434525229),(507,139104127639596),(508,9298240007368015970349),(510,1053963823134769180),(517,1058450378654703660),(522,1071980962973802535),(523,9445872513899808006240),(524,1085495068914647084),(525,128654337433645),(539,13208364209365737611305),(551,2089251611165467458102012474867716),(557,9445872513898263609388),(558,257522055946651336867326459912),(578,1139539363417989240),(598,9298212976966775767068),(650,1523770),(679,1157564200911765568),(681,1787965338231554052),(688,3547417),(690,1031393042198175805),(693,9924726655810712150020),(696,128452426897000134244384806),(699,8701700954753858054934388629831705),(704,3252503),(709,3449113),(714,1067482317055295675),(715,10331032386649173729288),(720,3481969),(721,89464347790447414392070149),(725,3449129),(726,36574175336292354722398233),(728,3547433),(729,3416365),(730,3547437),(731,3514697),(734,3383611),(736,128656552190107),(737,3383639),(747,3252549),(751,3449161),(752,11806353092076257116185),(765,1139531116543770772),(769,137454725931218),(776,250085952602926880966257614870),(777,3514721),(780,3416421),(781,3449189),(786,125357748953229),(787,11806353092076257017881),(790,1130524467246309524),(810,3416445),(815,1085497817693896828),(816,3383679),(894,8634071634176657293499),(939,1139539363417989184),(945,96718234970215894344900633),(983,12986944727088997072925),(988,3547457),(996,3383655),(1007,137454121869525),(1008,1139541013222342776),(1014,96718234826097956214775833),(1016,16779067605),(1018,3449209),(1022,21542936680),(1025,4464621008333893345312),(1029,115459056893975),(1034,500914421643819640010762882085025894088710),(1037,1157564200911634496),(1038,117108324352148),(1045,4464580475937112850464),(1050,1153060609606656197),(1054,1022438076189417620),(1064,11806208974139200626713),(1069,111225344855152483302383633),(1071,1139543212782469240),(1073,4464621008333759127584),(1074,1085496718383685828),(1079,257511175429753319072771342344),(1081,206716306792489),(1086,99136086609449551411879961),(1088,3088665),(1094,10330505466592283009044),(1096,84628386370159656615223316),(1101,279796514172965306069961351188),(1110,8412688192243150422164),(1112,36573843402994766131363869),(1117,36574175475913290294861856),(1120,36573843258876828269748256),(1124,19647258394216945212899336),(1136,210022760964158),(1144,1080989263015518249),(1152,742796666782169733297973993489),(1153,153933775577095),(1174,1135035763589218428),(1178,11806488200064876650521),(1179,11806488200064876781609),(1183,11806353092076257107997),(1189,89464679944441726964629529),(1193,137454121836757),(1197,38387859353240413342638121),(1199,12752044187),(1208,11806208974137992618001),(1213,2150175607069896720337866078683142),(1218,16779067611),(1221,487338852971504678199287786186679093895176),(1223,1022435876964696212),(1224,10330361346456203501573),(1233,1153060607526346940),(1243,96718234970215894344867865),(1246,12987070831177568067609),(1248,1540282755445940249),(1262,138002401026172),(1264,84628386370172851560062996),(1266,116006530498644),(1269,139100973129882),(1270,1720444883556638767),(1283,128657491853432),(1284,1053968221517553861),(1286,14765719765),(1292,1157494381520748640),(1293,1026930674324283433),(1297,120960574849172),(1302,139104127590618),(1315,9224403481030506987717),(1316,9445818464107210014865),(1318,1085497817693896824),(1330,36573843402994765124673565),(1331,11806488217657465602079),(1334,16912425024),(1337,11806208974138261184544),(1344,16913301625),(1346,11806208965891655467037),(1360,11806208975237772812317),(1361,11806208975237504278545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462620 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27ac0f981710b81 0x136a05cc21109fa 0x734170823111c2 0x184c0b283d30562) (w 0x193407c85210cc2 0x4540a583f70c86 0xd6415a836109ea 0x22445685fb1446)) (q (w 0xc140028a1b014a 0xf405c800b04ce 0x69404984fd0422 0x2e43fe8aa08173) (w 0x29400580051436 0x37e0db80048173 0xa4c3a040b98172 0x1bec49f81fd001a))) (q (q (w 0x24d4401870881f3 0x140068071021a 0x3bc1d2802680e3 0x84446809f009a) (w 0x92c0da80b7022a 0x3e40388115048e 0x1ee42b086131546 0x286c27a864f0c9a)) (q (w 0x69400280b901be 0xf8a026c0a50016 0x11c060852509f2 0x19c04280f3024e) (w 0x6c451183050c4a 0x5ac2f0824b03f6 0x46c049808b01a2 0x1fd443981b6808f)))) (q (q (q (w 0x2da038c0050b96 0x11e28a8071008e 0x25c033c3bd00cd 0x5ac1a185270c5a) (w 0x25e27180c280e3 0xc8c18f862500cd 0x1c404b83dd060a 0x19e04580d102d6)) (q (w 0x19c02384eb0e79 0x30a002c093000a 0x5ac00280c7060a 0x29402680930116) (w 0x1b62002c1a50016 0x4740a9400b888a 0x7040988762808f 0x19e08e8156809b))) (q (q (w 0x1c64c8888109e9 0x24e22882610831 0x9b40a3812b02b9 0x2832048c0910aa6) (w 0x44c27a40978676 0x44405340a5821e 0xfdc01c82b4814f 0x2e629085230596)) (q (w 0x624042c0b50109 0xf1405c851703be 0xfdc15a800501ca 0xb4a05cc795067a) (w 0x5ac16940c18116 0x39406080b90a4a 0x2e63ca8005078a 0x102c01986fd030d))))) (q (q (q (q (w 0x200c0fe82230e0a 0xf40ef80f710c6 0x1e4c34782d3021a 0x29c3c883c501ca) (w 0x22405c8795000a 0xce3c984e905a6 0x257a05cc851004d 0x1654060c9eb0836)) (q (w 0xb64111870503e6 0x46c3c888f11006 0x1494291802b0222 0x1407280d102d6) (w 0x1e4c169868f0f2a 0x1e4c27486d10066 0xe7c08880668187 0xf3c07288f100a6))) (q (q (w 0x13a43ca800514ca 0x45454285cf0c26 0x1b4406183610066 0x19c1c48a8080cf) (w 0x7b40b480cc80cf 0x55c1118705073e 0x474088815301ae 0x2a0402988f101ca)) (q (w 0x19c39684f51322 0x171c2e185bd000a 0x172c3fa88730b16 0x434019820314e6) (w 0x1634786d10186 0x1cf400280970ef1 0x29cc2e587f510e6 0x19c01982030da2)))) (q (q (q (w 0x32c061868f021a 0xba414840058f26 0xcfc04483248067 0x16002871e80a7) (w 0x102a033c1e100d9 0x13bc002406d807e 0x1d607580748187 0x5dc063c0d10a45)) (q (w 0x12066c0e50056 0x1ac34b40d789d6 0x13ac06683b280d7 0x53c0a240cd800a) (w 0x3be274806a81bf 0x1d2079c00d0f41 0x165c0bf40f78946 0x1242e640f98042))) (q (q (w 0x93400d80210032 0x10ec0dc813908ba 0x116a024ca1908ea 0x44e3d380e50056) (w 0x63c1f7810b03b1 0x16cc30c85ab0302 0x90c02f85c90b96 0x4e408681530446)) (q (w 0x11d421d82030372 0x6040b483568217 0x226c2d9807f1202 0x17c30885a9044a) (w 0x6e409c810d1296 0x1d0a03fc4750406 0xfc441a807f00a6 0xa43bf810b08be)))))) (q (q (q (q (q (w 0x19d4397830d000a 0x2a404d85150712 0x1e9c07984c701ca 0x80c024811300d6) (w 0x32c002830d0226 0x65c061806b021a 0xa600284eb019a 0xa601480d70dad)) (q (w 0x281a024c0730e19 0xdf4503405381e2 0x3ac3f8407f870e 0x3ac03981f28137) (w 0x1ee42b080b88187 0x15ac01840b98236 0x18640c283ef031e 0x172400d80190b66))) (q (q (w 0x1e8200cc9b710de 0x21415a401b8222 0x14940ef83f70312 0xf1401e816b0116) (w 0xf6076811e8063 0x51452481d109b1 0xa1a042c11d043e 0x148401c816b10be)) (q (w 0x344072801b018e 0x7fc09281568073 0x1212063c0e5090a 0x1940ce406180c2) (w 0x92c264885b03fa 0x15843098639049a 0x188430f861b0f72 0x77c129813307de)))) (q (q (q (w 0x149423780891446 0xf1408d80e500c2 0x1c9433a80030102 0x8940b6857080c3) (w 0xe9c4bd8147002e 0xb3c1e783d306ba 0x184c4c887af06e2 0x172c2e685cf0b16)) (q (w 0x1b428a81fd0fda 0x46c1b0848508ae 0x19d439783c5038a 0x2b418180da802f) (w 0x18400b852507ee 0x714002843b0052 0x47c0728031078a 0xf439280030102))) (q (q (w 0x39c07d80bc802f 0x6b404a8743103a 0x1b428a808903fa 0xf141b08381090a) (w 0x194083852480cb 0x27943bf84e700c2 0xa41e28031002e 0xc040811f01ca)) (q (w 0x714002843b007a 0x30406140178e4a 0xc6068803f0b2a 0xcc08d80030031) (w 0x11d421d81c50272 0xce03389ea8033 0x640fd80310a29 0x394068816b0a4a))))) (q (q (q (q (w 0x6639280030102 0x80c22e800f00f5 0x1421d80170032 0x1c94014811b023e) (w 0xf14050400f807a 0xb4017801c802f 0x217c0c281810692 0x172404285b308de)) (q (w 0x88c02f82430e86 0x6e433a872f008e 0x84428a82030272 0x6c00b87a100de) (w 0x46c00180810072 0x54a00cc0e50e4a 0x121406381250286 0xc0c178401d81ca))) (q (q (w 0xa400e851f10be 0xa34199402d81ca 0x1d0c524833b0642 0x88c07f805f009e) (w 0x37c0a981570112 0x5c242851d024a 0x1e8403782110a2a 0x5e07283010036)) (q (w 0x139c00b81070a3d 0x1e8400c802d0602 0x46c040800f0036 0xa400287250006) (w 0x35c01e811f01ca 0x1600284eb0dae 0x3e0b380690569 0x5e1b982070a15)))) (q (q (q (w 0x20a00cc0f7017d 0x14a00dc08d0132 0xcfc0d140298212 0x35c0808004805b) (w 0xbe0cd86d4800b 0x972018c0550e81 0x2cc07a4039838e 0x11e04380d8807b)) (q (w 0x77a027c3ed0009 0x1409f808b02f6 0x15610d800480a7 0x21f4251841502bd) (w 0x7c43a280790042 0xa8202fc005037a 0x424020837d0606 0x16c0c887f080c3))) (q (q (w 0x19600281f103a6 0x1452033c38f0009 0x1ee42da80090136 0xc7431f836f06ca) (w 0x12004c2e9018a 0x1234002406984c2 0x1be1cd800480db 0x1203cc3e70009)) (q (w 0x1024002407b87ea 0x21620180048107 0x12043c3ff0009 0xfcc002408d84c6) (w 0x26624b8004812b 0x96a050c3c10009 0x114400240ad809e 0x2f624380048167))))))) (q (q (q (q (q (q (w 0x12060c4070009 0xfac00240c38c06 0x31e3f08004818b 0x12065c65f0009) (w 0x159400240cd9412 0x3660a8800481af 0x12058c0b10009 0xabc00240db948e)) (q (w 0x39e0e9800481cb 0x12075c2510009 0x7c400240f38532 0x3de0d3800481eb) (w 0x1207dc8650009 0x40c00240fd81fa 0x4e009800481ff 0x12081c2ed0009))) (q (q (w 0x28b40024107845e 0x44e027813c8217 0x1208bc1cf0009 0x5bc002411d827e) (w 0x49e5268004823f 0x12096c1f50009 0x1f40024025804a 0x13e027812280fb)) (q (w 0x1202dc05b0009 0x24c00241238732 0x41c05780ca800b 0x402049c0f500d2) (w 0x118c1fc40af89d2 0x4741828123066a 0x302065c10701d6 0x28606682b50142)))) (q (q (q (w 0x28407883050185 0x332075c0610183 0xc14091832301e2 0x3d4030808b01c2) (w 0x77c04d80be820f 0xcda04dc10701ea 0xdcc0d640bf81e2 0x47402980eb01e3)) (q (w 0x43402c40eb81ea 0x3ac00481070136 0x1d0c06b81c50042 0x1b5c34a80250f42) (w 0x22427486750e4a 0x2bc03280cb01ea 0x3d408487de8013 0x27744ad870c80b3))) (q (q (w 0xc1436c81230892 0x3cc02d80930e8a 0x77a02dc0f501ce 0x218c2b081f90076) (w 0x14c439810d0c9e 0x1d1439387a70d2e 0x122049c11d0db2 0x22c3dc81df126e)) (q (w 0x21cc0c581330c9e 0x7143a2800b0b5a 0x1b6404980b70093 0x1e9c02d87a30196) (w 0x474060405b8e4e 0x168402f81068137 0x193432585b10b6e 0x1a5c439818b0c9e))))) (q (q (q (q (w 0x1b643d387450016 0x164065809b0f46 0x3d4393805b00ca 0xf1402a40098012) (w 0x4c18281228017 0x1cc2004c00900b3 0x164004872f09d2 0x16608480a08013)) (q (w 0x16e0098099082d 0x17e08e817b00c5 0x202031c4ed0101 0x24031406589e2) (w 0x1c9400186948133 0xe00480990ee6 0x25c096833b0aed 0x30c24240098602))) (q (q (w 0x240c13784cc812f 0x193c32585610b42 0x12a408784f50c86 0x46204cc003085a) (w 0x334041409b85d6 0x40c09d40c1824e 0x11a061c0131346 0xacc0be404781c2)) (q (w 0xdf41af40cb8006 0x3440b580fe819b 0x254c38d40e78026 0xd843ab80a500f2) (w 0xc08084350026 0x3fc0bc80c4814b 0x1b0400580e7014a 0x2dc08087270026)))) (q (q (q (w 0x1740ef40a5815e 0x1ee42b089350076 0x1d1436c88730c9e 0x47402980050016) (w 0x2dc05780a50202 0x56c161844e8077 0x189c2d18133045a 0x1ee42d881df13da)) (q (w 0x190c32781f90cc2 0x6e427a808b1056 0x1cc436c843514ca 0x40405b811b0cee) (w 0x4bc1e940eb8006 0x1ee43098a6706ce 0x1b0c36281b3037e 0x22c4327864d0cd6))) (q (q (w 0x3dc12a84f514ca 0xe0415a807908ae 0x40408d83610726 0x3ac073820300da) (w 0xec05280af016e 0x10d4532406d8006 0x1b407f800701e7 0xec075801301ce)) (q (w 0xc08080af014a 0x1b608081990077 0xf2052c08b033d 0x39403980470242) (w 0x24d402e403d8116 0x11e05b805300aa 0x58409983790149 0x11c49b81b90e1a)))))) (q (q (q (q (q (w 0x2bc018802f0042 0x13d432787b90b62 0x34025806d04aa 0x131c05b81010076) (w 0xc608080630006 0x149418280870645 0x4c045816b03be 0x1c9c031803b81a2)) (q (w 0x1e8a023c101015e 0x401d805d89d2 0x2dc0188101008e 0x1b64016804880db) (w 0xec03680af01d6 0x40402f80470002 0x2c5364047816e 0x40403181010093))) (q (q (w 0x2c02e810080bf 0xc14138892c80bb 0x26408b80fd067e 0x1b6404981c500d2) (w 0x4005805d015e 0xc408080b700be 0x5e41a1405d808e 0x1c4a02fc0130152)) (q (w 0x18e407e87f510e6 0x12a402f811f0216 0x18c0018101085a 0x2bc06987270132) (w 0x2dc08087230d82 0x1b602e80470062 0x1b5406984351055 0x10b445d40738006)))) (q (q (q (w 0x1b4086820300e6 0x2dc018804700ba 0x1c9a018c0030202 0x1c8c0188057014e) (w 0x20c09982c2808f 0x9ec059806906d6 0x1d40b9807c80af 0x3143ab812501be)) (q (w 0x17639180130a9e 0x22421b801903bd 0xc8a00cc0030062 0x18418284e7017e) (w 0x174536406180f6 0x18c02387250062 0x138402c40478e4a 0x166001803102aa))) (q (q (w 0x1c9202ec03b0145 0x6541ae40498092 0xc3fa864305be 0x5d401f803280db) (w 0x1c6c3d7806d0df2 0xdc4263866d0e22 0x43c038864d0c26 0x195409487270026)) (q (w 0x1c9421684f50c8a 0x6c04f40338006 0x76c38988910042 0x12401983010012) (w 0xc402e810f0d82 0x1934309864f0ac2 0x1c94023842d09ea 0x1c9403180030d02))))) (q (q (q (q (w 0x2f406582b48013 0x11c263872500be 0xc440d805b0026 0x2244c780a08037) (w 0x1a407e833f022e 0x1240314033823a 0x6c53640478e4a 0x18c02380090e4a)) (q (w 0x3c19140098e4a 0x6e08880c4801f 0x2cc07d83fd1445 0x1b62023c08b00d2) (w 0xda024c00914e6 0x77c09986d9007e 0x16c402481f90176 0x13d432787b90ac2))) (q (q (w 0xc00480310866 0xc8c06c84ac806f 0x10b416c870d060a 0x1d1403480470f46) (w 0x46c01d84e9006e 0x14c0458009061a 0xc14007403f8006 0x22c03480b301f6)) (q (w 0x13a401d8696801f 0x72c004403f807e 0x1260fc8054808f 0x45400287a3008e) (w 0x2c01f800909d2 0x8cc2c08090808f 0x25c403880e9013e 0x1cc433b86d90042)))) (q (q (q (w 0x158432187c909d2 0x91c45881930b62 0x13d432787b9022a 0x1d1400180090866) (w 0x2c01f84e9008e 0x3cc00140478092 0x1561ea80028093 0x1b6400381110185)) (q (w 0x12402a86d50062 0xfc00484e9008e 0x1c274832e800f 0xa1415c80ac800f) (w 0x16dc2eb85a30306 0x193c32683470b62 0x19dc01b84f50636 0x240dc826d0866))) (q (q (w 0x3e201bc0030042 0x15842d882430446 0x1b6201fc0030f72 0x1c340eb8781006e) (w 0xf405d84e90e8a 0x14c003802d01c2 0x2401d830d0116 0x60c0288284806f)) (q (w 0x70c3dc85b710a2 0x20ac18d864f0c9a 0x84136843309ea 0x1c340fe800310c6) (w 0x33c3c086d900ce 0x13a43a2867703b6 0x43401880330016 0xc0048007006e)))))))) (q (q (q (q (q (q (w 0xc216818a807b 0xbc21a88c0808f 0x80c0868007008e 0x13a40048037007a) (w 0x1c077402f8006 0x162003c063005e 0x173c30989bd073e 0xf5c3d081170fda)) (q (w 0x35c08e800500d2 0x2c3d380530dae 0x1c00486950002 0x142c02783b0800b) (w 0x1964302862f137a 0x2e416b80430c2e 0x19d401881a1020a 0xc6c02980f106e6))) (q (q (w 0x1d0c06b80670a2a 0x2c3d386d7000a 0x1c00486950002 0x26c013402f8006) (w 0x16f42c5861300ee 0xbc2e385cb0b9e 0x1d0c18d8373021a 0x1b5c0338515000a)) (q (w 0x2c3d380d700a6 0x2400386950002 0x202c17240278006 0x139441e825306a6) (w 0x2c404280830182 0x94029810d023a 0x1b5c01080090002 0xbe03780070d2a)))) (q (q (q (w 0x254014898501b9 0xc145068321011a 0x1a5400080530016 0xbc0188009000e) (w 0x35c07887a10112 0x4029800b0f4e 0x9b436b80090d2a 0xc9c1a280070e86)) (q (w 0x160018005004e 0x10421b84a30299 0xc142ee80db0f92 0x94c04681830052) (w 0x33c3bf8021004a 0xcc3a186d703b6 0x1a540048001000a 0x9e0018031000e))) (q (q (w 0x9c08b807f1445 0x1c34a80010112 0x44a013c0050012 0x1f242c5812b1322) (w 0x7142e385cb10de 0x9b401387a10fda 0x1d0c06780210efe 0x94002803303b6)) (q (w 0x35c02986d7021a 0x1cbc000800b0f4e 0x2401886950cea 0x2782002c003000e) (w 0x162c09a81370192 0xf6c01085cb10de 0x1d0c36b80ab0372 0x46c1868005001e))))) (q (q (q (q (w 0x1e9c06b872f0cea 0xc00480070076 0x20541e589c08017 0xd942e185a102b2) (w 0xf6c00a85c70b9a 0x4b43bf86d7004a 0x704045872f0cea 0x1400587a108ee)) (q (w 0x1c004803b0f4e 0x10bc026400f8006 0x1e843a180d708ee 0xec005800f0f4e) (w 0xc0048005000e 0x11cc23e80568017 0x5c10087af08de 0x173c32a85ab0c26))) (q (q (w 0x1e9c1ed85c90b96 0x941828323090a 0x224096877f0dae 0x1426380b301f6) (w 0x1c39780090236 0xc8a007c0690016 0x4c0038305012e 0x195409487a70112)) (q (w 0x3c3d087630b92 0x2c101800700d2 0x42007c009000a 0x184c00f80e30046) (w 0x173c09a81370b56 0xf6c464886f0b96 0x6e4101811b06e6 0xc0108009000a)))) (q (q (q (w 0x1e44a9801c8023 0xc4088801b090a 0x21f200ac013000e 0x177c2d0817f01aa) (w 0x1d8c2e585cd0b56 0x443d380150f42 0x1d0c36b80ab0372 0x1cbc0058203001e)) (q (w 0xc00280070012 0x194005c0070d2a 0x2c00080ec801f 0x3c02240118012) (w 0x2832005c00b0022 0x11dc2e48655006a 0xb419f87a1013a 0x24002800b0096))) (q (q (w 0x1c36b400f800e 0x10405a80cc8023 0x2c01881090606 0x23401480da802b) (w 0xc1400380310646 0x5600580e1002a 0x2c181837d0645 0x262c0308018802f)) (q (w 0x60c1298017024e 0x43401f85e50c52 0x28643d08205002a 0x2400281b9004a) (w 0x1dfc28480110042 0x1d0c00581db019e 0xc0188007001e 0xe416840178112)))))) (q (q (w 0x23c09a8137031a 0x232443786290c7e 0x8400a810d007e 0x1cbc33a82050022) (w 0x76c067877f04da 0x240e080310016 0x5c217800508ee 0xc003800f0e86)) (q (w 0xe00386950112 0x3405480cb018d 0xc43d380130056 0xe0058003000e) (w 0x404084f100d5 0x1800b0012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h58 h64 h73 h84 h90 h91 h92 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462620 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1508,(R Z2588 u122 122),Z3742⟩,⟨Z453,(R Z1839 u44 44),Z2780,(R (R Z3945 u76 76) u96 96)⟩,⟨Z758,(R u121 Z2093 121),(R u121 Z3143 121),Z4057⟩,⟨Z1098,Z2361,Z3425,Z4145⟩⟩,⟨⟨Z161,(R Z1550 u96 96),(R Z2644 u123 123),Z3783⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1879 37),Z2803,(R Z3965 u96 96)⟩,⟨Z799,(R Z2167 u122 122),(R Z3206 u122 122),(R Z4074 u96 96)⟩,⟨(R u71 Z1158 71),Z2383,Z3477,(R Z4162 u124 124)⟩⟩,⟨⟨(R u7 Z316 7),Z1609,Z2663,Z3854⟩,⟨Z657,(R u37 Z1912 37),Z2847,(R (R Z3984 u84 84) u96 96)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R (R Z2272 u76 76) u124 124),Z3298,Z4110⟩,⟨Z1197,Z2430,Z3602,Z1197⟩⟩,⟨⟨(R u71 Z362 71),Z1752,(R u101 Z2732 101),Z3883⟩,⟨Z705,Z2011,(R u121 Z2939 121),Z4005⟩,⟨(R Z996 u28 28),Z2329,Z3339,Z4128⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2485,Z3656,(R u92 (R u91 Z1372 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1520,(R Z2593 u122 122),Z3757⟩,⟨(R u90 (R u73 Z476 73) 90),Z1845,Z2786,(R Z3950 u76 76)⟩,⟨Z768,(R u121 (R u73 Z2106 73) 121),Z3158,Z4061⟩,⟨Z1121,Z2367,Z3433,(R Z4150 u124 124)⟩⟩,⟨⟨Z259,Z1557,Z2648,Z3792⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1889 101),Z2811,Z3970⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3211,(R Z4078 u96 96)⟩,⟨(R u71 Z1171 71),Z2392,Z3509,(R Z4166 u124 124)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1630 u64 64),Z2667,Z3861⟩,⟨Z671,(R u101 Z1938 101),(R Z2881 u64 64),(R Z3989 u84 84)⟩,⟨Z924,Z2276,(R (R Z3316 u96 96) u124 124),Z4114⟩,⟨Z1202,Z2435,Z3615,Z1202⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1763 u66 66) u97 97),(R u101 Z2742 101),Z3897⟩,⟨(R u7 Z719 7),Z2028,(R u58 (R u57 Z2947 57) 58),Z4009⟩,⟨Z1028,Z2336,Z3373,Z4132⟩,⟨Z1447,(R u121 Z2525 121),Z3663,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1533 90),(R (R Z2616 u49 49) u59 59),Z3761⟩,⟨(R (R Z519 u9 9) u27 27),Z1858,Z2792,(R Z3955 u76 76)⟩,⟨Z772,(R (R Z2139 u41 41) u44 44),Z3188,(R Z4065 u96 96)⟩,⟨Z1128,Z2371,Z3439,Z4154⟩⟩,⟨⟨(R Z269 u5 5),Z1569,Z2654,Z3818⟩,⟨Z629,(R u101 Z1896 101),Z2821,Z3974⟩,⟨(R (R Z833 u25 25) u49 49),(R Z2219 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4099⟩,⟨Z1182,Z2408,Z3515,Z1182⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1672 1) 37),Z2685,Z3866⟩,⟨Z676,(R u37 (R u7 Z1962 7) 37),Z2886,(R Z3993 u84 84)⟩,⟨Z973,(R u101 Z2310 101),Z3321,Z4119⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z2460 u44 44) u64 64),Z3619,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1788,Z2757,Z3921⟩,⟨(R u7 Z725 7),Z2033,(R u58 (R u57 Z2952 57) 58),Z4013⟩,⟨Z1058,Z2344,Z3385,Z4136⟩,⟨Z1475,Z2568,Z3690,Z1475⟩⟩⟩,⟨⟨⟨Z155,(R u90 Z1543 90),Z2632,Z3776⟩,⟨Z547,Z1868,Z2797,(R Z3959 u76 76)⟩,⟨Z776,Z2158,Z3199,(R Z4070 u96 96)⟩,⟨(R u7 Z1146 7),Z2375,Z3449,Z4158⟩⟩,⟨⟨Z293,(R u91 Z1592 91),Z2659,Z3828⟩,⟨(R u73 Z637 73),(R u37 Z1906 37),Z2834,Z3978⟩,⟨Z877,Z2250,(R Z3260 u123 123),Z4106⟩,⟨Z1193,Z2418,Z3540,Z1193⟩⟩,⟨⟨(R u7 Z340 7),Z1734,(R u37 Z2703 37),Z3879⟩,⟨Z701,(R u101 (R u71 Z1988 71) 101),Z2907,(R Z3997 u84 84)⟩,⟨(R Z991 u28 28),(R u101 Z2317 101),Z3327,Z4124⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2480,Z3645,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R (R Z1817 u67 67) u97 97),Z2769,(R Z3939 u76 76)⟩,⟨(R u71 Z745 71),Z2051,(R u121 Z3136 121),(R Z4050 u96 96)⟩,⟨Z1076,Z2349,Z3397,Z4141⟩,⟨Z1500,Z2574,Z3715,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1514,(R Z2589 u122 122),Z3743⟩,⟨Z455,(R Z1842 u44 44),Z2781,(R Z3946 u76 76)⟩,⟨Z759,(R u121 Z2096 121),(R u121 Z3144 121),Z4058⟩,⟨Z1100,Z2362,Z3427,Z4147⟩⟩,⟨⟨Z164,Z1553,(R Z2645 u123 123),Z3784⟩,⟨Z599,(R u37 Z1880 37),Z2806,Z3966⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2168 u122 122),(R Z3207 u122 122),(R Z4075 u96 96)⟩,⟨(R u71 Z1163 71),Z2385,Z3488,Z4163⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1627 u28 28),Z2664,Z3858⟩,⟨Z659,(R u101 Z1932 101),Z2855,(R Z3985 u84 84)⟩,⟨Z917,(R (R Z2273 u76 76) u124 124),Z3304,(R Z4111 u124 124)⟩,⟨Z1199,Z2432,Z3610,Z1199⟩⟩,⟨⟨(R u71 Z365 71),Z1755,(R u101 Z2734 101),Z3885⟩,⟨(R u7 Z710 7),Z2022,(R u121 Z2940 121),Z4006⟩,⟨Z1023,Z2330,Z3351,Z4129⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2487,Z3658,(R u92 (R u91 Z1373 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1525 u26 26),Z2594,Z3758⟩,⟨(R u90 Z485 90),Z1846,Z2788,(R Z3951 u76 76)⟩,⟨Z769,(R u121 (R u73 Z2109 73) 121),(R (R Z3182 u61 61) u64 64),(R Z4062 u124 124)⟩,⟨Z1124,Z2368,Z3434,Z4151⟩⟩,⟨⟨Z261,Z1562,Z2649,Z3805⟩,⟨(R (R Z625 u5 5) u9 9),(R u101 Z1891 101),Z2813,Z3971⟩,⟨(R u1 Z814 1),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3231,Z4085⟩,⟨(R u71 Z1172 71),Z2394,Z3510,Z4167⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1631 u28 28) u64 64),Z2674,Z3862⟩,⟨Z673,(R u101 Z1939 101),(R Z2883 u64 64),(R Z3990 u84 84)⟩,⟨(R Z943 u27 27),(R u37 Z2291 37),Z3317,Z4115⟩,⟨Z1205,Z2437,Z3616,Z1205⟩⟩,⟨⟨(R u71 Z369 71),Z1765,(R u101 Z2745 101),(R Z3899 u84 84)⟩,⟨(R u7 Z720 7),Z2029,(R u58 (R u57 Z2948 57) 58),Z4010⟩,⟨Z1032,Z2340,Z3375,Z4133⟩,⟨Z1461,(R (R Z2537 u81 81) u97 97),Z3665,Z1461⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1534,(R (R Z2618 u49 49) u59 59),Z3762⟩,⟨(R u91 (R u73 Z531 73) 91),Z1865,Z2793,(R Z3956 u76 76)⟩,⟨Z773,Z2144,Z3193,(R Z4067 u96 96)⟩,⟨(R u7 Z1137 7),Z2372,Z3443,(R Z4155 u124 124)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1579 u27 27),Z2655,Z3823⟩,⟨(R u73 Z631 73),(R u101 Z1901 101),Z2824,Z3975⟩,⟨Z864,(R Z2220 u123 123),(R (R Z3236 u59 59) u64 64),Z4103⟩,⟨Z1184,Z2409,Z3528,Z1184⟩⟩,⟨⟨(R u7 Z335 7),Z1712,(R (R Z2697 u84 84) u124 124),Z3868⟩,⟨Z678,(R u37 (R u7 Z1971 7) 37),Z2888,(R Z3994 u84 84)⟩,⟨Z982,(R u101 Z2311 101),Z3322,Z4120⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z2461 u44 44) u64 64),Z3620,(R (R Z1230 u84 84) u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1799,Z2762,Z3927⟩,⟨(R u71 Z733 71),Z2034,(R u58 (R u57 Z2954 57) 58),(R Z4014 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2345,Z3386,(R Z4137 u124 124)⟩,⟨(R Z1495 u89 89),Z2570,Z3691,(R Z1495 u89 89)⟩⟩⟩,⟨⟨⟨Z158,(R u90 Z1544 90),Z2639,Z3778⟩,⟨(R (R Z569 u28 28) u44 44),Z1869,Z2798,(R Z3960 u84 84)⟩,⟨Z777,Z2161,Z3200,(R Z4071 u96 96)⟩,⟨(R u7 Z1148 7),Z2377,Z3452,(R Z4159 u124 124)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u91 Z1597 91),Z2660,Z3829⟩,⟨(R u73 Z644 73),(R u37 Z1907 37),Z2837,Z3979⟩,⟨Z880,Z2251,(R Z3263 u123 123),Z4107⟩,⟨Z1194,Z2420,Z3545,Z1194⟩⟩,⟨⟨(R u7 Z341 7),Z1737,(R u37 Z2716 37),Z3880⟩,⟨Z702,(R u101 (R u71 Z1997 71) 101),Z2908,(R Z3998 u84 84)⟩,⟨(R Z992 u28 28),(R u101 Z2320 101),Z3328,Z4125⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2482,Z3651,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1818,Z2772,(R (R Z3940 u76 76) u84 84)⟩,⟨(R u71 Z746 71),Z2054,(R u121 Z3137 121),Z4053⟩,⟨Z1087,Z2354,Z3412,Z4142⟩,⟨Z1502,Z2579,Z3716,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1515,(R Z2591 u122 122),Z3754⟩,⟨(R (R Z465 u9 9) u26 26),(R Z1843 u44 44),Z2783,(R Z3948 u76 76)⟩,⟨Z761,(R u121 (R u73 Z2100 73) 121),(R u121 Z3149 121),Z4059⟩,⟨Z1102,Z2365,Z3430,Z4148⟩⟩,⟨⟨(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),Z1555,(R Z2646 u123 123),Z3787⟩,⟨Z602,(R u37 Z1885 37),Z2807,Z3968⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2169 u122 122),(R Z3209 u122 122),(R (R Z4076 u96 96) u124 124)⟩,⟨(R u71 Z1167 71),Z2388,Z3501,Z4164⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1628 u28 28) u64 64),Z2665,Z3859⟩,⟨Z664,(R u101 Z1936 101),Z2856,(R Z3987 u84 84)⟩,⟨Z918,(R (R Z2274 u76 76) u124 124),(R (R Z3313 u96 96) u124 124),Z4112⟩,⟨Z1200,Z2433,Z3613,Z1200⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1760 u66 66) u97 97),(R u101 Z2736 101),Z3886⟩,⟨(R u7 Z713 7),Z2023,(R u121 Z2942 121),Z4007⟩,⟨Z1024,Z2332,Z3359,Z4130⟩,⟨(R u92 (R u91 Z1375 91) 92),(R u121 Z2516 121),Z3660,(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u90 Z1531 90),Z2613,Z3759⟩,⟨Z493,Z1847,Z2790,(R Z3953 u76 76)⟩,⟨Z770,Z2117,Z3186,Z4063⟩,⟨Z1126,Z2369,Z3436,Z4152⟩⟩,⟨⟨Z264,Z1563,Z2652,Z3809⟩,⟨(R u73 Z626 73),(R u101 Z1892 101),Z2815,Z3972⟩,⟨(R u1 Z817 1),(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4091⟩,⟨(R u71 Z1174 71),Z2401,Z3512,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1632 u28 28) u64 64),Z2676,Z3863⟩,⟨Z674,Z1957,(R Z2884 u64 64),(R Z3991 u84 84)⟩,⟨(R u91 Z961 91),(R u101 Z2304 101),Z3318,Z4116⟩,⟨Z1212,(R (R Z2456 u44 44) u64 64),Z3617,Z1212⟩⟩,⟨⟨(R u71 Z370 71),Z1773,Z2748,(R Z3909 u96 96)⟩,⟨(R u7 Z722 7),Z2030,(R u58 (R u57 Z2949 57) 58),Z4011⟩,⟨Z1034,Z2342,Z3382,Z4134⟩,⟨(R (R Z1469 u25 25) u61 61),Z2541,Z3670,(R (R Z1469 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1535,(R Z2619 u59 59),Z3763⟩,⟨(R u91 (R u73 Z535 73) 91),Z1866,Z2794,(R (R Z3957 u76 76) u124 124)⟩,⟨Z774,Z2154,Z3194,(R Z4068 u96 96)⟩,⟨(R u7 Z1139 7),Z2373,Z3445,Z4156⟩⟩,⟨⟨Z287,(R u91 Z1590 91),Z2656,Z3826⟩,⟨(R u73 Z632 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2832,Z3976⟩,⟨Z865,(R Z2221 u123 123),(R Z3258 u123 123),Z4104⟩,⟨Z1187,Z2411,Z3534,Z1187⟩⟩,⟨⟨(R u7 Z338 7),Z1726,(R (R Z2699 u84 84) u124 124),Z3874⟩,⟨Z687,(R u37 (R u7 Z1973 7) 37),Z2902,(R Z3995 u84 84)⟩,⟨Z986,(R u101 Z2313 101),Z3323,Z4121⟩,⟨(R (R Z1234 u84 84) u96 96),Z2462,Z3632,(R (R Z1234 u84 84) u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R (R Z1813 u67 67) u97 97),Z2766,(R Z3933 u124 124)⟩,⟨(R u71 Z739 71),Z2035,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4015⟩,⟨(R (R Z1072 u69 69) u81 81),Z2347,Z3388,Z4138⟩,⟨(R Z1496 u89 89),Z2571,Z3696,(R Z1496 u89 89)⟩⟩⟩,⟨⟨⟨Z159,(R u90 Z1545 90),(R Z2641 u123 123),Z3780⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 Z1873 37),Z2799,Z3961⟩,⟨Z778,(R Z2164 u122 122),Z3204,(R Z4072 u96 96)⟩,⟨(R u7 Z1149 7),Z2379,Z3454,Z4160⟩⟩,⟨⟨(R u7 Z306 7),(R u91 Z1598 91),Z2661,Z3830⟩,⟨(R Z649 u69 69),(R u37 Z1908 37),Z2841,(R Z3980 u84 84)⟩,⟨(R Z889 u26 26),Z2254,Z3292,Z4108⟩,⟨Z1195,Z2424,Z3589,Z1195⟩⟩,⟨⟨(R u7 Z344 7),Z1749,(R (R Z2722 u49 49) u61 61),Z3881⟩,⟨Z703,(R u101 (R u71 Z1999 71) 101),Z2909,Z4001⟩,⟨(R Z994 u28 28),(R u101 Z2322 101),Z3333,(R Z4126 u124 124)⟩,⟨(R u90 Z1331 90),Z2483,Z3652,(R u90 Z1331 90)⟩⟩,⟨⟨Z440,Z1822,Z2773,(R Z3941 u76 76)⟩,⟨(R u71 Z749 71),Z2057,(R u121 Z3138 121),Z4055⟩,⟨Z1094,Z2356,Z3417,Z4143⟩,⟨Z1503,Z2583,Z3719,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z1516,(R Z2592 u122 122),Z3756⟩,⟨(R u90 (R u73 Z472 73) 90),(R Z1844 u44 44),Z2784,(R Z3949 u76 76)⟩,⟨Z764,(R u121 Z2102 121),(R u121 Z3150 121),Z4060⟩,⟨Z1109,Z2366,Z3432,Z4149⟩⟩,⟨⟨Z247,Z1556,Z2647,Z3791⟩,⟨Z609,(R u37 (R Z1888 u5 5) 37),Z2808,Z3969⟩,⟨(R (R Z809 u76 76) u96 96),Z2170,(R Z3210 u122 122),(R Z4077 u96 96)⟩,⟨(R u71 Z1169 71),Z2389,Z3505,(R Z4165 u124 124)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1629 u28 28) u64 64),Z2666,Z3860⟩,⟨Z670,(R u101 Z1937 101),Z2859,(R Z3988 u84 84)⟩,⟨Z921,(R (R Z2275 u76 76) u124 124),(R (R Z3315 u96 96) u124 124),Z4113⟩,⟨Z1201,Z2434,Z3614,Z1201⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1761 u66 66) u97 97),(R u101 Z2738 101),(R Z3895 u76 76)⟩,⟨(R u7 Z716 7),Z2025,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4008⟩,⟨Z1025,Z2333,Z3372,Z4131⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z2519 121),Z3661,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1532 90),(R (R Z2615 u49 49) u59 59),Z3760⟩,⟨Z500,Z1849,Z2791,(R Z3954 u76 76)⟩,⟨Z771,Z2135,Z3187,Z4064⟩,⟨Z1127,Z2370,Z3437,Z4153⟩⟩,⟨⟨Z267,Z1568,Z2653,Z3816⟩,⟨Z628,(R u101 Z1895 101),Z2817,Z3973⟩,⟨(R u1 Z823 1),(R Z2217 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4097 u124 124)⟩,⟨(R u71 Z1175 71),Z2404,Z3514,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u1 Z1666 1) 37),Z2679,Z3864⟩,⟨Z675,Z1958,(R Z2885 u64 64),(R Z3992 u84 84)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 Z2307 101),Z3319,Z4117⟩,⟨Z1224,(R (R Z2458 u44 44) u64 64),Z3618,Z1224⟩⟩,⟨⟨Z386,Z1787,Z2753,Z3918⟩,⟨(R u7 Z723 7),Z2031,(R u58 (R u57 Z2951 57) 58),Z4012⟩,⟨Z1041,Z2343,Z3384,Z4135⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z2564 u49 49),Z3689,(R (R Z1470 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨Z141,Z1536,Z2627,Z3764⟩,⟨(R u91 Z538 91),Z1867,Z2796,(R Z3958 u76 76)⟩,⟨Z775,Z2156,Z3198,(R Z4069 u96 96)⟩,⟨(R u7 Z1145 7),Z2374,Z3446,Z4157⟩⟩,⟨⟨Z288,(R u91 Z1591 91),Z2657,Z3827⟩,⟨Z635,Z1905,Z2833,(R Z3977 u124 124)⟩,⟨Z876,(R Z2222 u123 123),(R Z3259 u123 123),Z4105⟩,⟨Z1191,Z2414,Z3536,Z1191⟩⟩,⟨⟨(R u7 Z339 7),Z1729,Z2700,Z3875⟩,⟨Z688,(R u37 (R u7 Z1974 7) 37),Z2906,(R (R Z3996 u84 84) u124 124)⟩,⟨Z989,(R u101 Z2316 101),Z3325,Z4123⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2463,Z3635,(R u92 (R u90 Z1325 90) 92)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R (R Z1814 u67 67) u97 97),Z2768,Z3935⟩,⟨(R u71 Z740 71),Z2049,(R u121 Z3132 121),Z4016⟩,⟨(R (R Z1075 u69 69) u81 81),Z2348,Z3390,Z4139⟩,⟨(R Z1498 u89 89),Z2573,Z3708,(R Z1498 u89 89)⟩⟩⟩,⟨⟨⟨Z160,Z1546,(R Z2642 u123 123),Z3782⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1875 37),Z2802,Z3964⟩,⟨Z788,(R Z2166 u122 122),(R Z3205 u122 122),(R Z4073 u96 96)⟩,⟨Z1151,Z2382,Z3458,Z4161⟩⟩,⟨⟨(R u7 Z315 7),Z1608,Z2662,Z3832⟩,⟨Z652,(R u37 Z1909 37),Z2843,(R Z3983 u84 84)⟩,⟨(R u90 Z908 90),Z2260,Z3293,Z4109⟩,⟨Z1196,Z2427,Z3599,Z1196⟩⟩,⟨⟨Z360,Z1750,(R u101 Z2729 101),Z3882⟩,⟨Z704,(R u101 (R u71 Z2000 71) 101),Z2911,(R Z4002 u96 96)⟩,⟨(R Z995 u28 28),Z2325,Z3335,(R Z4127 u124 124)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2484,Z3654,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨Z451,Z1831,Z2776,(R Z3944 u76 76)⟩,⟨(R u71 Z751 71),Z2059,(R u121 Z3142 121),Z4056⟩,⟨Z1097,Z2358,Z3424,(R Z4144 u124 124)⟩,⟨Z1504,Z2586,Z3722,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
