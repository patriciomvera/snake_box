import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 89464347826477860678565896) (lf 1646665) (lf 139104396091627)) (node (node (lf 647215) (lf 116558433779736) (lf 647215) (lf 647215)) (lf 62125695688749) (lf 62127843385361) (lf 2089209)) (node (node (lf 10330428900450345598984) (lf 105565330604086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12953526425) (lf 139103322218709) (lf 3195139)) (node (node (lf 106113677861009) (lf 13893173320) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 1612345848116068390) (lf 3506497))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 8855504637150434525356)) (node (node (lf 3288473609) (lf 13423050824) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 14832804037) (lf 16712016089)) (node (node (lf 837756402579759250) (lf 13087752250) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 53332690034775) (lf 3244303)) (node (node (lf 1351717) (lf 15301640271) (lf 1351717) (lf 1351717)) (lf 96716463925156082222497824) (lf 66527500738601) (lf 3244363))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 1925339) (lf 9372026984762365821102)) (node (node (lf 1237139) (lf 11274838056) (lf 1237139) (lf 1237139)) (lf 1515685) (lf 136903762043081) (lf 210015244632158)) (node (node (lf 6375596055) (lf 116561118134336) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 9371950412022486253726) (lf 3178785)) (node (node (lf 125905692565637) (lf 131955623329876) (lf 125905692565637) (lf 125905692565637)) (lf 1597507) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 16643981319) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 15906480269) (lf 132507057856689)) (node (node (lf 30238650343447) (lf 105564659515436) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 6376087579) (lf 141304358772929)) (node (node (lf 53330676293657) (lf 14362894422) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 9445746397715736690848) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 139653010145376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840344261) (lf 1630363545496281130) (lf 3539303)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 12101424440460528091144) (lf 139104127639725)) (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 132506252353737) (lf 2089191)) (node (node (lf 14563877015) (lf 12214460470) (lf 14563877015) (lf 14563877015)) (lf 16711622809) (lf 139103322218653) (lf 3375365)) (node (node (lf 7084274890716363292816) (lf 125357748158536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866551) (lf 62129454243941) (lf 3195205))) (node (node (node (lf 1122437) (lf 1278087) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 745551) (lf 69826572574827)) (node (node (lf 5436219409) (lf 14362574934) (lf 5436219409) (lf 5436219409)) (lf 132503030833321) (lf 188022797295686) (lf 2072701)) (node (node (lf 12684861595) (lf 117660227125306) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 69825498701855) (lf 3457297)) (node (node (lf 55528357437477) (lf 16107044943) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238511067168) (lf 62129453998121) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125925) (lf 6241787981) (lf 62129856946257)) (node (node (lf 1286291) (lf 13892911144) (lf 1286291) (lf 1286291)) (lf 34638441930791) (lf 123709622493337) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (lf 16980123837) (lf 1585320401457250336) (lf 3260711)) (node (node (lf 30239321546787) (lf 123159664394326) (lf 30239321546787) (lf 30239321546787)) (lf 1630403) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 7379454317793297612932) (lf 17046683655) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702699) (lf 909391) (lf 9445818464107210014928)) (node (node (lf 47832447049751) (lf 11543371820) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 122060556427418) (lf 141304224686305)) (node (node (lf 10625756967207516225552) (lf 15302418532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 34638576148527) (lf 130307497435301) (lf 3473719)) (node (node (lf 22542605918217) (lf 138553766936676) (lf 22542605918217) (lf 22542605918217)) (lf 125908377182341) (lf 130857723322538) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 119311039013061) (lf 139104396091597)) (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 62125695672337) (lf 8855446076609906966728) (lf 1892535)) (node (node (lf 7969822190145161576584) (lf 123157516910646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150449853405433495704) (lf 139103053652125) (lf 3547567)) (node (node (lf 1335331) (lf 138551887888456) (lf 1335331) (lf 1335331)) (lf 9371810785588751548574) (lf 66528037642343) (lf 3342663))) (node (node (node (lf 1613957) (lf 11543830572) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 1695949) (lf 69826438324327)) (node (node (lf 10805715081) (lf 16107405424) (lf 10805715081) (lf 10805715081)) (lf 132504104607913) (lf 999917878962077846) (lf 139104127525053)) (node (node (lf 14832378013) (lf 131953878499386) (lf 14832378013) (lf 14832378013)) (lf 12953559227) (lf 123710025195735) (lf 3424537)) (node (node (lf 15369281699) (lf 16912449615) (lf 15369281699) (lf 15369281699)) (lf 141300197728441) (lf 136904835916005) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 15033171975) (lf 40133852274697) (lf 40133852274697)) (lf 130303739076749) (lf 100344827939109294114897932) (lf 13577312605488510992464)) (node (node (lf 1253509) (lf 125355600674856) (lf 1253509) (lf 1253509)) (lf 1396149973103861798) (lf 136904298930377) (lf 141304359002361)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (lf 16980091053) (lf 123709890961617) (lf 3457321)) (node (node (lf 56628540137507) (lf 136353804124246) (lf 56628540137507) (lf 56628540137507)) (lf 55531042054213) (lf 136905372803241) (lf 3391845))) (node (node (node (lf 95118293082253) (lf 94568200896536) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 1958095) (lf 9445818464106941382832)) (node (node (lf 7895918115861830975622) (lf 123156845821996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023577) (lf 12839492372788973043788) (lf 141303956250817)) (node (node (lf 106113677910169) (lf 16107724912) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 129757741613220) (lf 3391803)) (node (node (lf 57728185999399) (lf 138553901154406) (lf 57728185999399) (lf 57728185999399)) (lf 1630279) (lf 68727060930661) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 1140957193) (lf 12483526714) (lf 1140957193) (lf 1140957193)) (lf 62126769446929) (lf 186923151433796) (lf 206716307046456)) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455803985946) (lf 9298167940976811278492) (lf 3178765)) (node (node (lf 11208532131) (lf 14362001487) (lf 11208532131) (lf 11208532131)) (lf 35738356260913) (lf 66527500754985) (lf 3457353))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 1794255) (lf 110621361578709332567638062)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 8855234388183685070992) (lf 119311441764505) (lf 139104060407996)) (node (node (lf 2214846487) (lf 13087801408) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 140202833862815) (lf 3195163)) (node (node (lf 15369314469) (lf 117661971955796) (lf 15369314469) (lf 15369314469)) (lf 9445602264933595545776) (lf 132506789404873) (lf 3539287))) (node (node (node (lf 110512261111941) (lf 15435874311) (lf 110512261111941) (lf 110512261111941)) (lf 8707709974640019669132) (lf 14832738501) (lf 13577312605488242360368)) (node (node (lf 1745029) (lf 138549740404776) (lf 1745029) (lf 1745029)) (lf 1396149973036613654) (lf 8265118743802991411352) (lf 141304358969585)) (node (node (lf 35736342749209) (lf 1695939) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 9445746397716005191888) (lf 3391789)) (node (node (lf 100616656707747) (lf 126458870415456) (lf 100616656707747) (lf 100616656707747)) (lf 46734412128261) (lf 9150666052579047833768) (lf 3408231))) (node (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 62128917192781) (lf 991317)) (node (node (lf 18143619768329) (lf 136350985551916) (lf 18143619768329) (lf 18143619768329)) (lf 12416639129) (lf 139103053766869) (lf 9482770506747171700928)) (node (node (lf 123705863938201) (lf 16913031292) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 57731273252903) (lf 3375425)) (node (node (lf 89464347826477860678582308) (lf 139654083887216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 98531217821735768159698950) (lf 62129722466349) (lf 3457393))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (lf 97318121824421) (lf 57729796874311) (lf 132507057873069)) (node (node (lf 9961593105864873607174) (lf 117657945423896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 62128917192721) (lf 2040039)) (node (node (lf 1261038684137005064) (lf 12214362166) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 16711688377) (lf 123709890928797) (lf 3227907)) (node (node (lf 123705863905425) (lf 116561655005256) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117023) (lf 13208364209916567142438) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (lf 96218878664867) (lf 8560262142083443753096) (lf 9298226494919463764140)) (node (node (lf 5435957257) (lf 1278031) (lf 5435957257) (lf 5435957257)) (lf 132503030849705) (lf 120960776315076) (lf 16712016057)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 69825498701915) (lf 3260687)) (node (node (lf 24741763391523) (lf 15302516836) (lf 24741763391523) (lf 24741763391523)) (lf 11806208975238779568176) (lf 57731139051561) (lf 3342667))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 90673421184014633310388236) (lf 1053962173398220994) (lf 9372026984762097385646)) (node (node (lf 1269907) (lf 13087604776) (lf 1269907) (lf 1269907)) (lf 1548453) (lf 136903762043033) (lf 210015244632126)) (node (node (lf 10805829787) (lf 117660629778496) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 1843297) (lf 3326241)) (node (node (lf 15369281669) (lf 136353669906516) (lf 15369281669) (lf 15369281669)) (lf 565315) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154468903) (lf 663631) (lf 141303419347153)) (node (node (lf 47830836387863) (lf 11543273516) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 14967087323) (lf 141304224751857)) (node (node (lf 53330676293649) (lf 15033172035) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 9445746396616225063072) (lf 3359031)) (node (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377215173) (lf 16040960235) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 12101532526851584983048) (lf 139104396091621)) (node (node (lf 1695889) (lf 131951596797976) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 123709085524113) (lf 2089175)) (node (node (lf 10805780617) (lf 13893025846) (lf 10805780617) (lf 10805780617)) (lf 136902151184553) (lf 139103053717709) (lf 3449251)) (node (node (lf 8264866511433774596240) (lf 126457259802696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866543) (lf 66527500755045) (lf 3162439))) (node (node (node (lf 11074084997) (lf 11274616839) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 876623) (lf 69826572574823)) (node (node (lf 82209907429036952849055752) (lf 15033663584) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 188022797295638) (lf 141304224653533)) (node (node (lf 14832345243) (lf 123157785346106) (lf 14832345243) (lf 14832345243)) (lf 68723839311917) (lf 69825364451415) (lf 3211543)) (node (node (lf 11342749859) (lf 16107823216) (lf 11342749859) (lf 11342749859)) (lf 11806208974138999439392) (lf 66527500509225) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 130304812884139) (lf 5436448781) (lf 62129856716849)) (node (node (lf 1745043) (lf 116559507521576) (lf 1745043) (lf 1745043)) (lf 34638441930775) (lf 136903762026697) (lf 141304358756543)) (node (node (lf 12819095707) (lf 131954281152576) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 1585320401323032608) (lf 3309863)) (node (node (lf 30239724216359) (lf 125358687682646) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 1155085) (lf 17046757502) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 1712335) (lf 9445818464107210014896)) (node (node (lf 84023517546408279781031942) (lf 13892943916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136281) (lf 1810525) (lf 141304224686273)) (node (node (lf 88521357631641) (lf 15435874371) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 129757943210180) (lf 3506487)) (node (node (lf 57727112241189) (lf 139653278580836) (lf 57727112241189) (lf 57727112241189)) (lf 7822338331541218279556) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 119310502109321) (lf 139104396091565)) (node (node (lf 1695903) (lf 11275567144) (lf 1695903) (lf 1695903)) (lf 35737416572945) (lf 8265082710607389065360) (lf 1761463)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 2885984291) (lf 139651399532616) (lf 2885984291) (lf 2885984291)) (lf 9371810785588483047582) (lf 62129454243913) (lf 3375433))) (node (node (node (lf 13221798021) (lf 12214255623) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 1679555) (lf 69826438324271)) (node (node (lf 11879456905) (lf 16644276344) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 123709622509781) (lf 140754468831452)) (node (node (lf 14832345229) (lf 136351925076026) (lf 14832345229) (lf 14832345229)) (lf 106115557187757) (lf 140202833862875) (lf 3473689)) (node (node (lf 11611218085) (lf 16913129596) (lf 11611218085) (lf 11611218085)) (lf 141300197728433) (lf 128108608659657) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 6936768500368374268044) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 1745049) (lf 126455112319016) (lf 1745049) (lf 1745049)) (lf 1396149973103861782) (lf 123709622395033) (lf 141304359002353)) (node (node (lf 14966841503) (lf 13422362691) (lf 14966841503) (lf 14966841503)) (lf 16980091037) (lf 123709890961569) (lf 3522857)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 46734143692805) (lf 132506789159081) (lf 3506533))) (node (node (node (lf 95118293049477) (lf 100065759117336) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 7896026202252887867526) (lf 125355869110316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279021593) (lf 123709890978005) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 16643981379) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 1062977070777794724) (lf 3522875)) (node (node (lf 57727112241161) (lf 139653412798566) (lf 57727112241161) (lf 57727112241161)) (lf 56630687899719) (lf 62129722662957) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 2214731789) (lf 12886179904) (lf 2214731789) (lf 2214731789)) (lf 91882494582086001678942224) (lf 121510599237829) (lf 17249018089)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3195149)) (node (node (lf 11476967587) (lf 14362992726) (lf 11476967587) (lf 11476967587)) (lf 35738356260897) (lf 57731273269289) (lf 3490121))) (node (node (node (lf 319495) (lf 1597447) (lf 319495) (lf 319495)) (lf 33538393350181) (lf 1925327) (lf 132507192090855)) (node (node (lf 14027202705) (lf 100066832859176) (lf 14027202705) (lf 14027202705)) (lf 8855301943827497320592) (lf 123709622509769) (lf 1153060608667254972)) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 140202699612375) (lf 3244315)) (node (node (lf 125905424130181) (lf 123159530176596) (lf 125905424130181) (lf 125905424130181)) (lf 9445602264933595545760) (lf 132506789404841) (lf 3178845))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488437388) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 954848893111255172) (lf 139649252048936) (lf 954848893111255172) (lf 954848893111255172)) (lf 12819308727) (lf 9150562459341049888920) (lf 141304358969569)) (node (node (lf 53330676293663) (lf 14227767363) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 8302034753247350751392) (lf 3440941)) (node (node (lf 127004935774371) (lf 131956428636256) (lf 127004935774371) (lf 127004935774371)) (lf 97926681115943860034904130) (lf 1925227) (lf 3424615))) (node (node (node (lf 918828892453707908) (lf 109961363914776) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 53331750395921) (lf 1024101)) (node (node (lf 31337759301641) (lf 138550008840236) (lf 31337759301641) (lf 31337759301641)) (lf 16711622839) (lf 121510733455517) (lf 9482770506746634698944)) (node (node (lf 106113677893777) (lf 17046683715) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405471) (lf 61029808136231) (lf 3408193)) (node (node (lf 89464347790445215167578120) (lf 138555109113976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7896134315035445444742) (lf 68726792429613) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 101716705222823) (lf 44535120437257) (lf 139104127639781)) (node (node (lf 1187975) (lf 123155503644696) (lf 1187975) (lf 1187975)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 2040023)) (node (node (lf 10805780631) (lf 13087719478) (lf 10805780631) (lf 10805780631)) (lf 12416524441) (lf 139103322218701) (lf 3252619)) (node (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 647245) (lf 1957999)) (node (node (lf 3288604689) (lf 1695900) (lf 3288604689) (lf 3288604689)) (lf 132504104607919) (lf 1761367) (lf 141303956054201)) (node (node (lf 10805813403) (lf 13893058618) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 69825498701911) (lf 3293455)) (node (node (lf 55528357404707) (lf 15435874383) (lf 55528357404707) (lf 55528357404707)) (lf 11806208975238779568160) (lf 66528037642313) (lf 3391821))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651596) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 12617973924) (lf 123709622493385) (lf 210015244501054)) (node (node (lf 10805829783) (lf 123158187999296) (lf 10805829783) (lf 10805829783)) (lf 12953559213) (lf 1585320401457348688) (lf 3391779)) (node (node (lf 8412490009117514285188) (lf 138552693194836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 581699) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 7379382255801213173892) (lf 16912449543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 647239) (lf 141303419347121)) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 14832853147) (lf 141304224751841)) (node (node (lf 10625612834976808763408) (lf 15033983072) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 69823350956079) (lf 1876069) (lf 3408183)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 125907571875973) (lf 15906726059) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 12101532530700077023240) (lf 132507057823949)) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (lf 35737416605713) (lf 132505178546321) (lf 2089143)) (node (node (lf 101715631349897) (lf 116560447045686) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184537) (lf 121510330736797) (lf 3457285)) (node (node (lf 8265006124671624773784) (lf 131954818023496) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866527) (lf 57731273498697) (lf 3211591))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 102816082649251) (lf 876635) (lf 62129856897071)) (node (node (lf 9731940489) (lf 15302099044) (lf 9731940489) (lf 9731940489)) (lf 132504104607917) (lf 188022327394326) (lf 141304224653501)) (node (node (lf 10805813389) (lf 125356808634426) (lf 10805813389) (lf 10805813389)) (lf 1423205656265465914) (lf 69825364418591) (lf 3375385)) (node (node (lf 11611185315) (lf 16643981391) (lf 11611185315) (lf 11611185315)) (lf 106115691421857) (lf 108807456308923179341512744) (lf 3244369))) (node (node (node (lf 40134925950981) (lf 14362001415) (lf 40134925950981) (lf 40134925950981)) (lf 103915728511141) (lf 6241755205) (lf 62129722695761)) (node (node (lf 1286297) (lf 117659019165736) (lf 1286297) (lf 1286297)) (lf 31339772698647) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 14966579355) (lf 136352327729216) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 123710025212121) (lf 3375401)) (node (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 42332338626565) (lf 10470227992) (lf 42332338626565) (lf 42332338626565)) (lf 12819243183) (lf 1695943) (lf 8892402629997261095088)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 53332555817045) (lf 141304224555201)) (node (node (lf 106113677910173) (lf 15436636262) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 129757943210148) (lf 3522871)) (node (node (lf 26940786663433) (lf 131956831289446) (lf 26940786663433) (lf 26940786663433)) (lf 8412634141899923931268) (lf 68727060930667) (lf 3260783)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 119311039013001) (lf 132507057627309)) (node (node (lf 1695919) (lf 11544002604) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 8855446076609906966672) (lf 1144050660230742198)) (node (node (lf 1270064574955216914) (lf 126456051843126) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1414164371881812010) (lf 8265136760400524181660) (lf 3178761)) (node (node (lf 2886000675) (lf 14227767375) (lf 2886000675) (lf 2886000675)) (lf 9371806279240076607646) (lf 62129454243881) (lf 3408201))) (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 1794253) (lf 69826438291503)) (node (node (lf 14026940553) (lf 16912711804) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 119311441764553) (lf 140754468831420)) (node (node (lf 8117414157133615939724) (lf 138550948364346) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 140202833862871) (lf 3490073)) (node (node (lf 125905692598437) (lf 17046683727) (lf 125905692598437) (lf 125905692598437)) (lf 141300197695665) (lf 128108608659625) (lf 3473751))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 14832771277) (lf 111225344864161882050265136)) (node (node (lf 1286277) (lf 131952670539816) (lf 1286277) (lf 1286277)) (lf 1396146674501730326) (lf 136904298930329) (lf 141304359002337)) (node (node (lf 8191210140627843104918) (lf 13423370312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905906333) (lf 123709890896033) (lf 3195179)) (node (node (lf 88858040197222780681601030) (lf 139652339056726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530236715013) (lf 136904835670185) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 53331750395977) (lf 1024121)) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953526455) (lf 139103322218715) (lf 141303419248833)) (node (node (lf 88521223381137) (lf 16644595832) (lf 88521223381137) (lf 88521223381137)) (lf 69823216672799) (lf 1892455) (lf 3195197)) (node (node (lf 26940786647049) (lf 136355548954736) (lf 26940786647049) (lf 26940786647049)) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831861283) (lf 8560226109437932765320) (lf 139104127393965)) (node (node (lf 5435957261) (lf 1278019) (lf 5435957261) (lf 5435957261)) (lf 91882494649641645491191824) (lf 14832836821) (lf 17249018073)) (node (node (lf 120409073901723) (lf 139650191573046) (lf 120409073901723) (lf 120409073901723)) (lf 1414164371814563866) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 11476983971) (lf 15033172047) (lf 11476983971) (lf 11476983971)) (lf 35738356228145) (lf 62129454227529) (lf 3162443))) (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 33538393350157) (lf 1794243) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 102265856147496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497287824) (lf 136904298930391) (lf 2089087)) (node (node (lf 6375612447) (lf 12885549120) (lf 6375612447) (lf 6375612447)) (lf 16980091067) (lf 8265145767599913156766) (lf 3277083)) (node (node (lf 11611185285) (lf 125358553464916) (lf 11611185285) (lf 11611185285)) (lf 9445602264933327044768) (lf 136904835915977) (lf 3211615))) (node (node (node (lf 110511187435657) (lf 16107044871) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 15906611405) (lf 132507192107217)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 1794139) (lf 141304358969537)) (node (node (lf 35736342700049) (lf 14228676692) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956091) (lf 9445746397716005191840) (lf 3522861)) (node (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 97926681079912863791333380) (lf 7449976939) (lf 3457383))) (node (node (node (lf 647185) (lf 10201194520) (lf 647185) (lf 647185)) (lf 1450033) (lf 62128917192777) (lf 1024085)) (node (node (lf 1261038684137005078) (lf 139649520484396) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 106115288719529) (lf 139103053766813) (lf 9482770504547611443392)) (node (node (lf 123705863938193) (lf 17047249022) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117051) (lf 1612349146718330950) (lf 3440961)) (node (node (lf 89464347826474012186542088) (lf 139654620758136) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8486430125394151096454) (lf 59930162339885) (lf 3506545))))) (node (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (lf 128105521160359) (lf 12101532530700077023300) (lf 130307900350637)) (node (node (lf 1302673) (lf 125354526933016) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 132506252353741) (lf 2039991)) (node (node (lf 10268893321) (lf 109963377180726) (lf 10268893321) (lf 10268893321)) (lf 16711622825) (lf 123709890863261) (lf 3350935)) (node (node (lf 123708011454609) (lf 123158724870216) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309471) (lf 1908841) (lf 3178821))) (node (node (node (lf 9592613182895642705925) (lf 1277959) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 102815948431523) (lf 745549) (lf 62129856929895)) (node (node (lf 5436088337) (lf 14228357204) (lf 5436088337) (lf 5436088337)) (lf 106114751766697) (lf 52232641372183) (lf 1153058409375531192)) (node (node (lf 103914654638235) (lf 116560715481146) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026797) (lf 53332690001951) (lf 3326223)) (node (node (lf 24741763391493) (lf 15436734566) (lf 24741763391493) (lf 24741763391493)) (lf 11806208975238779502624) (lf 66528037642281) (lf 3457357))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 5436448837) (lf 1974385)) (node (node (lf 1253523) (lf 11274936360) (lf 1253523) (lf 1253523)) (lf 1499191) (lf 136904298930389) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 125357211287616) (lf 12819112095) (lf 12819112095)) (lf 12953559197) (lf 1585320401457348640) (lf 3211559)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 1614019) (lf 132506789388457) (lf 3440993))) (node (node (node (lf 7379454313395251101828) (lf 16912539772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 778319) (lf 132506789224625)) (node (node (lf 47832446984211) (lf 109962706092076) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 14967070875) (lf 141304224751809)) (node (node (lf 10625756950164884619280) (lf 15301640259) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 69823350956063) (lf 13134568226422339960868) (lf 3424567)) (node (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 16040943787) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 12101532530700077006856) (lf 132507057823917)) (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 132506252353681) (lf 1892567)) (node (node (lf 119307817394313) (lf 117659958689846) (lf 119307817394313) (lf 119307817394313)) (lf 136901614182553) (lf 139103053717661) (lf 3482023)) (node (node (lf 8265006124671490523280) (lf 136352864600136) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588751548590) (lf 57731273498665) (lf 3227975))) (node (node (node (lf 1351813) (lf 11543085063) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 11879456909) (lf 15436316774) (lf 11879456909) (lf 11879456909)) (lf 106114751733905) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 12684894365) (lf 126456320278586) (lf 12684894365) (lf 12684894365)) (lf 1423205656064114732) (lf 105784551419033653416149022) (lf 3408153)) (node (node (lf 125905692565667) (lf 16644694136) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744825) (lf 132506789404901) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 14362402902) (lf 22541666230281) (lf 22541666230281)) (lf 130304812916909) (lf 7315628109) (lf 62129722499121)) (node (node (lf 14295474329) (lf 123156577386536) (lf 14295474329) (lf 14295474329)) (lf 34638307581975) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 138551351017536) (lf 12819095703) (lf 12819095703)) (lf 12684992669) (lf 123710025212065) (lf 3424553)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 55530505183301) (lf 136905372803273) (lf 3539297))) (node (node (node (lf 1207006482650996740) (lf 92369177608216) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16040468655) (lf 1827023) (lf 9445818464107209818288)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023593) (lf 53332555767885) (lf 141303956250849)) (node (node (lf 123705863954589) (lf 16107044931) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 127558718357668) (lf 3359035)) (node (node (lf 57727649128487) (lf 136354877866086) (lf 57727649128487) (lf 57727649128487)) (lf 8412670172895966150788) (lf 62129722712109) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 128107132035209) (lf 139104127590605)) (node (node (lf 927837191354318982) (lf 12215091254) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695639569) (lf 1744981) (lf 2039929)) (node (node (lf 102815008792731) (lf 131953610063926) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881811994) (lf 9298167940976811344028) (lf 3227913)) (node (node (lf 1306066984232058915) (lf 14228774996) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1581121) (lf 66527500755017) (lf 3424585))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 1417261) (lf 1925325) (lf 110620845065368920025317422)) (node (node (lf 11879587985) (lf 17046929534) (lf 11879587985) (lf 11879587985)) (lf 7084346957107568115856) (lf 136903762043093) (lf 140754468700348)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 123710025162911) (lf 3522841)) (node (node (lf 11342749829) (lf 17047347326) (lf 11342749829) (lf 11342749829)) (lf 141300197695649) (lf 136905372803303) (lf 3490135))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486540) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 1745053) (lf 136350717116456) (lf 1745053) (lf 1745053)) (lf 11437260579666835849238) (lf 136903761928345) (lf 141304359002305)) (node (node (lf 1318945) (lf 1597519) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 123709622460577) (lf 3309867)) (node (node (lf 88859811084653856798556166) (lf 125359358771296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 8855486620552901755048) (lf 3359079))) (node (node (node (lf 918820095555379332) (lf 105563317338136) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 62127843418185) (lf 991333)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (lf 12416639145) (lf 123709890977949) (lf 9482770506747171700960)) (node (node (lf 106113677893785) (lf 16912449603) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 61029942616103) (lf 3350935)) (node (node (lf 89462576903014139050622984) (lf 138554572243056) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217785703672605851654) (lf 68727060930605) (lf 3441009)))) (node (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 9298240007368016167116)) (node (node (lf 2214731785) (lf 1597596) (lf 2214731785) (lf 2214731785)) (lf 106114751783085) (lf 14564368581) (lf 17249018041)) (node (node (lf 120409073868947) (lf 105565599039546) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 1826911) (lf 3211535)) (node (node (lf 93469629776035) (lf 15034081376) (lf 93469629776035) (lf 93469629776035)) (lf 35737953509409) (lf 62129454227497) (lf 3195211))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 59927477755949) (lf 1925315) (lf 140203907735727)) (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 12685090981) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 4228112407) (lf 13893107776) (lf 4228112407) (lf 4228112407)) (lf 103916399599773) (lf 9371954918371161129118) (lf 3326235)) (node (node (lf 15369347237) (lf 126458065109076) (lf 15369347237) (lf 15369347237)) (lf 9445602263833815416992) (lf 136904835915945) (lf 3277151))) (node (node (node (lf 110512261177481) (lf 16107233392) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 14832738445) (lf 141303419347177)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 6376104027) (lf 141304358904001)) (node (node (lf 53328528744465) (lf 14362001475) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211759) (lf 9445746397716005126304) (lf 3178801)) (node (node (lf 6715398561535624495238) (lf 138553498501216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747322053) (lf 7449960491) (lf 3506535))) (node (node (node (lf 647199) (lf 13892780056) (lf 647199) (lf 647199)) (lf 35737416622125) (lf 53331750363153) (lf 827477)) (node (node (lf 1261038683667218440) (lf 102266795671606) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12953526441) (lf 123709890928845) (lf 3187075)) (node (node (lf 123708011454621) (lf 13422420040) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 1612349146718330918) (lf 3473729)) (node (node (lf 89464347826477860678582280) (lf 139654889193596) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8486466157489704943750) (lf 132507057873125) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c109471790021c5a3c9c4a90f621e4a385c70b0f652dae30886b2821702c4014810b00c52da615383b896cf02c4014810b00c92a262e88a888f471e8c2174b65820228841d54b638bd61ae25b0c30315092d7e27c84e896bb11fc2064b5b8bce19b25acc7c70a952d5e19d82c487430b8c1ad83a116ab28ac5a64b538b9e2d4626886a6969f038406f8704969b03941694b4b8b9615ba5a4c3f30b010a7e155829f012d2d1e1a282c48e632024398473782061c46388873694470a3c1788a228e3f1c7c0414b4587e615f25a1c9c71423035c45b47138e2603945084aaf8efa1d9c58b4751955e1d42387c70f0ea12d0613482349447288c34c4b3f8cfe27aa3a7c8090e9d2cf60dc82ff05892cee2d7856c967328dc2a54b3788fa152a3d0c7a1085d2cd64488b33819a22da598c29505da01541008103165f1d443fd8732965b0d4c45b4b2b82c203f2594c3d109312c9e02a8102964b16d42b64b23834e0802590c67913f92c7e19383a286d3072c1b482d0963b1a6407e880d0e6b1f3439a4b1b87ca15ba510ca210e612c661a0822b04b12c5e0e782d0962b0224155839507792c4e01c803b05a92c462c781cf03f11ec640c87b0961f030c586c4e502452c2e19882c4960b034c4364a6f8cee22b433c88a7113e20a45378b050d312c261a48ae4960f0f8c2d9856e960b19e44538677115a19d445a85870ade15b41f1860b114216944584b038c0219a2580c0d3114d2bfe1b183a295fb0a8c04b4afb856a0a9404b479d816e09bc04b46ff8dfe1e742174af98c5614943634af78532120c32d4af58bc6190413d8275063d063e3158595141106360c68087031d2bce050809f075114fe0a684e70a7d2bc620580a3080d2bbe4e086e913750e1e13c826f04250e161b682d2822f0e1404b8117070e0c821c2c22507092bb6066889295d712242b04ae987c615aa573c62b0ca12b9636b86b495c719fc0dc888695c3220456fc0d710d92b763cf842e870b0e1418f438d8da21ada1c5c38b071a025a56dc9470c16252a56cc1c7033d2b5e1b6895095ab089c1914aa386f22a8a569c5250d89050e0a18ac386420c8c0a38ac295a30d0c35b4acf861e17545624aa995522512566c893019a21ba565c50f069a1ada539c3810706025a0ccc213033208523ebca730fad2b261138254958f0a8c1094ac589ae1a9a561c273012d2b060228aac957f06fc55ec6190ad92aee0d68ab29573182c2b64ab783660aa410a4ab588b611643594ab386a20b12558c4d5150d2abe387880a9447288c1d54aad8d061a141ff4aab87c615ba554ca87129d2a9e1e383c9083d2a96129825508c201da551c37b012d2a860ec82dc953f09b40a38096953b11ac23684209537135c5424a998542025a3e8c8150fa12a5e0d582c4952b0df41904a938c261ad2548c421083e114c1f7470b8e161f1a547ca2307511ce640987388eb320543ac4a8d81a62502545c6190d691d56409875495131b8c353495d92ba0072543c6e50d4d2a1637386a69507212c4cb80969243248441b801c95031b544a24a7f9376271c36d89c294fb173418281b904211d263f7874894f70c1c518c5cb0d4d201e51a89830cfa2644518880694f3205c1d34a778d82281e53587c2900f201c51a89830cfe26244aa89810cfa264435a86b70c0a281a53aca290e9929ce40c87f494e30db436247638ec620643964a6d8c5a189c533c083085e1c7c409879e94bf143c35b4a378f021f2e3e687ca900f201c4c8867d146d296e32986c1147329ac3fa48079086255452f8a67100e24ec3738349131e19e44c180cb14b60b12403ca671086255453689930da2263c33c898314de29b44c986d1131e28e443d82f10daa261c0b086d3131a299c52f8a550b0e1a64403870b0efa0b14192835107560a3c4734a6f8196296a536ca6d131e19e451b4a6d947221ec37289870d0a1a1c4c2890714b314945294a498752205e52488168f071e0c52c86c48fb720243ed476d8e221db2535c819102d29a617683a894cf262433b898f0dce24ec37289870da2264c371898d0cfe260c069887b0d061a14343898b130a241c527c62b0a4a03941b18a4f0d8529963ed88091039298e404880694c31f5c2bf4a5f946a260c33c869f131d2976517880281df052406280ee94b706c40e1801c94b31c444114a578a1e1ae252ac56d0d5a0b12529c2e306c6039436282d314a320743b3c8090ecd293e2558a4d903a292e40487b28cab17ac2398654949320643bc4a4782ae011c0804a458106015c38e88110e29290e07280fc8e4f1e44383c0830e0e1c9a520c19d03c528fe3b4870f0fba15fa51ec60f037e15b251dc87b147303344504a37930628d606b88a094670d2417f83b894630d4c4504a2f90321f5a516c2d114571de4514c8190ec5289e0068017038928961d28a23900e2886404877c8e0b0024041870110261c7a381c0090e0a1c0a50fc7110f05281e50388a08f5f20543d74a1d801210bc38188010f41286e3058a1986921ad250bc4410a3528560dc856c9427123c159867094231d8c169475f81060a6c38e88110ebd283e33a8990941b0d140d982c49417066c119843f887e0072504c1cf0afd281e27e85110885074e0e9862d0afd149e0748527095528161f184a2940724cc47c89f5064e0d6c500c28f0745) (q (ReplayFast.packedGroup 6 0xf7424c4bcd93762efc4e043d382060f4c399874508152f2e23c8a6697932d541d4496d92da1eda4b8cb4d12e91ede3db8970978f0584593406b86b6255458b8b4d070a2c4c36186c501be03840354bc58032006c3f24bc18efa1cc459347b794821edc5e04bc383420b125e0c87110ea0a24193835b07461de45148bbb962e1ef634188888f6f29045db86e50da21b8c5e088df125624dc498828902c20d8c055c3a90ef228bc0c78683125d01ae2348289064e2eec18a811309c2086c09a811500d61cf439c87b70e021ef431b804f02ba02ac241852e97830d6c5e0877914522ef25e0cb1f11e223dc5dfc161052a0ea25dec35b12f12eee144832707460c5c3b8877a977328a458b4bb786a61ada58fc289163d25c6163897094eb2c5c53a81f892bb0db4173895d070925b6459886d12da22625dac01b003224824b6ca4106b622d41a886b70dca1b8c45588b102c20a544b683a89767006c00c87ee90a7006c4294ba583962e925d8cb9711352ebe48f895912692e8602a8b9e8e771cec08a497192e22e825d6c01b003220425d5c6e70dca25125d4c8b50dce226a5d3c04f009228a44ae4ba583922cc25d1c67f128d2e865ce88b2973f03fc3b18384973b226c4ac88b497371dac5ccc7a709592e5e1a486b696b31cc45ac4b758e9e1fda56ec30312952b060e481a303f92ab6232872707f125c644b897114830b84171886e92fb2254193889892f32d3458b89758d061a144e64971912a2264459889305120c9c1ad83a312db1de45148b1712d31a0c45749658ade15b422dc45b07d52586510810292bb255459881c905a125661a486e70d6d255e04382b892ab072c1684939918e2304382490585ba1a4418f822703c12396258868f07f9230e190889f823e10f2429c0191051089611282270f9a025a08bc33f022d050e0468142909711b4560401d90be007241dc85310752056433881490272094409481190c62042404c8351011200641c88009053212c4ae47fb909e1fea3fcc85b0ff11fbe41487ee8fdb215c3f647e990d61fa23f3c82d0fcd1f9641887e48fbb210c3ee4443908e110a3e0c8450f811dde01a8776879301141e443c1907a0f0243cc46d155920fe0218a4087ff11b41ff43fb88da0fea1fec46d07f91f3642387cc87f311941fc43f788ca0fda1fac46507e90fe61e283f887ef0f141fb43f5878a0fd2221c83f0885006e00d84428023004422140198032110a00ec971003920ee4b2801c902b25e400e481390f20072408c97500392026482801c900324e400e47fb92c200723fcc96d00391fbe44f801c8fdb25a400e47e992fa00723f3c8c300391f96472801c8fbb255400e47cd92b200723e0c95700391dde41d801c887b10f400e43c9879200721e0c3c1003910ce219801c878f0f1c00e47438eee1d0a39fc7770e7d020e3e080828f6f1fbc3f6478f90021e3a3c5c81315b9002640980088f13204c3c4477590261dd238dc8130e351c76408871c8f0b20443c547538f0a1d4a3aec7850eb91e5e40487968e4b20543924721902a1c820cbc815032d1dc640a87708f4f1f343db479b8f9a1e6a394c7fb0e5111463fd845081571fec05540278ff6009a3d2c7fb0ff11e663fd87dc8e8b1fec3cc45e18fce1782394c7e90bc11c963f285e088a31e9c22847218f4a11420cbc745032d02ae39480aa81071c94041471d8e3a020a386c7210105009e38680268e131c240134b4f96de2dd2598c039169d2c562d48b3095eb021c58a442f88d210ba553c47115e9050e049814295232a9c5484a45806e2912560c3c915812a6e1868a9a8f67174c3d94b198c122c6253ec06114f9075601d81d483af00ec0eb463988d218e2242c46309090f6e1e183da87bb0f0c1ee463788d218da297c4670a5d015e01b805687f300f41fc43f7807a0fda1fac03d07e903ae01c80ea970711ac5c14b538dde2d4a3cec4710f392ab61e48aac87d70f1c1f54067807e019a031c03f00c5019601f8064892711ac249449588d61252248c46b092103c602080f081eb010407a4a4184e229020f0c04303c1077e02181de83c7010c0f143ed878e0fb2320c4710c81190e23886428a8311bc2a0453d88de14f21ffc3c907fd0fee1e483fa8c8b11c432243fd87920ff2079c04101e501a601f80688bcf09d42f34b67807e2d9a085c03f02152c3e0958b0e8a7f11bc29f40ef808203ba391c0e509551c06391808280131c040044b95839e07f254fc5a10b4e279240cc6510cb618a414b8a668fd708a412a47738f0a1dca3b7c8190edd1e7e05b8a9e8723089c18f438f872202441c7442f885e18dc3cf88130fd52e4e535880288bf117422f825697231a344354837924a20da22ac45508ba19ba5c7c60f0ae52e362f2831e9717048c190452d8a5a14ac533474181061c744088740971302240438394970f11bc2358560970b073c31585828e471fbc3914b8388aa12525c0c4e506412dee49589370a4a24a25bacb7516f50fbe1e383ee94c320645304b7f86b20c7a5bec1c704192dee338867308ba178c2214b7982ee061428b4b7788b2115420c4b75878e0f2420c4b73905a16ac4214a99855e2a625b8c7b11005285e21b8a1696df11c4235867096db11f432d451d8b8a15aa28bc51d086a145a41bc837012d179e2f38232837706ec2b647b38566) (ReplayFast.packedGroup 6 0x22e46038c249863207c3cc857c985f0e14616c763165530ae06a87e697e303942928bf08e930d6c1d2877914521dbc535838505a20c5418b8c1f0d8a1b0c06f80e104ce0654270811503ae1d2439e4c2986a6224a613c2fb064a0c9c5f188b9112600bc0648abb0fcd309633f88d098470d743624c218022006c00c87e6983f0d7403547b781f612b2000c0010f6e246c34389fa978305845e083a4983b0dfc57d4c1b91f60d3c45a4c19902a032445a4a49864a0c9c5f188fb116a064e0de81ad03251ede0008a490f6d302e31586c09813152432586c686e30dc4362451d87c214723dbc7b7181e1ada3dbc919181225341a486d70dda1bac4fe89dd13ea1edc6054c1587c216cc2b54c0b91f20a2c35c85eb0d261a444e889ef0a4a296e2ca862b14b51ede17a87b698132464499888d181227d437486d313ba27f460a88f90512302c3bc8a6b17fe1a4c4e84c17836202aa60ac61306a21ae2604c919138630243df42bd8122021c15e4c119472194a604c88d1266302460888f89827181435c4c1185da0a54193868d0d2227f45ec89ee981f0d4c4594c0d815622ca605c32705da2c7c1d5835d02c227f436a89dc98130d44603c6190d71214e0088852980b0d4c453496d927e25b25d9c0111765300e3408687123930063bc8a6b0d8d0d9e1b283670e192fe63d78b28949329240008bf897cf0d245f34bf98d0e2fe25ffc35d15a52ff633f88ac97a3239c5e888a097f705844554bf98d6e0d4c44b4bf79216006c00880191011292600086e314921a1c48b4bf58cfe2792524c00114922fce34388fe97e32cac2558bef8f621cb25f6c35311312fae3d7849894931b9c0008a490d0e24025f4c0c910012f9e1a9889a94931b443728bd3052a0bb43418687122a244448e816106ba292403545b18b6215b25f2cb2b13c12f1e1768bc697c70bec1624be18cfe244a5efc6c117bb29342544bdb89da13bc3d14bd986ba2f5e1d1881700d52f4e3438872976b11fc23a8bd4974319fc44347878c521e2a36dc35310d901ae31586c280030004035888f126a27ec3c386da92f31c343c783f68db71b6c49a836d1742277c4bc8767103a1b142928baf8d0a274a4bcc2e712f12e861b68ba10aba1a1428f89d30d8a29343914ba185ce12f426889d3132203945d0478793f6253c17386dd13fe0db437889f70de6277c5e9878680d700040358baf12652eb60088bb480d70004035894d175a0db44fe8bbf8dae2e5a5d6c94d177e2e5a3abc0111759087e04187010eae1cf410f811506392efe446894d0dda277436b89fd0dd62efc4fa4bd58a4614a45334bc5809e057c0814bbf85ce2efc411876d169a2c5c5de420180aa16a41004bbf8d8a1b0c292862b177b274434789ee8f7f19fc4f3406b80021efc0354bbb91d623dc3088bb180222f125d3c0190fd91efe3df836d174e2e7637386d112a11efe3df86b706a62e725d3c6b706a62ec24b6c01b0032004440047bf85ce1b9c5d586d10dc6252c4a88bd30f7d219631589748f7f2c5c341894880d7256443b4001800224cc44689fb14821efc47c88b306b62c7c3be87310ef229ac3b78a290efe26b44b983530d6e01ac4fe86d513ba05841ad8b2b174e040a3dfc00113f60b1c1cb83110f6f22cc55d80ab81aa03244084001948202ac49a800111f60d6c58f877914521e1e58b83dd8d0627c20f7c67f13d1000645a80d5138a0d6c44789b112ee2194520800107ba2d3458b89d313e2130425e899113be07bc34489fe83df058402a835b03de25841d443dd911e1dac39a83dd13be12f426889d31322039402a80fe8a5f1b0c18e82650bbe020c3f8863687bb1dac39a888f02c20f740728b2a87bb1cd44e984c10a5d0006000823706b6223c520897907ba1b6e34089fe8a5f2c9c4c843dd8ece20741ad83dd0d8a277c28f855c800322d406a834f00021a94064881507a706b41624001846e223c5208001177907be02a835b05a2072c1c280e1162e2d3414981ef12ba2ab41e9400186b6223c5148779000227fc36d86d913be2efc4fb40018ece207451487790ed61e9c3b487450e1e1d943d7877106b6223c4d8897710ca1b0c362851f07ba277c377855b13ee11cc14a862f0c5618a41d4815902ba1c7404187010e0e1e1c3ab87bf0f22000429787a301ca12b41fb80550b520f3420743dd8ece20741ad86c50d8628a43bc876b0e6a1d943b8888f136221940b085290a460ea4149828301061c043ab873d07ba0c742ef821f0322064e0648814815729043db896d06aa064c43a86b70dca1b44371892b126e24c40b08363052a02aa0c9c19306aa1adc371888b0da22244372888506b629045dd8bd38ece207436186c50c5614944ba4bbb86b62eea0c9c35514821adc06a819297a32aec06487dc979f2aec5e6c0c91051064e37186d10dca08dc5de835b0eca1da43b58a290ece1dc43d7870f0e8a1cd43d38779103a2f340c989e1177e27e20c9c35b0d861b14234819302c214a429183a905260a0c14a885d01061c043ab873d07ba0c742ef821f0322137e064801c87bb045406f80fc832711a41ad885112c6276c14a862f0c5618a41d4815902ba1c7404187010e0e1e1c3ab87bf0f22000429787a301ca12b41fb80550b520f3423b840e8003109c26f84e1063a087c00081c9032607dc0fc80550b3e))) (q (q (ReplayFast.packedGroup 6 0x304436142cf85ce1c443a982cf0201347e035862b18213476535806a9a371bbc2e186a69a2b18ac68a4b5996b2040a68cc62f0c52299a510ca210201345e016803304212b9e23e859315cd34560358a650b052d163158b449a27170c2b74d1186560e8a687c6b70cbe1ae2686c5811a1733d42574d098c961b0a675c81d15a52ace0d98ab28e3333ac2b5406f8e3a1c640374d0788fa152252ac1b914a934161d48ce10cad340e1b282870751340606e811099ff07fc0238110865f1c7c3ba832e97bb0fcc5ee4bcb89062f2a229c5c30ad6114c67ec6730cd209bc3224cf198ce1de43d884aa99d700cc1f54ce794722be2629ca3707512fce23e85a90cb12fbe27c86b694d305845344bed8afa2dee3ef87a709512c560bd8aeb855e0efa51fc2e1052a0d8c498caaf15fd12de25b8c53113124b61f4802f0ae51afe17686be896f12dc43a80d3096e21d44988933124e19f433f8935125a0c240d88bed058924c633c80d3124d12de5bd8aeb096e24c235fc161052a015423e85a902061ccc39887a50efa1f1c32c83a90d7e152249bcbc3162924a62558bef01f912de25b88bd0d021a1c3418685126e23fc497892905ce03942ca81cf0c5628fc16a4aeb896e22f457586810d0e1a0c34288ff125e24a417380e5039e33ac16a89230ed613443d38ce695d72fcc34388ff096e22f434086830d0a24bc49481cf01ca0b54675876b12461cd43d380fd0956339c0ab851f0dde2baa5f9c4b7117a0b9c5f944b7896e2dee499867919f9294e1a48b3c896f12dc2e5892d0cfe33f225bccff125a19ec33f8935124e0c1c06980cb10ea33c41628349123e12dc3438a870d021a1447f893716f6294c49444b799fe24b433f8927060e034c0658cf10cf624d41628349123e21d425b84c712521a0449b8b7b14a62fca67fc30703720b145f689350cfa33f649380d7113133ee5358ad299a70fcc6694cf98c161ad267bcb17145728ac1d447278b2a0a54315872699eb1e9c3ef4cf38a021b9435b4cf1836e06ac4904cef860e2a22676c9250c0a185c5d64ceb839e32f61f98cbc99d3037428f88e499cf24a45bd872299cb171c55c4ccd86523332671c3a70cb633863d2877e99bf28a41684cdd860e2ee266cc27119b1336e08c832099b306741194afd85662bf25dcc1b306720b12393c1cf06c60ea42bf87990efd07362bf857d039a1c9c1fa43ed80620fb2588c1a916222ee43a64cd78ed633563d384aa99a7166c0e782e10b021f843b68b1699a31b0451c8650999f1cc43e34ccd864a0cac46f8899058a06b46294ccb8de20c0c6614cc98a4a1b02663c2e719693316353868509b1330e1568345077d33060df8b8e997f1bbc24484d10ac52d462e48b5094e70d145394cbd97360b5253bca770a89322e6488c8a994f22bc06a8ca69977225c06a8808997303543ee4cb785ce0bb44804a6d8cb6194c241847914d932d61b68cb395a632c65288b4c995f0db4656cb1714a201aa655c8b7195303243f44ca7915e03243fc4a7387760efc1558a72994b0d1c4534bcd81aa2f32651c9cf0d1e27b2636c0e118d9328606480d50f81327e413889d14cd0b3e16781fe993b237c1a7889899370a241d5c16107552d1e0df8b46993319d40004c978c661b0a64ac8fd19270d3c45b4c91868e0d1444a4c8f9156323606480d51075322e17a82c51913070c0df81b1190f1f940648894990b118c233854496272c4c4194c8188c611a432848559342259c42a8a66800300046238c8099070a3c45c4c818cf2232a63fc7b10959307617a83bf183a0eea63ec1a30e062c8e0248b2298f7045418b41a3834607240fc4ba585a22e941694c798f1e0fd42c04c778b8a0faa63ac0d51029311e0008c4718e719e44e24c71868e22d2637c241048a069c0374c6d86d60b4a632c9b30036004400c8814988f0004623888118ca301435b4c6b90a6185c634c67713793196179892718ca16842cc85a7137a26fc4e08aef0c161bac3698941138e0d740b086b9064a0e943bc8a6b17fe1a3c4dc4c65980a3192633c1610749319649386b918ca271c179899512b621242f58677137a304c30c860b0c2e23b44e088530516137463389410dda26ec34c8803101629ac3d2836f06e21e1a633cc4f187730ec3be4853932e214a632c2f30dae1b543698941137627040b08a8f06b61a344864c638c161aca5d3cc61174d317e309861d18bd3186305861718bf26ac00d8011003200725d3c9e51346184400d8011174d30f63098c3c98bb23dc30588f298b722c430588ac98b30a2c14a88e098af0dd41b9871e98ab0bd41624c538192035449047878cb61e1c241871e98a3032406a8812989f0d7458f4c4d84c21b0a625c4ed0a8d312601c80370201311e33c8000988b1b5c37689e095032a044a84c4388c611a432c4c418892111c24c4c3f86a20d4c44a4c3d8c322792547c5a7052a2a3c34c4c3b94c61a62395c46308ce1522075c9b50dae24f205fc0bf01d61cac39c811498732c5c29744df805e137a61bc99d0dd226a261acc3512a21b4c4a54c358dae1bac4fc4c3388d2119c36043718a520dc23c3c65b0ca611e43c3436f86de18bc3614001800222f446588d911ae1a1c45d8c33176e224a610c8c9184130ce43786e70dca1b4437188bf119e236c46a8a4102c2224c3a48353064e) (ReplayFast.packedGroup 6 0x1644fb89c114a62fd23d9c2df073e175435384cb0f6635ec02cc5d50d021a9c26886830d0e01623d9c5d505be1a9c2658dbe80b30ac402c81ab1466084c3d984150ce219cc2f18645012209ec4994a339b0a078c246809104ee24ce1de83b9068e062a02cc2b10baa1a9c26884cb0d061a1c6a18933042a01646bc439f85be358c6b2839f0de219f46cc84cb1afa06ac0db8dc4873f358c5198d9b1ac2359435486bd073e0b7c44586fb1ba62c2c25b85d50d0e245c1628d9107662df26e9cd650372374633d89e49b7f19f44e04d639ac636fc44586e3111d36fe6b182e30d0e36fc48b4dcf93be1b8c4ed4d638cf617546b18da7910e06e46d34d6385c6358c0dc86871225358e17185d50d0e244c33e8aab12190e7e3428d63073d0b2e34382ca9b9b19fc4e54ceb8956292c6754dcb91f61b4447e4dc192820a3c4764d9d8cf6365633e89bc9ad7252414788f49acb359437886e713ed35964a586e3129d35866ce89510db2252a519c6ef0de6252a1cfc9430de2273a1cec5d507c62ba4502841f0832117402f8d6a85970b7c2ea827d1b6e358416581ab036e06cc6e08a33072e0e741cf82e31aca24345a98681099624446dd8d631b8614942758a069467370416581b9036e06ac5198d951b92032c40086e7102937264a086e7138936566ca867b01961fb26e3c36d00d5371606588010de200726e1c4a301960f1a6e0c2cb036628cc6b0867d17d20b8c6b28dbf8dc6246a5f4cc190dce2fa444d4dbd9756277a6b2c2e31ac936ee4a882e3123936e613982329b5f2004064889a94670b7c2ea82cb0d4e132c5198daf035636e26b8c2e31ae136e633e8bcc9b6f00fc02182129b670ddc1dc4daf9466175416f86a7099636b633e88a6946735846d68db305c6226c6d682cb0baa0b7c35384cb09a21a0413e8687183206ac0db81b314660d246d780db0d6a030c1bc83231b6b17941194db39b5a36c634388969b5f28cc1a48b89077e051c0c54dad85961a1c6d681ab036e03244044dad8596358416f827d18320b8c5f4834d1b431adc09883be97d306ac0db8be8983306ac0db8c189ac30b2c6b08da1111e06e433d88869b57315c38f85290d89368637386e310ee222c14781b310e1358616585d505be1a9c2658ae311011ab6109819903c50b2e13e85d505be083410a81c70d5a36844458d610d4e104c26884c1110a220c34088910d0e21cc34188890ade18ac4438d6d19aa1f6c165881d15f1358634e8d609b5319f44474d618d5a1a146d0888b05be09f42ea820d038e36a443b828f1ac221c26d4c3970dba1b9c44786830baa35bc6d3caab1b4b19f44404da18d5a175413e82df042a08346d08da38dc6223c33e8ae09b430b7c2ea86a7082a1a043418d849b3f19f44ff4d9d8dba1bc44fc4d9b928a1bc44ed4d9992821bc44e04d978ff603244544d959052364e06488a69b2303941b682d914a22b4a6c7c67d129d363633e891a9b17265c33e89b28d5b0b7c34086ad18060b8c4a88d89858a361e1a388b68d5b1a0c34386810baa09f416f8215041a1ab417182c51b12245c6c386a7082a36126c4c687051e23741a788969b0f1a1c371891b0cfa35a2356c5d504fa0b7c10a8059041a24cc3568d871b121bc4162834711613626341868705be1a9c26584d11af1361e34186810baa0b7c10a820d129635f420a869d1b0b19cc33882791b07178c3224d7d8baa2a244a78d7d1b0319ec4a34d7f928231c606b889a8d5b1a1434382df04fa175410681c7042a31c44808943058a0394356854309a22aa45438d73128e35f65558d7b8cfa2502356c68512861a0c4a486470d02251466a89470ade15b420986a70d5a1bea638c6830d0e175413e82df042a016410681c7126631c426584d10d3a35e6162834701b6005c0f1809104ee062c1de4c718baa0b7c69a8a8514ca2aac6bc8c71058935e633e8d77914e0d1c1624d75923635c633e890c94cb1a1434186871ae22454487891114ca244a6b8c2df150a35d46b88d770cf6277a6b8c6851ae135de34180e519aa19ec4f84cd58a4a18ac6b68cd50fbd35d6162834711590b661b682d89ae719ec4a74d718cf6274a6b7c6a710ee22444418889110e34d43788885111629963158cc914ca35b62c4857e9ad734d437884949ad324346b3c0d7112d359646e828f122d358e3438685121e0b8c4414d61858a0d3c4364d5f8baa018410a49338baa017c10a4149867a0d24499835d129903c60a480f09abb019c0884029805204426adc02d07dd356610680b304212ece4528bb297db0fcc2928bec9aaf26bc30286170ead35564d786110c021d5a6a9c27304ee067a6a8c093012a0e526a7c1b10589353623e85449a9716bc2b54d498b5e28f26a3c5110c221ae26a2c17b1a89350e1588d429a8b05b404b4d4385fe083204fc0a3013e15226a0c3eb086e114a69fc02900c934f62c48d1e9a7700ac0324d398de605fc1df4d37860e3332690cd210f71205e40b8c669a6b0c2c37986a69a67072c0e487049a630c0c3534cbd81ca32f2697ca4b103a1b12692c1cf1a4a01aa5a7c4d10dde122420c8421005a018c05880b3197e15842718b4e9a5b1db45a64d2b8f321602694c16115a6040438888229a4f073c16a4a078d8a281c2a34d2594a20b5a691c0e507e612b2690c71101fd337e66f874c9823)) (q (ReplayFast.packedGroup 6 0x1a0c6be821907e615bc3158593079606542be447f8372362423f8d7b0dca19ec60c447f85c60b7c2a181d592661bea079c91705c6252a015c02b01e61b8c0ea8687183211fc33e8d768bfb032422545fb81aa112a23fc0d70897225c171889a873f1ec425441299ab204a2159c47f02c6152a120c58d169107566d180f281f70854332856c81e700ac2e8868100b20b7c35386ad04fa0acc15486870d0a0a8c4428afd026e03cc0e38129034206ac0db81b901f6204c4438d430196136207dcc111b76362468688dd101203ec1e88a1c81f70b7c1cf8683043236242c686851afa0fcc0ca857d0c6203ec2fe85670faa1f4c3ae879b048e112c20341958fbe1e6c3d387b7081503ee16f839f1206242434182191b1216343428d7d07e600ec0f286350e96075407d81950eb609042fd8ae2873f0c941cf40fb8f2e292c578840b0a5a03ea3a5c7470e961e2c041852b0f262bc2686c2e3100219fc50ec0cb1aed0f565f3894e879f0f3c1ea8a1c910b20e441a82e310490a8e49f887f05c6242a079c5d100561a1c34282df0d061ab415986a70d020164079812903720a8c443887b1122220c444887710e616341f983630b021f6c40e8ad31a862212151cc111afa36ec10c83f31b12163433f85811aee1f7c26387a71af6055629284a8825334fc10840f38ba200ac343868505be1a0c35682a30d4e1a0402c81e30406005c0078a9701e630446be8dbb043204a406d8d7706a619f460c412987e6131c24f80d71af615bc2928129128e24042c680e51a1904a6171889681e703cc43d888311120fcc56f8877112221cc1b18cc501b60cec0b78129071e055428f8d2f09511ab634185d105be1a9c34080590d5a131c6c284871a7606e42b78d9b80620faa6c2c6731b0a19c269dc5d105be1a9c35684c700561a1c69d8d770cfe36264a382e3122534ee5d088808d5b174416f868100b21a1c356402b8ba21a0402c82df0de20ac435386830d0e00ac356cd3b0cd619c422b849301121ab269dcd850ce6362404482791a753626322843709261ab605a86ac9b0b178c32e86451b0a022469dc3871a760832509c66b0ce2115c05c849280570ac46c4820d042600ac03280891426123c32285e30ce536261588d850aae123c1de827703c6003c03281989b0719cc6c186709ac322b406a8d608fb303643f7421992920b8c48a41a58cfe265a0cbc1d1043206942c081970fb11786313821b0bc136064cb80d7114935f64a182e3121d35ee48882e3128935de48682e3128135be21b8d7c81f703ec2574ce382c211f46714d0b87e60394685857c9ad3032c06c88129a87131c33f88809a7b19ec33e89bd1a6b035c4564ce78cf622b2506ca0d1955335633f8940995731c46bd4a0d85c6283260cc91b05c6253a608c93b05c6241a5f4c67d10292a1e4e087d781ae22c22f8ccf5095903c63eb8652818b0314078436586ca18d436143b388ae125202cc2df0766016444786db152e2ae2165c4d1150d0b260dc82c480b30ecc340889100b20b2c2ea82c9110a134469a868710ee21cc34183631112369c1cec5f11a790b261d9868111221aa416f8685104a016432382cb0baa150c33e888109961a9c34388790d061bec439839d11120e5c443862b0b1235bc2f882c91821299619282c487671a1c1d94a558cf6275a1d9cd4300b2191c2ea82df076629545328681183227fc5ce8b9706922a1435a845d167a132c55982c50c4206ac0db84410fd2032428a4a658d02254252ac3b31a860b7c52a8a651af52aa606a889a94cb1a046558d8894ab0b7c3408dbb1b0e0b1406581ab036e1fa2506c67b12250ece5068d4300b20b7c2ea8a5515522fa460c8d7709961a9c55582c5076608340e38a64983317546b44be9836e06ac5be80cb01ae1fba5becbcd114d2aa62ea8941155206ac0db80cb10012aa65558d8094ab19f4506c0591a862df432382cb0baa0b7c5f48a0d14aa2a142688c1894ab0b7c5068ab30baa1a1434189431282252447080e5099618ac3538aa914aa251c2c48cd50be60b246738652983317543738b9706922a1452982c50d6a132c0d581b308ba2f346be8620941b1a0c16f86850baa274c4e2894f10ce27c407284cb10f218ac3538d35073a36f44f4858919aa0b2457c881f0f4a194c2f98a0d11f52fa66a18b7d0d0a17545f4894f1832277c6b4c4d11a6930664e982df0a4a30643918b0b149612dc40e836d15a52fa62ea8d4305be01645be8d690d4e2fa45f382c49ad3125c34186470d0a134434e8d9b1ad225145298da58cfe275a6cdc943172e0d2452982c50d6a00bc0d581b308ba1fec31080c91afb110428a4d6981ca14942558a4b103a2f9c16286c1035618ac6534d4385c6350c3438d689af3032c4044d718cfa274a6b1c67b123532ae0d581b71955350e3438d4294f30c9419e84b717fe0d7453c4d618fda03244564d438cfa0b8c5bec2df15c724cc48d4a33867a0c82499c89706a60e7e44b80c9058a06ac65d40598baa0b7c1cf86a70d0e132c02c89331ae224cc2ea839f05be1a9c2658da4926717541cf805905be1a9c26586871266222c4478a3311012ae6628886c946719fc5718ce5110d24ce1718917121a246c33f89130f6706e455c40598baa0e7c16f86a709961ecc02c894f128219fc4a38adb142901662ea86a70996) (ReplayFast.packedGroup 6 0x10c41068622988b0bc41d1420d841a376a5f2c6cf136d08362e381b9041a15ba36cc9ab087210ec5d3865f17ca1adc33b89af19de069624e81a48cbf10c421c843b04970d4c5d94235935610e404a843b0496293459f8ba7046a08cc0cd86d90cbe0cf46224dd385be0b125f2c6e317c9311604a808b0cee26bc37182c516de0c0c15b465f919210ec330865f1ba6269c33b89af0d460cf462286b70cfe37644cb893f17c635f414483631621374e2db8be58cee26ba36cc677135e104e19e8d52849726ac21d8431136637541258dd30c46376c475843b012a08cc66c819b1bba24fc045846b08e2344c2e1820d11920adc14486710dde1b644cf89b708260bec184890b10fe0d8c0b08be4882710e421d84311a9e0cec5d9420d8b860c1c10682110cca07542098a7a9bbb19d44d783310606353a6e9c9ab1ba626ca6ecc3030589375e06f82d4988b0b7c4648c4512160b84585893e988b232416f8db3127e0bbc5f189ae849726ac4d38dd9087610c4311824b049237541138dd70b6e311466e809517c6077a6ebcdd7135d376e33a89ae9bb310ec30785af19b231126ebc675136537564d98095087608d46e9c60f1b8b19ec4d14dbd819a2eca6ddc0cd10fd36e628884fd0035369e17f8a96962b1b94335488593c622144eb42a1866a2c5455182a09aa70c1c54b413f827e03f256ac67b13792886461898c8c37250c461893a8b7b28841d444238cfa232a08bc67b11a101d61c5867b0716035c19f8ad5044e01d408b8d948837232c4de85a113850e2e0d680d7067e2b541138075022e09646d181ef138901d619f8075072106be211841b0b7a0ffa08bc1af022e0962128c8cf052a276a08bc6070c3501d6113801515aa0cfc03a807100362a8c1c583230296045c1c98d5304f609442f44da38c3a182400d461b8c36006a6cfcd9f1b46278c2ca89e49b47163c2cf89ec9b3f234446a858911a536263688d878d6a117435b4b5d80a62d726c2c36d05a135f627c850b17ed35ee1aa8c0695ab0cfc08d8ad49aef17341f5462f8c9218bc2a5854502be2f326bacc130d72185c5fb4751876e3262100c5a70d321d441004cf199e2032465d8d4f17c119ae28486b688af19c422b866a9abf08c419147f1823604d21bcc0830fe108be1bc822f063d356617988ba9a870c2c6a14d4b861a13543534d4385620efa63bc5710ada116463b4d2f9a5e035c6ba4d418bfe15b269fc11b064134ce27e86b69a5f1bac5cb8d198d6a351c27e860117ed33de30086b499e3035c4864c9f8146040a64ac9eb06c6244a3c1c78318cd320617786988e8318342ff8c6482cf1d040b34c7d81922a5c63a4c61867622d230ac1010ec60b5a301c6150c06319262fc4d5061e283262ec11b09d1314627c86b28e930b8c3a444538c1a114a393c2e10e4d047e009811e988f010c0228584988b11b423885849033320440c4a6d988629b261ec2e718f92e961738ba481f7171c07d4c2f8a4a33c21e7c3c3079d2ed62338bb4984f11a468c4bcb88c62f2a601c03b1a6514b6233852c97cb0b8467b4bd585c630ba5e6c46717a92a3e1778a8e9777228c64f4bb183ca311a524cc27149124e64158938968b16245a24b4f8b9e2d3a00cc6070031230e17388c281e703dc0794bad861e357a28ec60d0a3929261948a48955b00f45564b3f949a2eea0a1c08702852cd63058d4a965b035c5e64a81819a3142526c60918bd24963028c6091b731145404879987a3172435c8eb17611fae4928bac8eaf26bc3ab43ff808a0ffa1fec04507f900660d787ea802326dc008801883c306740f046a38d021a8c4a88a4d138e0c0c6c382c5005e22dc06487e903622cfa351c6a318061a0434289d5166a039407b8a4d138e21ac43c868313e60b8c46d81e5039e230c4c9867f05aa27ac3b4876b0b921c3c39a8b2d13f22d3c5f24b2d8b2a0a540fc48db8d02236c3408a4d138e2cb40dc8b3e965b0c1c3408a4d165a271a351c681149a271c35188db03420c1c596c2c5165a367a351c681116e1a04601868313e61a144ea8b3505ce230c4c98c9513d60684351856f07ca0f842b68a4d138e34bc162869f1b3e18145db84fd003134be1a98d9e992b1a04526867f138d1a8e34081a1149a271c34289d5166a1a0c4f98c030d361a8435182c51a5e236c0e782e7197a264c2e489eb03523252549c6e3152534ee2718540818303040884d2f94f62cfa686c061152130460e18d410ad52fb610a826b03c52cd63408b3496d317443534b498b922aaa578c22b06452b8e05a8062949b035c34088b6943b182435a4a0d8ba21bbc35348c3839e32f2382c04d0e0900664db801b00321fa2442c9890432272a3eac77d07511f4e0648a9701aa1fa23dbc3790646066c119411f823e005c0068441118636e41914793866e0c8458686b88eb713ac2a2474b8d260312356ca4d199117f61f185fb8b9a15aa23fc6050d690fee02283fa88b70d2c5b442a187720eec1508d4481e7016416f80f303aa362433d8c191266112c1718353152e03242fd88008433164c3158bec83ab172c53d81b9032a15bc2b6849f08b50656018856e81e717ec0798c19141a01642e581b9089615bc2b680d708b503ce02c8681005603cc16f85fd10022f9c54b40f381e636ec16f82e308fe075460886e5183219ec6c485cb0d0a)))) (q (q (q (ReplayFast.packedGroup 6 0x6c6a24c818b5632026c5c02f10210fa61f481c10ae136060c08171012d183630685ff0ead354668988b2957b06d455e4d45840a204a69cc35f050e0e8a0bac175012d34b6423820500361fb21a0c3410d69348e30e82329a2713f428887569a1f18142b84253863a085c1294ce18da61ada66bc50b1075025624b809301293076423820500361fea41dc205108e006c41d4be58b5616844c443e787d20f9c5c3c443040a006c1e34afd840a006c42387f895f7142c30b86b295b30f8c2d98b3515d2273c49284f908d52b0e36b8aca9563006c3ee4aa38b56169c4c640418082010c16e4a9d937614244534a9993c2142445b4a738d6e182427e8852949f264454588e6936703740e3835905b926be14783aa934f0d54545499f8a1625b24cdcad903fd022e0458db88543022c1504075811601d24cbc08b153126060458da28717022c1c5493f81163512485c08b14e523ae0458afc9193022c60e429f81160a7a00dc08b00351e7e045879e90ff022c57d466f81162b0a330c08b1545025e045809689f7183c57444b58686297a238c03109450fb62518ab507d911be05a80bb042511ae25a8a048893173c35342a38e7a0452125c6e3116108d634789d082ef23b460389bc81f7151c2248548812b271445a850d09f63192049c50f09f2142c5d9408b811608d44d7408b919226cc235846f01f6267c372808b132e131c0bb408b812a1a0c4d388eb01f6267c04586a3049621fc46489b3012624fc16586871302242c151836308b7348c21dcd2d0f71022e04585cb0cc1092e46489b30dca022c235846f061e135455885590b9614044cd40fb81f619ba101c52519ad03ee07d86a3012624fc47582191302080c43f8a4f0495080e04585d509ae080a218c47107510256183808a8127024c46489b30dce2862049c8c913661b9c045830b01f6191c21d84310126116c529862081272a7435186bd012a024c3438394953b23244d9808b06162a745b7c6e7114b0cdc35a4235846a2292588c28f064e28b2522c02314892a7646489b3067a03ec323808b087610c45dc82c503721882516c2e506b60e8a511c161144528561758b4c936f2cf455986209357149439149a3804229124cdc661132d232633e8d808117022c464406580ca082a49bc3f30951211e06a8bb28f6f0ebc58544398f6e0c82045c439087610c45d9808b135e08d606b82348e971d2c16e469d8bd6090a34dc525095511b661d83a2846b19e44cb42258b4e1a62106c0d706ad08160648bb28117081407d846d08d61a0c34386a30d0a1a7434d89a71216266c31581cf011624fc37386f31366267c10c8cc91302207c20c87991ada268c1f18dd481171a1c4858683134e081434f86810d4603ec42380950126022c1cb82e1147e0e4c6578325096e0b14190831f005e030c1128a0a840b10e421d843117661a1c11a899f0d0a266c07d8205127e0a54106890b0d460d8c6dd87cd96aa29a2337c683134d08d64758235061221fc10282fb0d46242c49f820d0cde13444c086831186269a337c0fb06c60a54235846f0ac2055c5e44235840a24fc235846f046a05e443f866f1302134409885588cdf03ec0ab812f126d08d6235846f170e157c26385091b1508160f280fb0c8e10e404a808b087610c4181820517660d1c69c80c9057208d46ec4205840a21fc343890b0606079407d8647012a024c045899f0d461a144cd866f198e265c25b83311616032c06b823503160ae41df466f83ca03ec3238439012a022c21d8431198e12dc5d983311616032433e823513660ae46d0420d8d0e242c173820c8cc319fc4d141df833a077a238cce10cb1092e343890a81f726ac12580fb08e224fc37887cd143226ca238c6611346092c07d89ab08d611c433785d10cd21b8c33d89b28cdf0e5c3e6866f136523ae342899a8cdf092c07d89ab012a022c23584710dc619bc15b83510d691f366e28661811603ec4d5846b08e2092c2e1866d012a19a43788661147a0ada330c9ab049603ec2e18a14849726bc3308431087210ec33a824b136519864d78675136619e44cb80fb087210ec21886610d711b660dc8ce48cc3143c5d9465f86b20e8a311c1cf05ad180e4018698846b06b40de87cc841b21fc102c439087610c46de40fb81f608120bbc5010ab103ee07d89ab087210ec0bb89a3174e183c3a088eb0d0e242c34089b70b861a0c4d381cf034a24fc37883030d4e1a144cd8dd5099e132c43f88c313010696144832b05c20d8c5168afe82ef03ec11a89ab087610c42b2820d0c46069433086870b6e269c30186e311d605dc144893f06920c0c1dc46038d02025404983931aa20d246878b0f064505de48586e311d611bc2388177127e0b84588835906c62f920bbc90b0dc623ac21c809306060d241df83b906b22c44173887f018e05dc091843b0d020b143db8d50834b159421d84310c461b8c0f28095011611ac2388671056e0c0c35381a5172d083610689aa81f726ac07d860f1346083621c8a4d0cf6180a07dc8c901f608164d78439087619d433b8ba71365080e0308a9c81f708344d585d101f626cc3718b6f0406081432f82c481f70c1c21d84310d52188c341809503721a1c0f1800f1a261b6407d8a7b093e375633e89968db306e4045867d132e2d240698064841b26ac36c89b30876) (ReplayFast.packedGroup 6 0x263c2e28a3d11f1102e358840b09d637cc4b344478e222f1a205c16105da0ea414982830e5636e4323815b0a8e152c38e84730f52102c24284470e6e259e33c8e428e6f09f430587370b8a19b431286c317d6206a39bc679131d102e0b082ed075211cc02a84751cda1cdc20589730cee259a205c6c30c4a11d402a8db905260a0c2398525051209f47098aad1cf2184c33685870cf2279c1e88bf9081539e633c88f89cdb058417683a9052609f43058e6d05da058439bc737104539b66dc86c30c4a19b42d7867912e6384c4f74db98cf22182604c3a9053230225adc60116b5317627e8c5c8d63086436d82190d620b7c4368db915011ac610c86b1111639b443683531bf539de30586b89ceb0c941a883a3051221c2739c6db17c539c665688888d6339b410c86b11cdf21bc43683531aa62a02358ce6d04322e840f282190d5239bc738832506a60cf40c684b7000238bc2d8c6b10b6139c65f188730f7b32b43de4e6f843206c455c4e6d843239ae33c888c9cd318744b64e638c2e1ae2700c6c31c021b12729c049020538c61a18e52886330042ca84309677318c59d8b349b9f361c7184b018d52373c58047f189fa1fc2125c4eb04961ada718cb810a29383e1eb84989c0f13bc23c854a98130ea45768529181138062948c268b6316c44444dfb8dc637de6a386b70d6a13f43008d449bdf144430e86b883af28a453582d10d8618c40eb4de99cc61b0a2b3c44d089e159a680c5231bed086610c8b328023004427e88b680a7014c6014ceb86a622aa580c3430d6e2c046c38dfa96031aa44ed8dcf19ed086610c8e0e951338c44544a2591660b943d9ca2514dd086610c84971602033c10c45bb8b761eca10cce090432382a53cc0d1018e205225cc0cd1129086625c821917cd12e610c8e0109720c3c6f444d78be6347a10cce691c0e0d8c25c8e01061e135c54486831bde0d4c45488b1115e30fc147821914f22284675815700c234026f7c6851c01135e26184d706a60cf44548de110421e9c3418dee9cd3380425c8d53018e0344733c0cd0fdd39961a98dfe82b714a40ad4e638752152c130829a82c7058c1d480a90a95380625c8e01180a0c161828a971c3137a654b8de89cc30b946ed49a7818e1fba164c305059106d60da89a719ca1bf272fc46908ce1b1a72ec7a50cb1381e70384b9060a24ca656c2e106c632b272dcabb191d12e625c8e0e9caf1e9c49b4d4d8a4a35323f9c31f1cae0c8a31bca93122d10be5e58637085e1fcc23d870699d333a436244b981a612e272cc4f907cd0f961f2857294c318ac53044b989723842576cc270d8512e625c8aec9caf052c09144318c560a542928529075210c43bc847d090628bc0e64e15863e0b1406380d119af066c4044c01852a18ac60083a88973385406684b919a714944b4c685115112e606688a719ae385425c89691b792c660d687ee92d30c2434288a912d20d8c58c8cd31162228472ac6e30891394e35b8d870d6a13f430088529ca3279454988f296330d8c31586c7103e1e640c74af182322bc410241c18686301c27e851100e6070458c88469a331b8c68c86b69c9f1b8c67c4e49839e16642bf4d09839e361214dc0a9010634243b0829a959306b4564428d82c60a341d44e478362070c4084df98362070c3fc4cd79c0e320606688968147028c2a544b9819a12e445544cd89f2335a25cc0cd0972226a120c1cf048112e672484cd0972125c0668e071901314e14a8c531a0d320644b8df9112622a445083631c8e3202726c6a913b6373c67c4e4b8b662afa724c0cd1136033444980cd1c0e385426b84c3112e22a4450836319a625a2688c2891a21388e35b8d870d6a13f43008c20868318641a040a5814a388a723ccfb100539160e181b10fcd23fe1b1835d11fd390e3df89c28f2b246433c890c88171e5420547458e8a202a720c67918d138fe33c89c09c7738ec33f8677138538f633c89ba9c77279c33c89bc9c7304ac1914e3786861adc35a8b8d1a2538b671688f49c6b2ff44534e33939a38bc4e74e31915e22c410c88a09c5f0a545ec4e2d91de239c10c88f6933f13e44cf4e2b87c6171420c4e299c06270a713c0cd1bc5385670a8dda9c4b0cf41624b9397261a62711c0a90a91312e2918c4a9c43184c12d4e1f97fe0fcc41087a702a938760d581b7105105260a489fa9c3703344574e19818e03444144e178cea19dc4f44e15819a05d633c88a682d705ac0ba4e138d860d943188bcc9c23033444d4e0f819a22aa706c0d31195381e3438e069c1703346de4def9bde0552704c0cd114d381e70080cd1601381606688b49c0719f44fd4e01819a37fe33c88b29bfb0d545494dfb89fa20ea6fcc8b3099e229a0f0c27103c137de362839b0a8d37d61e2815512bd37ce35c86b70c161bf26f8c511002137be4578ded87e622826f5c60b0b8a15b26f4c0c701a220026f3c67518e537961aa8a5e92f311944bc4de38cea22d26f0c8a917fe22621b3c70d06ce0a0c1d44b3b88b22cea6eecddd0d6d377e4e98bff1269237e4778bff11bd377635c86130df9056e0ad854696772cd430583eb00662cea6edc0cd1165375606380d11021371606b89c29b7b19f445a4ceb8a4a33aa6c5ca971b160b126ddc6b70cc61ae26dccd4f1741368e2858d449b430d2c5454d45908e)) (q (ReplayFast.packedGroup 6 0x97e0b0803907520fd441188210eda1f2c6c2872b04be1d7a1face5f0815094e18986a9043200040c6812507ae1de4535825287af0fe4189816107521a1c1eb825310461c443b6810303da3612129c6c50a3e094c35c84e91499094e34288de800f058412987790efa1dbc53587311cbe0dc4361836f189218a46138005000e087a129c1610d52319c1d48d0304fa0a541fa82531aa60c1c49980390782380441187110eda040c6c28047038e082c01781b3190d0f0644e80c901aa0f02129c313000220ac45d889311722304463812d17aa038406f80c901aa380438087e710461cf40d68773022a094a1fac319149102a627584b70d6e1b8c05483cd849623dc1b3c0750537032406a801c815312dc0b08687065e0ea43bc877d14d61cc462480fd053613b4277836714b2038465680a915d90d9e72f816112062bb421880e312e90cbe25b829505370984143cd53060e337414382c484c3224c45c8075043b03246154163969a2e94054c95f0d1e25aa011c1610046028c579840902c5028e3be87810e621f2c051810281430a642418b390751008e0b08023105e00e4413883305f62aec06480d50eed008e05084b702c202a41d48a070a52148c233821d0f861f3c3e28a2914d61c443d786c302061264130802307861c3438b868700ae1d7c4ae85fa80af0f0c0118295184e0f3402b421d814212dc0b080a90752281c292852908ce147c2a5821d03ca0c1c18c893317aa037418e847d05350c761838d5312d2035406483c917a21fec26084b08633354c5f1827f050f00bc643421d82c2152c05084b701520ea4503852908ce1a1c10e828711760a6e3af826104be1b0c5288d84850f05840548a070a52119c0b083a905061c0439e85230c6e2f5406f8115050e0124081872d14521dbc5358c38843b05841d48a0708ce0a5445d831917aa208c40d80df0e221ebc10e810300461262143c3f9053605841d4863704fa14a4291846705060d9c380873d022a0a1a14dc8e3152625ba143c78f0a4a14a4233840518061d943b487670ee21e6440e852f063a384c10b847507ea16042c78e5110f2393c30a825511ed08762a583a9140e14a42918467050e0a54703864b0c9e1c1c49c88c106321e8c40d821d0e4902a650385290f021f2c11e40a182c2114434e832f053602a40508b588813333c081432f905e3374549882b052a217214dc45106261a1c14d8cdd11ba296434288ee8537058431b829b0f861f3c3e28a2914d61c443d78e5f020612641e1840885370584395854b047a319c19788b9152623541438b370536208c40d87110f5e040c52284988813008c50386c30a460984204870d079a1c5c5d280568c2b393c0df88f6865f1aa4141832e847b152c62587790ef61df453587af0e6208f201cc039006e00ec30a469d8a52281a31bc8bb0bf70a541eb445182c20ea40adc7790ef61df43c08a6b0f5e1cc43e5815b0a96327c2a58c4b0479102672f8aed080908f66248e5f0206126462083c3047910161eb8ba507f322e454988d487af18dc46e401f803e01ba159c31f0d72085c34e41b5836a0d741ac8679096e28cc4598e3702361bf46aa812b0d710a36204840f0b2e0fe213fc2f7156506d60da8dfe847b101470087aa836b1ac40da86fd0cf225cc43089f5048e23e411e82df05da09960648d8b11ad08f6147816107521de43bd877d0f0229ac3ac87310f96312c703826509d62b4435d84b70bd63804193823c84cb05843c087cb1c0e312c3bc8a6b0a96120c70042478d6e287468941b58d6209940da82df05e208fe0648d8a836b06d427586791cee390a11ec2470132040a0dac6b102c236e41328647047a208c40d8821143e1ebc3e58c670752058c395815b0a8e152c33c827d036a263c3e488f904fe1c743d48c41090906d64b9851f036a1cdc47c423d8d62058413282b308a21f3c3e28a1f18ce0ea433c827d131e174c3e488f9051a0c9c11e823f04fe12dc6a389670d8a147c62e8d550d86189433684730e420f2c1eb85fb13cd259e4b981611b72281c28f8bcd0bb631743ab47c98ba606cc30987c904b604cc6dd445182c2191c625815b0a9611443bd877d0f5e1cc433c8c4112e6397c0b08db9193e1eaa3e4c1b30552184c12a8b5b1a261ae2228c1610a9611cc2a3851f02b6312c72f8db90c8e319c1d4816304fa19e44b9898f0f56174c2228451064e12dc62e8d550eae1ae45ad8e3888a3056c72f81e51bd10ace35881611b72099415987cf0f8a1f2450f87af18ce0ea433c81b511f208f411f828d140e259c23a83cd08a10ace35881611b7209942a3854b056611d433c896792e6384c4f785bb1c8506d60da8b2913cd1cde193827f096e2ed462e85db1a8e1d5a132c265088f19e446b440b989a1d7a18cc15b1bd10996358816105da09943e787c5143e1ebc1d4867905120a0c14988f90632102c2758ddc88171ac40b08db908161cdc70789e6881723e43098973140e2f3435c85db1a250c663588265088e1f3a132c6b105da36e420587790efa1dbc53587310cf2259c27584ef178a044e4b986c50a3e1ae46ee8d5511f2317427484b702260c9c18c86c3043609945e649678d620bb4205877d0cf205842a5815b0ef229ac3988bc712e61dec3d78c4b0e5636e43238c41178a1eae24287ab0f521e2c64b871c8e6f) (ReplayFast.packedGroup 6 0x2fc17d830705be056433e819303420e5c35e8219092e223c4378873036a0cf473a835106a61de4438818d145206a45d88b170b62221a0dac3970d7a086405f82fb10e60c1c437867d10da223c6fd87bd111504be09984fd011626041148258817f064c0d080bf0589001e275825f09da13bc00340bf8cfa056409781b5072e1af410c82a3017e1a1c2fd470198fa22d20dac12f0cfa064c0d083970d7a086439082e300722f8c0da83970d7a1c0446c86fb00b2111e0ea81ee854739bc447412f854612dc0ac867d0326111c3908161025e1c9c1928c670efa1e0439887cb1892394c6258317817e0c94633877914d60dc43be874f0ede28a44bb88b512360a4c1a783851b0a23ec18b80df03d630f439d47279786064a097c1590cfa064c0d083970d7a086424b8be3064a319c18e816309d62ec4097818c8e4319f40c981a1072e1af410c888f0db60b12223c67d032606841cb86bd04320bb4170888f1ce621ca151c67d0e42064a0acc35d096e064c33e82a30e4e0d8c24b8159088e0bdc3ca41598d7a064c33e83590546087433c833d14660e5c0ac88f90352279c459812b1be51cf673282c48e6f223c17889fa8e4f0d7425b81a11c4a0872392c2ed05de2232151c36306ba1af425b8721060e0bec48d88bb112e0cf41ac8a33023604ac1518d7503523252390c1a1058a1c5e19e8c608e03223c176802b11b1114618e81f502c629a218ccca11145064e35e8397092e001418c867d03260b7c17d84510d630d8c48d41938d7a0e5c24b80050cfa086418c86b1111e1c0425b835d116a064c47d83270e42319a380c6bd072e125c002867d0e02236445a833b18f91c0635e83970432125c00283190cfa1ac438088b50e2e064c47d4717896e1c5c58f87218ef229ac3428dde83270d3c0c982c48e031af41cb8497000a0c6433e8219111e1ac438b8161136225dc45a833b01920b140178815063a0e2c47d828914d21384380471786c61c06343891a8d63223c1cb86871831193e19c81bf05891856192832b199a0b14130802f17722a5c64344518632001422882fb0bf7246c6598bae8a5f31b4528837089c31de43be84e10e62394a149c293081113865148ba488a3001422844c185e2380a23ac15911f1114610c8da8889701d4218c0c918e905660ac88b287b319f410e4319800a379c70142b38cea22ca10ec67913f5056603a80aa800b087400286b111560d4c0ae81f7119e0bb40ac41f79aa632320aec3630d0e24420acc005043a1ac410c82b3063224444678289115621444b1899d0d5207dc0ab815d02b210c44958001064e2c7c27584fd0a221de43bd883b14521dbc53587af0bb60da44ae83170d8a126438384e107b21e8a218c8cf122222ac1338b008817144473143c181ca090e69084ac83ef258c4ce83a90ef21df4514874f03ee013c0248ba483ef07dc0e78242863322ac1a98be3191e06c46d242b3919e22ac4788dfd13b6396c17d891104cf32b4121c68313b1087600280a98cf22772002c6b1000a02a40dac353017e1a1c22540bf86a60cf425b835d064a05841d2877914d61a146f040a99cca001635881b5000a027e17182ed0d0e00e607988ba8047008c45c889315760872011c319126500160da86b1004600141ac836306ba12dc51980a90d0e225c08d8d7517c100160b08039096e0c9c1d287790efa1e043b78a6b0e621f2c1b88ad31896001416380fd017e0c5a002c161064e0e943c087cb18961df43988c490ef229ac3618ad306e2397c3b78a29000a0fe41c28d85062a0c5c133821b01be045439e873f0e02028c5ed868512bd00160b08327074a1e043e58c4b0efa1cc4624877914d61b0c1b88e5f0ede0dbc7038005063a1d2445d8307126500166138701000a1cf463d4039813e296401c8243080a0c7411e42439aa60c1c162802f0d0a365a11ec16105120ea43bc877d02c628a4535873109d6397c08186b700921b8c4b78ba48073027c52c82c702c20a3c1d4877b0efa1dfc3ac87310f4a040c02380390142120c18e809909d60acc35c85eb15ee341412185870c56085c191814b072609dc1368253060e084a01cc1610efa1cc407e80e10f021f2c7038c4b0ef229ac01c8aed0782354c001409f813e1a1c1fc409f82c20a3c1d4877d0f021cc43e5810301c60284241809f09d6149435c85eb10ca3412071c1610efa1cc407e87810f96381c6258c490ef229ac07183070d0e24ca071ce5f02c21a1c48188bb08622bb448a80e30d1e243a0b1c7810f96058434e823c800705843be873101fa03843c087cb1c0e312c3bc8a6b1cbe28a401c8aed0006230439381628813397c5d2440591aa224c3718e2287f3245c68c8896804706d4011835906c60d7425b82a39466030c34388dd072232ea054c12b1b61008e0da86b1004602a4151825f063a0fe46a983f589d61adc12586e305350c760b08bc505261cc43ea425f82c20a641d487790efa29ac3988ad3183e1b1428f825e854713ac25b86b70dc60f3427586b90bd6058414c8483075234143be87810c561cc43e585490a3e149412fc10301fa2f1402880dd063a094e469868f119902a610c86b1036a008c27684ef09d60584054800704a607946a9830706320f044998bd50072038406f825f0ef228a43b78a6b1b0a397c36186c504ce384c38082a30a5d))) (q (q (ReplayFast.packedGroup 6 0x32465c42cd81aa1fea15dc4d50612346a134c68304d10aa621888b485470cac19488f7096e0d9c458429380aa07fa135cc331472310a134c6870cfa099e46c89f704bf27c4656891a84a7224c127c8b9069e032405f82c483cf079c162424b80ea329a11ec67d13e108a633d89e283cf353c26f41d7852a2f5a0dac6710ce618043224005836a00140eb849705e20bb446b82df03ce390a0f4c9f50dd2303c08341e78372303c16241d7800a06d426041bb804230320dac005013f0e5c04f419385da19f446c41139bb62232083c6b709ea355435a4005820e00140c981130d0600120c9c87305ca1a0c4464005820e06d4002811282c72fb468b41139cc23202002c1b502c6041c0028003092e0e5c089806198be13540dc85cb03762eb42b6884b00c229f413582c90842093c24582ba8227044c001868509aa034424b83ff100e175468641138d0a075c70d8193022506ee0dc85cb032a06ea089c00318be044a0c9c401092e03440dd859307e601ac0c9881f12261e645a241d78802125c0688dcd037706e42e58964836b058c083800510e62224172888d00560164445887b0b261a1444183f3032701ac68a8821059a2e620b1c10702c6033444b82e11125058e520887282b727bc20085870b1a164c4f389f50dd2182c0ad81bb07d610dc2438cfc82b7171c305856a820f19e43438ddb020d056606688ac829319f40f74133878a15f2089c0cd1161042604b827b0ce1041e3438e6a820b0fcc31585930af902ee2208b8a800b0d8c1ac82df0cfa001447f887312360cf470a40058cfa001411b835d06b202ec0828687058612dc16f80c7008200bc066810905de041c0d58815087e10f4519831f024602441194107820e1f9a084cdd5020f066c18f410590ea223c19e8a33005e0c7c061819b102502ee33e8005046e0d7416f81130d0e0b1416f835900820d7400186bd072e05241778133126a22f406880c7124207645508693021203b40828107033e082c4758b4104d20aec05d84410a82156c357856082670cf446c869300820344063881503b22a8408480ed020a041c0cf820b045a23ac15d86f90176158469d8562824b0fcc2568cf50b05044e43a888f067a374a071c893036e1fba054c1b91c890016002835d193a028619c833b112900161b182df000a028416f82c5018e02a417780bf817e06cc0d581b70fc902fe45c81bd035a1f9a054c8f9035a3752050c2df06ba0d8c002887510e21c945dc886e800b0b140178bd3018e1a1c40481ad11b9000e00180a10009028e0e38d84800b000c0548003000a233c6a98c8e800b000c00280a18cfa33ac4ef40058006001405440578256357a002c003000a015c0d489d703422f8c488867d13be099c7264057800619f44ef88f1000a06845f18911115637f413389da804306c42b64007867622aa002c0030d7a0e5c24b80050cfa277a001c67d0006087433c8e650d7a0e5c0c9867d02b2000c00380570432028410e81611b7206844b989ad11ae22cc0558191152e0bdc48c80a311f202fc3bc877d01c629ac39884ed09de03f408180df0042002438187470f421b0c31981d681c705840ad40bf82c2319c11d83a88147091c37e861305523774099825a8143068416f873d0e6d015e001867d043a399435e8397092e064c33e81590006001c10c8725043a36e418e805709d613b427780a11762063409680a30ef21dbc535867912e6044c70089f4814706846338a6904fa08ec14a867911f238844fa40a1832605640018007072e1af410c87250cfa087402b84ef09d60c746dc86b70dfa02843bc876f14d619e408988b28143319c534823b0cf211d202bc31d02c236e4228869d02c6040c6338a690e5a1cbc398823b052a29ac3d787c71cbe340424c854b0a8e19e41e18c410f5623e44fa8e1307a227bc6a489e6800f0e5c35e82191cd6000e33e80bf060e038c46c8c2901c602fc18381b505be000c25b82fb117614bc46388c1105619f446c816102b2064c1cb86bd0432125c202874900ae0c9c0034003817e0b7c0da815905f60c1c07188bb196619f446c8161080a098414783a90006028c24184eb0d72094c2f5862b1a09015e0b080a102c6340c38e87150752281c29181250f861f3c3e28a6b0e221ebc361810300ae1262092c1610142058c6818b371c0e302441187111346040a071c1b502c202fc17d82df02b219f40c980e3064a319c3be87810e621f2c6248e5318961c5c18b84b681c706d405f82df01c612dc0f3816105f60c1c0ac867d03260e5c35e8219092e08f411484eb17620634092824b0ef21df451487311b0a07a4081424b94d22c7c14a83d6847b0c74419890307f20a54534877902c629ac27684ef1c01038e0f381b5017e0c1c16f81590cfa064c18e80e3045213ac35b86e304be000c12583f5047a0e2c47b425f89d61adc371831318ce29a411d832f079908a60b084510452040c1e18beb0e5d038e0da80bf05be05640c9831d03ce0bec183825f01c60fe212fcc6714d208ec31b41e7836a02fc17d82df02b219f40c989771362246c12f84b702c20c742708a6903ea079c08187631b09097e33e80bf05be06d40ac82fb123605844bb89b103260c7445a84e10896319c534823b11f508a618e816108a2058c0818a690e5a1cbc5148a6b0f5e0a4c0128498836b) (ReplayFast.packedGroup 6 0x1cee34189be8e5f0d8c393c687000a24320c9c2ed0326232a01bc03d006e1032390ca6b145233a41c244bb8e4212ec392c0d711691c8633d8d35097517b62388dc283db17b410184ef03da0b5a38bc0550bd91c5606587ee80bb035c06580d900b91c0e06587d88df30d8c0728c2e8ddf0d8c6b346b1808e2ada357c0d711251a7606b88ae8c6f035c45546338a4a1e0a317c0d7115117d633d89c48bdb0d8c0728d288b83249c2c7c8a70a5b01d459644bb800a10ee56a89c4806700cc1e342498c5628bc3ed87f5103a194c32c8c0b0bda17d4240852c80a71b94280824907d901360268052873b260435c42b78c3a1ac211ac23501a60ada1c5ca3f052a0e7448942b7856e382411a42dd81a6271211ac2b715c108765578c4e83b70c945008c3e815719e4055415b867a0c7c51982f702b60b1454b8041005e030c21f415b84fe0bdc66c82dc815702ac347821d0c5e00144598919000614244f7858f05c6191c24b815b096e307c4118a1f140635ec721415b843a18bc0028919000622cc284835313de18ac05583630b1e0b8c11a88d70d7a125c35c85eb08ea0a3c0358823103e287c3d283a90ca6195c0ab815b0b1211cc4c789e709760e2c6ab40ab8c5e001448c800306c6163c171823511ae087432389d101ca18cc4598509015612dc1c28a290ef2280c2d887be815722cc1a986470d7a1ae455388b313a2039405581db0c6e17042c283f1087612b231bc3fb0b0a16d43df4633800a274431780051232163c1718363057627ba317c005043a08d446b82f7047f22cc1a9823e846b19e411a461d86b20d8c47f8a33067a389418f802f0186335a11ac0030c3a001448c8cad13de08d430e800512320d8c2c782ed052a087435480f7092e039445985090c5e12dc5d8838502ae28aa317c21d000a163c30e88b301ee07941cb83110192125c7128e471c85187633c86910c3a000c002858f05da0a5410e86a901ee125c4f7862f096e307c4118a1f11660ea42848157176100c60188d0e8c5f087419e800513de165430e8003052a22cc28486b90bd6347a30ec35d096e0d6410e833d0006001430e8679043a22cc2848d3f0816304c3ab461d800a17ee33c87be832b06544b245e1945225522d8c5b51579163e33c82b6803f00dc00f45418bde1782297c6eb143513ee314862e885f11a421744ef85c61f320aec15d13c102660f28750804730fc011401f8132007a100c2f3040113b60f28c98820f1ba4083412f86aa04ba123c355048d12d625a8e3089cb163c50444e186aa37ba26fc3430fe100e665b8038899b00f44bc44c186722b22245c33f15e1114e2d784fa88a31bc46a1444b89fa35ea1fac34719e10fae28084cc87a30d246d343cd8c161d02138c6f31a95077e13881de878722342d3886e871714c42ad42e1819a0cf451982f9063e031c0208e2501a2066c21e8123012203b44828a0a8597092c49742b7800a22340028dda84d30ca4717423d9c0a223a10ec67d000a08720a4c8cd195a243a02ecb191129001602e81490006018400286830479001602e8149000600140f7c6ef060e2d4c0ea400580ba0524001800500c31b940f781d4800b1a14001805d02921a1c0308d71056e09a40028d8d057732c403542b78d0e0d8c47f830703722d5c44b4061892e0e5c0308da884df0b8445042698cfa27da094c5cb060e06e4094424d8b260fcc68a415983722f8a0a4c67f0d06278c33f80030292017400286bd060e1a1412489cb1312056444386871226325422d42498baa0b2a0f7c5d5060e0b2a086cce71169017600186bd092e07bc1f5805d05760c741e8405d87d601740f7800500061b9412484b711aa1304341810d11a5092619e86b70d6a361c27a8605184104365ec828f11720d44545405d800607bc372800509161a0c02e80f7063a04342e48687157e092419283cc84931b9422886b70d6a361c27a8605124a2fdc00d8205108e28fc3fc410d83de000c372848b00ba03dc18e8497021a12dc1e18683000a19fc4f18e2f13c904363728269067a1adc35a8d8709ea137c30483f480bb07bc00186e5091613443418397021a17245a8884b0492122418e8e4f0c1637ac21086690ce60174126826f056d0926343830907150436001848b092e092418e884b021909260f78003000a0924372844b07870c9458a83c2889712dc341845306a612dc341844a84931b94134833d0d6e1ad46c384f509be18246a2820506121fcc1248e2489bf18842f2832301861fca245c00303de00141f586bd092e130424583d18dca0f42260c6e5064a2a2c1e6c3cd162a25f224cc61710d50f3619283cc89171b943418451079a12dc229cb1508950f3613483cc88a30d4c19e84b7089722c471788ae886308144238ab087eb081442380da87d707bc33f8003115a0f761a98b1487870c944be83dd0d6e0f0c35a43dd8a0a187435d43d786b223fc519831f0d6e1ad46c384e50bca2fda1e8c5c30c161a0c608856c878718241e143cd8d6a1adc6c38605078713d45d9438b911639c443942698a122b420f7c00304d219f45d781ef111e236418e89910d0e246c46183dc83df19f40018269057607ba1b3c43708a5043624484d10b9e2d4c20c8421021a356c5bb8cbe865f2664232846908ce2f7a18ec84b169d0c5e4618912849722bc12588f485c3)) (q (ReplayFast.packedGroup 6 0x8d452a80ef8cf61af464a86331395018600386bd00a60e5c32386fb00c21a14077823501ee0164055832514f6132c39389bb0df226e2077c0070d7a014c1cb86470df601842e4832501de132c106c6a7057e2d22077c0ab11961a1c39e890c80c3001c07785d50d7a014c1cb86470df6018426583070d4d03be0298397046a0c94341809f01de12dc12f8687069e08fc10d820d13b235ac1d5425f86ba0c945fd8687074a083411f40ef86760c945fd8687021a0e943bc8a6b01de08fe12f88d8821b1af41b18d6319290186055843a80a70184003810d0d060c9411a80f700a61a1c06b833d06a2064c01c84b7116222bc10dce2f19062f62086c061000e04341618b4883ef06e45a4410d821a07dc60d420d8ef229ac60f822883ef19ec479834f115904360868397046e0832086c33b021907a633d88b481df1af433d8c9500d6278a030c007064a08d407b80ef096e064c030868706a200e400288ed0d0627041478bd9137d018611a80f7000e064c07784b706ba018400289c10d0e2434342868313720aec4df419396a60c1c18e40ef867600144534061800e08d407b80590325001e0778061000e000c4e141db86ba0fe20e8c23f11ad001e077800700c2270c05581e881df04a4030c685000e0ce429f805300c2075437180d70d062a244554061846a001c19c853f00a60c1c07780f7072e0184677802b0dc61a1c3418ab303b612dc0e88985056e261a0e8c30703ee074465a893283a326644af884d1396243c4e688ef0b1a0c9c63387790efa28a43b78a6b0f2e36141c2831506ca1b1436181d101be086c291857b176a0f3c20341f791560d4c0fb41db867a127435b40618a7e1f5c00383390a7e014c0778235072e018425b81db130a261c5ff81611046287c15b827f11ce0c9c14783a6856f03cc65a890683b7014c15b81db072e03cc1838933196a18ba0edc39701e6272448887130ef222ac0ed81f6856f09fc3488885056e167419385f3051e135c67189d880c30c1c0f2841301ae389406580e280a70c1c03084c700a514fe19c8007000a229c1a980d50192354c41444ef8bca0c8a19cc685067112ee4df89c1195a24321abc6af11950ce60778007046a0d5c19c84b687f3205c5ff4339867228d419c80d70d0e224c34183dd9152225c46188ae86730f7419c83f8896b00144dd43f98d0600144dc89bb1c3e26fa1eec00513050f5e00289c08673001419c435786ae125c19e8cf30d0e00e41eb83dd0c8e1b8c25a8d870d6a1adc5fd860109f208144238c210036307459f87dd00aa039414485bc87bb0cf41ab8cf30d0e0f5c1ee88c5130a26344c3829509dd0f7619e835719e61a1c1eb803907ba233c12889c900aa03942de80d717f50f761ee88d50e2e273a1eec6bf196623321ebc0391176241c487891102c2149462983f886af1a1c00288cb137224344c188c30e750ce61ee88a681df08d4003835d01de12da134c6a7093615aa077c26901dd0ade71688f084d31aa41838687056d03be07b826906c60d6435e868714660d5c30e883501de1b94352853f11c909a619c826886af0d8c343833d07ad0ce619283630d0e0f5c34f861c84d3027c1b186bd0d0e0cf445d8907121e0f5c37286e302ba245c0b08525052a0eac51b8d06800f001c126c9fb029319f40a4424b8cf6279a082c10513cd05264e1812981ae22ca082c67b13f5001e003800501471c944e24007897608d41268149020a001c25b8d370d0e1a141cb80f306ba03dc31b8c670f061de42928a29121e028c0944007872e1a1c07985cb03ca1af4003816103aa06e418386150df615b43328215008e040c398877d0dde319a003c1b9060e001c16241bf8b2616544624149849a12ec11a8105072e1a1c07980f7025207bc0e3868301ae22c4457889706c601ac411876d05a1041612684bb046a041425b86870d5e1a0c01c832906ba05240df891513da0a5457f8779145225c20dfc039065209a40df41498b861a1451e80d7029106fe01c8917131a230c3428e32820b093425d82350d0e04141958d67146a1a0c12581bf04c1075e06b8894837f230c342862e820b041434185c30d0a28f406b88930293052447a88dd11ce230c47741498072225c4578363051224c2082c6830072041446a88d3117618ac1b186c31046287c57f828f04c104163eb8039052a04140a4898b11ea245402a85a9037e2bfc06c80cb0efa1fe43a782271335052665681d711ba0d6419c80d901960e444044105852a00e42fb8105131626944b589150b520d8c57f87790efa1dfc514874f0f4a2c8c32d8481174904162fb8295195a165431589070ca61fd43428a2f020a052201cc39705c600e2126c24d097608d407b86bd072e163c2e580051376075409481b9060e058437d81c714ca00ac39f84b706ba0e943bc877d14521cc46c2890d02b2076459683570d62040a39fc30703720b14397c33b114d163e12684bb046a163c25b835d065200144c189bb0e8e232a2c7c72f000a260c4dd88cb00aa058439f858f0b861d1c1958a3d11d91d1e1768bc08e7f0bb417d864f11da2584688424d897608d4397873f03de03dc0028983138204a40e386830d0a26fc12689b88e7f1a1c39f8741800a232a39fc6850d0600144c1890d1372230c4df458f800a24344e0873d0656163c476473d947e) (ReplayFast.packedGroup 6 0x24043428943060e0c720f7c94b0d0a250c34389011c2207bc18e42c185820652079c0f3196e22fa1ccccab1ac90c7645f8877063a1a0c49d88c312910bb650682ec871719d400143798a4a12ba1b2cadf03250d8627c8da286bf384443b43558006271c00f8890862b1a8c34186871292063c48042ed917e21dc34186870d0a0c744a4861b12010b8e25584a901d2133212fc28b04bd0b0e5d586b4831f28bc0c74163800623e437388e0805b00b40b142bf928e23840d488be85770d6c58b42b78b3202a2151cb070362070c1e442158372171c10a427f88ee1204576426788d20de431c4265914e0d542708a730d69098607289d2848f181c2b6423981ca22a205ec681017a22ca106c685137102f60ce80bc83a308e418a419d8d7a1a8a0adc0d7138103b62e38210817b007c6e24023843a22da00fc67901da086c05e80ed01ee007c17182ed05e200e416f815b096e0ca419382bf004607420adc389041a0672062c3210d2603140ad401f8cf2007a11ac27703c5007e13388b3048e235c13f80bd064a007c13082b713ba27d40b0829507521de4514868b13a22d3411a424784ce22cc13f81e5017a0c9400f826104ca277448c868b06be274205ec6790179086e35189fc817b03b410d826713f901a603480bc84370b0c151824701da007c5fd87b30435091e33c8246850f24945d3860113c9091e34682a3048e0a1c36889dd003e0a1c3688161074a1df439882bb0d16274215dca431231091e143826706a61ad42f58bb709fa13ac00f836113ba25cc4308247123227d46ab816111f2279c1d2828f0ef21dfc3c087b10f4a1f2c2a3868b0d1227444f785270a420aea1b0c3530d020ada151c0ed050e1b54151867904350d7e0728c2d16990d466908722841b08dc1064339952e0a6a17cc2950b4e11b2166c0c90599099646b82f704c90826104831085c30d4c35a401f81da1a8c00f80ed16410b2e55a86170ad5007e00f82c38d1a00e215fc6810e6d007e07686a31bfe19e407686a3003e12dc1ad82358d1a246200fc0ed06b2007c19282870d460adc4fa886112e609844ee823507360e645198d3f0d1a1a2448c89ef06c20394095892916561ae45b185210e66355c3d289e70577162453642b78da61adc083c6b509fa355200fc235050e19e4346810706b20adc15d86d10daa24644ee835b06be0d8425b833d063e085c4598d3f003e08c4606401f916605844d68d130eae014c22284e10bd623e44d7828f0ef62d943ac801f04890aee1ac868112320d6c25b833d063e361c35b86b5170217943ab42b781ca1a0448c41078d1a0d6424b8681123227d41ad86d3096e0cf471b81071b9e3382151c3530cd50a1e33c827f8cfa27ec133c0ed0d45098636a866a84bf167c0d481f884a322d428389de847f14ec62e42358d1619e434089d0827f04ec09f422985da326a10ec0d5195106765c882df043a0c8418f874b0186067466c8c0d087e00bc5f1421d8676086e45b8681116500e617882e300722462106c26101420a1c23a41f7840a036a0f6c7190ad9076e0668880832703b4077415d8cee000a094c0cd110d03b633c800280830be402080cd067a28cc17080c7152e034444f815b01da048a077ce091101038e33a89c48007001c094800280a70cf435c4003800e270c05589f500a622cc1a981070005027e0658e4680a7001c094805280c3008472383e51021014e00389c31c06001e0298061000e07941838d530196035c07182c480c3001400380531aa62df2003c685000e08d43438039013e1a0c030409f919e23345f888ba80c3018404f805301de1b8c35b86b50c02024a077c06101ae08d43438039000e2fec0ae80ef0326076c4e789ed01ca080c31141db852a32b45348b551399064e4878917122a1494600415d8d7a00e44e4815d04a22f2448841178996076a077c363112d018634280ee800f027c0298007046a03dc18e868319e61d043438060821b11c425183df170d027e342823501de043404f8687046a18bc6b38363196618da086c683046a03dc00386870072064c07784cb07fe045c08681db8b920f8c20f8419016a0364031411784ce08d4194832b096e359c165862f06c603941518d2504c1043613381171ba204341c5822881df08d43438039000a26e4465890d06c6039407781ed096903be002890d119608d400380f703260f5c656873a80a71a140294061800a12ea029c007046a03dc077805900c20c9419e8353096e014c0ed896880a708d4029806106a62fec19e84b706a21a1c002800701de0c944e489bb122223c426583a119de0a3c3eb40ef8d0e097c0308053064a08d419e835106a612dc47f88ab03b6224c477890f043a25d2030c053064a001c11a80f700c2016411f8685000e018410681f7000e0184343823501ee016419280ef00a62952106c007046a03dc030805904fd01863428007056e132c12f821b0b920184192823501ee0aec34382c3041a212c15f420d8996172410642c3922e1be44e742bf87c638ac20f848d0cc624b403142bb800e0f8c2e48053064a08d446789c913b6330434388f112220a241b18b5507450ade12f827f8d0a014c1928235000a26e44dd81db0e5e12da12fc09f0469086e11a8053013e0c9410d823f93be1a1434389d30df2246a10dc053046a027c3438685064a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd24026885b01761b0c36282d305a2189401a40bb8556023c0468085002a004c1ac836d106e28cc15280bb063e2c346038232809b28bc5148085011e023433c8a830cea219c33b88570556004c529882d162e073c2cc835906da15fc41b862b054a217c30587928087200c5358a290cee215c1558043007e004c1b186c30d8a0b4c1688625065a00d40378b1700d620b405480ed10bd00d60a0880d0f36200c53582ab107a211401a868f188e16d42d9884f0b0e16bc41688430a56039c253885f009a09fc206432d94d60aac1b186c30c4a0e5c042808f011a19e4541867710ae1a5c163832d10b6311c2da80d306210cb653582ab145219d4433867710ae004c58b806b105a02a4672885e85570aac41a868710c6023c04680850cf20cb21d4c67910510cd600f8192865b035c54142d981ae0aae00a800b00261fba152c08f002a0d0c52b831f1a7e2e34691844284e3222c46a89cf1442245a122c27b0c8909061a58a1c846b0d2c603422b877e0eec155866084430cd410f817b127e1984152421f87760efc15a8660842f0c341eb41098ba60ac41dc83bf0212066411a82128213051c0588415021107ee18684cf0d4d068e36986b281bf17145744099837215ca037c8af03f6090418189ef04e201bc4f686eb07f101be10f824104e20ebc1d88301060627bc1e789d905b2245417f88d307ca27c403785eb0132014c5c083de81330b7c44485a70d32200c4f886d713e610ec40687cb101e1d4c535876f145226944b58859125e31b41b68a710d86148c2ee864901be152c275844f01321bfc24b87bb09e101be16c891504820b7c17f88d3060627bc138830111120f3c4ec85a70d32200c1f289f10dae27cc21d880d0f96203c3a98a6b0ede28a44d2896b10b2068c037892f18da0db453886c30a4618a406f842f0a9501be03788f5044222ba037c2d9122a090416f82ff11a60c0c4f78271060222241e789d90b4e1a6440183e513e21b5c4f9843b10161e9440787530eba29ac51483af07620e5c4d2896b10b20a2c591865b090611e44ae8409125e0dd462b831f00de1dd410b832d0489068e27582d9122a090416f82ff11a60c0c4f78271060222241e789d90b4e1a6440183e513e21b5c4f9843b10161e9440787530eba29ac5148397134a25ac42c81a311ea090417f88d3060627bc1388301115e088406b80988443090413883af07620e4466d80d50ff1068e14581a31646196c329848308f218a44ae8dab0e361d543ba8221065a31ba10fc24104e2087c4f986d7075227c210fc5db048209c41d8830111120c0c4f783cf13b20b6448a82ff11a60b7c4d2896b10b20eac4f886eb13da169c34c8803101e2014406880b14521dbc3a987d10f961e9420985230a5210ec5e5822b125e037c2a584eb0d72304c2f5860913c6206447a81a90acd037e6c281c9070a037c1b6815f12ba087c1458b2284570f3c4ec84130a52176c4b58271075627c437589ed0a46216416c891504820b7c17f88d3060627bc18088890b4e1a64401843b1796202c3d2880d0f960ebc1d889a5063e2e3411586b911ea13ac14587870cb217e427d443b86e61782209c27104820c0c4f782df05fe234c1d589f10dd627b42d38699100629ac1d783b105b22454538892f063e08c465343e58d3a0f921fcc67513e109c613883ab13e10f9633e89be84e3090418189ef069222bc52f8270879f0eac4f888af0a120f3a1d5c24107530c0c1d4424184820eaa1efcafd0a2222ba1bdce2506f62c3c2778438879f1bb45cb43ab87561a7433f89be854b0a941dc43ab93c622bc16280c91bf107860208a33063e03140f0874a875319d44f742d98d0e27bc34e82718cf226fa120c347115d07ee0fd80cd111107ee4a4801f01ae26fa0cbc675129d0606031894c82ab1b7c67c4137877e0ee40c08660819f0c341d480cf0de2034c1eb8983026e26f434185c3137e09c43518685137626e42928bdd15a504de4658683137e04dc18686f10d0626fc34089c707ae260c3428687137224341f982410fbe1e9c1f2818502aa26ea09bc3df056a0a945418171026e023415688ed04fa232c34089c7061a1bc41eb898311920eec4868661029e249c0cb8029805235720cbc1cf0352168c424895b132a135426189bb13720f3c29283f304820b641d581970fc21f7c07386350ea61e6c0fd8b5d0e090f9637883bf07bf0d242fa43d78b9e2b12067c0cf13810f3e2928e570ed50ea61d480d3079d033e06788b0879f0e5c6cc89c5159e07546ce43a9861a1b9c56780d313820ac42e88c5f1b6e0d241d443ab98621b221d4c3b9077e360413d8a12874f003c0d88c76874b253433b8946874319dc443439b8cee22b21ccc4430036211c10283c709450a5e14b81fe863b0db439042ed96ea0672160c6091cd10a4e33c894c833b166c14940b3899613446b740638732252c554819d1276173c16086a71c220c1c341868507fe1a041768063016602242468d8285db252c638894105da2a42160c19d1276132c4a0894b07320b044a382ed8cfa253c5f38cf88583067449d84cb19a907be70880f310ed067663881ef0582067410c42c183de0bb44a384010732252c16085c319890b064a582ed128e170c20082c085db19fc6bf41ef9c220bb44a081ef17450bb64a584c705da0bec4a584c705da) (ReplayFast.packedGroup 6 0x17f44bf81b9097601bc4d485eb0c66119c23484630b4a3342135c5fd12fe294c463846508c609ac16f8303060226b443e80550d321d14206426b94a6231c29789a9168e23a4145826a8c730a5414788c7099e23a22d1c41512122e4c2d145fd8bfa24f4319842f087610544cc89b512120b942d183630cf2208c4ca876d169a181a31bc87d085610a4212808100fe01f431ac0cd177517f62fe8633876226b22fec3490bfa1adc6c386330b6a13e430e4633869217f435a862f8c0a18a633b89a08c3b19e44ca461b8d6e361c27a85b48c2b140435b45fd872e03ac2de846708d2118c53b84eb0bf9181e069887c8bfb0e5c075842b08521094040807f00fa119c23484650cf2265433b885508d62f7c4cc444f811a02ec2278670818b134c0c28562808b166c0224041808203121f5c4c507d508a61958228842f1bc410b45f58a022a722a1c5430df517b62a186f68317150c0c545198a86146228ac5430a29144e2a1851289b3150c26c45738a861bf2249c543092512562a184948923150c248418d8a86063229ec5430a79145e2a185168ac315842b9455b8ab615ca2afc55f0ae515762ae85728ab315642b945638ac615ca0c1c1830ae5061e0c3857282df05bc2b9417382e615ca298c5310ae513de27b857289eb13d42b944f389e615ca2a9c5530ae506160c28572896712cc2b944bf897e15ca269c4d30ae515562aa85728aa315442b945578aae15ca247c48f0ae5122624485728a9f153c2b945378a6e15ca29cc5390ae514ce29985728a6b14d42b94487890e15ca27fc4ff0ae5141628285728a07140c2b9417982f215ca0bec17d0ae5142628485728a9b15342b945e58dea15ca264c4c90ae51406280857289ab13542b945e18dd215ca2eec6d50ae5176637985728baf1b842b944bd897a15ca263c4c70ae505fe0bf85728b7f1b942b945bd8dda15ca262c4c50ae516ee2228b028b73181457444718c2e11c22dbc335132916d600d8205108e1f022d8c5b110f9101e3a2840689a313442b942a1854212da2d9cb7b0b3916c600f89948b5f058439545a386c6397a2cec46508d215f22c9cdc1138114ee199853a8b1f30f40ff804f0e1916262e28aaa826f0cc409b45858b2a17dc1458d1e8ae718dc4dd867d0ae515d606582a28ae715cc4ee8575065a25122bdc30306921b9c1d8868702121ad46c389b68aeb22ac2b989dd13be1b9c5db857313ba277c1a486e70a1e144427e89bb10761ad43028da48ae718dc71e45678b561a621f5c3eb0219151e30285fc8a7f1bac5b543438686295a29dc00b026e05c414f452b81a2031c00e423b83fa08ec0ff4527802e089c03a87f28457034c445400b801608aa110c00b0441087e005821e8213002c084416b801605aa18ec00b063900ce0058032826f002c09b4521801617b2283c00b1b010a8600582a089f7002c4cb443f8016242a21ec00b11910a7e005829e8867002c21e43c7801610fa16cc00b08650ade005879e8433002c3ce40bb801621fa04bc00b0cdd023e0058660811b002c04b40859202225c6978916806b002c1cb804310261af410c8433087a10fc01a8192809b1fbc409801f01ae20a201ac54309920fac1cc401380261a6200ac28b0ca5004e0058587078e10f433a8677102a1fb42b7856b124a169c054400b85b2023c04680851506013401a80150026002c05d4035802a002c0098035054b1b9c5f4404d802a004c005804d002a002c0098085011e0234541801f10020adc33e87ef102a0d3435a86b70c0a0a9215bc0150016004c15b44f18cf6205226bc8c30761110e18186a708860ec201ac03510c509162ba8244821315d408441e18aea0782037cb2500dd0a8e151806e805b15d401643dd8aea0f720dac5750369133e2d8806e899b2cec03744c38aea2a2225dc5bb00dd12d6725806e894f2b64037445388a601ba246c5751b3d12062ba8cfc88ef2cd403743678aea0d9a238cc1500dd11b6583806e83bb0774037444f8c7a01ba222c63b00dd110e2ba85d688771a24037442f8d1e01ba20ec5bf00dd1056348806e882716cc03744098b7201ba1ffc575107d078e2ba81e287fb161403743f98aea190a1f2c57507fd0f7e2ba83fc87af16bc03743cf8b6e01ba1d9c5750bb10ec6341806e875715d434a42b7856e20a2021c01f00850cb600186a2856f19fc42b42ab86622a52152c4fd0a22110a13fc5ff0cd105061a98a5e81db0ac42e386728177200400f8a810fdd01363f780151501011602a8b9480872cb43f7403f86620c8201ac043006a013434c8085011e023433c8a830cea219c33b8857008a00fc009858701760f8c20e841f098a03b45c183b30d7103b62c3860b166a15cc15b806e817719d4433867710ae210c5b985a50b2e217c2dd885a809b0054009800b0cea013443340358cea219c00a800b002600d4026c3530fdd00d600a8013001619dc42b867510ce0214047808d0cf22a0c0218035009a20043f4880f143e0aac05d8ce1180e304c35c885f106208cc30b8b11088620dc191811b0fdd02ee042808f011a19e4541867510ce005400580130a1e1fba026c0150016004c3f483490dae2b9435b8d870c0a13e42214043810a023c046867915060aac17580d3104900d64018a6b14520214047808d0cf22a0c33a88670cee215c15580431072)) (q (ReplayFast.packedGroup 6 0x191c13e82ad017623b40d4808f077610f41ac890d019e0dfc440408f84fa05c4440868706fe2432015c0070b9e260c2e888cb0b860c0c37883b106623764110821f034200bc01582ad0176289c0b880da8057055c19881371b66220448682e7164e2cbc022400786061bc4080802b000e249c198808f043e0ad405c8670800f0c0c37886850d0e191c0158359019e040435383b1000e232c1588671194a114408484d90aad00ae08083030de21a144dc86a70d0e243434089c70c8e050c493836d019e2204072800711960ac401583bd0ce20e141018556800f0c0c378868513721a1c48686470d02271c1b680cf11021a9c1d881cf1b22001a080c3030de21a144dc8687121a1a9c1d88681138e191c2c781011196050c493836d019e16bc44041438662087c1dc81430175001e00384d106762202080c3030de21a1c4868681138e191c15883b9077a0cc40ab892706da033c440802b01ca0e143b587670e6a20740808ad3008e05cc0c383870119163e31283030de21a144dc8687121a1a9c34089c70762191c1ac8245019e178c44080e50b5e232c158802b0ce6163c4c181d509b20fcc4de848f0b1a023c2be89270fc21db41c2458f8c8e033c01582b111021bc434289b90d0e243434089c71966163a2d7c0e511860b9c31189830ed613443d3869a8b4705fc27b855e8b3b09cc046458f8ba6181a003c69709aa1a9c2ec8a7f000e25022c5c5f50d6d15d619e8b628acf1704476455989ea141414940338d2e07942c385990b4e16ac20d89c113061474019848901c6178463185bb09ea214a019c5990d2e079420d85ab1306169c4e0851d0b0e25041778675138a182c6f5856b096a23b4010803309fe249c1ae8c4f0ef229ac5698531885e26e227fc33d00a6047c234851489e70d1c0bf843c889f17940c38173089d13be2798a04897f0044259c0d7138d00464fc801f186a007c4a88349172e1ad46c38601002109fe222827e89630c4445f8697000d048e09187f3012236d21d7c34909de10e419083af1c49128e27f84f317ed11a602b88528677230c4c140578676015c596446785ce32ba037c06f0b1d059e037816688cb01bc60141cd80de0732231c06f18ad10ae0378a66885301bc3c5442580de1c1a206c06f0e3d020e0378082880f01bc38e43f580de1c321f5c06f16610f7e2de8468873f06c4606437f86da073c1738a74865f0ba465743158122255a160c3490d7508061458200852725b4102801b108e00d212cc67d11f5088e1dd83bf06fe0a7a05bc0cd028a088c14980c901aa20040d680cd092e0c5412c80c901aa20040d6834f026202dc3238063129a0e740cb40b7816e0b046c743159b1e01d409782bd8d52000212ccba30896363a05bc12d04b602dc12c4155862a018a05bc2bd016e0552149c223019a051406480d510020d3c6a982928633171c51e4223819a051406480d5003e204c0d6867d111e04bc6bd8ba082ab088c046414590e2007c47040eb8c5a0a0432c408187ea225a037c06f1362020433e899481330bcc2b3408181ae228a03fc2f3164d01f620984c50aea0f8c236841f083206e40e180d315c501be04c839f063224f4075809900de14042db815480df03ac18c893d013201f429a89b50b6e0c6449e80eb013201f4298832f186e26a4233806f094610341e5808112fe165c03f408187d61804359407f88ca118c203869880fb03ac1978c371352119c18c809900de15742ac80b909120f7c258814500fa035c069818880fb03ac1978c3708ce157418c893d085610a4212808100fe01f44ca801f10fa05e45dd4467863224f40758099097e12cc2d8432f8132055418c893d085610a4212808100fe01f405585a2863301bc19789a90632026434289ad0c3a119c2fe8c0a88d3141435d432f81d616f41a48cf70c350c6604c81558d1626d2075c0eb02aa24f41e8831882ab0cbc2158429084a020403f807d02aa0bc431a887c82ab055440687cb0b5e18da0aac15500de02642158429084a020403f807d0d3219e433b8597132a2154235897e82ab01bc2158429084a020403f807d09d6321433c87c7132a298c28584f90d3219dc2da85870b2e21542dc897e81d7231c19780eb05de01bc2c58699100628bc2ce40eb927a03ac4d4832f0692231c2c5846708d217f436089b502aa18a2075c06f127a231c2c5846708c617f460585b301d61ff45cb87cb0eb517f603785fd103d16ce037846708d2118c6058651136a17ac584432f865e26b22c5c09900de16641cfc68513590cbe3428099813226b4340832f13690266037842b08521094040807f00fa19e44ca839f0b0e16642cb85910b16231c4bf89a910aa0f8c3058098873f16cc49e8999073e0bc431b45b3933201bc23384650b6618760378591135201bc2158429084a020403f807d0b1614bc42a46038a021564244860b07d90e7e301846708ca0e7a303c4890ce517f63cc859c80df10ac03e808100fe1094214806f06a62eea037c3b100de26b22d1c99501ae2eea037c61d00de361c35a86b709f218bc2da406f8c5217f44bf806f136a1b4c4d485a501d618e462187f714c61a64172841512111036178860680df01bc319426b84fa055c1df406f8cee17f44bf842b08521094040807f00fa215403788c70c6616ac20a890905d2168c135893c80df) (ReplayFast.packedGroup 6 0x37c029803b07f6267c18f844507fa12ec0ef40e781ce1bac54340e7866e1adc4528b81050d00260fa829d034e2b0400440a78a4a12ac3dc87b114961db4401881d05aa1a642bb8cc8813b1af434b82c7094a0eaa01dc33d0692247a013c02705ca0ba4175803a813719f41ea406d81de034c56f403b8cea19dc33c809b00762a3443b403b80763834437403b94a600ea013c525196633ec3e187f5100619e433a86990b0e2b4c41188210eda1e9c16884a9038e009c1f8857901360274053838909d629bc1a9809b07fa189435c806d0bd6120c32b409d996633ec40186790cea19dc56988230eda0b440e38699004e149441087a709520fc42bc809b0b0e0ff435e809d09d629bc1a980e7025102760e48427196633ec40186790cea2b4c411876d05a2071c34c852510421e9c25483f10af2026c2c383fd05a603a43e186bd0d2e281c2a2840305c60fdc12e87910f1e1d0c3d684850c8e19042f1809d0d6a15cc1cb8164839333ec4018ad310461db416881c70d32161c29288210f4e12a42bc83f107fa189401384a51bea207c33b87c30392151420182e307ee098c3c687850fc616b432684790e5210a20e4ccb319f6200c33c86750cee2b4c411876d05a2071c34c80270a4a20843d384a907e215e404d858707fa1af4275809d0076039e34b8c131cee1adc320857304ba294c17185a511a902761a98a6e81370b74447406d80da08ac4e0406d80da39dc46c82c9111d01b633b803b910e034c4de40278392072c0e7803b0a4a12942d581eb0b4207cc5698821103e29ac3d387cb1bea12ac33c80e705c612a41fb878d0f12002403683db004e026c04e8548814f281c053854480db11ec0368545089a1c221c9c1ff04760a721c7c5e5030a0ef21c4c52501490cae06580d905b10a361e98702850b0bc458240e1865623f2011c91d01ca008c19d40258cea27fa011c99300aa169c43481cf11860894401880f101a28bc38887530f3601140ce8297050a03fc0708023084a00943c8828d0c9615fa011c97b050a0fac0c8802286f703940708c7907e90cee21789d486571a5c1958a1106a90cae1848c9305c3031c06883d30fd10a5e0278296857b12cc15e8647186a007c0668890857b0af430082e0865305e42698562857b2edc27e8df0856f173455542ab96862ccc448801f12a222dc1a382ff0fa507760ee8ac6843f1404359420d938600cc21d89c6825b18ac5178c7f1a3a26cc2c14101841a04b44e283491b0e040435a417d82fa0232061c0ad0186229c07185f5176d030e05680c301c504be17a82b6818704bc6028d87018504be1068437088204b44e286050d661ad41a98514825b19d405641018c0a030e42988a7017313f45db40ad9386087c15e80ad015e270410689c306060ec409788cb0b2a040448681cf025a23b414582bd05ce02e44938b0b0342070c0fc88290e9a030c155818f138d02e6080890d025e232c4e183b1065202e44c14329825e232c4e183030202243410686850b9226e434086a7138e331c268412f93860c0c080890d041a06e42e581d50d0a2c2c1198ac513721a8c0978926857b08344e18303194a353a15bc3471a9e2cb2080c687138502be0778101128202bc4e380bd041a19d415b42b981c6270a057c101041a02bc15bc9c5180a33e215ac34907bd0ab627a850510a508361068c691385099628286b2847f1d345148d26841b083434b8007043f0cb44a0420d825a31a44e1808b128236744e28349041a087c1328dd9144e00bc1a483030d021a1c11f8b89077e09b415c42659b3a271463489c3011625041818349025a08341dd8dd9144e00bc11fc349172e1ad46c381310c42036c22085150309087e04589411b3a27141a48c6913860c0c0968b6f043e361c5c686208467175426886a6841b022c4a08d9d138a0d2463489c306060832045cc690115087e09689c5114a0dec5cb420f980a2712106c8a704070b140648e1c835b0bfc1dc83bb02e613ea0cdc327144505ae22c851a825b05ac4e1819b138e000c4a08345025906a605e80ee833705ac34089c282d709940714143828e167209ac675138504be4408059196904b618183d31b2620a40de82c481632d9c1df40af87162502056ce191101025e0b981870119022e00186a3138501e608d8d3f00f2022c04b84de811701e4192812d11da0cac4e2808b025e015c09a408b938a0c8c0438089072e0adc0b5817d016202b41198cd90116066c0298bb7058a02bc0a18c6a815f014c34b83890ae6182c63440ad815a0c8a03cc325025a23b41938927064601e4056c231165901e6192812d11da0c9c493832b138a0c8c139823319b2022c007819b00a60b14066846100f2214c04380af015a0b6c0a1c88105be1a5c1cb890d06220e4c1078137047e161c0b08142825f137c09a851110a504b6296832506b2249c19489c501aa03345968bcf035a04bc0d482f711960af40ab82b7025a096c3098a8f138106a635b8397071e1b2c274839c82872c7407289b8826f17742c54101800e270c6348007138619d450d89c4819f0c0406380d11a9e20a2015c4110901001e65280070b9e260c2e888cb06061bc41d8864700560ee41ac80cf11021a1c48680b991860832047c1cf05ce337c022402b8056249c00385c3137a1744465858706061bc41d88681138e))) (q (q (ReplayFast.packedGroup 6 0xcac2d48587177a263c1a2875713fa000c4a6837702ea000c4a6867d13f616f435a43778b0e071c2f183fd07e222cc06683c107850d161f0839f0add0cae001894d0b0e27d42f2860d05421d5c28e85e5090e19cc05d844f0ad611642af85630a6e136c0108dd4854310dc13f848903d909ce2c381cf038e09cc4fa807d0c1a0a6e2b583e7088a10bc1fd83fc84e716a403e898e84af112c0a0424f839e10ea111c01f0225087600d8847040a0f220f4c3010692353c6ea409f813e2aaa0f1c01f110d06f634b86850d46000c4a140f18b3e03c20d7c059088d056624b852500b2264418581591236129407b872309b21ed41b982110d4e1e644f489f7168a107202cc30b02b2246c567888f00b20394351852509561ee43b68385054222d20ccc5250c561ab43914159916a0d1c0ac81e882871724450410b8c4a037e3388457016b124c2378089016a02fe0cc81e2811f02f44374077868a0c0c1e980770bb2023c06582c5037a0b6421980d70a31023e1a283d3049d01de1818345043a01dc0618b790262145c343868502e6025c2aa8553053e0ee41d8835904e637645a3845f034206cc0de810b07de06bc6d48303184a0204047880680ef035c1818345043a088c1dc83590196034c1e9823701b235a424e832b01be0f1c3538687030e128c1d8814300ee2a945a38257034202fc30f808f0b9e1f72111c303068a032c1e9829f02e605b406f421d86060d141e9823704460efc005827d096e087406980cb01ae0a6c26386a707621a8c2c38dd901b2068405f8d6906fe202214dc0cb07a6037e06c849d01bd093e28b80c901aa0b642198512843b0c0c1a2822306ee030c1e983bf054e002c25b843f198608dc0408dbd049e0b9c14d821d195e0ec21bbc3030732145c1bb4399868a0f4c5404377868a0c0c1e98a8106060d14005843f05c62bd41df82a707760a7c0a9886d0223135408880290ac2105c353425186ee1414128438989ea168c45a437798ca14245d943759796194211dc1850bae0ef20e8c1cf0b3601541b68d09011e1d943b481a10ee21c3c5c7819d028208ec0e84373861628c21b0c37508ca0b521a5c34d0a290d0e5178a088683142c29f4151810e05c40a88028865f34e40e9877881e303c427242fd8eda349a037c62b0b2a073c2fb828b0b0a194c1b983750fea1ffc51487531bae01ba17cc6f108910bbe480894300c62544013894c85c70eec1df8b89029e09b4046420386920c040c285bd077507a618580ad068e03540648a970fda13c41a380d506162a5c06487ed0dce2e5c1a3850f0cfe080a056c8ad073602b40f442dd952e1c0a056c8b3115a1b9c1e887030cfe02b2168c5eb0be61ad4164c34b0281078617e837703c21052151c33d0c29078619e81e084c7034c48641db8a461b020bec5091af505be0b7817c821b17c42be410189960432057c0d70d5225040ed89410202270437580ae820325040a0810112821b9c4e18c6912820d34101826312810a764dc80271219098e37389c30dae271c2de829d0c5610bc13189b8853b1b9c4e188cb044a202c3d285a70516194c1a685eb0d7213f437389c31196102c36b89c70b7a0a744dc812f121a10bc1978469124d0a764e18263804e04bc486420385fe080a0edc29d1196076c13189c283b70bcc0ed429d85be25041a6820284c73724080414d89ce053429e425d87c6104c2b540a781220e0434580a70d9d096626284ee83a728bc0e9422d8a122eda0b2c50902c9075e2ee8afa8283050433c81d680f717940bf850300f508ae2de861483eb1b5c19b8d8682c71224262807d07ca38aa0a2c595170905060eb825903ea08ac354816301ee05144768141112908ae44a822d11e6035c115422d8d52058c44a834d0d6a1adc27e822c849313d45cb422d8c0a1262115c67f11d908461858b6883af075c47641a781ba1f7c01481110f4e02d40d3893683eb12e443841eb8c560fcc2c18d1506b20dcc1de827d0491058e47c88fb02c6372a0ecc50107d9072e30585c306ce07b20e4c6710ce6178c12241a78a3e15820bac347116505962ee86b6825314cc27a855e82470bbc17c411d80062cca077c3351371039e0ec81ab0421037e1e3843305b214641cc40cf898622da053c4e30a7902762af855d0912136a03dc4c50912158a034cde300d221b407282eb14de200c51483851132009c19e807b113616f435b86790be901ee034886d05d629bc40183630e2501a60698174804f00ec013836d06c6149433a8679096e385c4a789c506622cf446c82e91c4e223c07280a709561ee43d88a4b0eda200c40e82d50d32026466481c70b0e169c4c8862507fa2ba44fb82a30c1e047c1e6403b804e0db425b86970d7a0d641b18679013a19dc06f864700760cdc292831f00f6034c034834300a6033c1b082311ad1033e17580e509561ec44018a6e80f726f40678a531102232c17580e50b4e12ac5b8869880d3009c1b684b70d2e1af41ac83630cf2027433b80df0c8e00ec19b80e70d6e34d40698337171a0c7c5198a530c32185c06c80d701d2047c08e843300f6353c0d8822d076a0edc236808d092201a2074c2050036048a073c337171a28cc5c086ab08ba0814429801b1a5a2b2c1a08122807725042b9803b0d6e1ad45c6899e81bf129416380e71296251c56d894107ae) (ReplayFast.packedGroup 6 0xc52199c53b02810c6618c81408637149c0a042d5846e164a167c3d3028109061208140857f12d40a042bb88a60502005c00b02810a9e11b82be848f091c0a0429f899e050214bc64f0281099e2708140838307040a042618916050203ac0750281006600c814084b708dc21c411f846e047a12acccb0281093e5a3814084772afc0a0422d846e3162113c29f0281080e11b85e683fb2bd40a0407180e205020f3c609028101ce0398140838b089c0a041b3854e05020b5c2370389058e12a814082bf096c0a0415b8c26050208ac619028103ee0d9814081f30cfc0a040dd869e0502053c34703cd02966df89f6810716f4116402586c20b5a011c4c10281002645880cd1116035c4e0801f12960d1c19c82ff12960334445801f02b500062cc82e90d320ba44018a29162e0d6406e80010012008c0538e2680470d0c000400985d2200c514824f0003073c40182e9145236140008025039e0ba44018a291b0a000444882d5116e166451782c716260da44078753097e0a5c011840106f50006000823d15be00062cc81cf100628bc10180dd05d228a458b836b06b20b1c58982d51b0a0da415d880d0f96203c3a9876f06260b6c31281e51bae08ec367851f014a055c0af80f9010610340ff81fd0ec20024323864b051605ac2a281410d5213ac000868b1bca08e2052c1cf06d61d4c2a480fb014a058c0418407081a099c3b087a90e7210b42ef8485022a01541c9831a8477073c174880314520b5407282bb0d16250c36b833284070f142c040a5809e0294167416b85b6073c2cc82e902ae057c07c8083081a07fc0fe876102d625bc004416b8c96151427584ed01ae378a0b1c1cf052e341c1bd40dd85d2200c5148b1706b2073c16a8d8505760c4c16d862503ca19d406e816310ee05ac072868b1285058e0b183510d9e14d411c820304c2223a101c17f0a122b0c000416393fe22dc2de8a9902fe2b2c00040dd8cea073c174880314522c5c1ac8d850576058c06e820313fd0376174880314520aec0e78d85162e19d406e816382d6226c4a7835104590376174880314522c5c1ac82db0c4a0aec0e78d850cea0d44367853505aa037428f880f0ea61ec42cc818502c6274c49b8301132208ec269827d19fd058e17488031452058c58b435191b6175c4a74345816e226a11cc23910d90d0e174880314520aec708424f839e3614599416b86b62b5a0b1c359040503160c285e50912171406281630ac2106427180cd02d505c62f58619049d029e36b8349177e0c041dd83b90a0e05c410c80a68677141c1de43298bba030a188c67901850b6e2cc82e90d320d0c401424f802a0502112c62b05d2392452e8224846b21b41a68df6831708d40a04091811202440c5423d8cf222020b2c6db047a0594448423d849e223416d836510ee0d2411e83a085b717742de889106ca21da127c24f10ee0d94351424f8b7e0d2412786b6847b1adc23f823c84e71224204844e849f1424436423d89ea14146a2416582ca21b2103c1c308262c6a0fac6010c220a4a0f9c5e118c507c655d814081d30cdc572837d0dae07d45c686b7064213e407441cd844e0e440cf82db040e0c4204fc50b034500ee3158a2f14d61b042ca862b08fa120c2928529039900460e7858703e207cc04f85a10676004454f8be5049e27ac01384890076251c2f2844f047a09cc150c67513d109ce28285bb09ea34b211ec0270bca1224062855f04e6221a01dc09f06761684008824f13d6079434b803b01ae01a201dc3350835004604f8675039e0cec252809f0b56161c0e38011154626441fd843b07fa264c22280270bc20d42008c1cf0676027c2d38587002227dc01d8e3e841b0c046a7852a80772ba44928259007610ec4fc4011839e0cec04f8697087608f4008834513fe009c2f2807d041a007c4a74011847a073c21d833b013e00444ff802700fa31ca139c51f04e500460e7858708760cec04f85a708ee0a841f18011138d08f60e7858708760cec04f823d06520af4150c47707c6318c3058027054214bc2ac4329911e27fc013848904fe147463288b509ee0ca21bbc48909a6113c06284e30ac108f611e8345839e10ec19d809f0bc2009c15ec2bd116d0cee04f85a70b56073c21d833b06ee328c1a2842f130a274c25380ef0a5e250a1a8c47706a2318a1bbc5a106950d4672c84cc869710bc4e543458cea027a199c67513a5027e0e783b1013d0cae00389c085970d540018a10853727e40018062849727ac001894684930d641b683b9066612da083c0e5173d027e04f89e70b3e27d41278107049222cc4fe8003129a1bac4fd867d1b89092612488b2818b1224062424993fa000c4a6834704961adc4fd4107813e279c2cf89f5049e27f4001894d11660d1c12589fb0dd6041a04fc149049e27f4001894d13f614bc4fd809f049e27f4001894d03e607c40e781e513ea2ef4124852503d20f0c139c0e506a109264fd8003129a05d62de8248813f161c0e781c702ea027c3068ae90535027e0ba89f50b52263c2c3809e82eb270c33e8175049e27f4001894d0b0e27ec13989f50dd6318c67c82cb069509ce4fd8d570b0e073c0ba824f13fa000c4a681f103ca16a45de898f08e20d240f480610d720f0c28a8cb3196a0d6466d84b682eb093c4fe81f303e2073c0f282731386)) (q (ReplayFast.packedGroup 6 0x16632382c304a6018a015c6470586018c37880590122016c01580bb915a0d3469980b3850e1ad2015c6470586018c1d886f10d02170c0e58c6319f2182c353834d0ad602cc015405b8c8e0b0c03180910656016c1d886f10052223c34386851236274c0728525035e12ac46c87b905ce0bf2048c6470586018c02c83b10de200a4342809113d2170c34386a7099602d604b81d511b1024632382c300c61bc43428059076200a404880b501761a9c72a86870b86079a05dc0590c8e0b0c03186f1159602ec62d82c100c502ee2658059012202d43238685076200a427c849b050e1a1c350856b03cd02d632382c300c61bc446881c918c6182c13440598176030402c86470586018c00380910de22b2c44940918c8e0b0c03183b10de200a434085d104220ac434384cb15960d0405a80db012206d202cc6470586018c1d886f10d0a02fc05d805b11b2274c2e882b10d0e0164292891b132216340858d0a818302fc05d805b0c8e0b0c03186f1018223640ac8bae8183125c32382c300c61bc401483b106920304108868702121a1426c40c18c8e0b0c03180bb0692101205fc6470586018c3788029046a223a05dc6470586018c05d80f70016191c1618063092e1c9405788a109960be205dc02908020ec434280bb01ae1a1c08340bb8c8e0b0c07b8062810f1a1c04b405b8d020af44ff40298d021a5c32380870052170c34086f1042e0c340fd83b10d0e1a9c0e584d50d460d9c02d80bf11b2246c5d780bb132102fe01485c30de207ec08840678cfa0caa02dc2b1016a036c3388507021e0e1a014c6810d2e191c0f782c700520c3c2e882ab0006018c378821704220ac403383b109aa038428382b1017e036c02d8493086e091422b406780521bc410884d50562085c2e8830f03de0b1c03383bd021e07741c380de80cf00a4378821109aa0ac410b85d1061e07bc163827b01be0ec2014c6970c8e00a410b806680531a0434b864700521bc4043c11d00c500a606981ef07621a140148681010e27ac4c488d1139602ee2cd81cf0a4a0fcc49b8d2b0f69021e07b86810d2e191c031824b00060af432380630d021a5c001867b13fd00a634b86470052019e1968062805313540f782c70d020c340c286a7079e02ec1c783bf01a600a42478b890ac2158c110833709c6285c28d824508a900a618684d50d4e02ec1c78185010e07bc163802900ce1a1407a4067801a019c0604087810e053c01440bb830a02ec33381510ac107c633f832a83df1a1c489867f04c5027e628809f0099079e0a9898883c7056c10f41c98b861744468415393960c5c44341118cfa001a05fc0bf042503de33f800681c30c3419d40db83920ef205bc00911a9013600d804c8107171c6a0405d991204542b8400b80ba002c1818c91059e044202ec05d010607ba005c05d0106030c05b889b00ba020c061801f016e21b434b80030016036c45a400b861230fc17080c701a20c2402e800b187e07c46c4838d0866145206dc05d010619f406140838d3e036c02e80f701c2020c44040e180ba033445380db01ee0d7c07086d11c1503de07b80db19220b3c54089a719220b3c55c40f781b60354068886c81b7054c00f80f701b6035444d815301ee036c00786e70cfa0aa20a9c05d01ee036c06a88a681ef017406480f7114d04461278d6081ef007c064867d1751037649d86e71321036e07b805d01b603741678b2d054a02da02ec05d02220b0c638411199223762070c69701c1013610288470099025e48d8097111d041e45083dd10d9010e02180d31ad1010e06c80cb0085002e340800a812f274c4618990810702dc436407783c6251a005c2370536041c64881e7058e376407d800b0106061419983bb05c60efc0fe822702a60442005c29b0016041c64882cf045601dc29040838536041c64882371bb200bc1678097010619ec15440839922090435b8d87010613d40fb41ef8cfe030a005c4c709aa134414d810719220b3c34281ef0016201a0f7c2cd1151079e0f381ee84a7134417c41ef820e324411b868712361adc6c3824109ea2fda0f3c67b012d041e11b82c3012e25440f38d72812f08dc14d82c30d2e025c4a8806304960ec414b84b70d0e07bc4808caf117e08cc0ea40978536324416782370d0a025c11984d107620be435386870b0e17243518913139623444f28dd9039e068401787ed018e221c17380e5031e1cb43a680fd04d607e204bc2370d0a0a6c04b8107139623444c482530d0e221c26b891284a713540c282550885041e14d824e801708dc06182c3068a08dc351829b0016094c04bcc9101f606b40d983bf012e2d9c13b820a80170a6c64882cf15721a1c11b829b1922093c02a80c30596002c25b8be105ce041a165c2370536093c061817f17f90b0e34b832c85371a5c18482cb06060a6c4a083030689079e61f86b70ab2079c161429b860631c211bc697046e000c5a186970bb208dc00180b7116d08de2ec8e110d2e0d14638823681c3000c070423786aa2502053c0031135001624b8e3f13ea1a8c24b8e3f13ea1af414d800515ba22c40538bf4828336840a040e9846e03a20e6c1cd02810926124814080ef01dc0a040af846e02ba0bec17d02810d3e11b83ae868708dc27f433f8a5a0502146c28d02810b86170814086730fa40a04315846e) (ReplayFast.packedGroup 6 0x3c459802314de203c3a9860500fe22c402188a107c6151c12e8d0f112616440d0828b03f2012c033404380fe22c40108059116a18142ed801900a22c2402188b7112e18ac043407f80b222d4297802080cf010c44b4051805a229c0108051001e22cc0118a6f10161e9440687cb100629ac44e88270b4a11f432886590bf20a4414080670dae22dc0ed8bcd1776341c09d86c680cf286401040518b7a087a021c02105ea0d246a780428033016445a8021005a229c0a082c900320ed4146401980b222d408a802d114e00840c5809506720b2400c87148097073c0484043805a1c0c4534023805a229c00788b30046003c4598021072e00b445382df05ba2f9c6f140239126034c179886c8043003c459839b001e22cc0258021022a378a010c04b113600b4453800f00ce014444c80d300860a5c011820900410146028800f1166226c033889705ca29bc4018a2906b60b4c01688a701a61a2c11c4051801e22cc44d8067112e0b945378803009600b445388b700d222a464480d3008615c42b6805107c6127c18e889880cf012c44d802d114e003c45980910d1a22dc64480bd01a6010c2b8856d14de21b41e583e30942127c2c38803101e20344508a6b0e221e6c0288899183e0d7445883190d8a147c4498055178e01fc207815708e6156a028cc89052e02840e6404b816a225c00788b3113602f4537880f0e22200c0338091005a229c44e80d30086029c43681910362224c0b08675056e040c07e88b511421b642cb804b00a222c40e983ea816b003c459889b017a29bc407871100ce024401688a701a6010c43681b102c2040c02380a711260bdc15b80e70b8e1a3434980ce814f003c4598067005a229c069886d1136010c0d8818d017a29bc40587a5101e1c4450f8091051208a45348bc7116a04fc45083e30b1215c405a88b080cf029c44d8091005a003c45985f503e622c42c8828f00ce22dc31580bd14de200c4058a6b0f4a307c3298575113102f601688a7001e0a144594067801e22cc048802d0bea07cc45885911136229c05d81d70bba04dc3028bb305460c9412c889911421a2c454868d112e0b941ad832f08b6019a05dc5dd043d02d600788b30b22227441385eb0c0a185c329865b176618ac316862708e6137445b8bcb0bba04a2048c091015b105444b40a780b222d2048c00f116610ec21788b700d222a2043c00f116601a421788a880cf003c45982e514de203c50f88031452209c1ad8a2d05a6289414c813902cd016600782b2805b37fc007c02d114e001c4588681116e019c34b800311360ec4315800f1126165402c88b50d0e1a1444b80cf039e19fc53088ad0fea17240b88a9b16de21b402dc467096d00b600388b10d0222dc03386970006226c1d8862b00b6016445a802d001e224c34288a9019e132c54286870b92225c45681cf1ada0b443ed80f1103a09f4145824915f1019e34b8681116e000c44d805b00b222d403385f5172d019e0168059116a1a5c34088b70006226c34288a9000e22c41d8862b001e224c2ca805b00ce13540c28a850d0e225c0e7867f115a17244508ded024a069c0a24067805a016445a86970d0222dc001889b0d0a0ec40078893000e22c44368687112e041c17381cf09a2063c542874d0b92002c12f88ac80b7016445a86970dce1b4404340598762019c34080071162003c44985950cf622b400585f7051600b444e8827116e0b0c315889b0ca61a143fa88a900b621b402c80290b9202046f6812c810f029c45b40678d46001c458800b0bee003c449828b19a6296a02dc00f11261a1c44b81cf0d2e000c44d800711621654016889d104e13542ec81850d4e07ac0a140598bb200b400788930d0a1a1c35384d1020d00b63408697116e000c181889a801f00b444d8697000622dc05e886d01a6003c71a402d815a003e00388b10b9606e402c8681116e003c02d88b50d0e1a141d888971152033c54d819910d9003e18585cb0bb208cc1d8868706e6131c5a58965001e00b202dcdad0d0206e4003868507622d2406740598d2e0cb444d402985ce01bc00540078c8e1a5c340800700c6000c45b8647000e018c34080290d2e035c1aa40078606001a015c09711b1001e015867d00522b84015867b07621a1c351800700b6100432382c300c61bc4014805903921a9c34284d901ae1004454889711260fcc07282b101be0de431286ac80b31a1402d802902a6001c02d84010052191c16180630de2170c35384d901ae041a003c05b0c8e0b0c03186f10052019c0038685098e0ec434386a70b8601640a981c880cf19fc32382c300c61bc403383b10d0e1a9c25e84970d46016c20080290d0202040438153020e0b9c1b381ed04420d1c25b8dd90ad20742043c05b0802191c16180630de2021c456809111a1021e0ea8893068e03240548dd880cf016c32382c300c61bc401485c30ba20f3c33f88d10d0a054c27988ac80b7191c1618063100e00ac17c84cb00cd016633d802b8056016432382c300c61bc401480b504221a9c1e7805b11b21a14043405b8c8e0b0c03186f1016a016c2b2802b00b207640f840b58056191c1618063098e0cac33f805a812305fc1a3845080b700ac02c86470586018c37880290d020ec402d85c30d0e1a1435384c7039602d202dc6470586018c37880bb13d1)))) (q (q (q (ReplayFast.packedGroup 6 0x3c03c8d3f06b2048a018c33d0ab213d428487f3046220a40e18030802f003c00b8b2c806b004449389c5067a01343058e77074e023c01a800f067e102c1a140118326000c01f8327001e0e5c18983250d2e030c4e28011119603ec71d86bd02fa095c205857301060a4a01fc0030d2e0e5c18980c3138a1af401f8573016a004446586d91c7500fe0c989c500061a5c1898011119638ec00180c315de0d7401f8823143e3114007828f02f900fe00182f1009a0e5c0618aef06ba307c14f8415051e024c1d1877914520e14217805080230bc44e2892706ba1af40618011009230ec01f4049938a249c35e8697072e030c193800f0092191c2b9817d18d101264938327064a1af400882f1138a0d74061895b109238fc577815b02c21a64401880f101a29ac50f87cb18461b0c534862504fa0a0c024854b08e619b472083d70b8a18c45da8982809313ac35c403f85e23114633829515dd00ce1cb800f0066033403b403381ae26f2008c03f002200cc0118e42806707940088007091a0ec2012cd9513d100460088025000e01ec1d84025807e00440118587001e305c0ca4011807e00cc2c380ab015e253405c89190022027400a804b03ca246444682e7177a02ec0728401005a00941f883f707fa1e440ef874300921dac39a87a701fe03f4391804f027a14940b440499b0a02f416b402581ca0b9c4b984ad04861ee402780490eda375c01240bb840e02fc13c8275010e391c05d40bf8c82178c0dd40bd96fe12da04ec03f015e008c4e18033013a253205dc19f102102e60558414815f0ec4055c023007e00cc2ca818101560cac0038004815b05b400740ab807e16544fa80330302008c4e1809d8a5e380a03dc1e50b3606fc4c6403f8046169c2cc8033007e252c03d8415085e0bba03dc04d032d00fe2cc807b005a00fc04e85a71c7e14bc639409d8cfa10bc4dc8027121a04bc007403f80f6169c71f85ab007e14bc507403f8b4e38fc2f2807b0a5e16642c3851d04e6122413f842f013a19d44478c65007e0e242af403f85e6274c2cc802d0a3e139c20a891b0022039439187b90eda361416b893506b200fa04fc4f7001d02762f2848904fe14742698377043a031203dc5a70b4216ac34b803303ca26244a3809d00f619e420d407b80f6279204ec5a10b3210540168913004e0d2a03ec4fd001d00ce016809f005a02ac03e838b0006169c48b85ab120e16641cb891b08ee0f8c019407d8156027401680ad0006009c0578599072e01f401940b5802a0d92057c5ab154601344c840ad871600b2055c09d005a000c2d385a113ca244c013804d0541027601680030b3202ac04e842f0022000c2d385a10b3216ac4c289cb01de273c25382bb034a274a055c02d013f000c2cc8414813b00b40018599085e243a019c335006501ee03d800e811303646bc40598046030a028c9b901ca2432026c04d0bc20162026c04d005a01440fa85e1014e1aca028c5e100a2180450c4051800e01446aa82b50ead014602885e101120b02028c647013901362f0804d172e02ac27a8088809b01340d180ab00a20226354825080a3013427a81a2809b014402685e1000e355429984f50c0602244e140518cee1844305804d01561784696853309ea180c04489bc809b02ac0038647009a14cc0288d55013b19dc5d34051809a15340d1404d8bc201442a8804d0992030c044c5e118c6001c2fd404d8bc201442a88c63000e0e943458051090e02ac02685e10aa2155c003809d01762d7c32e86cf029618545db808880a3178405586a9016a01442f086cf0c7e02ba044c33d01960482028c5e101560144044809f015a02bc2af409f80a2178405586a9013e007c0b28183016b157c0948250813f014405585e1013e13240c182ad0abd027e05585e1016a027c06140b580a202242f080ab0c22013409480af82de003a028c0ab0bc2014406186150a0202ec26481e30abe18440a38189024e02bc5af804c80a302ac354805109ea0942028c5e1016a007c0b280510abd02d62f080ab015a157c5b58ce112da13a4093800e815b13d4282896c815718040d180a78a12003a04ac289045a252a049c901121a02ac48b40918006253203fc07f11b1006600c830900d1006600c82c3117d01fe01184228033008c465806700fe024400c8087015100660488019001502460338dd8811f035400740878192003a03fcd4f184901a634b82fb060612c445f808f0059019e1ab804b117e007c56640598172003a028c179001d012e1a3800e8087140c0074021851617dc010402f86a6003a016cb430cf2086a011c0d7001d00862d48b6c802b0334007c00f116600541cd4019805e05aa00ac021072e016445a8be7002a226402c88b5005a229c02180930032159400788b3004629bc40587a5100629ac5318021113a209c11586b70d721b5c2f5861718b622dc5d9837106de137402585910c5615041ba404b805a229c0218059116a024c01086b70dae22dc04380ac802b016445a802d114e010c04980190aca003c459802314de202c3d28021066e03a411586b9116e17ac62d80151126078444b8069115211ac4508ae7085d005601688a70086016445a809300420cdc35c856518b617ac00c80e9116e003c459802314de202c3d285a7002a18ac04840438032016445a802d114e) (ReplayFast.packedGroup 6 0xb9c030801f096e32d45de401f8122007c01380fb00fa03241a780aa804f263c0488119111a009c4fa805309d610bc4e88d4d0e1626aa030c05d0122046c07a88d71232046444682e7021210bc4e88cc7196612dc1ac8a330192031407d80608243088c4a6411b8046017471440e981d2303202ec023012a017401180db01060c42071c04b01e1007e08a8121003d017633c80e2803f0d2435c805d08b2007a071c023085e0a7206dc0231bcd00d61a480348143020c08d400981c6002201ac0db0141009601a802481db03b4012406980d2009202ec05d004904960b88024824708ec0124121857e009208ac11500490476644802482370504012411983d2009208bc24f0049044e1068024822311fc012410f8a5e0092085c2b7004904262098024820f08540124105822e0092030c0610049040e0ca8024815302a401240ff949e009207ecd4f004903ee6ab802481f3075401240f799da009207aca53004903ce645802481e32cf401240ef83860092074c1b10049039e30b802481c7171c01240e18372009206fc3e3004903762e4802481b715940124089811222ea053c2f305d221ca001c003014d030e06e898e81130f44044890c804b34f40118e3b004a00fe01f80c2815b012c05982ff0159034e06980c30dd62712033c3310692019c00089348147028c375805881b310a4231404f809e270a03fc2ff00fd035e03d808313f5009633f802481ab008c71f40cb93f6001c4fb40ad952e303204dc04b05fe026c15784fb011a02b41dd409b80960ee41df80d7011901ce043809a80cb035435b40478cf2011a007c15f02c6003c03983ff00c902fe05a8033011a02d41dd80bf005a153c35b40bf87760ee40b98218810302041818918817b002c08940b38032235a057c165111d02ae01786b6814f00e44a640a197de02ca012c025004638ea049c0930abd018e0168079029900ce0c38aea804b008c0128033128e1b9c1a480070606002c6ec80871ac2018c050807d0196036c06c8d2d07760efc6af831504da1a8c34380bc814300cc4ac8946813f0d2405386b680c706dc0d587ec803f12846cd400d803e0032021c0630cf2117405085ff013e010c42940a1809a385c031c0630086001c4e180150141018e2f2804300c5028600386470022007c4a6408d815e02ac046409b811e0f1a04ac679009101c60388d5910e501c617482eb10dd018e061845d009a001c04f80630bfe19e408240638eae19d46324027802e0d2401386eb00fa1ada013c071004e1bac67b8063040901c63758cf700c6006a013c6eb004e33dc0318846804f001c1e3881105b210bc0268c1d004e10545fb40638c22033c06586ba80bf107c20c805f0929015e05081c50636032419140478046012201ccd7f0762026c01c88bf1aa6023c6d7403986be002c031800703ca02542ca80470d0a250c34389010072073c072823f03f203841534047817e1a1c023806306be24040cc81bc808f01c47088047117e015c06f8232808f018c2ca800b000e0254351862b00e213441af8687120200e40e7867f128e172442581550e9a1fd40fc81ff0342011c2b68655084101c65d18071017e03866c78be70d6e361c23f807d12d902fe5ce8d8e80e32e8c0388307000e07540dc82c501be2f9c05f40df8b7e363a038c8bf0d0e24ec1af800b000e025403189010072073c0ce818f0e99003e038800e80e701cc00740db8256003a06cc131001d035e0bd800e81ab143c00740cf869a003a066c50d001d032e288800e8193046c00740c58232003a060c6bd0bd902fe35e8542817b1af41ca40bb8d7a0fe2016c6cf005902e629c802c816b175c01640af870600b2055c381005902761be802c81271b34016408b8dbe00b2041c6d7005901ee36e802c80f31a2c016406f85ce01ba022c2e7008901de004827080eb002c23a406986622cf202bc30700d101461988dd8807f00346e44039807200fa027c32b009300344a0403f920203cc175894c806b18142f44031931e001c4c64011911a001c445400d8022270c0718035011601244868011138600c402889270002232c01f8305110205840dc80c305ca1594006802d0da638fc2c88699033620340bb87cb09d62cdc00789830b9a013a01fc03f041d014600882b90186003401680111386012448682e500621b4c71f85911876022c02b8051001d015e00889c3001a00b406186d31c7e0cf4024890d05ca022c147800f0816015c4298d3f00f2197a02bc33d00ae304a028c07501f2070412b840b04c220a2027c25704ce091c4294049801a0106346802c807f004409a40358022270c006802d0652038a018c00d002f10ec0164011801a00b434b81a8801b0e2c00189c5007e013471f801711960044493833d00620c141b2815d137a06e471282f7121a00343bc8a2914d601ac50a8530801b27140088927067a05744de8397002e232c01f800d1826014c30b8293060a0d94026803505aa003c0088927138a000c03c8d3f06b2311201fc0030d2e38ec4e280030d2e0e5c35e80c30ae6005c36c88ca806327140088927067a005c01888ca806b00442b3403186b20d8c020890c801b06e406185590a0a1aac0188d0f0ada00346bb401780061a5c71d89c50006004449386970d7a0e5c061833d006a38fc2b980170062014c609861710a6)) (q (ReplayFast.packedGroup 5 0x27d201bc00701aa00be33c80a2800f005433a8081002e19d400380370b2a18ac017803b034204742fb828b0ca61fd43ff8a2f0ea6051402283f3111a1a14441403b800e00dc33a803b002e00bc0e785950c5617dc14585850ca60db43ff84b70ea62c2c02882df033a223201dc017017a01d402d402f802e00144a98841005e21ea01bc675004619f40274007800e19d4014c005015a02cc2ec80f8800f005400b80290062166c003862b006e008433e87f50cea28bc0408133028a00f406d806c806f191c354800b0182004633e8058800f005c025802900620e5c04281cf0cea00441738cbd006e00ec0038685139d00ee07e8c0c806f0c0c0a440318d5201fc02580fd004619f45be4029800a00a4483402f80de002c4c74029800a28ec00b8005005e231442089530cea263c0148030805f012c00282ff152e09ba013c0b7009a2362012c2b1016a023424780ed0ce2010c0494019802e18ac0ed847d15ce00dc32c80eb0bf217bc148806b08562f3409d8d068027005c31581bf05b6231400b862b03b611f457386590bf217bc14880d900d5001600b805f0d52004c00380dd0dce1a141a48a19172e2d8435181111b0e132c268857b007e006400285950c5604943fa8a6b199201f460e40138026017c1a480c701a20c0407e8e66803f033c013401380be027c02f8013111a00bc048805f1232006e00b810f13ea0d24056802708ce12dc03a801f01f6014c6a8822f0176009411880728027017c00980830622005c02f8349010604446c38041172e028404a8bef1afa308400d800100c61faa009c023047a005c02f810f0692008c71f85910c56029417a805d01e603f4043808f05e60a2c3bb80131006202c01d8e5c814b017c08780231c7e038c33c80171196089448640638662027418f83210406018a04ac0e10215017e00a809501ba017c2ec84d11a61017e00b8095000e1a5c342884b00be0294351868701020334447819913a5033618186a3009603f404386850016038c00c8017051617dc52d8525011e1fea02fc0dd000e037c265810500be10d421b80cd0201036e037801680bb012c02e8c548193371c00b409587b20252062c0fd0551025601182b8803f012c22080c904b61edc19040178762007c01189c30242005c00f8091809603a462a4027804e1ada00fc0170046025401182f5009603f4043808f0751005e00b80c5003e024404f824d018b007c06d809f008d02ae0738264813f16f404f40a9860203f453c40618fba0804409405d810e02a200fc01f0236017401189c3024200be0178083172e009e0888d50803f046c02e89190122046407a888d11ae) (ReplayFast.packedGroup 4 0x15c154400f801e00bc4fb80351c7d003e041808b13ed002e003800b01060d2433c80650136232a005c67511b201fc02587008013022c00282ff00120ac4083800b16ce0ef2005c08b05620bfc083800b075a0092005c2ff000a02c2003c015001e02040078037000e004c0f2800b013e005c00289fb0d0a00aa005c0170b2a073c31580190076006c005828b17e629843fa401b8036223201dc0170b2a073c4fd888f00160b9c02a828b03fe2dd45f94019802e00141cb8991018621ec4c7834901fe04446c38467060603f421884b7023e10cc07780508027003c07180b2801f005c01b862b0c8e001c00286970b22003c483890310e6246c00981e501320ecc401880d101629ac3cd87cb0f4a049450c85bd0032048a009c007123619e4044400f802e00dc2c88007044a003c05782eb0d32200c53580c900760d242de80ab02ea28640888c2100d203da007c017006e08942c88007000a003c01d80f51056230403886991006202c53587a5002500ee00b82250b222364447806905d61a6449a880314d60322007c0170d2e00dc1128647000a00ec00783b30245003e00b81151922047400282ff0366003a01dcc91000e03c446c4037800e00dc01d834913ee032c33c80d2807702a40878112806f005c0038005006e032c08780770d0a))) (q (q (ReplayFast.packedGroup 3 0x20c1a48b970222361c03e8bf68003000404f8017000a0024003867500f2025a004c007000202d400483490222361c0ba800f1841002600386750002002c00480af11b201e400b859105d6274c1f980e5197a071c00c835900261894086401981ca2e6c50a401385fe038405a802d0a3e02e425784fb0f72082c1de8711148d003e17f80b5035a00cc046400b800a2644462834905fe02fa004c0b70012009a000c0170cea001c002800b03ca029c2cc81cf001e0004033869910161e940098083014228645cb81111b0e0a2c2f5865b08fa248c218809d1701004e00b80050b321a6440787531322223c49a819d0516) (ReplayFast.packedGroup 2 0x3bc08780610039000600a80010102001c351801700120004007802880130024005400f800e0014446898f118601e44e8400b8002001c06b86a3003e27ea004c011002e00c40e781e50002001c002807b011622344c783b313ea0b9c011800905160bb40104009800a04740814001802a001c33a80011236)) (q (ReplayFast.packedGroup 1 0x40234005800200e4023894c800700040118049000219e40014001802a00043438001012219d400082f5022e001402e804b010e315406280fd0342) (ReplayFast.packedGroup 0 0x2a00140008023001a000c351888c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h14 h44 h58 h64 h74 h90 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,Z996,Z1818,Z2781⟩,⟨⟨(R u7 Z316 7),Z3951,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1186,Z2030,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z571 u44 44),Z4035,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u90 Z1432 90),Z2367,Z3319⟩,⟨⟨Z801,Z4104,Z801,Z801⟩,Z1588,(R (R Z2618 u49 49) u59 59),Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z1869,Z2802⟩,⟨⟨(R u7 Z340 7),(R Z3968 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,(R u74 Z2161 74),(R u123 Z3086 123)⟩,⟨⟨(R Z646 u69 69),Z4052,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2383,Z3385⟩,⟨⟨Z864,Z4120,Z864,Z864⟩,Z1627,Z2662,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1098,(R u101 Z1901 101),Z2856⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3985,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u90 (R u74 Z1328 74) 90),Z2257,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4070,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1535,Z2434,Z3469⟩,⟨⟨Z909,Z4136,Z909,Z909⟩,Z1659,Z2683,Z3756⟩⟩,⟨⟨⟨Z187,Z3933,Z187,Z187⟩,(R u7 Z1139 7),(R u101 Z1941 101),Z2898⟩,⟨⟨Z499,Z4002,Z499,Z499⟩,Z1399,(R u37 Z2291 37),Z3300⟩,⟨⟨Z777,Z4088,Z777,Z777⟩,Z1559,Z2486,Z3550⟩,⟨⟨Z966,Z4152,Z966,Z966⟩,Z1750,(R (R Z2722 u49 49) u61 61),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1014,(R Z1840 u44 44),Z2788⟩,⟨⟨(R u71 Z321 71),Z3955,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,Z2054,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u74 Z576 74),Z4039,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u90 Z1436 90),Z2371,Z3329⟩,⟨⟨Z805,Z4108,Z805,Z805⟩,Z1592,Z2648,Z3633⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3898 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1056,(R u37 Z1879 37),Z2808⟩,⟨⟨(R u7 Z344 7),(R Z3972 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1221,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨(R u74 Z684 74),Z4057,(R u74 Z684 74),(R u74 Z684 74)⟩,Z1504,Z2392,Z3395⟩,⟨⟨Z877,Z4124,Z877,Z877⟩,(R Z1631 u64 64),Z2666,Z3689⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z1109,(R u37 Z1907 37),Z2862⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3989,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1346,Z2262,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z742 71),Z4074,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1539 90),(R (R Z2460 u44 44) u64 64),Z3503⟩,⟨⟨Z919,Z4140,Z919,Z919⟩,(R u101 (R u65 Z1698 65) 101),Z2687,Z3761⟩⟩,⟨⟨⟨Z191,Z3937,Z191,Z191⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),Z2906⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,Z1403,(R (R Z2325 u105 105) u125 125),Z3304⟩,⟨⟨(R Z782 u14 14),Z4092,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1564,Z2586,Z3577⟩,⟨⟨Z973,Z4156,Z973,Z973⟩,Z1758,(R (R Z2748 u113 113) u125 125),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,Z1855,Z2793⟩,⟨⟨(R u71 Z330 71),Z3959,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1198,Z2058,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z597,Z4043,Z597,Z597⟩,Z1445,Z2375,Z3339⟩,⟨⟨Z811,Z4112,Z811,Z811⟩,Z1602,Z2652,Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3902,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1067,(R u101 Z1889 101),Z2817⟩,⟨⟨(R u71 Z365 71),(R Z3976 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1226,(R Z2218 u105 105),Z3204⟩,⟨⟨(R u74 Z691 74),Z4061,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u90 Z1527 90),Z2409,Z3434⟩,⟨⟨(R u90 Z899 90),Z4128,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1645,Z2675,Z3716⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z1121,Z1931,(R Z2880 u64 64)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3993,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1363 u25 25) u59 59),Z2266,Z3291⟩,⟨⟨(R u71 Z749 71),Z4078,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u90 Z1544 90),Z2472,Z3512⟩,⟨⟨Z932,Z4144,Z932,Z932⟩,Z1726,Z2691,Z3776⟩⟩,⟨⟨⟨Z287,Z3941,Z287,Z287⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),Z2910⟩,⟨⟨Z541,Z4010,Z541,Z541⟩,Z1413,(R Z2354 u14 14),Z3308⟩,⟨⟨Z790,Z4096,Z790,Z790⟩,Z1569,(R (R Z2592 u113 113) u122 122),Z3591⟩,⟨⟨Z979,Z4160,Z979,Z979⟩,Z1765,Z2764,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,Z1865,Z2797⟩,⟨⟨(R u7 Z335 7),(R Z3964 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1202,(R (R (R Z2139 u10 10) u41 41) u44 44),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z631,Z4047,Z631,Z631⟩,(R Z1471 u61 61),Z2379,Z3372⟩,⟨⟨(R u65 Z840 65),Z4116,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1608,Z2656,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R u101 Z1895 101),Z2830⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1231,Z2253,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4066,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u90 Z1531 90),Z2418,Z3443⟩,⟨⟨(R u90 Z905 90),Z4132,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1654,Z2679,Z3724⟩⟩,⟨⟨⟨Z183,Z3929,Z183,Z183⟩,Z1127,(R u101 Z1936 101),(R Z2884 u64 64)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3997,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R Z1367 u25 25) u59 59),Z2271,Z3295⟩,⟨⟨Z764,Z4084,Z764,Z764⟩,Z1553,Z2482,Z3528⟩,⟨⟨Z945,Z4148,Z945,Z945⟩,Z1730,Z2698,Z3786⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),Z2025,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z551,Z4014,Z551,Z551⟩,(R u90 Z1423 90),Z2361,Z3312⟩,⟨⟨Z797,Z4100,Z797,Z797⟩,Z1581,Z2604,Z3614⟩,⟨⟨Z992,Z4164,Z992,Z992⟩,Z1791,Z2769,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,Z997,Z1824,Z2783⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3952,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,Z2031,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4036,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,(R u90 Z1433 90),Z2368,Z3321⟩,⟨⟨Z802,Z4105,Z802,Z802⟩,Z1589,(R Z2619 u59 59),Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1050,Z1870,Z2804⟩,⟨⟨(R u7 Z341 7),(R Z3969 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1215,(R (R Z2164 u105 105) u122 122),(R u123 Z3087 123)⟩,⟨⟨(R Z647 u69 69),Z4053,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1498 u89 89) u125 125),Z2385,Z3386⟩,⟨⟨Z865,Z4121,Z865,Z865⟩,(R Z1628 u64 64),Z2663,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1099,(R u101 (R Z1904 u69 69) 101),Z2857⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3986,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u90 (R u74 Z1331 74) 90),Z2259,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4071,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1536,Z2435,Z3475⟩,⟨⟨(R u90 Z910 90),Z4137,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2684,Z3758⟩⟩,⟨⟨⟨Z188,Z3934,Z188,Z188⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),Z2899⟩,⟨⟨Z500,Z4003,Z500,Z500⟩,Z1400,(R u101 Z2304 101),Z3301⟩,⟨⟨Z778,Z4089,Z778,Z778⟩,Z1560,Z2487,Z3572⟩,⟨⟨Z969,Z4153,Z969,Z969⟩,Z1752,(R u101 Z2729 101),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,(R Z1842 u44 44),Z2790⟩,⟨⟨(R u71 Z322 71),Z3956,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1195,Z2055,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u74 Z583 74),Z4040,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1438,Z2372,Z3333⟩,⟨⟨Z806,Z4109,Z806,Z806⟩,Z1594,Z2649,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u37 Z1880 37),Z2811⟩,⟨⟨Z360,(R Z3973 u14 14),Z360,Z360⟩,Z1222,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3198⟩,⟨⟨(R u74 Z685 74),Z4058,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1515,Z2394,Z3424⟩,⟨⟨(R u90 Z892 90),Z4125,(R u90 Z892 90),(R u90 Z892 90)⟩,(R Z1632 u64 64),Z2667,Z3690⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z1111,(R u37 Z1909 37),Z2869⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3990,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1347,Z2263,Z3247⟩,⟨⟨(R u71 Z745 71),Z4075,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨⟨Z922,Z4141,Z922,Z922⟩,Z1712,Z2688,Z3762⟩⟩,⟨⟨⟨Z247,Z3938,Z247,Z247⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),Z2907⟩,⟨⟨Z519,Z4007,Z519,Z519⟩,Z1404,Z2329,Z3305⟩,⟨⟨Z785,Z4093,Z785,Z785⟩,Z1565,(R (R Z2588 u113 113) u122 122),Z3578⟩,⟨⟨Z974,Z4157,Z974,Z974⟩,Z1760,Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1859,Z2794⟩,⟨⟨(R u71 Z331 71),(R Z3960 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1199,Z2059,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z599,Z4044,Z599,Z599⟩,Z1447,Z2376,Z3341⟩,⟨⟨(R u1 Z817 1),Z4113,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1604,Z2653,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),(R u101 Z1890 101),Z2821⟩,⟨⟨(R u71 Z366 71),(R Z3977 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,Z2250,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u74 Z696 74),Z4062,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1528,Z2411,Z3436⟩,⟨⟨(R u90 Z901 90),Z4129,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1647,Z2676,Z3719⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,Z1123,(R u101 Z1932 101),(R Z2881 u64 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3994,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1364 u25 25) u59 59),Z2267,Z3292⟩,⟨⟨(R u71 Z751 71),Z4079,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u90 Z1545 90),Z2474,Z3515⟩,⟨⟨Z935,Z4145,Z935,Z935⟩,Z1727,Z2692,Z3782⟩⟩,⟨⟨⟨Z290,Z3943,Z290,Z290⟩,(R u71 Z1169 71),Z2011,Z2911⟩,⟨⟨Z543,Z4011,Z543,Z543⟩,Z1414,Z2356,Z3309⟩,⟨⟨Z794,Z4097,Z794,Z794⟩,Z1571,(R Z2593 u122 122),Z3596⟩,⟨⟨Z980,Z4161,Z980,Z980⟩,Z1773,Z2766,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1866,Z2798⟩,⟨⟨(R u7 Z336 7),(R Z3965 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1205,Z2154,(R u123 Z3083 123)⟩,⟨⟨Z635,Z4048,Z635,Z635⟩,(R (R Z1472 u25 25) u61 61),Z2380,Z3373⟩,⟨⟨(R u65 Z843 65),Z4117,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1609,Z2657,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1087,(R u101 Z1896 101),Z2833⟩,⟨⟨(R u71 Z370 71),Z3982,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1232,Z2254,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z713 7),Z4067,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u90 Z1532 90),Z2420,Z3445⟩,⟨⟨Z906,Z4133,Z906,Z906⟩,Z1655,Z2680,Z3742⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z1128,(R u101 Z1937 101),(R Z2885 u64 64)⟩,⟨⟨(R u74 Z488 74),Z3998,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u123 Z1374 123),Z2273,Z3296⟩,⟨⟨Z768,Z4085,Z768,Z768⟩,Z1554,Z2483,Z3530⟩,⟨⟨Z947,Z4149,Z947,Z947⟩,Z1733,Z2700,Z3787⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3948,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),Z2026,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,(R u90 Z1424 90),Z2362,Z3314⟩,⟨⟨Z798,Z4101,Z798,Z798⟩,Z1582,Z2613,Z3615⟩,⟨⟨Z993,Z4165,Z993,Z993⟩,Z1813,Z2771,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,Z1831,Z2784⟩,⟨⟨(R u71 Z319 71),Z3953,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1189,Z2034,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u74 Z573 74),Z4037,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u90 Z1434 90),Z2369,Z3322⟩,⟨⟨Z803,Z4106,Z803,Z803⟩,Z1590,(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u7 Z342 7),(R Z3970 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1217,Z2170,Z3097⟩,⟨⟨(R u74 Z679 74),Z4055,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1500,Z2388,Z3388⟩,⟨⟨Z871,Z4122,Z871,Z871⟩,(R Z1629 u64 64),Z2664,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1100,Z1905,Z2858⟩,⟨⟨(R u65 Z424 65),Z3987,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2260,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4072,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u90 Z1537 90),(R (R Z2456 u44 44) u64 64),Z3479⟩,⟨⟨Z913,Z4138,Z913,Z913⟩,(R u37 (R u1 Z1672 1) 37),Z2685,Z3759⟩⟩,⟨⟨⟨Z189,Z3935,Z189,Z189⟩,(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),Z2900⟩,⟨⟨Z503,Z4004,Z503,Z503⟩,Z1401,(R u101 Z2311 101),Z3302⟩,⟨⟨(R Z779 u14 14),Z4090,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1562,Z2541,Z3574⟩,⟨⟨Z970,Z4154,Z970,Z970⟩,Z1754,(R u101 Z2736 101),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,(R Z1843 u44 44),Z2791⟩,⟨⟨(R u71 Z327 71),Z3957,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1196,Z2056,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z589,Z4041,Z589,Z589⟩,Z1439,Z2373,Z3334⟩,⟨⟨Z807,Z4110,Z807,Z807⟩,Z1595,Z2650,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1060,(R u37 Z1885 37),Z2813⟩,⟨⟨(R u71 Z361 71),(R Z3974 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1223,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3199⟩,⟨⟨(R u74 Z689 74),Z4059,(R u74 Z689 74),(R u74 Z689 74)⟩,(R (R Z1523 u14 14) u26 26),Z2401,Z3432⟩,⟨⟨(R u90 Z895 90),Z4126,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1635,Z2670,Z3691⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,Z1113,(R u37 Z1910 37),Z2871⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3991,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1349,Z2264,Z3257⟩,⟨⟨(R u71 Z746 71),Z4076,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1542,Z2462,Z3508⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1723,Z2689,Z3763⟩⟩,⟨⟨⟨Z260,(R Z3939 u14 14),Z260,Z260⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),Z2908⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,Z1411,Z2330,Z3306⟩,⟨⟨Z787,Z4094,Z787,Z787⟩,Z1566,(R (R Z2589 u113 113) u122 122),Z3579⟩,⟨⟨Z976,Z4158,Z976,Z976⟩,Z1761,Z2755,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1862,Z2795⟩,⟨⟨(R u71 Z332 71),(R Z3961 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1200,Z2061,(R u123 Z3050 123)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4045,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1469 u25 25) u61 61),Z2377,Z3351⟩,⟨⟨(R u1 Z823 1),Z4114,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1605,Z2654,Z3653⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,(R Z1073 u69 69),(R u101 Z1891 101),Z2824⟩,⟨⟨(R u71 Z367 71),(R Z3978 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,Z2251,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z702,Z4063,Z702,Z702⟩,Z1529,Z2414,Z3437⟩,⟨⟨Z903,Z4130,Z903,Z903⟩,Z1650,Z2677,Z3721⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z1124,(R u101 Z1933 101),Z2882⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3995,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R Z1365 u25 25) u59 59),Z2268,Z3293⟩,⟨⟨Z754,Z4080,Z754,Z754⟩,Z1546,Z2476,Z3519⟩,⟨⟨Z938,Z4146,Z938,Z938⟩,Z1728,Z2693,Z3783⟩⟩,⟨⟨⟨Z293,Z3944,Z293,Z293⟩,(R u71 Z1171 71),Z2022,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z545,Z4012,Z545,Z545⟩,(R u90 Z1421 90),Z2358,Z3310⟩,⟨⟨Z795,Z4098,Z795,Z795⟩,Z1572,Z2594,Z3599⟩,⟨⟨Z982,Z4162,Z982,Z982⟩,Z1787,Z2767,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,Z1867,Z2799⟩,⟨⟨(R u7 Z338 7),(R Z3966 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1206,(R u74 Z2156 74),(R u123 Z3084 123)⟩,⟨⟨Z641,Z4049,Z641,Z641⟩,(R (R Z1473 u25 25) u61 61),Z2381,Z3382⟩,⟨⟨(R u65 Z849 65),Z4118,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1611,Z2659,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1090,(R u101 Z1898 101),Z2839⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,Z1233,Z2255,Z3211⟩,⟨⟨(R u7 Z714 7),Z4068,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u90 Z1533 90),Z2430,Z3446⟩,⟨⟨(R u90 Z907 90),Z4134,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1657,Z2681,Z3752⟩⟩,⟨⟨⟨Z185,Z3931,Z185,Z185⟩,Z1129,(R u101 Z1939 101),Z2888⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,(R Z1388 u89 89),Z2276,Z3297⟩,⟨⟨Z775,Z4086,Z775,Z775⟩,Z1557,Z2484,Z3534⟩,⟨⟨Z950,Z4150,Z950,Z950⟩,Z1735,(R u37 Z2703 37),Z3789⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3949,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2028,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4016,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1425,Z2365,Z3315⟩,⟨⟨Z799,Z4102,Z799,Z799⟩,Z1583,(R (R Z2615 u49 49) u59 59),Z3616⟩,⟨⟨Z994,Z4166,Z994,Z994⟩,Z1814,Z2772,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1005,(R Z1839 u44 44),Z2786⟩,⟨⟨(R u71 Z320 71),Z3954,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,Z2051,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u74 Z574 74),Z4038,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u90 Z1435 90),Z2370,Z3328⟩,⟨⟨Z804,Z4107,Z804,Z804⟩,Z1591,Z2647,Z3632⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z3897 u14 14),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1054,(R u37 Z1875 37),Z2807⟩,⟨⟨(R u7 Z343 7),(R Z3971 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1219,Z2188,(R Z3104 u122 122)⟩,⟨⟨Z681,Z4056,Z681,Z681⟩,Z1502,Z2389,Z3390⟩,⟨⟨Z876,Z4123,Z876,Z876⟩,(R Z1630 u64 64),Z2665,Z3675⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z1102,(R u37 Z1906 37),Z2859⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3988,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1341,Z2261,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4073,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u90 Z1538 90),(R (R Z2458 u44 44) u64 64),Z3500⟩,⟨⟨Z917,Z4139,Z917,Z917⟩,(R u101 (R u65 Z1692 65) 101),Z2686,Z3760⟩⟩,⟨⟨⟨Z190,Z3936,Z190,Z190⟩,(R u7 Z1148 7),(R u37 (R u7 Z1973 7) 37),Z2904⟩,⟨⟨Z509,Z4005,Z509,Z509⟩,Z1402,(R u101 Z2317 101),Z3303⟩,⟨⟨(R Z780 u14 14),Z4091,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1563,(R Z2564 u49 49),Z3575⟩,⟨⟨Z971,Z4155,Z971,Z971⟩,Z1755,(R u101 Z2742 101),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R Z1844 u44 44),Z2792⟩,⟨⟨(R u71 Z328 71),Z3958,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1197,Z2057,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z590,Z4042,Z590,Z590⟩,Z1440,Z2374,Z3335⟩,⟨⟨Z810,Z4111,Z810,Z810⟩,Z1601,Z2651,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3901,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1064,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R u71 Z363 71),(R Z3975 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z3200⟩,⟨⟨(R u74 Z690 74),Z4060,(R u74 Z690 74),(R u74 Z690 74)⟩,(R (R Z1525 u14 14) u26 26),Z2404,Z3433⟩,⟨⟨Z897,Z4127,Z897,Z897⟩,Z1639,Z2674,Z3708⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z1117,(R u37 Z1913 37),Z2875⟩,⟨⟨(R u74 Z479 74),Z3992,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1358,Z2265,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z748 71),Z4077,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1543 90),Z2465,Z3510⟩,⟨⟨Z926,Z4143,Z926,Z926⟩,Z1724,Z2690,Z3764⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3940,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),Z2909⟩,⟨⟨Z540,Z4009,Z540,Z540⟩,Z1412,Z2340,Z3307⟩,⟨⟨Z788,Z4095,Z788,Z788⟩,Z1568,(R (R Z2591 u113 113) u122 122),Z3589⟩,⟨⟨Z977,Z4159,Z977,Z977⟩,Z1763,Z2757,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z1863,Z2796⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3963 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1201,Z2117,Z3052⟩,⟨⟨Z628,Z4046,Z628,Z628⟩,(R (R Z1470 u25 25) u61 61),Z2378,Z3353⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4115,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1606,Z2655,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u101 Z1892 101),Z2829⟩,⟨⟨(R u71 Z368 71),(R Z3979 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1229,Z2252,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z705,Z4064,Z705,Z705⟩,Z1530,Z2415,Z3439⟩,⟨⟨(R u90 Z904 90),Z4131,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1651,Z2678,Z3722⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,Z1126,(R u101 Z1934 101),(R Z2883 u64 64)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3996,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1366 u59 59),Z2269,Z3294⟩,⟨⟨Z758,Z4083,Z758,Z758⟩,Z1550,Z2479,Z3524⟩,⟨⟨Z940,Z4147,Z940,Z940⟩,Z1729,Z2696,Z3784⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3945,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),Z2023,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,(R u90 Z1422 90),Z2359,Z3311⟩,⟨⟨Z796,Z4099,Z796,Z796⟩,Z1580,Z2601,Z3613⟩,⟨⟨Z991,Z4163,Z991,Z991⟩,Z1788,Z2768,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),Z1868,Z2800⟩,⟨⟨(R u7 Z339 7),(R Z3967 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1210,(R u74 Z2158 74),(R u123 Z3085 123)⟩,⟨⟨Z644,Z4050,Z644,Z644⟩,(R (R Z1495 u89 89) u125 125),Z2382,Z3384⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4119,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1623,Z2660,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1091,(R u101 Z1899 101),Z2841⟩,⟨⟨(R u1 Z398 1),Z3984,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 Z1325 90),Z2256,Z3231⟩,⟨⟨(R u7 Z722 7),Z4069,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1534,Z2432,Z3449⟩,⟨⟨(R u90 Z908 90),Z4135,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1658,Z2682,Z3754⟩⟩,⟨⟨⟨Z186,Z3932,Z186,Z186⟩,(R u7 Z1135 7),(R u101 Z1940 101),Z2896⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,Z1394,(R u37 Z2278 37),Z3299⟩,⟨⟨Z776,Z4087,Z776,Z776⟩,Z1558,Z2485,Z3545⟩,⟨⟨Z964,Z4151,Z964,Z964⟩,Z1749,(R u37 Z2716 37),Z3791⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3950,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1184,Z2029,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4034,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,(R u90 Z1431 90),Z2366,Z3318⟩,⟨⟨Z800,Z4103,Z800,Z800⟩,Z1585,(R (R Z2616 u49 49) u59 59),Z3617⟩,⟨⟨Z995,Z4167,Z995,Z995⟩,Z1817,Z2780,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
