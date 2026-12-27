import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2477102 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 1013431976714698912) (lf 17046929436)) (node (lf 11879587985) (lf 33539064438813) (lf 1957999) (lf 117660227125306)) (node (lf 1286173) (lf 56630687899719) (lf 3260687) (lf 17047535718)) (node (lf 1368103) (lf 103367511405016791359471638) (lf 3285391) (lf 1368103))) (node (node (lf 10000343173) (lf 846777897163456660) (lf 108203214782563847118569510) (lf 17047027752)) (node (lf 46732801122309) (lf 1564735) (lf 1007699) (lf 2080960)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 3440941) (lf 14966579355)) (node (lf 89464347826474012186542088) (lf 5973286937) (lf 12483354682) (lf 89464347826474012186542088))) (node (node (lf 1122313) (lf 31339772813353) (lf 7047274537) (lf 102266661453876)) (node (lf 100615582834835) (lf 140200551833775) (lf 7986798647) (lf 15034024008)) (node (lf 106113677893777) (lf 663631) (lf 3547567) (lf 106113677893777)) (node (lf 58827831877675) (lf 51133398294557) (lf 2080903) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 106115288703145) (lf 128108407095464) (lf 13087719478)) (node (lf 6789122479188201341064) (lf 680003) (lf 3195139) (lf 126458065109076)) (node (lf 55528088969221) (lf 5704933395) (lf 3408215) (lf 55528088969221)) (node (lf 4228243495) (lf 123710025195735) (lf 16912678936) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 3691421747) (lf 7181475939) (lf 102265856147496)) (node (lf 10134659219) (lf 106115557187741) (lf 140203773452463) (lf 17047175226)) (node (lf 6936696433977169445004) (lf 8486466157489704943750) (lf 3408153) (lf 6936696433977169445004)) (node (lf 88859811084653856798556166) (lf 118761685827734) (lf 3449251) (lf 88859811084653856798556166))) (node (node (lf 11074117765) (lf 93696104730989123407855638) (lf 130857454854310) (lf 12886310956)) (node (lf 86321931657349) (lf 106115691405487) (lf 679987) (lf 14228676692)) (node (lf 18144022470681) (lf 1925339) (lf 3424565) (lf 18144022470681)) (node (lf 92919941079177) (lf 119311441666201) (lf 1105999) (lf 92919941079177))) (node (node (lf 92918464454789) (lf 3825655849) (lf 7047258185) (lf 109963242962996)) (node (lf 118209782161559) (lf 106115691421873) (lf 8255135803) (lf 17047289928)) (node (lf 123705863905425) (lf 1712335) (lf 3490121) (lf 123705863905425)) (node (lf 1053937981860438178) (lf 123709890977949) (lf 98966247473176) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 833265998702641304) (lf 16040943787) (lf 116560447045686)) (node (lf 7969822190145161576584) (lf 1613893) (lf 3350935) (lf 125358687682646)) (node (lf 99517145063587) (lf 48933972254741) (lf 3318163) (lf 99517145063587)) (node (lf 11745452199) (lf 140202833862815) (lf 98966515908636) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 31339638464533) (lf 13134568226422340206628) (lf 11274936360)) (node (lf 46731190509587) (lf 106115557138589) (lf 909393) (lf 1572943)) (node (lf 8117414157133615890572) (lf 128107132035271) (lf 3178785) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 48934106603593) (lf 3383707) (lf 127005875314855))) (node (node (lf 13221798021) (lf 105015642742935) (lf 7047274597) (lf 116559775957036)) (node (lf 117110136316053) (lf 106115691372703) (lf 1876181) (lf 15302418532)) (node (lf 106113677910173) (lf 14027432133) (lf 3359031) (lf 106113677910173)) (node (lf 128104984289445) (lf 123709622395033) (lf 14362402902) (lf 128104984289445))) (node (node (lf 110511187435657) (lf 3825639449) (lf 860201) (lf 117659824472116)) (node (lf 1253401) (lf 106115557171377) (lf 139104060407996) (lf 15301640271)) (node (lf 11208532131) (lf 1712209) (lf 3342667) (lf 11208532131)) (node (lf 90673421238059478307602444) (lf 123709890928797) (lf 13087473688) (lf 90673421238059478307602444))) (node (node (lf 1187857) (lf 94905178124558541550600218) (lf 7315693613) (lf 126456051843126)) (node (lf 32437539397651) (lf 97926681079912863791333380) (lf 3547567) (lf 15302656100)) (node (lf 125905692598437) (lf 12544200348022960848916) (lf 3424613) (lf 125905692598437)) (node (lf 16040452263) (lf 123710025212121) (lf 109961632350236) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 11363464594523139899412) (lf 1892455) (lf 15033761832)) (node (lf 46732801155093) (lf 139101174472861) (lf 974947) (lf 1835200)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 3375401) (lf 10805829783)) (node (lf 8486322024707295297670) (lf 5973401625) (lf 11543830572) (lf 8486322024707295297670))) (node (node (lf 1122439) (lf 101167352037526) (lf 860263) (lf 126455380754476)) (node (lf 30238650343447) (lf 105015911309487) (lf 974951) (lf 2080963)) (node (lf 123708011454623) (lf 15906480325) (lf 3522871) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 14832853147) (lf 15436144742) (lf 8560118009301034123400))) (node (node (lf 7379454313395251101828) (lf 101717107974297) (lf 128108608430249) (lf 16912908340)) (node (lf 119307280507029) (lf 869299194305052832) (lf 17114579134) (lf 2080975)) (node (lf 55528357404707) (lf 123709085524113) (lf 3473749) (lf 55528357404707)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 117657945423896) (lf 8707709976289488437388))) (node (node (lf 11879456909) (lf 104466155389082) (lf 139104127639725) (lf 13087752250)) (node (lf 120409073885339) (lf 125907571875973) (lf 3195149) (lf 126459138850916)) (node (lf 125905692565637) (lf 990910679573102740) (lf 3359079) (lf 125905692565637)) (node (lf 97318524526761) (lf 123709890961617) (lf 15033663516) (lf 97318524526761))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 1013431976446263456) (lf 94569274638376)) (node (lf 14027071633) (lf 33538661785629) (lf 140203773485287) (lf 15033909306)) (node (lf 51129237020685) (lf 127008023060679) (lf 3293455) (lf 2081020)) (node (lf 30239321546787) (lf 122060287959238) (lf 3457393) (lf 30239321546787))) (node (node (lf 11074084997) (lf 1499191) (lf 131407277777063) (lf 98967589650476)) (node (lf 86321931657363) (lf 34638576148527) (lf 1007667) (lf 13423370312)) (node (lf 12819095703) (lf 1794253) (lf 3522861) (lf 12819095703)) (node (lf 89464347826477860678582280) (lf 123709622509781) (lf 1572871) (lf 89464347826477860678582280))) (node (node (lf 79790579942186610048679940) (lf 31339772813337) (lf 860261) (lf 12886376500)) (node (lf 118207768879251) (lf 140200551833759) (lf 7986667575) (lf 125357748158536)) (node (lf 123705863938193) (lf 647239) (lf 3178821) (lf 123705863938193)) (node (lf 102816082665643) (lf 51132995575837) (lf 85772107743256) (lf 102816082665643))) (node (node (lf 95118293049477) (lf 106115288703129) (lf 1925227) (lf 109963377180726)) (node (lf 7969714099905612644488) (lf 811075) (lf 3227907) (lf 16913170516)) (node (lf 55528894341157) (lf 5839151123) (lf 3490135) (lf 55528894341157)) (node (lf 11879702695) (lf 140202833862875) (lf 17046896664) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 6778806307) (lf 12886278184)) (node (lf 10403094675) (lf 139101174472891) (lf 1076488969238724782) (lf 1572931)) (node (lf 8117288054694580748428) (lf 99135754527527676485877828) (lf 3490073) (lf 8117288054694580748428)) (node (lf 100616656707747) (lf 999917878962077846) (lf 3187075) (lf 100616656707747))) (node (node (lf 13221601413) (lf 93696104703966975552176150) (lf 127558852591782) (lf 13087637548)) (node (lf 99516339658901) (lf 106115691405471) (lf 2072805) (lf 14362894422)) (node (lf 18143888220177) (lf 1053962173398220994) (lf 3473717) (lf 18143888220177)) (node (lf 128104447402149) (lf 123709622493385) (lf 14227767303) (lf 128104447402149))) (node (node (lf 92919001325701) (lf 3825655833) (lf 7047258153) (lf 12080242740)) (node (lf 118209782145171) (lf 106115691421857) (lf 16980484317) (lf 14227767375)) (node (lf 123708011454617) (lf 1695943) (lf 3162443) (lf 123708011454617)) (node (lf 1053944579064422562) (lf 139103053766813) (lf 100065759117336) (lf 1053944579064422562))) (node (node (lf 1433745) (lf 94902964506261946789871642) (lf 130857723322538) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 3449251) (lf 126458199326806)) (node (lf 125905424130211) (lf 12544200349672429731908) (lf 3514795) (lf 125905424130211)) (node (lf 12819226795) (lf 140202699612375) (lf 100066027552796) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 11363464596172608782372) (lf 13134550210374361710628) (lf 13892911144)) (node (lf 46732801122323) (lf 139101174472885) (lf 909361) (lf 1695936)) (node (lf 2214846487) (lf 128107132035269) (lf 3277089) (lf 2214846487)) (node (lf 127005875298467) (lf 5973401685) (lf 10201653272) (lf 127005875298467))) (node (node (lf 73735) (lf 855785096552431766) (lf 7047274597) (lf 117659287601196)) (node (lf 7822230218758660702340) (lf 140200686117047) (lf 1876149) (lf 15436636262)) (node (lf 123705863954589) (lf 14832771277) (lf 3408183) (lf 123705863954589)) (node (lf 6789194545579406164104) (lf 1794139) (lf 1835143) (lf 6789194545579406164104))) (node (node (lf 110512261177481) (lf 3825541145) (lf 7047028777) (lf 15033860148)) (node (lf 84628054252200188107210772) (lf 7121298999747529801888) (lf 140203773386943) (lf 2064463)) (node (lf 11476967587) (lf 123709085556937) (lf 3375445) (lf 11476967587)) (node (lf 6936768500368374268044) (lf 139103322218701) (lf 109961363914776) (lf 6936768500368374268044))) (node (node (lf 1140957193) (lf 105016045559979) (lf 7315497005) (lf 16912924726)) (node (lf 50031738724379) (lf 125907840344261) (lf 3178761) (lf 15436873830)) (node (lf 99517145063557) (lf 12544200349672429617172) (lf 3457381) (lf 99517145063557)) (node (lf 16040583343) (lf 123710025212113) (lf 13892812828) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 11363464596172608667668) (lf 108203214782563847118798918) (lf 125355600674856)) (node (lf 29139004465157) (lf 139100905906333) (lf 974931) (lf 15302393956)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 3408169) (lf 12819112095)) (node (lf 1384489) (lf 5973385289) (lf 12080021511) (lf 1384489))) (node (node (lf 1237127) (lf 855785096552431766) (lf 7047274569) (lf 16912842796)) (node (lf 47832447000599) (lf 140200551866551) (lf 974935) (lf 13422420040)) (node (lf 88521223381137) (lf 13758931085) (lf 3359035) (lf 88521223381137)) (node (lf 8560118009301034107016) (lf 14967070875) (lf 2064391) (lf 8560118009301034107016))) (node (node (lf 1155085) (lf 106115288719529) (lf 128108474212521) (lf 17047126068)) (node (lf 88520954929289) (lf 869299194036617376) (lf 140203706269886) (lf 117661971955796)) (node (lf 29140078370853) (lf 941365585509941392) (lf 3490133) (lf 29140078370853)) (node (lf 3288719399) (lf 8265136760400524181660) (lf 15033630744) (lf 3288719399))) (node (node (lf 14026940557) (lf 1548349) (lf 130307497500845) (lf 109963645616186)) (node (lf 837756402579759250) (lf 8412634141899923931268) (lf 3162383) (lf 16913301604)) (node (lf 8412490009117514285188) (lf 48934106488855) (lf 3408231) (lf 8412490009117514285188)) (node (lf 106114751783085) (lf 1013431976714764496) (lf 125354795368476) (lf 106114751783085))))) (node (node (node (node (lf 1204357) (lf 106114751733905) (lf 1013430876934635680) (lf 98967321215016)) (node (lf 14027202705) (lf 106115557187765) (lf 131407411994799) (lf 125356808634426)) (node (lf 85837127663781805736230924) (lf 7896134315035445444742) (lf 3326223) (lf 85837127663781805736230924)) (node (lf 30239724216359) (lf 999917878962077846) (lf 3482023) (lf 30239724216359))) (node (node (lf 13221568645) (lf 93694038668630720082395158) (lf 131407143297191) (lf 100067101294636)) (node (lf 99516071190675) (lf 34638576148511) (lf 811091) (lf 1597519)) (node (lf 14966579351) (lf 1925325) (lf 3375413) (lf 14966579351)) (node (lf 89464347826477860678565896) (lf 123709622509769) (lf 1572999) (lf 89464347826477860678565896))) (node (node (lf 79791760533807327459983364) (lf 3825655861) (lf 7047258185) (lf 12080144436)) (node (lf 100615985504407) (lf 7084410014100092207262) (lf 64878166081592) (lf 126457259802696)) (node (lf 123708011454621) (lf 778319) (lf 3195205) (lf 123708011454621)) (node (lf 129205167038635) (lf 123709890978005) (lf 92369177608216) (lf 129205167038635))) (node (node (lf 918828892453707908) (lf 101716973658265) (lf 16040960235) (lf 12214460470)) (node (lf 7969822190145161576596) (lf 1614019) (lf 3252619) (lf 17047388244)) (node (lf 55528357404677) (lf 1744981) (lf 3539287) (lf 55528357404677)) (node (lf 12819243183) (lf 140202833862871) (lf 92369446043676) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 3959873587) (lf 1876069) (lf 13087604776)) (node (lf 10403111059) (lf 139100906021021) (lf 1144045712696787118) (lf 1597632)) (node (lf 8117414157133615939732) (lf 99135754527523827993837576) (lf 3522841) (lf 8117414157133615939732)) (node (lf 127004935774371) (lf 122060220711062) (lf 3219847) (lf 127004935774371))) (node (node (lf 11074183301) (lf 93696104730989123407757334) (lf 130857387475110) (lf 109962706092076)) (node (lf 117108525703317) (lf 140200686117051) (lf 2072789) (lf 1835203)) (node (lf 1297054836638056464) (lf 1679437) (lf 3506485) (lf 1297054836638056464)) (node (lf 97318121824393) (lf 123709622493337) (lf 14228185172) (lf 97318121824393))) (node (node (lf 110511187370117) (lf 31339638497305) (lf 57731139051561) (lf 13893009460)) (node (lf 118209782210711) (lf 106115691389105) (lf 16980353213) (lf 14228774996)) (node (lf 123708011454609) (lf 1827023) (lf 3195211) (lf 123708011454609)) (node (lf 1417261) (lf 123709890928845) (lf 102264782405656) (lf 1417261))) (node (node (lf 1433759) (lf 94905178124558541550665770) (lf 1941613) (lf 15033876534)) (node (lf 1269787) (lf 55531042086981) (lf 3482023) (lf 16913186902)) (node (lf 125905692565667) (lf 12544200349672429731860) (lf 3375461) (lf 125905692565667)) (node (lf 16040452267) (lf 140202699579551) (lf 12886179868) (lf 16040452267)))) (node (node (node (lf 873787397950718084) (lf 11363464596172608782356) (lf 13134568226422339960868) (lf 116559507521576)) (node (lf 29139004497941) (lf 106115557073053) (lf 892977) (lf 14228652116)) (node (lf 4228128799) (lf 114912455598217) (lf 3162407) (lf 4228128799)) (node (lf 127005875364007) (lf 48934106603545) (lf 10470088732) (lf 127005875364007))) (node (node (lf 319495) (lf 104465954168998) (lf 57731273498697) (lf 15033794604)) (node (lf 7822230220957683957892) (lf 140200686117039) (lf 1745077) (lf 2064451)) (node (lf 106113677910169) (lf 14027432077) (lf 3473719) (lf 106113677910169)) (node (lf 8560118009301034123428) (lf 104576584825608357357961242) (lf 15301640199) (lf 8560118009301034123428))) (node (node (lf 110512261243017) (lf 106115288719541) (lf 128108608659657) (lf 125356405981236)) (node (lf 84628054252196339615170568) (lf 869299194305118384) (lf 17114710238) (lf 2064591)) (node (lf 11476983971) (lf 114912724066449) (lf 3391829) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 123709890863261) (lf 10201194520) (lf 8707655931444491223180))) (node (node (lf 2214731785) (lf 104466222637226) (lf 59930162339885) (lf 17047142454)) (node (lf 120407194837147) (lf 112713432342661) (lf 3211529) (lf 2064608)) (node (lf 125906229469349) (lf 121510599237829) (lf 3506533) (lf 125906229469349)) (node (lf 1450033) (lf 123710025212065) (lf 116558702215196) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 103915996881045) (lf 108203214782563847118798886) (lf 126455112319016)) (node (lf 46731190509573) (lf 7084401006900703232156) (lf 974899) (lf 15436611686)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 3457321) (lf 10671579287)) (node (lf 22542605918217) (lf 48933972287513) (lf 12080701492) (lf 22542605918217))) (node (node (lf 1368199) (lf 104465886920854) (lf 7047274537) (lf 17047060524)) (node (lf 47832446984211) (lf 140200551866543) (lf 974903) (lf 116561655005256)) (node (lf 106113677893785) (lf 14832738445) (lf 3440955) (lf 106113677893785)) (node (lf 32438747504683) (lf 122060556427418) (lf 2064519) (lf 32438747504683))) (node (node (lf 42334217805837) (lf 106115288719513) (lf 128108541542600) (lf 102266795671606)) (node (lf 119307817394327) (lf 869298094524989600) (lf 3162371) (lf 15034122324)) (node (lf 55528357437477) (lf 5839167571) (lf 3539285) (lf 55528357437477)) (node (lf 4228259887) (lf 9298154428528259072156) (lf 125354526933016) (lf 4228259887))) (node (node (lf 11879456905) (lf 33539064504365) (lf 139104127393965) (lf 13893058618)) (node (lf 981871590655615122) (lf 8412670172895966150788) (lf 3211535) (lf 17047519332)) (node (lf 8412526037914533249156) (lf 103367511432038939215151174) (lf 3457383) (lf 8412526037914533249156)) (node (lf 106114751783081) (lf 8302034753247350751392) (lf 126454307012636) (lf 106114751783081))))) (node (node (node (node (lf 1335429) (lf 797232803100295312) (lf 6913040483) (lf 100066832859176)) (node (lf 7674638256168252833928) (lf 106115557187757) (lf 140203773485231) (lf 16912957498)) (node (lf 121508719730837) (lf 8486430125394151096454) (lf 3375385) (lf 121508719730837)) (node (lf 56628540153895) (lf 122060287959190) (lf 3252619) (lf 56628540153895))) (node (node (lf 10000375941) (lf 93696104730989123407855654) (lf 130857454854342) (lf 102266124582956)) (node (lf 117108257235091) (lf 106115691405495) (lf 811059) (lf 14227767363)) (node (lf 14966841503) (lf 1925315) (lf 3391797) (lf 14966841503)) (node (lf 97318121824421) (lf 123709622509721) (lf 13422878792) (lf 97318121824421))) (node (node (lf 79791760605864921497911300) (lf 31339772715033) (lf 7047258153) (lf 13087703092)) (node (lf 118208171548823) (lf 106115691421881) (lf 8255266875) (lf 16913072200)) (node (lf 106113677861009) (lf 909391) (lf 3408201) (lf 106113677861009)) (node (lf 837765199746654370) (lf 139103322218715) (lf 94568200896536) (lf 837765199746654370))) (node (node (lf 9961593105864873607174) (lf 106115288604825) (lf 15906726059) (lf 13893025846)) (node (lf 7969822186296669536392) (lf 1630403) (lf 3326211) (lf 15034138710)) (node (lf 95119098552483) (lf 46734814781461) (lf 3473755) (lf 95119098552483)) (node (lf 16040468655) (lf 123710025162911) (lf 94568469331996) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 1482805) (lf 13134568226422340206660) (lf 109962437656616)) (node (lf 1220629) (lf 106115557138605) (lf 7449976881) (lf 13423345736)) (node (lf 8117414157133615939724) (lf 99135754527527676485861384) (lf 3490077) (lf 8117414157133615939724)) (node (lf 100617059377319) (lf 1777753) (lf 3416479) (lf 100617059377319))) (node (node (lf 13221666949) (lf 93696104730988573316399126) (lf 1908841) (lf 11543371820)) (node (lf 117108257235077) (lf 106115691372719) (lf 2072757) (lf 15301640259)) (node (lf 1297054836638023696) (lf 6241755205) (lf 3522869) (lf 1297054836638023696)) (node (lf 97318121808009) (lf 119311307448473) (lf 14362001415) (lf 97318121808009))) (node (node (lf 92919001391241) (lf 3825639465) (lf 860233) (lf 116560312827956)) (node (lf 7896026205551422750854) (lf 106115691389089) (lf 139104127525053) (lf 14362001487)) (node (lf 2617548835) (lf 1958095) (lf 3244363) (lf 2617548835)) (node (lf 90673421238057828838834188) (lf 139103322218709) (lf 12886147096) (lf 90673421238057828838834188))) (node (node (lf 927837191354318982) (lf 94905178124558541550665754) (lf 59930565189677) (lf 125356540198966)) (node (lf 32437673631771) (lf 55531042021381) (lf 3514795) (lf 17047404630)) (node (lf 95119098552453) (lf 12544182333624451366932) (lf 3391845) (lf 95119098552453)) (node (lf 12819226791) (lf 9371950412022486253726) (lf 13087506460) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 11363446580124630417428) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 46731190542357) (lf 139101174472877) (lf 13577299093589848621104) (lf 14362869846)) (node (lf 4228112407) (lf 128107668971721) (lf 3309863) (lf 4228112407)) (node (lf 6715398561535624495238) (lf 5973401673) (lf 11275395112) (lf 6715398561535624495238))) (node (node (lf 581639) (lf 104465954168982) (lf 57731273498665) (lf 125355869110316)) (node (lf 1237015) (lf 140200686117023) (lf 138553767657652) (lf 2064579)) (node (lf 123705863954585) (lf 14832738501) (lf 3506487) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 15301927012) (lf 8560118005452542083208))) (node (node (lf 7379382255801213173892) (lf 101717107974313) (lf 128108608659625) (lf 126455917625396)) (node (lf 101715094462613) (lf 869299194305118368) (lf 17114710206) (lf 2080847)) (node (lf 1351717) (lf 123709085556881) (lf 3424597) (lf 1351717)) (node (lf 8707709976289488486540) (lf 139103322218653) (lf 116558433779736) (lf 8707709976289488486540))) (node (node (lf 3288473609) (lf 104466222637210) (lf 130307900350637) (lf 12886425658)) (node (lf 120407060603027) (lf 125908377215173) (lf 3227913) (lf 2080992)) (node (lf 125905424130181) (lf 121510330671253) (lf 3539301) (lf 125905424130181)) (node (lf 3288703017) (lf 123710025179345) (lf 117658213859356) (lf 3288703017)))) (node (node (node (lf 2483200005) (lf 12685058197) (lf 108203214755541699262988326) (lf 16912810024)) (node (lf 46732801187861) (lf 9298010295745849426076) (lf 1007715) (lf 2064576)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 3522857) (lf 12819095707)) (node (lf 89464347826477860678582308) (lf 5973385241) (lf 12214919222) (lf 89464347826477860678582308))) (node (node (lf 1630343) (lf 1515577) (lf 7047274569) (lf 100067638165556)) (node (lf 47832447049751) (lf 140200551866527) (lf 7986798679) (lf 117661166649416)) (node (lf 123705863938201) (lf 15906480269) (lf 3350935) (lf 123705863938201)) (node (lf 32438613270563) (lf 1810525) (lf 2080775) (lf 32438613270563))) (node (node (lf 9887797112474236461060) (lf 101717107875993) (lf 128108541542568) (lf 12886392886)) (node (lf 119309428007061) (lf 565315) (lf 3187075) (lf 125358553464916)) (node (lf 55528894308389) (lf 6107603027) (lf 3359063) (lf 55528894308389)) (node (lf 3154468903) (lf 1826911) (lf 126454038577176) (lf 3154468903))) (node (node (lf 14026940553) (lf 33539064504349) (lf 1067481769849749676) (lf 116560715481146)) (node (lf 981886983952621714) (lf 1630279) (lf 3244303) (lf 16913317990)) (node (lf 8412526040113556504708) (lf 103367511432038939215151126) (lf 3539303) (lf 8412526040113556504708)) (node (lf 106114751766697) (lf 1013431976714764448) (lf 16912711708) (lf 106114751766697))))))
set_option maxRecDepth 524288 in
private def p2477102 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc161a58304860f0d2c183401380260caa004c00906550046008832a802b1ab400a462b8d6e00522e8c5d10029183633080148bdf1a3400a458d8c8e00522c5c6ab0029161635980148b0717bc00a457d8d6200522b5c6b9002915a630680148acf18ac00a45458d46005229fc6a500290b9e173801485cb0b9400a40018a7e0002033c56900cd13862c684e08a8316342a244f98b1a13e228ac58b0a29147e2a0851e8a47150429145638ad6158a2a4c56b0a91140e2c2858289ff16142be43b58ace0ed2033c50300cd139e27f80668003139c00047c7869a1f1a3afc25f0ebd1dc61c9879a8edb0d3c3b6472180661c8219fc3d9067d1dbe21987708e870b9c3b7472d84b61d0a2a5c0550e59062601a818885e30b7c17840478066011a022c0330089010e019804286b70d3c2a540598072016202bc03900ad0d261a4835a819f00ec067448b869e122a0cbc03d032d066601e81988fd31fa436e42fb85ca0bea246c34f09190fbe1a683ee86130b9c184430585ce0c12183c2e7060d1ede0f687b6900b0d640374803880e1072400c3e507fd1ffe1818426863b0c0c18e45018a02019a270c4e10001164602481b28a77164429d474981021d223fec4a708211fee22984c48ff302dc0c0822a8fef0e4c1cf85d8819b033411b47f5876e13623f9c251049e17123f8c05501d51fbe22484c489f713ec033451187361b0227dc4fb0b1614423f6c48309ad1efe1a68349080516062d087bf0d010e2e181838a8a03160428047eb84121dda3f4c3930dcd1f9e25d84bd0cd51f9612282510b950bf617282fc8fc70a8416c47e182020f723dfc3a50f7d1f7e13382dc8fbb091425e844b09891f6e3b2806f03f60b623ecc2170a3a067a1b3c4a506ce104a3ebc0c3070d1d7e11b8235018a1d7a3eac02d01691f4e091806e8fa30edc1c147cf866e0ccc18c47cd85620abc03747bf87ca100c1ac87be8f97091412786068f93082438e47c787ea0fa416d858f840a163a3e2c2c1058601ba3e1c35908051f0606480e88f7f1d9426c47bd809e021a3ddc35d07011ee601d803f07191ede23481c880a7014c0dc413b80c204ec08844dd8b16137400047b5848a197a2c3c0b7070113de2c384f68e97096c3a547b383fe0b522a8c5790a310c862a883208f63057c22381a48f2b101c21b87750f2a10423d7c20904551d1e13f821483df08e411b81ef0e8d1eb61ae839105d60dbc2b9840e863b015418e47ab82be1ea610482168f27060411c474185d61e4a28ec7410a391e9e05d84c30451143610181fb00dd13c6278850c89fb13f403347a58e1e08623d1c12101fd13b6276851c8f43064411a479f897a143a3cec39f09891e6e25d84c48e571cac0d14799898a126424d84130ae60dba065c0cb04711e5e25e86748a9f153c19047958ade146a3c9c407081d1e4606483888f1f0bac22284148eff02343bf473b85d61cea3c6c0c9046d1e2e25c87008f13113c262478781320dba3c2c4b9073610fe21f84c4867f0a6409e84d1067e04423c1c0db03651da61d887688f03061415182268eff047407f450b8ad6142a3bec27d04161c723bdc0c904711de6181845508551dde2608187044d1dd621b8187033d157e2c8855e8bf7051c102826705b517c62f884430bf612ac2ff477387c20e0a2fbc0c500dd17c62fc87750c0213142f887730bed17c62fc838f0be616541f285ed0bfe135426c81f3056e01bc0a6840307fe0d641e785f08eeb180425d84bd0bee17ac1f285ed0beb0acc26c45f18bea0e6c2f84773897613141c985ff095a17d22a5c08103ce01ba26fc4df0a960c823b8c40708211dbe184845906091db6232848d03e607b413a476b86ba0dfa2c4c1f103ce06e22abc5890aad0ae60a582dc8387070c15c450f8886131215cc2b904e913be277850e857b0af415f806e85570f9426c42a985520aaa09fc13d027e1a623b4c35308091d9e16b8765856a0adc0374763837205440dd4761854e08da3afc18f00dd1d76392836e8eb70b0c11b4759832206da3abc30307111d560c582388ea7082412282168ea3101c21984128e9f0acc26b474d802a0b94173831c85570aac03745738ae616142ac474b831e1d123a4c1e50e8f046c0374745855e08ca3a1c1fd031e06e23a0c4ed0a55163e0fe806e8adf163c2b7417f837606e40a8817e8e7f0ab413b473d85021a1a39dc35d06dd1ce6181842a8a5314a42c485208d531aa400a473786ba0e4c1b745718b1215c233cc6790b42005239ac3b1029603a2132c26304ca182a399c43909891cc6257872f896a1b8a396c45b04ca05d40db472b8e261462298c5310b22141a2a6c067064213f42c6854c8a7313c429c472986a2125a393c3990d7d14be278852e8a4f0354284c5270b1e1422392c55b0a591c8e1c986be8e43019c02384fb0b1613ca38fc4c1083a129c115450580c20762274c06709d2141238ec15b04251c6e0b182128e3304e40a6806e8e2f057c109455b89de156a0a9c1d903ae054c0e547158ada15e62c885788e271644298417b800a003c0bd44e58002019c270858d09f9138e00084e509c51c46208870f8a561c362c285728e17082410a429d85660aec14e45558b1e1552384c0010642138c2c3854e89d713ac29447078b1e149a0a1c143026601ba193c32700291c1622184390df1) (q (ReplayFast.packedGroup 6 0xffa38bc267009e038233ec24b1009184e1208716892309443094247848e19f221dc43b09210c3625f830c876f0ca41db4185806a0612293c4c10a4d2016261880c8feb1304408475d81421d723dfc7bf100904c612d813080c7001c03141ef903a07ba173c45705cd015e12d805689cb090c27247ab88aa1fd23a3c2410f55184e10587468b2308042c84505852a141221ac3930c2506d612981b4869700fc1a54309807e0c22183c03f060d0e0636c8009106d0dbe28e8212861b0e44180835d080e10d417584130ada15d42af85490ab60e04186836f016e010404780e6907701a40278839819e03a241bc6d9002600442b4482f832220ba419c2a7046916460b785909057064439cc4590e71206e238882b0cb104c6098881b0f9920be22b842a836b094430240578e5a063c0fe8057004606d2182c03f0609015e03580570e5920b63e680cd00dd20ae14b86228f67058c238876e8f4b0a5c3d9474184a2092c31f413185aa0b5c0fe81308e2b0634214441f886a107a2a3c71508350f6e19283da888b11c40b187a50edd084622282eb0aae15c433d82110f1d124617584070e8215b42a385790922106a40ec03b007a08e23fec18f058208d239ac65904fa18ea340c17703750f6e19483da8cff0f8c26c402181ca008407444a98ffa0862012c02505f911361ce844d095105f6002800f02f917ce0da807d036d0b9e0bb816b05ce10aa2bec5f30af90d3e140826e869b0d3c1a684d48cfb20ac115467b86de129420742b985721a0a2e6c4bd048a13122d0c1810365036606c823889c71024271458184ce08140fe87cd00de08ee062823a85731a1c33b82b904a217340a582450cba08fc4178101041e19f42d086ab0c4e16041d8867f089219ea2c0c14b0cfa16842c082db0e6a1f3233fc16305060ae412885cd074e0ec41d686810cf619fc175809f100e15742ac852f0e1a207410c4735809e03ac0748231011206cc01684ad0169160633e85a1040a07f43e6806f018a209c0d68232857320bc33b867d0b421a1c4198443098a0ae40fe87190b010ae633b86871066110c262838f105e19f42d0882d0b9a099c0a582b905b609ec15084ad0cfe027c1cd83930cf61a0402a873501d2197405b860c905b19dc3438833088620b426245818d1212b433f839b0726160433d483584ce0a5c0ff82b8905f19dc304844b049e1a0c41984c5105e1734343882d873e20b2419c4bb097a1a0432e84c70d1120be304882f0cf620cc33f84ad0d0d20ce0af824f0896027c3ccc2eb07361e62417c6830d0e19dc0a5882f0d1120c624482b509ad20be127844b0cee12b433f87710b0120b6256867e8eb3097c3ac480b8606202a413c25f018a03a240ec4a70825201e04f814185d61cda098c141026201ba3fac779100e1ffa3efc13d0fbd1dde15982d705aa209c1ad43b7876e1fd440e84d48a4f1ddc0c384a7083913961ca80bb0412026429386a8830b06140c184e49057067406a4547881e0c2e2a3830a90531ff41094827823208da254c2eb09512096223815f033d0766010802d036d018e0b7806303b2074c23381ca847b064c11e4823866e0bf2410c0eb0112033a40fc0b707091ab60af86ac8e2f082438b481d856a122a40dc1411033081416e4531845614c406a481586ba0db440a837c902f0db440ac5550ac1204e0f9848a89530264254417982da05e419341c983d207223aec01b003a1d720e4c155039112a6126815f0952129c252875d8eba085a254c15f095120460c387770842203e27f85348e6b0974064880f0e6920161ff840507d220123a3c0950e8d17de12e87cd046a08dc0ca85f6901f09740a580510f9a0b6a3cac15d03ee11c43ca480d87321312405c3e50705202624384d6900f07c40cb476b851e1daa3c0c6c106061b9a282c2030a091dae16b82dd04061d923a1c409081d153e1068780854b083405c82a489c7153c20584e28e4f08343bb46d587421af2170c2b3046d0b7e17082df06d5131e15982aa8943128426384c9065e0c82366c4b30df50a9615282288d731b5400980090022169a2d4c6cd0b51184e25d876a89f712f431f432f86da0cbc1b7412d89f604b22b3c6130012004c00885668d570a5c35546b7811602ca2d4c0090b5112a620985770aea14bc2ad821709521e1a355c2dd05ae0ac428646938d261aaa2bec0090af91ace27f852a8d5b101c21b84108a8f15bc2a3464d8c9a1ab2358c15d0821199e232848a8b33199c009800900221662283c55f0a0d075603d81d4883f101c20f4127823e049c1de46ad80260044004858c8d57004c00880090b291aa604c82148d4b11c43c7457d802600442be45a9802616a2351c15d0f29158e29b856307011a3603482068cc3120c213411d8de2112c30c408d823a02340674647890611aa315c2a7050e0974169850d018a08da2c9c59307321612306c2090b6608542f7c7070a6517462e887270ba517461cb83a10bb1012602480868b67082411445ad8412089a2d4c0110b15160633e8580802b16cc00a45a78b7a18aa2c9c5930ba116662cf860c8b2b16942f7458d8b3a16322c5c5ad0d5116162d8858a8b0716e42c2457d8b2a160a2b5c5b70af915a62e0856a8acf165c2b445458b32159a29fc5a70a890d2e1a58742865716a429f42e7807e0b9a184c34b0611) (ReplayFast.packedGroup 6 0x127e0c8845705ce1d621dcc4a3093e0ee2223c551084110460b381b303f20804037436f8f6618f2198c0a90146005208ec03d082208ca01cc039023904261e5810c81ff03fc08f8108832b0ae4342405980d2046c070802380460162031c063097212f40ca883f0f16177c33881430de5065625e8063032a111c39c836f0fce172c30383e5074e0cc42c082670296200420183330692081416e84cd0ce50dbe2cc81910ee60dbc064825f04710dbe0ca87390ee60f942fa836e8ee716640ca84bb00c6176442785c5856617ec09845998e72111c0ca84bb00c617140a1861687db0fb426c433187520c0c02a8459063a198418f83310b3212761f58382888f065425d85810e72111c4338447097a19ca223c581032a1ce425e8063088e1f9c2e583e5074e052c26a840307fe120c19983c70b31111e2c08739032a12ac12784bb00c6127415982ab0bb21ba412e814b0b82057c01e86ab04f6084c22386328e9318ec14a85fe8e7312f403185db0e7219b40ca85810e8b0acc06488368e7312ec37345c18566097401e87768b03018c2c0884f0d320e9c2e74581832a12f425d836f0d321a5c32f83e501920e1a1b7c0630b9d065625d80630f2e178c2e086ef01920dbc350825d026a06543a2436f80c6178c25d86ef06de0e9c37b436f8f2e018c2f186a104ba12ec37780c90b8203a41b786210b02013c3e6436f8d42018c2f1879704ba12ec37780c901d201043b086890b820dbc31e86ab0e050dbe228824f06dd160612f8191046511ce0c88580888f1c3c22343ed87da01ba02ec47300ba074235bc1910b0206e209ac147026a01ba263c0e501d6031c027806e8937002400880130ad5126631a847910bd04c612f8130828703241d383e5070d04c640e87c50ebd0476028806e81cf097c0c882388043012c01080e70e9200b40d9406384a212640a184b9097a04c4031883f098e19c2031c143093204c425e811d0ee60f942fa867301a2047424c8143097a04c43b9806307ca17d435b86630936127425684ab0cd2214c337406387ca17d433983e50bea1ce413d859f041e1354155883109060ab43b2865d00c609fc2f54739895a19ca098c70302621b5625686e4826304740a1879704b61e2c0c888330d12034425d86ef0b8220ac09886d50dfa1b2424d849d10a504c62e0827b04fe04c430046d584b60644065882b08ae0b9c02b85f30fb51ade1d2880a828721540a18868873b0e7c36a434b885a0d2c21441438d3e04740c8814309361274256884f0e721a54354852d0ab61a3c1ce885a82872154434869f04f6126408e80d1041e1a8442783e5095a0aac26a82bb090621943dc82c105761f14031c3d702861344255840106ae021403d847f0222043c03186b690d312f432f48658cee09fc2f64499893212e4379483f897212ec37544998d321bdc08e84bd093219b23b9c7e709330644159825b0469113622784430d8510460c7806e823b1dcc08e8621097612f430b860705660aac30c811d823a1dcc436883f097612f443484bd08220f9425682ab05660adc15a866f0cd2167c226871900de198c1ac83a50805104625d8499093a1ba4435815f08960f4c25686db0132085c295870d088e10444328632907f1dcc08e886d0936126424e87030dfa057c22584ad0dca02641cf82170a5a14ac2ad870d107e111c20883bf10ca18f2436c85d097a12ec255886890d712ec25c87e70dd60acc3a7867f09062182434c67310cf131c376486180120044009858490bb12ac381411d90ba0e7c04c87730936126424e88610dea1bc408e815f042e14b4295855b0e1a20fc2238411077e18d4432c46d10c70a5c268486189561bd242fc0110012004c00a485d8dba12b437a45838022004c00485828ee7182c34c86a10d3e216434a84bb0d2e0f9425c869d09aa120c3b9868f089a216e255869a8ee70c0c1d287730d260f4c1a983fa90b312b434f4857802614fa42ac4b90d39213e25d86968eef1ddc3a7403d807600f411948458dee0f5c300439d873a213a416c4c1097e19aa1a6c34d108907961a681e48b1f0d342c74581869a16023edc34d105904c61a681308ed70d343b545f7869a17da355c34d0d5500261a6800880230d34008450d869a1432009c34d002518ae1a6862a8f9b0d343e64749869a1d223e2c34d0f891d9e1a687da857b0d3415e4765869a1d923afc34d0ebd07be1a681ee8e330d3438c4711869a1d9a154c34d055101be1a6806e82870d340a143b98e22084a07fc10902220ee407f4853873a1aa4392884e80ff01fc04281b886df056c13e81f706dd111e24c8471088e1ac21b7c49d06de0692428c2f706f1213e1758786909b0a0c385437d86020df2169c25d027a0b4a0aac155032d1b66060823889ef056c10d44e7808a13dc2734193830e064a0edc1db03410d361a686d890970e6c262484982be09040d0484784821faa41ec83d0a551f2612087c8908b0f641e58012847b0604419422d822e034a112c6df013217720c9c22d093a089206bc193047a035c11a45098a12034a279c56f0d59137626e84f29087093c3214311862210a4184484184121e9a21ec841088e10f437c48418c3610c430e483f81320db241ec70d0edd1f4e175839b0cf5119e233827483cb00e416e82d703ca01f43e9483784ba08da408c3e5074e))) (q (q (ReplayFast.packedGroup 6 0x199e001876a8cc3000c3df45838006160a32ec0030d551436001850c8caf000c3a6432780060c9a323c0030f9918e60018766857b000c15e461d80061d922fec0030ebd0d6e001835a8bef000c38c45df80061c42037c00300dd10fe1cb843e89ef092435b42ab80060f94155873b0ec9106614184f6848f106433f41ed883207b2090c247024116f620c86668b731c54090425784ae04822dbc7a1024116c64178120893f127c090447388e604822d2c419107d167e3f68120863b0c7409044e389c60482073c0e702410d2e1a5812081af035c090438b8716048221ec41908790b9e17381208b3b20c409043b788320eda2cbc7ff0241164e3d581208b0717dc09045178f020482245c647024112263308120890b1de409044838eae0482212c425024106360c6812086070c0c09044238846048222fc48902411176241812088b3121409041918322048222bc4570241115622c8120885b1154090442b8832122a0ccc419033110a62168120884f10a409043d5885604821ddc42702410e2620c87048613106418443498832117a183c41908b900ee20c83068007000c2de4015850a1cfa006c209048a1c6c0b1883c80171c6c38787b28007000c005800d002a12f4257859d048a12b4255858b0b6e110c262838f072600ec2d843358726151a14ec2d905ae07fc134403f84fe160201dc03f00760e22139c335069100f60c383d4802b0034001800b002a0034001800b0ad2167c2d282730566167401e82ab00c608fc12d825d0b261e8c2cb42738b3e095440e414388821312090c69d0bbe1bcc09086390dfe20d430e84ab0df2112c25686e10cba195c127877110221baa090c6ff0956207c37086f902861be437f865d0cae09cc40f86e1013e17f404786f30bbe1a740a580630b720a641eb833f021a044409083b10d8a1adc11f8245049e0b7416b86710a2e1872090c6f30bbe1a740a585b9080a0ffc03d83bb024201bc2c183ef056a2022139c6ff10221bac432881f0dc2197432b86f902c6073437985df0d3a052c2dc87050e0215cc362827307ae1dc411f8245049e19c430e85290bea0a743e342738de6177c1d887010d3a052c2dc8769105609cc15a88090b05207e25686fe9023207c37086ff0bbe1bcc34e814b079e2044380481f90ca1be40a1c5df0de60e9c32e86570d3a018c3808143103e19c436282450d6d21ae1cd87fa90d3093c1c9886780c61e8a432c4ab0dfd215e12787708553099c145884b05ae08141544273865209ca2efc6ff0bbe12b437045df8dfe177c1cf865d0cae215c03184c509561c1242bc5df0cba094432b462b80aa03243e0874b0269070e14b862b038604d21bac37506ee03aa33fc2ad0cfd037609a80dd0e95215602a826703751f061d487c090a7099c42543ed8eca0fb23efc2990fbd0b4e14482a705a51a060258680903f0f942dc814b0e7620442018765076e0ccc40f8582909f0e7c3d145738ae61a9232ec20f0cb920e6034807d107121061c784c48f471144262455d88961dc2294c2dd05ae145e158858e89e30a842d9433b88a60e84262424780aa11640db411587761e8a015c02b06760bf206ac5110eae1bca033c0bb0132082403185530aba1c4c2af852f09e2210411587bb042e0354069811503c2091c00d80750e42019c1808517029d07460ad81f7043214a40e840c381860e22425c2dd05aa051c154482b8e321efa40fc4d910120fcc3df40958e8202ec04a481380c612ec328480b8f661ab638787ee8a831504314454788861dca0cec24b0989053e0ce814e833f056c0cf454188f2150221bc063080e10dc2a386ac8cff09d40f684d684e709cc409867e90031fcc3b947ef8416058c13e821288cf0aa4233427387c613520f5c27303d6071a3f5c3a10fdd1f9e1cc850e891f123c3ba447f86460ca423f45738ae605023e2c44904a20e843b9441183161042013c005004e033c38b47c384aa08d23dcc3bf00b604123c7c3a310011426284870a8cbb1bfc25786568b331664366865888d3058c3c7443b8412082c32e441d860210ea1eac439083907b623481ed091508b62ff83d50de9045608a822c8f2f026422383950a1302ec28441c988d207223c9c2590f190b9610687a6812b0254306403180620b922c3c09f0b0d1e2e37680c90bc1095e12b87a08b3312ac2578654898313042cc46b78892212a2a8c4c10aa10c7622c831c8b3309242cc44138482104a271c25b0d6d0b8e17184e280b3048c02c402180060082306c0630c191dce03184c48aa310dc2a84411801a104218ec3a906390c4618883048e7705243b9437d897e0df238bc1470e2d16ce03185b28b5b018c2d642fb86760bea0aac1e902a90dc625283708e4b02dc07146a9816e1eea2c3c3910e161c9439d441f86ba1cec2a983010abe161c20f444784121aa201ac0110012215a019c037006600d422381a2883f15e43c9841e8ee70ec43e1475987860bb41b5437d86ba0e441be473986ba0e4c1b6415383da054a283c7bb0a0e03522a0c47d0d25137612885ce83131504178414f829e0622084c28d0211010e26e80428b97031c1c24599830e1104210871f05fe207a2a8c187100505860b08550882710dc3f584070a661c1c2b7874706d2104a2c0c09f0e150bee01582fa821303e4084455185de104a10dc1630435) (ReplayFast.packedGroup 6 0xfae1ab8055029603a416d80c70b1d0fa61a2814d0039020e1e2808307610f9e18584d080130024257864a87cb0cac26a43e386aa052c1d643e1897e107a033c24300cd0256107809487b7090c28441d184ce07421ebc4bf087d0f4e238846887a3090c3cb40c38752030a1e7c1470a510f3612e862a8007096c00143cb8486111a00ec40300390f261fe801c878f100400e43c587fe00721d8c3fb00390eb6202801c8293052400e414d829a0072099c133003904de09b801c827304e400e43ab87c200721d3c3c900390e961e3801c87470f1400e414b829600721b4c3a300390d661d3801c86af0e9400e4355876200721a9c3f700390d361fc801c868f0d5c00e434586b200721a1c3f500390d061f9801c86770f9c00e433987d20072198c3e300390cae1f2801c864b0f3400e430b87a6007217ac35300390bb61e8801c85570f5c00e420587e20072100c3ad003907e61e7801c828b051400e401187560072004c2050022184412782010d7607e4031801d0d220bb421786d70b3a17dc15583d3078e002422e877109aa0f9436742ed83f2080435d801d040a0044308824f00c6114436b859d0bee0aac1e987710d9e0f1c004830309110aae4208660840b12b4365401189560812004c013002200241954205840a007210dc30307a9081610086bb0dae12b43658205073e0e4c2ea86cf05561a42102c6d10d22080435d84ad0d961b5c0fc80630b3a110c10282590ba908162fb84ad0d961b5c1a2834304ce0ec402a82ab0d5603ac36783bf011e2052100c3430682086c308801d089e1a4410286cb07360bb42ea86d3106a18bc17a82010da211a4175830a85eb11c425586d085db0814365844f05a3018c12cc2510f39091e12884c48437018c1278453098a018c127833b0baa0e5c1cd801d0d961b5c36786910da6052c10d42418842203c11541f983f2101c10086d0842f14740cf41f980c60804368843303f215ec2b7857f0a3e0d1c1a187b3042e18bc2ea86d30dae1a4400e8297106a170430887cb0cca057c21b84950ee9086e1e7878e842f10e403182510f3a1b2c102c4ad0da5080625586d283f30d0c1a3841a83bb08040fc806e83a304d40c787830e95069612c87170c8e08da0bec45500aa138a0aac15d0d49030e18180c2803b007432984af0de9007637a84ad003903fe09a80e881ab082c13f821280e711243b9401d8d32007436e86f504a2018c25586f108861e7200ec6f50bb6007430c826700e6163c06a866d018a1d6c37b40d580e607f41028063048a1bdc1f687e9098a110c07f407384ce1b743ef813b0bf21a0c04f80730416035433682450b02149429587130e1a1bdc0aa87a505b618d409a859d0f661e1437886c100aa116c2c484d682ab091413380630542183411380b703020ad430e8135009e03a40dc838f085e1dca06ac13b0d06082c13387df0bf201cc36e809f01aa055416d82b30ded05561338063026a1d2c0c780b70192036c0d986e702ae0d7410c85250abe0dfc1ef85f50ded04ee14586c481eb191c16d40d584ce1fa4315851080e709ec13f869d0d05017e141821a803b1bd400e815f01fd0076228824f0bb6018c37a86f7098a1fa43a285db0cda007407f824f08a21b7407a857700c613141cd83930bf2027c3d4852b09da017c29287130fd214441c7857f041e103409d859d0a2e04d41f680c300a2035426c83eb10be0d54039802b06720bd419b8087016a134416880ea81ab0e3c15085b3016e035209dc77509261542039c59d0a2e0fb4028831a80bf0c9419483db09561bc402f86350932218a02fc19f0f6601ca00ec66d00c6114412786dd0bb6131414c813f003a017c07fc4ab0de1017e336820907260e6c127806300be1494295871309da09041508413044e01ce22e8517030210a202fc329064a19b41048393073603d42bb824f033607743a982130d060da413e87510932117428b848b02aa10a200ec06308a2093c36e85db01ea13143f4857709561bc40be87a90a5613b436e84ab0de211442ed80f50aee03fc238841505da07dc031824f098a1fa40be810104120e6c09d81a503a20074039804500be13e427a413b827e0a6436e806308a2093c07a84c50a221fa41c9839b071e15dc07f81f704fa1ecc23881a50d06167428b841500820ab41f682e90636021416c40ff8532018c228824f0dba03d426287e907260e6c1c785770c6a04ec198834d09a211b423e84990ede03fa09dc299067e217c1e583eb0276187426c417d87260e6c1c7808f06d20cfc3a8885f01ff145c24e40f5849e083c297851f03ba1a0c105877d042e084c31a808f013e09ec25585f90b821bc409f833f0cda03fc42f83cb021a04ec07a863881ff066c23c82410c3a0184282817d01fd090616c859f03ea1dd20eec2ad051617043368753011e027c2fc813f067e042442f82470b3d067e0fb819e8233097c2db411784fe0862040c2d703c60464040806e80ef061c120820900c608ac42381170eea21240ee807709cd14a610287bc8007000c29442a980060aa2315c0030c55070e00181c281bb000c06e46c58006214a1f6c00307d9119e00184668d57000c4154031800600c234ec003109511ce0018472826b000c09a44c78006131a33fc0030eed138e00184e28b1f000c2c7467180061f6a0bcc00302f1)) (q (ReplayFast.packedGroup 6 0x92408d40198032007c0d0414388b6015419487f9036d046e25e8142807b12f401e40db8c52036c12a862300c609742e3825b0c0608fc427811a82a300e43e040db8c52054408d81690c4605d40bf85e7013e036a0bfc629053218ea06dc1690c4618a406d817504f605fc313820b042a14942af863d0c5217d41ef811b08d218cc21a80b705c105fe314828b0c7505de11b808181020b520bac6290cfe18f20b4c4af0c750546159863c80a7064422a8052826311841dd411b81ea18c207fc58f019503d6256863a81df0604401819081bb115427340db849e094430180030b8d032e06583ed05b5032e0a682da80a7096c15886470b1e014a064c52d0a56156c386867a80d701bc01c814907ea03a417f86a880930d14183403181e603bc219402b84d6128c1384029809e0524074402180520d64001802904be03243aa802b0b2a012c074878d04be008408d818f029201ba015c0290192097c01580550f8205240f7402b8052097c065819100760d643c840298d2e000e0d68003035e097c0d480db0a11000e00180c906b203fa001c04904be08cc2c781b9035a01ac018816b060e097c0d68029029603ac07f80c100560d9401881690faa097c0a580eb034a000c323810709d100c60d6802904be052c075802d01fe03040358309009208cc2c7802b02ae00c42c280dd0ad60c3429f831b068a03d206ec02b072606b401680c1016e012412f82330b1e06e41b2806b097205d40b8845b0b1a1f542a2853f05a60c0433c87bb041609f42b2852f043100a6024825f01ba1b6401440dd835a05ac024825f0466163c0dc806b06aa0c1a053c36f0cb500a606e804904be08cc2c781b900d606b405380f502ee00a418b8306814f012412f82330b1e1112024c1ad04be063c0d38135014e08c416d402980520122053c18f026a000c0d681d1043a029c15382b3005a097c0d381ab031604c40bf849f035a0874255829e8263063c09a825f0cba1c0a053c25f035a063c09a81a705b500ae12f802b02a204c405381b10b15029e015872d035a097c01681d1018a029a0a8c1ad04be05443b1858f04670ac411d413184021cb409a825f01fe209c053c58f00de06e411885fa8057029c015813100d60f3418483af0636052c1a28647034903fe12f80fe82630ebc189813082cf082c0b3413184be052c1ba83ac8057097c0d680a7079a116c119814b06520d5412b80c5062600ac17e83cf06460cdc09883ef0791095e03580a7079a0c241aa831b068a04c43724233805a052c24e40a7835a01ac053823304ae06b4035834b0b1508ce12f81b181820b8437240a7835a06c40538327046611162b482b30a2d0d2e0b58306864f01ac0d6825782ee0c1a119c1ad02d608ca053c0c1014e0742119c30700d503fe3a580fe83a3097c3a5813501c1045e1058116835306b412f81a9009e191c11941ad84be074412b8329035a000c03585c5046e0b240dd885d060d06b619381d104be013c0d680f4865301541aa80e884af0c9c0c78256864f0744001825f0a22163c164823a84af031411885fb00dd074620781d0834b097c16d88270b1d02be37180af0b4d05f62c78173867213620b3c27d088901ae0c884730a2201ac027858280d7064412f851d00d6059c12b81a502d205cc3bd82b3064d059e28e814701ce055c0c8825f02321dec159832902ce05f425682ef04be000c14f80ad040203aa0bec47302fa12dc3ef854c8653064412f877b02320acc11c80c10a3a051c03580e702ae11cc177817d064e00b4014816f009203ac1a5848d06521dfc100834d0216153637e86010cb61b2437786e50c7a14a604f8572869706441a54327864e12341a5451d8c8e147210cc157011e00b410c858c8a3b11cc28bc25f02960b6a288c25f03660744284c04f01e91416122860c8a030da42494137829204dc03744fd868a01ba27cc149068a0072274c3450759114e2298772857b0af423444e7831a086a1c5c21b0716060405b840a893b0d543f8436386c602f41bf440f83fa04d21b8c25b0006127409c858f05a90bbe12d81911065058604e82ef06e20582205c0630f5d04b6127812c86e7018c3ce432183c60662000c39b08920bac20787d3082a1d0c252840b003e02441b5800107820f0c1904367895e1c0a1b0c5550ade0dac1b9835f06c202741b38159087d0b8e207809d01220b8a0d2c0a50182069224fc0a9014615a2073c0e70182127a271c3a5061616a226fc3c5097f0ccc00e422f85420b2c16480e901d602dc10e85a1045d128615b861d0b1e053416e449d8c8e053400140f181e203cc21f449984c20b5416b81390b1d0eee18283ba87bb0cdc1ee449386560e0a0a9c15303ad122e18187d087630d5c1d8448982720534037446986561362223c3990db50f461d2830b0d250a96064825d029603a402886470f1904b6225877280ef018c10582150a4a1c4c15287a707a21394151807502590026004807680cf0024033443f80121c22171c00905c506160048184886f0024250412d801204b2219c0090a99107e00484de864300241904413801213a2202c0090a01100e00484fc8803002439043ff8b620644065830487fb01b434643fb8f3a173a1fcc2510ee50fde3e5877287eb0d1418d43f385ae0b74158850c87e3110c3b8400980121b4a1f6c13900dd) (ReplayFast.packedGroup 6 0x1920e2c1c501b507a623c80da83af11dc06d41d58536036a0e9c1ff01b5068e0e68206832711ec06d417988fa036a0bac1cd053d05be0b780da82e7080c06d413b852a036a095c28f01b5020615388330ec20a1404041298aaa15bc1b684a50d61048e1ac83c4823707cc215409786ba025c106822304fe0f6c04a84e5025604a4151875d080103d607a813a8197074c06d406d8cbe008430540378466172200ac30d002a0d642208249097a01b419580370aa215fc29c80cb041a11a426a82a103e6064c09b80b7003a0e1401d818b023619da065c32b030e032a01bc0370b31032e1c38383016e0bfc120406d86ce00dc186801506b2061c22084bd00da14d427f842105fe124c32d406d806e190c00a82490cb611a415082ad043100de01b8187049201b42a888250af61254279406d830e09242208037033e036c1048015061a01b4052c85b0d3d01b61ac814b00da1c0c37d832b0fae0f1400e83b706661ae423b817908d2135430e81ed010a0752036c03309561bf423483bb0656187415a82cd09aa007403d81ed0b7a075a01bc30d002a0d6428c87130af213042a8832b003f1c0c00cc4ab0df900561868187049200dc00a801f00321a5c131865100da14642bc855106c101b6412836e80670a5c191821701b5006600a84ad061a110412484bd006e00cc06883d700da029400c87710dbd0296143832680db12ac00a403d8726131200fc015061a007c0a58307061a007c0a582870d2d007e00a84410492007c01e84ad0ee21a5201ec0370882061c124801f0196068c02080a5002a0c340cd8223007a01b407480cf02460b6c16b829707f901b6186824906aa05cc39887850d9100f601b8441030e092400f80cb034601040528015061a066c1118069019e03a40b987710e61007e0528015006e0c340c384410492066c11186970dde00f40d1804100d2033c074838f003d01a6034806d052e177a052c441049212f401b830d030e029434b814b007a068c0208089071e0d543fd86be807b0c3434b814b002a110412485190a361c4c2bc8707007a149c25382a103d20b5c1918650814b00542208249097a00dc019830d01a2061c05280cb034601040b980890296190c1a582f682e700542208249097a00dc019830d01a20d5419b83d7003212ac361408981d2022407540cb830e110412484bd0a32007c389857908420dec38f40a5895e005601b830d030e1104124819b097a088c376869f0e06052c0b980db02ea1964131806d01960d7c05b808d019e0054052868701d60834020872b04550d7e124830d0dda032c34f817301b605d432c82630296039405882870dc5032e10083550dc61e14363406d80da0adc1fe80ca82eb061c2208249097a067c28c835f003d05ce186869f02961c0c376844104920c240e683a707ae0dd40b9817505b105ce0a583bb0a1a0b340b943bb85ba0b5c101861c806f092401b834b075f0f5c37643a784c6199a1a5c3d7095a0d2a01bc30d01a2110412480370b461a7c257864305ef006442d403783ee036c0fa8309061a1104124814b06ea0b6416e82a104c605d425584ad006e194432782878726007a01bc30d01a2110412484bd04121fd401b8019098a0dbc1c986de82eb052c06885bb0d8e1c0c32c83550c3a0ad400c8345050e014404381750df60cc418d806105ee0f721bac0db061a0344220824904f60a5c14785bb0dda1d2432c80190df60dd42c0831686eb061c2208249097a14941af84c486df1bb41b0c4ab0dd10d7e389857908160dec2104019830e15440af857f0a5e14e428f80190e8d0d2e3c286da866f19441eb8648864f1cc4327401980320022191c27b052e1c7406d431789621b8a189c3250d710c360ed84410492007c40283a106021b1c376869f03161c0a180c39f06020c1e256869486030e7c25686db0dca062c1ce42fd895a1b7a0edc17d0bc1011627a80450806076c3d8417d895e05f216fc4a1093105f62e4817d0fca0b7c2f142e187560f1216fc5cf0956177422184ad0bae018c26287f70736062c2e9417d8b92173c2f182b305be096c3fe817c85bf12b42eb85e3057a1fdc25585dd05a7110c400405380a616da15ec32b0be90ac635683d283bf0a8c389853b0b5a077c01542a98dd2194433587dd0c2d0a1e1aa83e882e3116c0b88854825f1014289812e845b0e9c116427186ae0072135c35d01761e9c1ca856282db05b406d4257817602641ca8506845b095c185822c84af1ae4155857c82fb05f4065423b8caa11243244233874219241cc86510c86062c32d423188b210a210ec65d01b50866393864083fb0a1c06d41b984ce06e409a82b503fa0b520f4c29304c6052c16b41c78f6e071c0f48426801709ec14b800b01b507be14b80da83a3094412285c3000617aa0dcc2d705ba0adc2c7419589220652053c0a70df906de1b48382836311d4237855508920bac16f8360835f0d7c1e0836a835b093c0d5c06310d506a6297856f0951069e33180030c1d05a6221816883431124238816982c6105207ac40f0551036e0b4862301ea18c40d086330726036c312863b095618dc122879e834318f406d862502d2188c12280f50c6212f40d0862d034b0e6c3c441a18c52062e1ab832b08d20fa430e417f86aa052c075417589120f141d6833909f9046e1a282bc803f)))) (q (q (q (ReplayFast.packedGroup 6 0x66c068868b0b460d441a6811102161a7c13d828d01da12ac25786770d36012432182b105d6058c238811907a615cc10882a10aea024c29e854900560c3c0df8042826717f4087c2c100dd020e1e28083026601ba080c10102e902d608080b480cb040403240fd820203f207dc10101f5037608780dc8217042c06e410d821a03720eac1d501b904ce09980dc85570aac06e406180c20372054c0a901b9041e08380dc827b04f406e428d851a0372144c28901b90a6614c80dc85230a4406e40a381460372055c0ab01b90c361ec80dc81f303e406e40f781ee0372004c4d500110c0626c800885f3135c00442f789b60022176c33900110b9622e800885c3121c00442bf857e002215bc2b700110ad615a800885830b0400442c38586002216fc45f00110ab6156800885670acc00442bb89a60022140c2bb001100c61408030812f0e5404b422f858e08ba169c39906010256111809484d7130c135425780c6095a15ec26707d50abe25e84f680cf0e5403340278006009a02ec28300b90a9e127877282d311c40b442a5849e1df2029c25b00a5020612a80808547130c1b1429f86aa0a9214ec35509f1015e001805683bb0e840ee427380f609ca14dc6431086091403642978c8604ec34b411783f2045a123c06307120e64123428f866200220bbc25502ee1f0a12fc0b7011e18320e2c1c508d5090e195800884630b7c00441b9837200220c5c18b001108b601e86e88317092422886df097a13140d2818b0d35084e34d8451049212f425686df0b321bf40d684c503171b0c1c9818b0dd1079613d84d10b320aac14180dc80a30d54028411182220372028c051029203aa084c10901b9069e2578649098a091412781a683bb1a3c00483a1071e077419581e5073a140401d8213045a0e8c1928034845b020c1e2861d0912117c26d421388ba0f920f2c18b03bb0e6404e84ad0dd9074e22184b10df5048e1d58122839f0e7426241038caa1f4c324409d873e111a048c35d05d60e6c20a85770aea148c2ad87370eb20dac04e80910206073c0df81c1087d00061cd85550ade00020dec13706b2131a0d5c63f0cd2198c0d5860682df05bc30341b1849e114a0b7c63f0cd2215c33541618cd21dc4335403184da0d3c0de8030827f16a41cd803482770e641fc411789c61dc41d2830b10c10426080822c819707740b780ca8193018c27d400183620002035c39307c101a630582d30c3e027c0b180630886151c11f87cb0012052c33f806905661d3c15e82db0516079c30b86090ae6045c307852501920d542af82e900d5017e04f805e81cb022441c40c7827e0372056c1e501c9029e0278089107501060e981ef05b9007e05680dc803304ec06e400986ce196c1218063048a00242f1801f08861e7436a870280130064053825f0dca1c0c147862104860d9c32d82450b7e217437e804103d21a840f784d1077e21140a5809f0ee21f74377839b0d921d1c3ee839b071e057c06882450412018c292852d0a561c4c2ad84ed0e1a05840048483016e031c11481ff0fc5010612f86e506ce196c00c8703051e188412187dd071e0e4c37786a103de052c020838102f20f9a020c3a505c10066381801906ce196c020827d0d120a0c06e86a1027a1c0c14786210486084c3a3808f02120914031825f0dca1adc364827b067e0e0406e813d06aa21141d684d1068a119a109c3670cb60a3c3108243048a018c12f86e50e06010414186b70d921e5413e868904f6029c29584ed033e13140c08393108a1bbc26883030eda10a2020c85d00821bf2053c28f08a21882020c25f0dca0d9c32d828f0c42056c1218209048a084c0d686c90a561c34276840d08961f741aa83930dde1a840a58041078a0eb4053833b07560bd41a2819f060601bc1c081810461010612f86e506ce196c1478621035a1b241aa844b0a56140c38684ed0a5a156c292871302b61c0c0688243048a16fc1df884502c20024181847102d207dc0cf82e90f620604020842906361204394428f851e1c0a14ac2f906390a3e25686e509561bf4221824306ce196c12280630d42052c133828f0a4a1c4c0d284c50d920e4c19486ef016e13c41f540c38752030a147c24306ce196c12280f50d121fbc0e987df007e0372143c2ed01b9090e38186a10daa19d412186210006178c1b3865b04a2096c031879d089e10e402986c88487090c33a4265849e219a12fc4ad0e05090e35082430bc61c0c25583670cb6093c37e85470daa0e3c1cd83930d920a9437742438e060d9c32d824d00c611443ce86d4808b1384022405d83ee056c02e4145828a037211ec5e10dda0b9434340d58572057c06a41d184ce099430240d984be036206ec1d10bfd036e0e980da8187115402a80dd0186195a0e1c1c304ba08f40cf41d18bda12bc0e8421d85ea0eb20e8c5e90be2093c0e885e483db0054124848f0edd04d612e81ef043a04d415781ed05a907360f9813680ef0264121807682e30084335402f86ee00bc41140db82e2036a0e3c1cd038d0a160e6847e814f07340534241839a1cd20a9c15301b508ce0e683fc83bb077406d421987e6036a0e1c1c301b5085e14e80da83d707340f5417b839a05ea103c41101b507260e681c88407164406d41ff8a1a036a0fdc1cd0f6d018603080da83db07ec06d4065839a) (ReplayFast.packedGroup 6 0xe2426580a50d0a032c374809700ed032e1ab80b984860e2a052c125014a0b7c24440b3816605dc32a803304fa0a0c3428145055602960528301028e0b62059c1770caa00cc1b8866f041206e43f285dd019e1abc2da81e902f2126c25683a50dbe08941cf828f01660c041de870b05420ab401680ed0a4a14b4306868500e2077c29d855b0172104c21b826e816705dc32a828f06020ef409382ad005a0ad4342814d04fe03dc03081110166001c0e580ca824b0ab417c403382ee195401985dd0c360934228837305f900ce019866f024a186c0bb8655026a0a2c34282a50a56140c12784510ee60e3c06784cf08da052c1d6835103ee125c240818c8067049430d81770caa04d41458685054a14ac281824f08a2082c3b9838f019e133c236814b075a0f141a881f70066125c0c08187048612041888428826b186c109866f0296097415982d6824b186c22881770caa093c03184ad0dbe04943ce80cf03d205e424d85dd02470e940a58122824b12b436f861b08a205dc32a824f00c608b206bc02d0601033e25681770caa018c36f80d70456052c09a81b90006099c26681a50d860d5402a8329078a02240928243019d04d636f81770caa05fc04f80d70c3604d4228822b0dbe05dc32a828b03161a14337820b04ba0994019839303021dec37441358c3611440bf80d7045605dc32a84d1077e04d40f2841903160844295866f041613b40e18684826b035c30d8135031619ba06bc0d702ff0aac0df40d78dbe17741cf81770caa05fc0e284d103de0b44132842f0712186c17285b901ad07162ee81c7099a1b7c1cf81770caa09440bf8063098a069422883890c360b941b8832b038a19bc37480970d09071e36f81770caa05fc0318259085e11441c4861b05ca16e417c846b055a071a108c6df02ee1954031822b02960854296855b0e721ba40d286c3053e19bc0c5861b057a0a842828267016e0ca20bfc2fd02fe084424d422b82ee19541278245051a186a108c21102ee19541f3828b0d0a086c33782b3061a090c374839304ca186c001825b0bba091c2db421b861605dc32a836500c609140c5821b05a213142ee838f0736052c10e86c2843705dc32a8245089a113c17a83e30bba025c3748243076105fe0bb8655074a13440bf866f04330a3c186417f80c609141478301059600b41e383c5068a0e3c22684c482ef05dc30d869b0df60984149823082ef05dc33782130df505de37d869b052605da011c07d004502b60a58355015a05fa0f5c24305ed05de159817683c3053440c41c9839208d20ecc359066d074e14d84dc833b0b6c2c782ed0601063615982f883131dc4376417386b20bb42e5414f80361312078c43f01e213241a7414785da163a090c2430601039e1d1831281af0be40f5846a81a7094c3f540c3856609742c1814702e60b6a057c2b30006187c32c824f0b06051c12e80d1013201f42a3838f011203ac07480d70f160e4c05740bb85f20b6c16f81a2815304f412e80190431026615982da8103000c30f8081035a1962040c0030c3e02640cd801b0d6a16ec262869f047e094c12485e10ce6052c15980810f8605dc11b82db0d0e078c13d812b052202dc3c581a3010a014436380a90d9a11c40ae82eb035e0242054c5590e1a12cc0aa86fa80a30d741aa8051053a0eb404783df077e205c21a409989760acc3c986ec80eb001c0ec83210d01019e30f86c70df6116c033807500aa039c2a580a880eb187c363845b04361bb425d801b0bc20e6434f8053033a19ca033c6fb0c3e1b1c03386ed032219cc25e801b096212cc371823b0079019e37d801b032219cc06185e1049612f425880478f3a1b8a00dc44308721144227861f0d8e04842f0806703020644339814f0cb2011c00d86ed06ae0c0c12183828037092c25e83990035011e0a786590242178404c81d30dc5006e05d840b0a6e142c29985550e0e082437d85310f52034c00d80750962011c37184f506ba1e1c1978188829f110c366412188861bec259844f0d8e110c37d84510c3e10e402a80e7085e02a632c823b01521a7a061c295018502a602a80e70ce60d5413380db029605fc1948089011e02dc0908181031a102c2d3853301521c1c4264121824207640b585a680cf10e422186fb085e113c363821b0dda114430f85bb0bc212cc32c869f00a60bbc339831704a20e6425d835d0132019c1978737029e0bfc1ea414f81320d7405d826b0f76095c2b2875d0a5e14e417887a90456150c0f08515029d0bbe10582090d0e0bbc33942fb82160bec088433784860072199c4c507261bb2012c7cf00490cc6275857110510cae1218008836f090c0db4323873a0e6c2e9431f8c3e1bec15786c6863b187c00a86728633051414882dc805b0adc15a806e800b001402581b3005a0c3e07580e106b2033a11dc673048a1962081c5710aae08ec0818326823b00a408e430d85660c02158c7cb0c0a092431f40258632009418f428d800619ba108c299061a13420dfc29909a105d61b48243070d0296156869f095a12bc15686430502197c12284bd0d2a046c26284430149037603080dc82370e3c1c983c504861a5a08cc28105f1042e00f828706f1013602680a901d5024e17280090852090c18240498012046c180404387be090c1be8696805710bc0108071071e)) (q (ReplayFast.packedGroup 6 0x1bc042807d00ba00741ef803e80bb0e3c10083550dc60204363403f88960eb407583bf011e02c43718393086a04a42b0403184ba187c107824f00be02bc059880b0d0d008e00a800d03b619cc0a582b304ba0b6c0ff80c5106d0056018801503b600340a580170c3e112c12487950142008c10080a30b9a12d432c4023801a00c430f8249002e00543ca80a103b6008c0a586e3063e15741aa80450dda122c3f08243097d00c600682ad0d0e08340168071002a076c011873d0542005c30f844b04921ad42dd80310cb21cbc00b861f03b6092418f855d053a090c376403188e2057419883b90a7a1484136805d038200c2011c017001a187c1118023007e052c12484bd0f2a02840848045063e1b1c37187fb0402028a022c14b06aa0f8c1e282f5051e1ae201fc659055a00b434382a50a561f74386838f00c61b8c08582e902d1005600680170c3e076c0a580770cb200fc02280970dc6080405282d903fe0bb417b83c509020c941d1801501421ae2052c15f04f61f74309852b09da1c3405181ed0141028e05180e70789028e121828f0dda0e5c36386b9064a0872050c2e505f1025e3ee839300ff0484376404583b601dc32c815f0296112c12486b50b7612f415082ad056e00b415a868701aa07fc038827f0a4a14b429587dd0e2613bc276854f0b5a16cc0c180b700c61b8c0ba86ed072e02fc05e86c7008a04bc1a2803901360f8c3dc808680c70e3c0d683930d8e1bb412183e8807f005c30f800d0296112c1248223007e00643718033005a018c084807f053a1b1c1cd878505ca03b203fc243031101de095814b04c60292035c34507c5018e00c8145055a0adc01682b503fe0b74030c0610222037405180df022a020a02fc14b04ba0acc16d82d7020208cc3b080ff0432030407e4059805a02ea011c291028a02ac1318221063202b416b817b00b2008c187404980fa039201fc00d028a006425a803f04d2085c04b82dc807f0a1c00681450402007c03b810b075a043418a80e2805f0e44175835d0aaa15bc0a081af0eb20b8a015c05506aa2084194400d90b200342e780170d2a1a7c25784430c86018c26e879c80430b0c066400d90b21a7c01f869501a60124010839306ba00ac00b8443005e11c4006823f0336046c0b1805f0506027c035807f02320c040b38281057101fe010835507be0bb41bf80b706520474160813680d715940d4856080bf034c024802b00aa0d5434f82ab018e0eb44138345026500ae00b80d30d3e00bc006823f0d2a1a3c02480210056010c01f404b87361072021c1630a5100ae01086950d1e0bac221819b02360aac06384af0c86058c0d085730ada023c050855f0af2010c0048301078a0f1c24082c3058209cc077806f005601fa021c02106ba0e6c0cd811b07be010c1bf8191016e1b643aa80e100961652024c69f001a197c122803e801b1a54069819b0236005c00680210726143a006c65f0d2a034c0cd811b005e005c34f8471088603dc0d2868f001a00fe2578642801b0a0c02f85cd001a14941c984550e26032c34b402f8d3e0c1c34f84af0c8600fc3da84dd03a608fc069801700d61a3c0178301053a0b0c087402f8d3e12bc321803f09ba005c069823f0f6a074c035868f06aa012404f839300c60bb40178133029213a2017c3df00aa0d541df83430682205424e82ff005e0c6a035c4af0c86012404f880700d6154c0c8855f0db20364004830105be0b0c037804f0406081c2ca40d987260d74257864300c60f7c1bf80b7047100fe34f84ad007d01b616984c4807f1a7c257864300c6005c221869507f6005c0698443033600fc3b8806c807f1a7c257864301a6012403180170886036434b824306b20cac1808127090207cc1e882e5080e1adc347829d00de05cc15f82ff0572106c359803e81b30fc400b404983aa0aac06384d10a8207a414783bd0092002418083c5078e03e408f82df06aa09cc16281110322036208dc4bb097a01b2069c0d30c1504660048301053a0b7c161806e81ff046414081c904f1034e00b80d301fe190c34f811b02fa0c1c1cf812c82371a7c3218843060e046c0af844b013e1e64347812d06aa0e4c34b812784860cac1e281cd0601046e22581f907a21a543b8869704860d64195830109020b9417080150f0a04dc32f868f003a0b0c27e40d38c16034c42180ff895e1a7a069c60b002e112c07f85cf0d3e0aac257864300c60a5c069824306561a3c180835703e6020a07fc69f060e03de2578643018e0aac08d8547002d03b63cd832b0dd9038e1e280e304860232067c2b304b612240c7823481670514156828905ad029616e82d7012f0adc0ff4017802e1bea03bc2870402007c17d403386020b6417681fe802f1a6c17e80170bba00cc0bb865505a20e2403b866f04b60c340c682b305da0b7c07f407780ee0a6400b85dd02ee1954145868505a20e24226842f00c6065412881a50a4a1c4c019819b012e032c374401785fa00cc001866f029608ac13381770caa01dc14586850416033c0f78285053209ec03186af06ca027c10d85810422126c29683c10786118c232855b083e0cac0d285430dd21b0c39b8055093a0d541788089002e02d203bc0b3019e05dc32a803303720dc43f2866f0bba066c03185b5095a1b7c1e585250e261e740d2842f089a) (ReplayFast.packedGroup 6 0xc031802b00e60e3c2e686690086198a00ac1e1005a01c2005c00f0002003400e829300b60484012830d031a0bb403f8813001605f411a81b503e20054244806f01461312005c00d0002009418682ed031a003c0a5809903ce01bc0428059001e0094006814b0132000418682ed031a079c037807d010a01fc1ef821900b6048400b801d05160a4c14c80a703de09ec00586050c8a166c40d8651064e05741ae805100d619240aa80910e1a0f0426480f30769014609086510726204c18582050c9a03a405080b700960144324400b801a000402d8121003a0a640f780170016093c30a861708e20e4c034400b802e0004006801d05160a4c14c80a70416003c0128099061a0bb40c681e700de021403f805b02421dcc1c783ad022e002c0504059840207e41d64025800212b4012404985be0be2012c049001a000400e82930562016c090802480930004256800d001e016c000817d02960b6c0fa801d05260ac403f8017024207bc024816f00b201b4302881b0d4501b614582930532029c106800a80b7005c000800d003a0a4c15082b3056e00b415a82cb059201fc06482b100b602ac03f806d03f2028c154867d027618fa02dc17d00b601861ac84cd024d016e25682930562016c3028615066a185a02dc28b05260a640b7817d0562032405380610aba016a00ec00f0002003403884af003901c604b82f8803b003415982b1001a0004016814d001e0b7404282b3095a01fc064804900da090c00e8357039d01b604e816f0cfa0aa2024c085001a0534000817d03b200040be807f001a005c0a6800f02de01241c783550b9a0aa404a855d0c0900de01b84c4807b0c040a38076806b110c04e85470c7e19f4328400f80020034007801704ce05f412d8261047e110c064806c801f08fc000800d001e0acc12e8255024205f4256802580fe204c04e84c4802b00040fc800d00020acc0908015014201fc08b4015801a0c341a082050566048421e83490b4a0c2401281ce801f000400a8121006a0054180800d04c6000403f84ad02de005c000800d002a0be4007828b04c60a3c176823f019201fc0a5803d00e2028416f811700de01ac230830507aa065c009834710820eb2007c28f05da0034131823f002a0324000807f029600f400b84ad05b2079c0d1808500f201ec00780710142045c03583ad012a0e3c0d385cd055e1812007c27704ea03f400781fa80f70aac08880df075900f6000800d03de00ca00ac001002a00d62578268802b000400684ad059e00b4156823f002e098c00a803d053a01ec09183590656137c0d5807105ca00d42b3864d027e06c203dc00d005a00f414e800104c601fc256823f010500f600a800d04c60324000807f095a0b3416782b5005a0adc15682a1047e005c12182bb00f60aac053803d02dd01ee256823f002e01ac09880710cd21e143314071847e01c411f879510160742038c7950c1100560068263000201fc16382cd059e0ad401682b7055a08fc00b801500e20a7404d83590656049c00e807b09960e0c0a9803b084a024a04dc4ad010703240418095864e1b6c35e839707ed020e26281a50e4501c625682a1048601c40b0407f8886005a038c4ad0192029c01ec03d00c3083406880710c2a0c9c36d85ab0d4e035413f85250a5a1f7438984ef071e0e5c11482270a9e1af405e80bf025e00e41a28185010e0eb404d87b8807b032401e805b814e032406880710c2e16bc32880d502be09fc04f85250a5a0fdc3cc85050e2613bc1c786bf0a9e00e41a28087075a016c1df8105022604ba00ac2ab00c1000600680150002096c067805d8132163c176830c8003005c00680150ce602b400080190bc201fc25e824b0fcd00660a5819c800302b400b800d002a19cc25e82ad005a1a1c0f0820d088600640418095048600042f0824b00b90006095814d0ce612f435a85bb002e013c1ac829d045e0f1425a86c70a660efc00086e2812b00b40f0812b003209ec15b858f088619cc1568687029a12f4376867d03b6013c0158063014a1b1c3718095015e0d1c37686b50b7611c4025800905ca1ae41d9809102ae06cc21181ba815f05341e783c7004e0cf403240958dda1b8c1ae838f0256110c01685bb07be11c4017856106fe02dc10f87168107005c0068015015a006401681e104f60adc22182b5054219cc25e823b0cb2020c121802900ba1782014c359037a097c0144083829a19cc376809503b600ac05286c70b0e1b8a00cc02d03c20adc2c78443029a0ad415682a10ce60c6400c823b0cb21734057838f00c6090c04140ad802e003400a8673047e098413385e1015a02c41cc807e8163151c32c40af8d0e17843f787c50a4a1b1c3898345047a090c13840ad801a00b400a82670bc208fc00b84bd088619f437680ab84860172053c2b90c81020e1ac81bd020e020a052c14d0402018a051c38f09d20772039c14d0bb205c4328802b00c6091435f838f00e5025e16b82d502720d6a03bc14505120b62031c267014d0056006801500ee005c186861f0ce6018c1804077802a187c00b82430dda12ec22582531019018e25e8253089600b402ec023098900fe40686ec80630d5c1f44023871e0fa40ee4015801a005c00a802303b619cc159825d02960b6c30f8471046600c432c87c30f2620dc0f186ed016e))) (q (q (ReplayFast.packedGroup 5 0x16430f8441049e02a418e848106561dc4028401b86aa007c1438036802f008432c80050bc2094425c8439001e011a003c441054d001600e80210d3e005c0038003000a017c0614005800e005c00780050dc61b1c1cd8080800b005c09e800704ba000c007800510261bb437186590c3e0e4c127814e802f1a7c00382b3002e178432c801b0046187c00786e30d8e0e7c229401b801e1b8c2f0839f00a6187c00d82a6802f001c11f85b7002d008e0c880430082015c12d83050ce2012401785f2802f06d43f985c880270a3c14e80d6800f0074003400b811202d2003c021001e0324009865900160ac437186730c3e001c14187c904ca14941c7839b07261c4c36386ed007a02e2003c01b0c3e19cc00786e3002e16042928713098a0e4c0d686ed000e1b1a00bc69f04fe1a1c00b82df0249005e244803280271a7c32c800b0562003c064801700261b8a00bc00f007a1b8c00d82590bc2005c08482e50b2e0cca00bc04500d600b405040138026187a005c00f01921b8c11d81a50015004e0d686c6800f00f401c8597006a013c1728181081602dc00380250026005c011400b8336002a012c02500561ae2019c2ad03fa00ca000c0750001002e005806680b3036c000405180160dba027c16d0001012e0a1800080930ffc000404388ae0002020c5b1000100f621680008073164c000403790a2000201ac485000100c60058598805f0b9c000402b83ae0002013c16b000100960c980008047105c00040218966000200ec4ab0001005e1798000802b116c000400f89620002006c2ad0079002e206800080130a8415b82b50b6600e4392400787560c0c1c640058f1a008416081508003005c0068001001e002c00a8293053200140f7828b014e03440038489019e0b2c0908049105a10c43a0880b006d001e00084ad001a0004007800b00ba001400b819d002a0a4c01680c9000e1d0412180230a8e0c9c0d280310c91001e3a08034800b0004256800d001600040be800f029606740008017001a003c005807f02fa052c001801505320a4c15b82b505920074004812304860d643eb81bd0656137c05a864d000e00140cc82e48013003400b8001001e002c03f801d064e005414982c9005a0adc150817d0006032407a8299014e052c0208471005601cc324804b004a009c0578009068e0b9432683bd01f602340458716804f005c19384710b36192401785610006052c031838f0c7e0834322804f07be0d4c1518435010e02dc013871700ca023c19681030ae61eb429e815902ca102407840258006052c031834d040a02ba00ec02d056e05f400a82930532052c02080610296) (ReplayFast.packedGroup 3 0x140048659001e1b8c00580010dda187c1c980068003000c0004009804200142f084b90cb2094421c8047000a10e42f0865904a212e4006803e800300140a583550012005413380008017052c1aa800904860f1426f80130fc1000602a849d0002002a006c01104860fa406b40098042005c00d81450cb21b8c00f800d0c3e002414f88690dd90026002861f03ee056c127843909720d54339831d030e0824240819f098a1f6428c8393011e1c4c376800903d5003600280170cb2007c25c8355028a000c00a826700aa1274006823b0ce60134044808f0d0e10ec32b8241004e1c2c2f7804a803f001400b801b0dc6)) (q (ReplayFast.packedGroup 2 0x260028007000200ec00582b1001a000400e86c700121bb2006c24306b20e0a005c0070062002c00e823a8017002c01682b50542001413381e104f6000400e86c70ce600a41d7400b84ce0062004c3d70009001e00284b90002001c0ed803104a21cca003c005007617440db81dd0646175a000c01d0042) (ReplayFast.packedGroup 0 0x7434f8021000e00240018031003a187c1278005000200ec00683af0d8d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477102 : (runProg 6 (evenMask 217) (s2477102,get4 s2477102 0) p2477102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h64 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477102 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R Z2485 u128 128),(R Z3979 u63 63)⟩,⟨(R u71 Z368 71),Z1508,Z2806,Z4057⟩,⟨Z652,Z1773,Z3386,(R Z4161 u63 63)⟩,⟨Z917,Z2194,Z3823,Z917⟩⟩,⟨⟨(R u65 Z63 65),(R Z1335 u89 89),Z2619,(R Z3998 u63 63)⟩,⟨Z460,Z1553,(R u57 Z2924 57),(R (R Z4078 u32 32) u63 63)⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),Z3530,(R u71 Z746 71)⟩,⟨Z994,(R u60 Z2243 60),Z3908,Z994⟩⟩,⟨⟨Z141,Z1396,(R u60 Z2656 60),Z4018⟩,⟨Z522,Z1597,(R u57 Z3014 57),(R Z4107 u48 48)⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),Z3620,Z798⟩,⟨Z1032,Z2336,(R Z3938 u63 63),Z1032⟩⟩,⟨⟨Z287,Z1431,(R (R Z2699 u120 120) u124 124),Z4037⟩,⟨Z593,(R u37 (R u1 Z1677 1) 37),Z3319,Z4135⟩,⟨Z880,(R u57 Z2074 57),Z3718,Z880⟩,⟨(R u7 Z1146 7),Z2409,(R Z3958 u62 62),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1239 57),(R u57 Z2493 57),Z3983⟩,⟨(R u65 Z415 65),Z1529,Z2850,(R Z4064 u63 63)⟩,⟨Z699,Z1817,Z3433,Z699⟩,⟨Z940,(R (R Z2220 u105 105) u123 123),Z3861,Z940⟩⟩,⟨⟨(R u65 Z67 65),Z1364,(R (R Z2642 u113 113) u123 123),(R Z4002 u32 32)⟩,⟨Z477,Z1581,(R u57 Z2928 57),Z4086⟩,⟨Z759,(R u101 Z1901 101),Z3566,Z759⟩,⟨Z999,Z2258,Z3919,Z999⟩⟩,⟨⟨Z179,(R u60 Z1403 60),(R u60 Z2661 60),Z4022⟩,⟨Z529,Z1634,(R u57 Z3124 57),(R Z4113 u63 63)⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),Z3658,Z802⟩,⟨(R Z1072 u69 69),Z2359,Z3942,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1444 u124 124),(R u101 Z2742 101),Z4041⟩,⟨Z597,Z1712,Z3328,Z4141⟩,⟨Z892,Z2132,Z3756,Z892⟩,⟨(R u71 Z1167 71),Z2418,Z3962,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1302,(R Z2563 u58 58),Z3988⟩,⟨Z447,Z1538,(R u64 (R u56 Z2867 56) 64),(R Z4068 u32 32)⟩,⟨Z704,Z1850,Z3469,Z704⟩,⟨Z952,Z2225,Z3881,Z952⟩⟩,⟨⟨(R u65 Z71 65),Z1384,(R u56 Z2648 56),Z4008⟩,⟨Z482,Z1585,(R u122 (R u121 Z2980 121) 122),Z4092⟩,⟨Z787,(R u101 Z1932 101),Z3572,Z787⟩,⟨Z1009,Z2267,Z3924,Z1009⟩⟩,⟨⟨Z185,(R u60 Z1410 60),(R u60 (R u56 Z2665 56) 60),Z4026⟩,⟨Z546,Z1643,(R (R Z3208 u125 125) u128 128),Z4120⟩,⟨(R u65 Z840 65),Z2011,Z3670,(R u65 Z840 65)⟩,⟨Z1102,Z2368,Z3947,Z1102⟩⟩,⟨⟨Z334,Z1471,(R u56 Z2766 56),Z4045⟩,⟨Z605,Z1735,Z3339,(R Z4147 u48 48)⟩,⟨Z903,(R Z2142 u58 58),Z3778,Z903⟩,⟨(R u71 Z1174 71),Z2462,Z3968,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1313 u58 58),Z2594,(R Z3992 u48 48)⟩,⟨Z456,Z1542,(R u57 Z2920 57),(R (R Z4072 u32 32) u48 48)⟩,⟨(R u71 Z736 71),Z1865,Z3508,(R u71 Z736 71)⟩,⟨Z969,(R u60 Z2233 60),Z3902,Z969⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1391 u89 89) u123 123),(R u60 (R u56 Z2652 56) 60),Z4012⟩,⟨Z499,Z1590,(R u60 (R u57 Z3001 57) 60),(R Z4102 u63 63)⟩,⟨Z794,(R u101 Z1937 101),Z3579,Z794⟩,⟨Z1021,(R u101 Z2311 101),Z3930,Z1021⟩⟩,⟨⟨Z190,Z1423,Z2683,(R Z4032 u62 62)⟩,⟨Z576,(R Z1656 u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4131 u63 63)⟩,⟨Z871,Z2055,Z3712,Z871⟩,⟨Z1128,Z2375,Z3952,Z1128⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1499 u89 89) u125 125),Z2788,Z4052⟩,⟨Z635,Z1754,Z3373,Z4153⟩,⟨Z909,(R Z2165 u105 105),Z3784,Z909⟩,⟨Z1209,Z2472,(R Z3973 u48 48),Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R Z2486 u128 128),Z3980⟩,⟨(R u71 Z369 71),Z1517,Z2843,(R Z4058 u48 48)⟩,⟨Z670,Z1799,Z3388,(R (R Z4167 u62 62) u63 63)⟩,⟨Z919,(R (R Z2217 u105 105) u123 123),Z3829,Z919⟩⟩,⟨⟨(R u65 Z64 65),Z1341,Z2627,Z3999⟩,⟨Z467,Z1564,(R u57 Z2925 57),Z4080⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z3534,(R u71 Z748 71)⟩,⟨Z995,Z2250,(R Z3909 u32 32),Z995⟩⟩,⟨⟨Z162,Z1397,(R u60 (R u56 Z2658 56) 60),(R Z4019 u32 32)⟩,⟨Z523,Z1598,(R u57 Z3015 57),Z4108⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),Z3632,Z799⟩,⟨Z1051,Z2347,Z3939,Z1051⟩⟩,⟨⟨Z290,Z1432,Z2700,Z4038⟩,⟨Z594,(R u37 (R u1 Z1678 1) 37),Z3321,(R Z4138 u62 62)⟩,⟨Z882,(R u57 Z2080 57),Z3722,Z882⟩,⟨(R u71 Z1161 71),Z2411,(R Z3959 u63 63),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R u57 Z2497 57),(R Z3984 u32 32)⟩,⟨(R u65 Z418 65),Z1530,(R Z2855 u120 120),(R Z4065 u32 32)⟩,⟨Z700,Z1839,Z3437,Z700⟩,⟨Z945,(R Z2221 u123 123),Z3866,Z945⟩⟩,⟨⟨(R u65 Z68 65),Z1365,(R (R Z2644 u113 113) u123 123),Z4004⟩,⟨Z478,Z1582,(R u122 (R u121 Z2977 121) 122),Z4088⟩,⟨Z769,(R u101 (R Z1904 u69 69) 101),Z3568,Z769⟩,⟨Z1000,Z2260,Z3921,Z1000⟩⟩,⟨⟨Z181,(R u60 Z1404 60),(R u60 Z2662 60),Z4023⟩,⟨Z535,Z1635,(R u122 Z3201 122),Z4114⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),Z3661,Z803⟩,⟨(R Z1075 u69 69),Z2365,Z3943,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),Z1468,(R (R Z2748 u113 113) u125 125),Z4042⟩,⟨Z598,Z1726,Z3333,Z4142⟩,⟨Z894,(R Z2138 u58 58),Z3763,Z894⟩,⟨(R u71 Z1169 71),Z2420,Z3963,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1310 u58 58),(R Z2565 u58 58),Z3989⟩,⟨Z450,Z1539,(R u64 (R u56 Z2868 56) 64),(R Z4069 u32 32)⟩,⟨(R u7 Z710 7),Z1856,Z3472,(R u7 Z710 7)⟩,⟨Z958,(R u60 Z2226 60),Z3896,Z958⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1388 u89 89),(R u60 Z2649 60),Z4009⟩,⟨Z490,Z1586,(R u122 (R u121 Z2981 121) 122),Z4094⟩,⟨Z788,(R u101 Z1933 101),Z3574,Z788⟩,⟨Z1017,Z2276,(R Z3926 u48 48),Z1017⟩⟩,⟨⟨Z186,(R u60 Z1414 60),(R u60 Z2667 60),(R Z4027 u48 48)⟩,⟨Z569,Z1653,Z3257,(R Z4128 u62 62)⟩,⟨(R u65 Z843 65),Z2048,Z3707,(R u65 Z843 65)⟩,⟨Z1123,Z2369,Z3948,Z1123⟩⟩,⟨⟨(R u7 Z335 7),Z1475,(R u56 Z2769 56),(R Z4048 u62 62)⟩,⟨Z609,Z1750,Z3351,(R Z4148 u48 48)⟩,⟨Z904,(R Z2143 u58 58),Z3780,Z904⟩,⟨(R u71 Z1175 71),Z2463,Z3970,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1314 u58 58),Z2615,Z3993⟩,⟨Z457,Z1546,(R u57 Z2921 57),(R Z4073 u32 32)⟩,⟨(R u71 Z739 71),Z1866,Z3509,(R u71 Z739 71)⟩,⟨Z970,(R u60 Z2237 60),Z3903,Z970⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1392 u123 123),(R u56 Z2653 56),(R Z4015 u62 62)⟩,⟨Z503,Z1592,(R u60 (R u57 Z3002 57) 60),Z4103⟩,⟨Z795,(R u101 Z1938 101),Z3589,Z795⟩,⟨Z1022,(R u101 Z2317 101),(R Z3935 u62 62),Z1022⟩⟩,⟨⟨Z247,Z1425,Z2689,(R Z4033 u63 63)⟩,⟨Z577,(R Z1657 u128 128),(R (R Z3262 u123 123) u128 128),Z4132⟩,⟨Z875,(R Z2060 u120 120),Z3713,Z875⟩,⟨(R u7 Z1135 7),Z2377,(R Z3953 u48 48),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z364 71),Z1500,Z2798,Z4053⟩,⟨(R Z646 u69 69),Z1761,Z3382,(R Z4156 u62 62)⟩,⟨Z913,Z2179,Z3786,Z913⟩,⟨Z1210,(R Z2482 u128 128),Z3974,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1225,(R Z2487 u128 128),Z3981⟩,⟨(R u71 Z370 71),Z1527,Z2845,Z4059⟩,⟨Z678,Z1813,Z3390,Z678⟩,⟨Z922,(R Z2218 u105 105),Z3830,Z922⟩⟩,⟨⟨(R u65 Z65 65),Z1362,Z2639,Z4000⟩,⟨Z469,Z1565,(R u57 Z2926 57),Z4083⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z3563,(R u71 Z749 71)⟩,⟨Z996,Z2254,(R Z3910 u32 32),Z996⟩⟩,⟨⟨Z163,(R u60 Z1398 60),(R u56 Z2659 56),Z4020⟩,⟨Z525,Z1600,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z4109⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),Z3633,Z800⟩,⟨Z1058,Z2356,Z3940,Z1058⟩⟩,⟨⟨(R Z298 u69 69),Z1434,(R u101 Z2729 101),Z4039⟩,⟨Z595,(R u101 (R u65 Z1692 65) 101),Z3322,(R Z4139 u63 63)⟩,⟨Z883,Z2117,Z3724,Z883⟩,⟨(R u71 Z1163 71),Z2414,Z3960,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1248 57),Z2541,Z3986⟩,⟨(R u65 Z424 65),Z1536,(R Z2856 u120 120),(R Z4066 u32 32)⟩,⟨Z701,Z1842,Z3439,Z701⟩,⟨Z947,(R (R Z2222 u105 105) u123 123),Z3868,Z947⟩⟩,⟨⟨(R u65 Z69 65),Z1366,(R (R Z2646 u113 113) u123 123),Z4005⟩,⟨Z479,Z1583,(R u122 (R u121 Z2978 121) 122),(R Z4090 u48 48)⟩,⟨(R (R Z782 u32 32) u48 48),Z1905,Z3569,(R (R Z782 u32 32) u48 48)⟩,⟨Z1002,Z2262,Z3922,Z1002⟩⟩,⟨⟨Z182,Z1408,Z2663,Z4024⟩,⟨Z538,Z1637,(R u122 Z3203 122),Z4115⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),Z3663,Z804⟩,⟨Z1076,Z2366,Z3944,Z1076⟩⟩,⟨⟨(R u71 Z330 71),Z1469,Z2753,(R Z4043 u48 48)⟩,⟨Z599,Z1729,Z3335,(R Z4145 u62 62)⟩,⟨Z897,(R Z2140 u58 58),Z3775,Z897⟩,⟨(R u71 Z1171 71),Z2427,(R Z3965 u32 32),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1311 u58 58),(R Z2567 u58 58),Z3990⟩,⟨Z452,Z1540,(R u64 (R u56 Z2874 56) 64),(R Z4070 u32 32)⟩,⟨(R u7 Z713 7),Z1857,Z3498,(R u7 Z713 7)⟩,⟨Z961,Z2227,Z3898,Z961⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1389 u89 89) u123 123),Z2650,(R Z4010 u48 48)⟩,⟨Z491,Z1588,(R u122 (R u121 Z2982 121) 122),(R Z4099 u62 62)⟩,⟨Z790,(R u101 Z1935 101),Z3577,Z790⟩,⟨Z1018,Z2299,Z3927,Z1018⟩⟩,⟨⟨Z187,Z1421,Z2676,Z4028⟩,⟨Z570,(R Z1654 u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4129 u62 62)⟩,⟨(R u65 Z849 65),Z2050,Z3708,(R u65 Z849 65)⟩,⟨Z1125,Z2370,Z3949,Z1125⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1495 u89 89) u125 125),Z2772,(R Z4049 u63 63)⟩,⟨Z629,Z1751,Z3352,(R (R Z4151 u48 48) u62 62)⟩,⟨Z905,Z2154,Z3782,Z905⟩,⟨Z1182,Z2465,Z3971,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1331,Z2616,Z3994⟩,⟨Z458,Z1547,(R u57 Z2922 57),(R Z4074 u32 32)⟩,⟨(R u71 Z742 71),Z1868,Z3512,(R u71 Z742 71)⟩,⟨Z973,Z2238,Z3904,Z973⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1393 u89 89) u123 123),(R u56 Z2654 56),(R Z4016 u63 63)⟩,⟨Z509,Z1594,(R u60 (R u57 Z3003 57) 60),Z4105⟩,⟨Z796,(R u101 Z1940 101),Z3593,Z796⟩,⟨Z1025,(R (R Z2325 u105 105) u125 125),(R Z3936 u62 62),Z1025⟩⟩,⟨⟨Z267,Z1426,(R (R Z2694 u120 120) u124 124),Z4034⟩,⟨Z579,(R Z1658 u128 128),Z3317,(R Z4133 u48 48)⟩,⟨Z877,(R u57 Z2067 57),Z3715,Z877⟩,⟨(R u7 Z1137 7),Z2380,Z3954,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1505,Z2799,Z4055⟩,⟨(R Z647 u69 69),Z1763,Z3384,(R Z4157 u63 63)⟩,⟨Z914,Z2191,Z3789,Z914⟩,⟨Z1213,Z2483,Z3975,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1231 u120 120),(R u57 Z2490 57),Z3982⟩,⟨Z386,Z1528,Z2847,(R Z4063 u62 62)⟩,⟨Z697,Z1814,Z3432,Z697⟩,⟨Z926,(R (R Z2219 u105 105) u123 123),Z3854,Z926⟩⟩,⟨⟨(R u65 Z66 65),Z1363,(R (R Z2641 u113 113) u123 123),Z4001⟩,⟨Z470,Z1580,(R u57 Z2927 57),Z4085⟩,⟨(R u71 Z751 71),(R u101 Z1899 101),Z3564,(R u71 Z751 71)⟩,⟨Z997,Z2256,Z3916,Z997⟩⟩,⟨⟨Z164,Z1402,(R u56 Z2660 56),Z4021⟩,⟨Z526,Z1633,(R u57 Z3123 57),(R Z4112 u62 62)⟩,⟨Z801,(R u37 (R u7 Z1974 7) 37),Z3653,Z801⟩,⟨(R Z1070 u69 69),Z2358,Z3941,(R Z1070 u69 69)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1437,(R u101 Z2736 101),Z4040⟩,⟨Z596,(R u101 (R u65 Z1698 65) 101),Z3327,(R Z4140 u48 48)⟩,⟨Z891,Z2126,Z3738,Z891⟩,⟨(R u71 Z1165 71),Z2415,Z3961,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R Z2562 u58 58),Z3987⟩,⟨Z440,Z1537,(R u56 Z2863 56),(R Z4067 u32 32)⟩,⟨Z702,Z1844,Z3456,Z702⟩,⟨Z948,Z2223,Z3875,Z948⟩⟩,⟨⟨(R u65 Z70 65),Z1367,Z2647,Z4006⟩,⟨Z481,Z1584,(R u122 (R u121 Z2979 121) 122),Z4091⟩,⟨(R (R Z783 u32 32) u48 48),(R u37 Z1910 37),Z3570,(R (R Z783 u32 32) u48 48)⟩,⟨Z1008,Z2264,Z3923,Z1008⟩⟩,⟨⟨Z184,(R u60 Z1409 60),(R u60 (R u56 Z2664 56) 60),Z4025⟩,⟨Z545,Z1638,Z3204,Z4116⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z2000 71) 101),Z3665,(R u1 Z814 1)⟩,⟨Z1101,Z2367,(R Z3945 u32 32),Z1101⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1470,Z2760,Z4044⟩,⟨Z602,Z1732,Z3337,(R Z4146 u63 63)⟩,⟨Z902,(R Z2141 u58 58),Z3776,Z902⟩,⟨(R u71 Z1172 71),Z2434,Z3967,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1312 u58 58),(R Z2590 u113 113),Z3991⟩,⟨Z453,Z1541,(R u56 Z2882 56),(R Z4071 u32 32)⟩,⟨(R u7 Z722 7),Z1861,Z3505,(R u7 Z722 7)⟩,⟨Z964,(R u60 Z2231 60),Z3900,Z964⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1390 u89 89) u123 123),Z2651,Z4011⟩,⟨Z493,Z1589,(R (R u122 Z2998 122) u124 124),(R Z4100 u62 62)⟩,⟨Z791,(R u101 Z1936 101),Z3578,Z791⟩,⟨Z1020,(R u101 Z2304 101),Z3928,Z1020⟩⟩,⟨⟨Z189,Z1422,Z2677,Z4029⟩,⟨Z575,(R Z1655 u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4130 u63 63)⟩,⟨Z864,Z2052,Z3710,Z864⟩,⟨Z1126,Z2371,Z3951,Z1126⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1496 u89 89) u125 125),Z2786,(R Z4050 u32 32)⟩,⟨Z632,Z1752,Z3353,(R (R Z4152 u48 48) u63 63)⟩,⟨Z906,Z2161,Z3783,Z906⟩,⟨(R u56 Z1195 56),Z2466,Z3972,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u122 Z1333 122),Z2618,(R Z3997 u62 62)⟩,⟨Z459,Z1551,(R u57 Z2923 57),(R (R Z4077 u32 32) u62 62)⟩,⟨(R u71 Z745 71),Z1869,Z3515,(R u71 Z745 71)⟩,⟨Z992,(R u60 Z2239 60),Z3906,Z992⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1394,(R u60 Z2655 60),Z4017⟩,⟨Z512,Z1595,(R u57 Z3013 57),Z4106⟩,⟨Z797,(R u101 Z1941 101),Z3613,Z797⟩,⟨Z1028,Z2329,(R Z3937 u63 63),Z1028⟩⟩,⟨⟨(R Z269 u5 5),Z1428,(R (R Z2695 u120 120) u124 124),(R Z4035 u32 32)⟩,⟨Z588,(R u37 (R u1 Z1666 1) 37),Z3318,Z4134⟩,⟨Z879,(R u57 Z2070 57),Z3716,Z879⟩,⟨(R u7 Z1141 7),Z2382,Z3955,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1506,(R Z2802 u120 120),Z4056⟩,⟨(R Z651 u69 69),Z1765,Z3385,(R Z4160 u62 62)⟩,⟨Z915,Z2193,Z3792,Z915⟩,⟨Z1219,(R Z2484 u128 128),(R Z3978 u62 62),Z1219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477102 ok2477102)
