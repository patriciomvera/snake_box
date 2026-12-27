import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 125356540198966) (lf 141841429446662) (lf 141841429446662)) (lf 9076653869361651925142) (lf 140202833862815) (lf 17114816747)) (node (node (lf 11879587985) (lf 16913072200) (lf 11879587985) (lf 11879587985)) (lf 1614019) (lf 9076870068535266394310) (lf 3482023)) (node (lf 1335331) (lf 14832771277) (lf 139104396091627) (lf 3391845)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 2007251) (lf 11275534376))) (node (node (node (lf 13221798021) (lf 15436562534) (lf 13221798021) (lf 13221798021)) (lf 1116994424628641944) (lf 141302345474257) (lf 69827243663423)) (node (node (lf 118209782161559) (lf 2064591) (lf 118209782161559) (lf 118209782161559)) (lf 125908377182341) (lf 57731273269289) (lf 3211559)) (node (lf 125905692565637) (lf 1712209) (lf 8855504637150434525356) (lf 3252619)) (node (lf 11879702695) (lf 119311441764505) (lf 16980549861) (lf 16644243576))) (node (node (node (lf 92919001325701) (lf 16644571256) (lf 92919001325701) (lf 92919001325701)) (lf 106115691372719) (lf 15369789603) (lf 141304359002353)) (node (node (lf 972878685320454280) (lf 139652339056726) (lf 972878685320454280) (lf 972878685320454280)) (lf 44535120453641) (lf 132506789404873) (lf 3350935)) (node (lf 127005875314855) (lf 132506252353681) (lf 140203773485287) (lf 11275395112)) (node (lf 132503030849709) (lf 1794139) (lf 16712130775) (lf 126455112319016))) (node (node (node (lf 1433745) (lf 16107044931) (lf 1433745) (lf 1433745)) (lf 141300197744825) (lf 9003074085041038983332) (lf 141303956119745)) (node (node (lf 10671579287) (lf 136355548954736) (lf 10671579287) (lf 10671579287)) (lf 745551) (lf 8855486620552901755048) (lf 3342673)) (node (lf 97318121808009) (lf 119311307530437) (lf 132507192074417) (lf 1736711)) (node (lf 12282388627) (lf 139103322218701) (lf 141303956185273) (lf 15302230116)))) (node (node (node (node (lf 1597573) (lf 16912924726) (lf 1597573) (lf 1597573)) (lf 106115288719529) (lf 9371954918371161129118) (lf 16846119099)) (node (node (lf 12013723795) (lf 14362001487) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 9076870068535266164902) (lf 3227913)) (node (lf 12013838499) (lf 13758931085) (lf 139104127639725) (lf 3424615)) (node (lf 1062946280693907620) (lf 9076798002144061571222) (lf 2023635) (lf 1573016))) (node (node (node (lf 319495) (lf 17047175294) (lf 319495) (lf 319495)) (lf 1126004372998078618) (lf 9445746397716005191840) (lf 14093884496544902398014)) (node (node (lf 6715326495144419672198) (lf 15034122336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8412670172895966150788) (lf 66527500738633) (lf 3522857)) (node (lf 1368103) (lf 62128917192777) (lf 69826572574823) (lf 3449251)) (node (lf 16040452267) (lf 119311441666201) (lf 8523817079) (lf 100066832859176))) (node (node (node (lf 110511187435657) (lf 647235) (lf 110511187435657) (lf 110511187435657)) (lf 140200686117023) (lf 8634112179769926238370) (lf 141304358969569)) (node (node (lf 119857371898002) (lf 136354475212896) (lf 119857371898002) (lf 119857371898002)) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3342661)) (node (lf 8486285992611741450374) (lf 8855446076609906966672) (lf 8855513644349823500462) (lf 12214919222)) (node (lf 106114751766697) (lf 16846135515) (lf 17114783927) (lf 139649252048936))) (node (node (node (lf 1695903) (lf 2064451) (lf 1695903) (lf 1695903)) (lf 141300197695649) (lf 108203214782563847118798886) (lf 9482770504547611443392)) (node (node (lf 14966579351) (lf 139654620758136) (lf 14966579351) (lf 14966579351)) (lf 1794253) (lf 1925227) (lf 3473751)) (node (lf 6789194545579406164104) (lf 990910679573217476) (lf 8892402629997261095088) (lf 15033491552)) (node (lf 1499191) (lf 1826911) (lf 9445854497302812360888) (lf 2064556)))) (node (node (node (node (lf 1597587) (lf 1597626) (lf 1597587) (lf 1597587)) (lf 136901614297257) (lf 1585320401457315920) (lf 9445872513900345131228)) (node (node (lf 47832447049751) (lf 15301640271) (lf 47832447049751) (lf 47832447049751)) (lf 117111747322053) (lf 66527500755045) (lf 3244303)) (node (lf 15235113123) (lf 663631) (lf 139104396091597) (lf 3211631)) (node (lf 1062946280693858444) (lf 1777753) (lf 2056371) (lf 1245263))) (node (node (node (lf 1368199) (lf 1572943) (lf 1368199) (lf 1368199)) (lf 1564735) (lf 1859683) (lf 140203773386943)) (node (node (lf 119307817394327) (lf 16644735096) (lf 119307817394327) (lf 119307817394327)) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3326257)) (node (lf 56628540153895) (lf 101553310987325458780586000) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 8781505959783715651750) (lf 123709622493337) (lf 8523800679) (lf 13087604776))) (node (node (node (lf 7379454313395251101828) (lf 1736771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 140200551866543) (lf 1603338648727339076) (lf 141304224751857)) (node (node (lf 4228112407) (lf 131956697071716) (lf 4228112407) (lf 4228112407)) (lf 128106595147913) (lf 136904835899593) (lf 3342663)) (node (lf 1333122667527872550) (lf 14430150867) (lf 1974385) (lf 1572999)) (node (lf 132504104607917) (lf 14967070875) (lf 2039929) (lf 1409091))) (node (node (node (lf 3288473609) (lf 13422420040) (lf 3288473609) (lf 3288473609)) (lf 1153027620231053472) (lf 131407277777123) (lf 3219847)) (node (lf 123705863954585) (lf 1794243) (lf 16040943843) (lf 3318163)) (node (lf 8560118009301034107016) (lf 1098999269854716100) (lf 1007735) (lf 16107044871)) (node (lf 105015777091735) (lf 53332690001951) (lf 9445854496202495295672) (lf 12214362166)))) (node (node (node (node (lf 11074084997) (lf 1736890) (lf 11074084997) (lf 11074084997)) (lf 136902151184537) (lf 193520556769360) (lf 1139548161054703836)) (node (node (lf 100615582834835) (lf 16107823216) (lf 100615582834835) (lf 100615582834835)) (lf 117111478853765) (lf 62129454243913) (lf 3277079)) (node (lf 125905692565667) (lf 1712335) (lf 139104127590573) (lf 3457393)) (node (lf 7449485359) (lf 66526963769417) (lf 9224480056518695862450) (lf 15033630816))) (node (node (node (lf 1188972292932182022) (lf 15033958496) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 106115691405495) (lf 7181492323) (lf 9445881521099197104318)) (node (node (lf 972865490711134344) (lf 126458199326806) (lf 972865490711134344) (lf 972865490711134344)) (lf 8486430125394151096454) (lf 136904835916005) (lf 3473719)) (node (lf 100616656707747) (lf 132505178579089) (lf 132507192090799) (lf 3383707)) (node (lf 1369121227842846736) (lf 123709622395033) (lf 7986798647) (lf 14228455464))) (node (node (node (lf 647215) (lf 15033172035) (lf 647215) (lf 647215)) (lf 7084410014100092207262) (lf 9003074085041039229092) (lf 141304224686273)) (node (node (lf 10805829787) (lf 131956831289446) (lf 10805829787) (lf 10805829787)) (lf 8560262138234951729288) (lf 136905372803241) (lf 3195211)) (node (lf 92919941079177) (lf 14430134419) (lf 13577312605488242360368) (lf 647175)) (node (lf 132503030800529) (lf 139103322218715) (lf 1693419988264484952) (lf 1695916))) (node (node (node (lf 10805715085) (lf 125357748158536) (lf 10805715085) (lf 10805715085)) (lf 565315) (lf 128108608413863) (lf 3285391)) (node (lf 123708011454617) (lf 5436448837) (lf 9224444023324234498218) (lf 3473761)) (node (lf 129205167038635) (lf 103367511432038939215151174) (lf 1666398940256026706) (lf 2064391)) (node (lf 105015642742935) (lf 123710025195735) (lf 17114833147) (lf 13893025846))))) (node (node (node (node (node (lf 1106053) (lf 126456051843126) (lf 1106053) (lf 1106053)) (lf 9076626847213796245654) (lf 140202699612375) (lf 17114816731)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 1630403) (lf 9076870068535266394278) (lf 3547567)) (node (lf 1306097770826088483) (lf 15906513101) (lf 132507057873069) (lf 3457381)) (node (lf 1053944579064422562) (lf 119311441649815) (lf 2007219) (lf 1409176))) (node (node (node (lf 882795696314450053) (lf 16107651184) (lf 882795696314450053) (lf 882795696314450053)) (lf 105015911211163) (lf 123709890896033) (lf 69826438225983)) (node (node (lf 100615985488019) (lf 17046683727) (lf 100615985488019) (lf 100615985488019)) (lf 8412670172896167502018) (lf 66528037642341) (lf 3309863)) (node (lf 1026915284316102818) (lf 53331750395977) (lf 9298240007367613317292) (lf 3375481)) (node (lf 16040468655) (lf 136904298930391) (lf 16980549845) (lf 2064536))) (node (node (node (lf 110511187370117) (lf 2064576) (lf 110511187370117) (lf 110511187370117)) (lf 106115691372703) (lf 15772475619) (lf 141304359002337)) (node (node (lf 102815008776339) (lf 125359358771296) (lf 102815008776339) (lf 102815008776339)) (lf 48933166948361) (lf 132506789404841) (lf 3547567)) (node (lf 127005875298467) (lf 8855446076609906966728) (lf 131407411994799) (lf 1409031)) (node (lf 106114751783081) (lf 1558312547588464722) (lf 16712130743) (lf 131952670539816))) (node (node (node (lf 1302663) (lf 16107724912) (lf 1302663) (lf 1302663)) (lf 141300197744817) (lf 1892455) (lf 141303419248833)) (node (node (lf 12819095707) (lf 16913399920) (lf 12819095707) (lf 12819095707)) (lf 12175328519692063703106) (lf 9150634525732254580904) (lf 3277139)) (node (lf 128104984289445) (lf 121510330785989) (lf 141303419314353) (lf 1736839)) (node (lf 12550824099) (lf 139103053717709) (lf 141303956054201) (lf 15436447846)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 106115288719513) (lf 9371954918370892693662) (lf 141304224768221)) (node (node (lf 14161240211) (lf 14362992726) (lf 14161240211) (lf 14161240211)) (lf 55530505183301) (lf 9076870067985174806694) (lf 3326217)) (node (lf 15235063971) (lf 15906611405) (lf 139104396091621) (lf 3457383)) (node (lf 8707655931444491223180) (lf 9076770979996205891734) (lf 2023603) (lf 1245251))) (node (node (node (lf 581639) (lf 1572931) (lf 581639) (lf 581639)) (lf 1126004372998013082) (lf 9445746397716005126304) (lf 14093884496544365527102)) (node (node (lf 7895918115861830975622) (lf 15302557796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1630279) (lf 66527500738601) (lf 3195179)) (node (lf 30239321546787) (lf 53331750363153) (lf 62129856897071) (lf 3473785)) (node (lf 12819226791) (lf 136903762043033) (lf 8121147495) (lf 12483625000))) (node (node (node (lf 110512261177481) (lf 1695811) (lf 110512261177481) (lf 110512261177481)) (lf 105015911309487) (lf 1876069) (lf 141304358969537)) (node (node (lf 119859250970779) (lf 16913268832) (lf 119859250970779) (lf 119859250970779)) (lf 99135754527527676485861384) (lf 136905372803301) (lf 3211591)) (node (lf 8486322024707295297670) (lf 1728595) (lf 9372026984762365821102) (lf 1523719)) (node (lf 97318390276241) (lf 14832853147) (lf 16577781975) (lf 12215222326))) (node (node (node (lf 1695919) (lf 2064579) (lf 1695919) (lf 1695919)) (lf 869299194036617376) (lf 108203214755541699262988326) (lf 3162371)) (node (node (lf 14966841503) (lf 17047715966) (lf 14966841503) (lf 14966841503)) (lf 1925325) (lf 16040960235) (lf 3490135)) (node (lf 8560118009301034123428) (lf 1098999269854716114) (lf 9445818464107209818288) (lf 15301640199)) (node (lf 1396180759832092710) (lf 53332690034775) (lf 9445854497302812229816) (lf 17047060606)))) (node (node (node (node (lf 1597603) (lf 13423296584) (lf 1597603) (lf 1597603)) (lf 136901614297241) (lf 193520556818520) (lf 1153060609606975724)) (node (node (lf 1252030385236402182) (lf 15302516836) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 125907840344261) (lf 57731273498697) (lf 3260687)) (node (lf 8338730055520019054755) (lf 647239) (lf 139104396091565) (lf 3285391)) (node (lf 1433647) (lf 53332287348809) (lf 1859795) (lf 1695896))) (node (node (node (lf 1630343) (lf 1695936) (lf 1630343) (lf 1630343)) (lf 69823216672815) (lf 6913040483) (lf 9445881521099734106334)) (node (node (lf 119307280507017) (lf 2064596) (lf 119307280507017) (lf 119307280507017)) (lf 98531217821735768159698950) (lf 62129453998121) (lf 3359031)) (node (lf 56628540137507) (lf 123709085556937) (lf 110621361574202983892762670) (lf 3219847)) (node (lf 1450033) (lf 136903762026697) (lf 8523800663) (lf 109962437656616))) (node (node (node (lf 112159850864772) (lf 1736899) (lf 112159850864772) (lf 112159850864772)) (lf 140200551866527) (lf 1603340847951945796) (lf 141304224751841)) (node (node (lf 6375596055) (lf 136354743648356) (lf 6375596055) (lf 6375596055)) (lf 8560262142083443769540) (lf 136904835899561) (lf 3424585)) (node (lf 1333122667058085896) (lf 14698586323) (lf 62129856946225) (lf 1105987)) (node (lf 132503030833297) (lf 14698569883) (lf 1693419988264484952) (lf 1597612))) (node (node (node (lf 5435957257) (lf 13893173320) (lf 5435957257) (lf 5435957257)) (lf 9445602264933327044768) (lf 135805726957799) (lf 3227907)) (node (lf 123708011454623) (lf 1925315) (lf 16846282987) (lf 3375457)) (node (lf 163834346455083) (lf 1761367) (lf 1007715) (lf 16107233392)) (node (lf 135802505339063) (lf 69825498701855) (lf 2056315) (lf 13087719478)))) (node (node (node (node (lf 13221568645) (lf 14362820694) (lf 13221568645) (lf 13221568645)) (lf 136901614182553) (lf 123710025212113) (lf 1153060609204256988)) (node (node (lf 118207768879251) (lf 16643981391) (lf 118207768879251) (lf 118207768879251)) (lf 125907571875973) (lf 62129454243881) (lf 3326231)) (node (lf 95119098552453) (lf 1695943) (lf 130307497500845) (lf 3482023)) (node (lf 4228243499) (lf 123709622509781) (lf 16980582645) (lf 15302066276))) (node (node (node (lf 1188989885118226438) (lf 15302393956) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 106115691405487) (lf 6913024035) (lf 9445881518900173848766)) (node (node (lf 972878685320454294) (lf 131955757547606) (lf 972878685320454294) (lf 972878685320454294)) (lf 8486466157489704943750) (lf 128108608659657) (lf 3506487)) (node (lf 127004935774371) (lf 132506252353737) (lf 140203907735783) (lf 3441023)) (node (lf 1369155862660497424) (lf 136904298930329) (lf 7986667575) (lf 117659019165736))) (node (node (node (lf 9961593105864873607174) (lf 15033983072) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9371810785588483047582) (lf 8707908163813707907236) (lf 141304224555201)) (node (node (lf 10805829783) (lf 136354877866086) (lf 10805829783) (lf 10805829783)) (lf 8560262142083443769480) (lf 132506789159081) (lf 3244363)) (node (lf 128104447402149) (lf 14698569875) (lf 13577312604388730732592) (lf 1695751)) (node (lf 132504104607889) (lf 139103053766869) (lf 206716307046488) (lf 1736876))) (node (node (node (lf 11879456909) (lf 126457259802696) (lf 11879456909) (lf 11879456909)) (lf 581699) (lf 127008828350631) (lf 3326211)) (node (lf 123708011454609) (lf 7315529805) (lf 1941613) (lf 3490145)) (node (lf 102816082649251) (lf 103367511432038939215151126) (lf 2023669) (lf 2064519)) (node (lf 135802505322647) (lf 140202833862875) (lf 16980599019) (lf 14228570166))))) (node (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (lf 9076653869361651826838) (lf 140202699579551) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 1736783) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1728707) (lf 8781695141208057757862) (lf 3383707)) (node (lf 11208532131) (lf 14832738501) (lf 139104127639781) (lf 3359079)) (node (lf 130304007577771) (lf 9076798002144061571270) (lf 2056439) (lf 12215058486))) (node (node (node (lf 73735) (lf 16644522104) (lf 73735) (lf 73735)) (lf 855786745484361882) (lf 123709622460577) (lf 14093884496544902529118)) (node (node (lf 118209782145171) (lf 17047347326) (lf 118209782145171) (lf 118209782145171)) (lf 7822338331541218279556) (lf 62129454227529) (lf 3375401)) (node (lf 1026913085091496068) (lf 62128917192781) (lf 1957999) (lf 3408249)) (node (lf 11745452199) (lf 123709622509721) (lf 16443547861) (lf 17046896766))) (node (node (node (lf 110512261111941) (lf 17047224446) (lf 110512261111941) (lf 110512261111941)) (lf 140200686117047) (lf 15504007331) (lf 141304359002305)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 99135754527527676485877828) (lf 136904835915977) (lf 3178821)) (node (lf 127005875364007) (lf 8265082710607389065360) (lf 140203773452463) (lf 1409159)) (node (lf 132503030849705) (lf 14967087323) (lf 17114783975) (lf 136350717116456))) (node (node (node (lf 1433735) (lf 16643981379) (lf 1433735) (lf 1433735)) (lf 141300197744801) (lf 61029808136231) (lf 9482770506747171700960)) (node (node (lf 14966579355) (lf 139654083887216) (lf 14966579355) (lf 14966579355)) (lf 1695949) (lf 9150666052579047833768) (lf 3359063)) (node (lf 128104447385737) (lf 121510599237829) (lf 9445818464107210014928) (lf 14362402902)) (node (lf 12550824083) (lf 1008927827197329612) (lf 136904835801273) (lf 16107536496)))) (node (node (node (node (lf 1335431) (lf 1573050) (lf 1335431) (lf 1335431)) (lf 136902151184567) (lf 9371950412022486253726) (lf 141304224719085)) (node (node (lf 945853788618670227) (lf 15033172047) (lf 945853788618670227) (lf 945853788618670227)) (lf 1459208065542299714) (lf 1908841) (lf 3162383)) (node (lf 11476983971) (lf 14832738445) (lf 132507057823949) (lf 3506535)) (node (lf 1062946280693907596) (lf 9076798002144061472918) (lf 2056419) (lf 1597592))) (node (node (node (lf 1122439) (lf 1597632) (lf 1122439) (lf 1122439)) (lf 1126002723126591642) (lf 9445746397715736690848) (lf 14093884494345342271550)) (node (node (lf 7896026205551422750854) (lf 15436775526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 56630687899719) (lf 57731139051561) (lf 3178801)) (node (lf 30239724216359) (lf 62127843385361) (lf 69826572574767) (lf 3506553)) (node (lf 16040452263) (lf 123709622493385) (lf 8121147479) (lf 12886278184))) (node (node (node (lf 110512261243017) (lf 1597519) (lf 110512261243017) (lf 110512261243017)) (lf 105015911309471) (lf 13134568226422340206660) (lf 141304358904001)) (node (node (lf 119859250946194) (lf 139653010145376) (lf 119859250946194) (lf 119859250946194)) (lf 110514274869385) (lf 132506789388489) (lf 3227975)) (node (lf 1384489) (lf 6107619411) (lf 9372026984762097385646) (lf 1523847)) (node (lf 132503030833321) (lf 14967070931) (lf 16577781943) (lf 1523884))) (node (node (node (lf 927837191354318982) (lf 17046683715) (lf 927837191354318982) (lf 927837191354318982)) (lf 1153027620231119024) (lf 108203214782563847118569510) (lf 3187075)) (node (lf 8191210140627843104918) (lf 1794255) (lf 15906726115) (lf 3359067)) (node (lf 8560118005452542083208) (lf 1098997070630109380) (lf 9445818464106941382832) (lf 15301927012)) (node (lf 1396180759832092694) (lf 69825498701915) (lf 9187586568371679461560) (lf 12483739702)))) (node (node (node (node (lf 873787397950718084) (lf 1523791) (lf 873787397950718084) (lf 873787397950718084)) (lf 106115288604825) (lf 193520556818512) (lf 1153060609606975708)) (node (node (lf 1252047977422446598) (lf 15436734566) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 112713432342661) (lf 57731273498665) (lf 3293455)) (node (lf 95119098552483) (lf 778319) (lf 132507057627309) (lf 3342703)) (node (lf 3288719399) (lf 66526963769431) (lf 1859763) (lf 1736856))) (node (node (node (lf 1122313) (lf 1736896) (lf 1122313) (lf 1122313)) (lf 69823216672799) (lf 7181475939) (lf 9445881521099734106302)) (node (node (lf 119309428007049) (lf 17047388286) (lf 119309428007049) (lf 119309428007049)) (lf 127008023060679) (lf 66527500509225) (lf 3408183)) (node (lf 56628540203047) (lf 132505178579145) (lf 132507192090855) (lf 3416479)) (node (lf 62125695688745) (lf 119311307448473) (lf 8523800631) (lf 11274936360))) (node (node (node (lf 112161729912964) (lf 14362001475) (lf 112161729912964) (lf 112161729912964)) (lf 140200551833775) (lf 130307497435301) (lf 141304224751809)) (node (node (lf 6375858207) (lf 16913301604) (lf 6375858207) (lf 6375858207)) (lf 7969930299079227113608) (lf 128108474212521) (lf 3490121)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 13577312605488510992464) (lf 1597575)) (node (lf 106114751733905) (lf 16846119067) (lf 206716307161192) (lf 13423181896))) (node (node (node (lf 5436219409) (lf 14228717640) (lf 5436219409) (lf 5436219409)) (lf 1153027619828400288) (lf 131407277777095) (lf 3252619)) (node (lf 106113677861009) (lf 1925339) (lf 16040943787) (lf 3408225)) (node (lf 102816082665643) (lf 47834326425623) (lf 1007699) (lf 16643981319)) (node (lf 105015642841239) (lf 69825364451415) (lf 8523833451) (lf 109963377180726)))) (node (node (node (node (lf 11074117765) (lf 15033909344) (lf 11074117765) (lf 11074117765)) (lf 864792845495894168) (lf 123710025179297) (lf 2089087)) (node (node (lf 100615985504407) (lf 16644694136) (lf 100615985504407) (lf 100615985504407)) (lf 125908377247941) (lf 66527500755017) (lf 3522847)) (node (lf 125905692598437) (lf 1827023) (lf 139104127393965) (lf 3359091)) (node (lf 7449468967) (lf 119311441764553) (lf 16712114405) (lf 15436284006))) (node (node (node (lf 84122371432581) (lf 15436611686) (lf 84122371432581) (lf 84122371432581)) (lf 106115691405471) (lf 15504023779) (lf 9408965512754617893054)) (node (node (lf 972878684850667656) (lf 136353804124246) (lf 972878684850667656) (lf 972878684850667656)) (lf 1646665) (lf 128108608659625) (lf 3522871)) (node (lf 100617059377319) (lf 123709085524113) (lf 132507192058031) (lf 1245191)) (node (lf 97318524526761) (lf 136903761928345) (lf 17114800375) (lf 123156577386536))) (node (node (node (lf 1187975) (lf 15302418532) (lf 1187975) (lf 1187975)) (lf 9371806279240076607646) (lf 9003056068993060733092) (lf 141303956250849)) (node (node (lf 12819112095) (lf 16913317990) (lf 12819112095) (lf 12819112095)) (lf 8560262142083443753096) (lf 136904835670185) (lf 3260747)) (node (lf 97318121824393) (lf 8043744303020015894674) (lf 132507192107241) (lf 1105999)) (node (lf 12550856883) (lf 123709890928845) (lf 141303956299993) (lf 14362706006))) (node (node (node (lf 10805715081) (lf 131954818023496) (lf 10805715081) (lf 10805715081)) (lf 680003) (lf 135805726941383) (lf 3350935)) (node (lf 1008894837821472912) (lf 7315497029) (lf 62129722712165) (lf 3514795)) (node (lf 129205167055019) (lf 103367511405016791359471638) (lf 2056437) (lf 17046683655)) (node (lf 7010591510958326464662) (lf 140202833862871) (lf 16980599003) (lf 117659958689846))))) (node (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (lf 9076653868811560468630) (lf 8265145767599913156766) (lf 16846250171)) (node (node (lf 10403111059) (lf 1736911) (lf 10403111059) (lf 10403111059)) (lf 1859779) (lf 9076843046387410583718) (lf 3211529)) (node (lf 11476967587) (lf 15906480325) (lf 130307900350637) (lf 3408231)) (node (lf 792728653582860428) (lf 8191327264458147414166) (lf 2023651) (lf 1523864))) (node (node (node (lf 188423) (lf 2064570) (lf 188423) (lf 188423)) (lf 1126004372998078634) (lf 9445746397716005191888) (lf 14093884496544902529086)) (node (node (lf 118209782210711) (lf 14363033686) (lf 118209782210711) (lf 118209782210711)) (lf 8412634141899923931268) (lf 62129454227497) (lf 3457321)) (node (lf 1026915284316102788) (lf 53331750395921) (lf 69826572574827) (lf 3424633)) (node (lf 12819226795) (lf 136903762043081) (lf 2023543) (lf 11544100904))) (node (node (node (lf 92919001391241) (lf 13423370312) (lf 92919001391241) (lf 92919001391241)) (lf 140200686117039) (lf 15772442787) (lf 141304358969585)) (node (node (lf 120409073868947) (lf 131956428636256) (lf 120409073868947) (lf 120409073868947)) (lf 99135754491495030974873608) (lf 136904835915945) (lf 3227973)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 9372026984762366017742) (lf 12214255623)) (node (lf 132504104607919) (lf 14832853203) (lf 17114783959) (lf 16912810024))) (node (node (node (lf 1433759) (lf 16644595832) (lf 1433759) (lf 1433759)) (lf 141300197695665) (lf 108203214782563847118798918) (lf 9482770506746634698944)) (node (node (lf 12819095703) (lf 16913465464) (lf 12819095703) (lf 12819095703)) (lf 1679555) (lf 9150666052578913616040) (lf 3424599)) (node (lf 128104984289417) (lf 9003002018649834406084) (lf 9445818464107210014896) (lf 15033171975)) (node (lf 837769598262853778) (lf 1135030266232520908) (lf 9445854497302812360920) (lf 16644407416)))) (node (node (node (node (lf 1335443) (lf 1523779) (lf 1335443) (lf 1335443)) (lf 101717107875993) (lf 1843297) (lf 141304224653533)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 1459221259950268482) (lf 62129454243941) (lf 3211535)) (node (lf 12013854883) (lf 1695823) (lf 132507057823917) (lf 3539303)) (node (lf 1062944631225090188) (lf 9076798001593970114710) (lf 2056403) (lf 13423018056))) (node (node (node (lf 1237127) (lf 13423345736) (lf 1237127) (lf 1237127)) (lf 9224227823600260169882) (lf 9445746396616225063072) (lf 141304358887615)) (node (node (lf 88520954929289) (lf 16107864176) (lf 88520954929289) (lf 88520954929289)) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3309873)) (node (lf 56628003282983) (lf 62128917192721) (lf 69826438291503) (lf 3539321)) (node (lf 16040583343) (lf 136904298930389) (lf 8121147447) (lf 11274838056))) (node (node (node (lf 6198790635083801870468) (lf 1695939) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 140200551866551) (lf 1603340847951945826) (lf 141304358772929)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 128107132035271) (lf 132506789388457) (lf 3293511)) (node (lf 26940786663433) (lf 1522266157846519874) (lf 9372022478413690945710) (lf 1572871)) (node (lf 106114751766673) (lf 16846151899) (lf 16577650871) (lf 1573036))) (node (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 1153027620231119008) (lf 108203214782563297027211302) (lf 3195139)) (node (lf 106113677910169) (lf 1925327) (lf 15906726059) (lf 3391835)) (node (lf 8560118009301034123400) (lf 1098999269653364932) (lf 9445818463007429755056) (lf 15436144742)) (node (lf 1396180759362191382) (lf 69825498701911) (lf 9445854497302006923448) (lf 12886392886)))) (node (node (node (node (lf 9463472261) (lf 1695930) (lf 9463472261) (lf 9463472261)) (lf 136902151184553) (lf 1585320401457315920) (lf 1153060609606910172)) (node (node (lf 87421443301523) (lf 16107044943) (lf 87421443301523) (lf 87421443301523)) (lf 125908377215173) (lf 66528037642343) (lf 3326223)) (node (lf 125905424130211) (lf 909391) (lf 139104127590605) (lf 3441009)) (node (lf 4228259887) (lf 66526426882121) (lf 1728691) (lf 14362542166))) (node (node (node (lf 40134926016521) (lf 14362869846) (lf 40134926016521) (lf 40134926016521)) (lf 1432213954964602910) (lf 6778806307) (lf 9445881521099733975230)) (node (node (lf 828750302635278472) (lf 125358687682646) (lf 828750302635278472) (lf 828750302635278472)) (lf 7896134315035445444742) (lf 132506789404901) (lf 3424567)) (node (lf 88858040197222780681601030) (lf 132506252353741) (lf 140203907735787) (lf 3359103)) (node (lf 62125695639569) (lf 136903762026649) (lf 7986798679) (lf 13892911144))) (node (node (node (lf 647199) (lf 14362894422) (lf 647199) (lf 647199)) (lf 140200551833759) (lf 9003074085041039229124) (lf 141304224686305)) (node (node (lf 1288081174635470870) (lf 139653278580836) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 8560226109437932765320) (lf 136905372803273) (lf 3162443)) (node (lf 1333122667527872520) (lf 14698602707) (lf 13577312605488510992432) (lf 13422878792)) (node (lf 132504104607913) (lf 123709890978005) (lf 206716307161176) (lf 1409103))) (node (node (node (lf 9731940489) (lf 117661166649416) (lf 9731940489) (lf 9731940489)) (lf 1597507) (lf 131407277777063) (lf 3260675)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 15772442795) (lf 3440993)) (node (lf 102815948431523) (lf 52232641372183) (lf 811091) (lf 16644104312)) (node (lf 100617327796375) (lf 69825364451359) (lf 8523833435) (lf 12214460470)))) (node (node (node (node (lf 13221601413) (lf 15302344804) (lf 13221601413) (lf 13221601413)) (lf 1116998273120780456) (lf 123709890961617) (lf 69827243663455)) (node (node (lf 118208171548823) (lf 2064463) (lf 118208171548823) (lf 118208171548823)) (lf 117111747289221) (lf 66527500754985) (lf 3359011)) (node (lf 125905424130181) (lf 1958095) (lf 9298240007368016167084) (lf 3391859)) (node (lf 7449600047) (lf 136903762043093) (lf 16712114389) (lf 16107372656))) (node (node (node (lf 92918464454789) (lf 16107700336) (lf 92918464454789) (lf 92918464454789)) (lf 140200686117051) (lf 15772459235) (lf 141304359002361)) (node (node (lf 7969822190145161576584) (lf 16913186902) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 40136939708425) (lf 136905372803303) (lf 3277119)) (node (lf 127005338443943) (lf 132505178546321) (lf 140203907735727) (lf 1245319)) (node (lf 106114751783085) (lf 9150593986187843240088) (lf 16712130791) (lf 125355600674856))) (node (node (node (lf 1302673) (lf 15436636262) (lf 1302673) (lf 1302673)) (lf 106115691389105) (lf 9003074083391570215076) (lf 141303956250817)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 647245) (lf 9150666052579048063176) (lf 3342667)) (node (lf 128104984289447) (lf 121510599237843) (lf 132507192107217) (lf 1695879)) (node (lf 12282388643) (lf 139103322218709) (lf 141303956185305) (lf 15033794656))) (node (node (node (lf 14026940553) (lf 136352864600136) (lf 14026940553) (lf 14026940553)) (lf 811075) (lf 131407143297191) (lf 3449251)) (node (lf 1008911880453079184) (lf 14027432133) (lf 62129722662989) (lf 3375461)) (node (lf 129205167022243) (lf 103367511432038939215052822) (lf 2007267) (lf 17046757502)) (node (lf 9076653869361651925158) (lf 123710025162911) (lf 16980598971) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e253bc741096a1d5a4b4c1d512d1095612a825700d929d605080be94e71b94391463b808e021231cc63b0b0a18e2230c57b0c65116e230857f08b529c6047838894df075c1394a6d8e9a01b2535c08f07d20e22534c4f50301299e08a8177030d29960bb811294c715ec2bf813f0a7a120a4edc1d9009605ba398c57b0afe276a1a6c34d07d60de2335c28d0d8a1cc433580008db70b8c36d828d0d8f1c843634a61832a155a52fc5ad0946174a52ec141090618bc0ff4a5b809a05ba344c7210d112966288861092ef08244bb4a5787160e341ab840894ab237c2dc880a94a723042dd880a94a3072413646678bde199c2cd85ec949f0c340294a4d89b219442f746df8dbe0b8a525c35106d929262538156943b167450e4a4789f61862522c58906cd25c61018201035625c2393c593091519fe19485db06e319fc393436986d216041b84a43877a1374520c04d05b128fe1d185ea947b0ab423549b1839e06fc036468d83721a3402d468f8d1e016a47fc5f90afa21bc45289b1116a23fc3f54a3b8866119a47fc51d11fd28e610c8904946f086c4824a35853a0dba4c6c4c50bcd1a9e4c686a68d031a043534a3381360232518c14103fd28be32a85e8945b12dc22c4a2b814a080a514c5af1015289e36d82e2944b02841c54a2381420802510c23103fd287e1d585ea943b13442f34a1b84260eec2f54a198caa185a50bc5ab11bd285624e85d89427075c2b74a11815e05a236ec13903fd19e617186790db9283e2ce83ab127928360bc818e941702841014a09887a172c15a84bb090d23de2dc88f6940f16bc502c3990bb1280e25e816a9403009c01481ee93ff1254098815093fb089c112860913f7038406449f9826212840a949af935e184c18289b093df0f6c4f746e58e721b92093c1dd047208a2091c123000e049a4fbc3cb019127d607a81d5042a09ca35fc6930e261afa4f9c08100d927c614e836693df0d4c1b749ed887a0a5c25d845c93d7169408f82a108b927a604f838893cf14dc4f2c5010ac9278e29a844309010fe61fc83570709278604e806c93bf0d4c1b341c5838a01b24eec43f08ad276e0a0848693b3010c14c82d893af091431a49d583b6071c03649d38b52175236bc081034601b2336c66d0dae0b8a4e8c52907de15c24e7c433089d26f615d84c9056d26be30b86150a0214444d7462d856a262c2c984868c5710cc2d884688ae318b42b8862a930b07244de461b81f2261230bc6170afa186a4e2c1751389273614b8456939714a42aa49c98b1a1862496c6451259271e36c82e2938b092c11349c38c7e18524e0c83b0a1620fa4dfc83b094620fa4dec11502d125e611d897893770fbc31449b98f9626943e7499d81b208a411680dd133926de1278200936b086c26e85f09367164c1b549b18bf626be2fe82f6935b0e542eb49ab8e0626024d4c247049201b24d3c16f020a05c24d2c2390401268e09e806c9343166c2de863f0bcd267e2e185ec8be30ef42f7c5ef0af617c24cec1a700d9263e019898e933710f422b49998a3211624cbc5c904ae08024cac307060a18420b6c14102d925361dd894c932717e430849918b3a17b24c7c59b131217b2381c7030baa2636340872a93170ad42e5838a931316fc2e082ba930f161411449858cb609d24c1c13903be080a4a6c59b12992606219849108a125fe12285c90c6925f600a897b85020a0c16c4979847a01b24a5c59b129525de09e896f92de09044bac58b040925ce09c81df03f925c606e806c92df09040fe496d838604f40b7496b86320c6c16d4701877a252a356c6ad0e0125a60e1806c92cf1cd43804965847e08a24b1c5130c2525861a9836a92bf0b6c16c82ff055119fe20c867f0ded23fe309861b0bf623fa4aec0f90171256e2c9836c92b3171c1c4495792ae07240e6883e92af1f3c0eb87e492ab168428c861292a713442f64951876a02f2355c7330d55214e4298014929f0cec16d494d8ca617c24a5c6550be125261de83b51161251e10d82151081251624b85d492871d8c443806c92830cec217481190221d3400a493f8c8620e249ec5bf0972179a49dc6250e6e1bca352c6750d4924e607280c8926f17041cf85ea926b016c171868f0e661b62499c28906d924c62c9836108b924be26585e6925b17e4309492b8b7a17a2494c3df06d5249e2df84b90bd11bee37e86fa924b0edc2f6470986a20e2a35ec7290e111a0e34186bc8e6f1ce439b49238e521c9a490c7050e45247e07080870151247639d86b78e521ada373c73b0e521b9a48dc3530b3124660988468922f0d441c2491586aa0daa38ec71d0af1244e0d98150922316e40f746978da219f602d867d0d2d243e086814a8d6703cc07d806c8d0b1acc342890d8e461752485c50f08b124260c8818d020e060a483c213120b0edc2cf85ea920719d4391435b86b61662480c6ff0e0b1ce438246758e721aca339c0010cea19ca47fc3db07c60bda12cc05f00c2096247ec21501ea011c05b48fb85c61b7c33dc0010cfa19ea356c7350e491a3634687310d5919c602d868f0cdf19c4337800091f3130c0a0816e85e70bcc00a48f7826207aa09ac1350a5611a247ac325083123ce1f5841291e30e543cb48ef87220e541cc8877114e23b614b8366919f23b4467849711a123b6251849111b1) (q (ReplayFast.packedGroup 6 0x2a9644e8acb15492b7e1f683f312691c9e393838e95bb1f643f28511158f00245634adb80221bf256cc6550c7e211256bc0130022002438c475f8c2a17f430b851d0a1220cc56580130ebd2b5600e871e938f205c4e34ad3898a2b461d385e6938f2b2c4e34acf864a24d2566c3e905560e1a565c6150c2e17ec2fe851d00112b262df898c958f004400986ec958b164c1c24aa58c2a185c2fd85fd0a3a26ca4e3c6150c2e17ec2fe851d137b004c00888108f63004c3d849b38026004438f49af8caa194c41c498f86261a5c1594989897210f422e8459060e0a9225fc5bf0b36194425f85e6911b038404380ac90b315f42c7836a8ecf216444687670ce1261e2bf89b2822707740bb81150272044c2c3820303fe0274125806d008e072c0b4497b8472082c4b2826b037e26c404e890e92cb072410a826a921f07740fe82010b0a17341138177029123b60f28aa5002121ae435888e90df15f4114486b872a222a111c22304c60632433c3870712172c15c48638b4a10fc2cc485f83ca078c178485d8b4a23b242dc30b060e0dba42bc6090fa608a2429c1dd049e213e30282268dbf18144b246798b16261a1a7c3ed07de1b7c33c834f0cf610dc0e9484d8b4a117a04bc1e506aa025c061808c908f15f42c7836c905b030405b83a101591fce2c1859706dd1216242858709111f4e06382f08f6300443a2478d8b06165c0f1828106dd1da600f80528ec720cc0bc8009106605dc0bc875f80221c6233fc3990cfd1d76031897a8eab0c6c4c747018b361c0200ac77300291cce3b487328e531dec39447218e7e1c8238fc7770e3d1c6e3a4871a8e331d4438c47458ec6214a389c7650e251c2e3b7870a8dfb1db437e46f18efe1bc2377c7410ddd1bb63a286ec8dd71d5c3754753863626f217bc75f05ed1b063ae86c0850700cc14142778ea609da39cc31b13111cd6018890e85770c6c15d42b786360ada15cc31b05711b8e3af86e285670c4c15942b186260ac2157c313055d0ace13d82b2856309ec15842af84f60aba17bc75505ed004e00982f68013002417b401180220bda00ac86300291cce42d80148e5321ac00a47218f1a005238fc86700291c6e3f980148e3320b400a471390ae0052385c85f00291bf642e80148de321bc00a46ef8f620052376c7d300291bae42380148dc7213c00a46c1909a0052178c2f100290a0e141801484ef09dc00a4285850a0052173c2e700290a061408014850f0a1c00a46b18d821ac234dc6c10d351a2e360868a80b71bc402d46cf8de21b3a000c71300011b3639086cc8d871ccc4e340d78d86035a354c6c30d511b4e39486d28af31cd42bc46918e6a1a4236ac6fd0dd51a7e37e86d48d3b1c6c38c46958e361c2a1e1c7390785040e39c81028af31c7c2bc43c38dda0f0a348c6ef07850d3e371834e82071a7c08140d78d3a035a02dc69500b519de348805a800319dc00049a3841e268a171c31705c519fe257867e933b0a044d7497b80d226724afc97b12bd18b62e5862c931f0a0c4c74a0d8b562512380c2190e0104d62dc813493b7136c4ed49d9876a27624f3c5091419273e32089e6938b12444e749bd850626f24b6c1dd138914ce104896c826f00a409b4093804e024a1a7c27d069d14c618b8530851f0c5c299428d84f20a3a01dc27905190096012803a8073009401c42b380560aca158c02b05610abe01582ae86630c441984095804e0252531c4c314c51b5e18f86d693db16944f649ef8b4627ba4c4c283131124f62ce893c926f167c49b42a585020a92028c02d00a1013e016804e868f0c641a3434586320d121a4c31906910d0e18c8342815700bc05540ad805e02b2054c02f0151243e0d2890e829300c40a44549863e15220a3c031028d052e018814a88130c74204435d850a0d72151c28105450a9e14082a68a8f0c7c2a3454b863e152a2a6c31f0a9911261438448881b0c742064407863a101a205c31d08150aee14182ba856f0a0c15b454f863e153a15cc2830571249e2ce892694d306a4534491f805e247a543c64f150d2b0e122864d04e52b062948abf886611a255ec2450c9e09ca55dc5cb056a1202520c2b5148108ae115805a957312ac25888d0956f15542ad8527036e24d238ec0a50401074e39c871c8383074c0e0806c8e2305dc11346d98c0e089a171c2e30a621b643998710956b1cdc39149b983ba1f3c10581e90b9e02844dc4ab3808e0302053c5cf014e0802558c5910c6d0f261e483c50c6d2abe185830d03192ab629f856a94db205c5364aab8962274a554c04d01812a9e0ee8aa58c0e05e41134aa3848a0812550c301061615aa54fc60709d613bc54f8634821f043c2cc4a9f8b16089a54ec0c904512a6e11f8638953314942aa4a97887a172c2454a958a4a159a549c52910412a4618e831908590e36098852908d90e1e1c3858907191afe2e582b507191a4e0478035017108de11b86bf00b508ae3898692844b08ac2c88224945316a45144a8f87920f2c1144a8d8b5a16bc3fe4a8b903a20a41f7881a85530a041544a89846209c2543c23f04e12a1610a82749507240c2eb4a8181360e2253fc0a10711268e10081ff013a268a1e3c3c7078a0e1250bc5a9142d29f6182830105a529ee121824100d91f0653d84b5093a1f0253dc7b3093e21ea53cc9a90802) (ReplayFast.packedGroup 6 0xe54409881917de206a5fac09d01752fc62e28bf097e7209c3c3880d0af21f3430dc2150392186a2bcc7870f56209c51d88250af2204c40c84ab101a1b1432d86450cb22074414882307320ca41b889d297d70fb42084b7b82a22ac635385d893c317344f04579947620942558579147620942ea8bd710422fac40c4579904e20642bc86c595621f322bcca3b104a12ac5bd881d104e20642d183b50e5a1bec3928967057a20343a5880f102a191432c8829104616a4583857908a60a241a7836d11ea0d44336c395103515e651d882509562dec40e8827101a196441184ff101e1d2c15e872512ce2c1c32288290b52205440c83b50b460d3e39287230af215cc2bb8437069e19cc3488a268af3259c228828900760db4362834b0cda17dc2bc4b7b901a2dec32d882696f7209c5bd87cc97e31514123863482db083c0b64bef809a0ed410780a101792fb6107809d017d2fae1da8a3b104a16b42d7881b16a61fb206dc0c101b602f2163c2cb058e0e5c1594be9896e2f9e21e8be58b42115a5f1c53508862aea5f0c5350886120a5efc15905ad2dde2d18b76933b16844ce4bdd8b4218525edc07100e6156a5ecc82716f72064558c5a316f51b5e12285c904de09b455886d696a70ad45a949cd8b4a27325ebc5ab093e175259ecb3d06f129e6490846c8ac3076c4ea856114f12f561cf85ec97a7167c1a8839f06d519c6096812b0ce12f4607480a8979f19d438281ef08d62f3604782ab07152f2e1a8839f0b3e17045b0870901d20dac1e28408874f17041d34bc98b3e24924c8c4d313212f1e2c4836c978b16e409889f9057e11aa5e1c5bf097226425e0c58912092efe2de864b12092ef61f883eb1269275e12289d708ee07fa483c5c3120d2eee12289d50ac2275c31c859101d2265a558c0db01be2ac25dcc4d30bd12ede10884c70e622e225dac4a702a12ece14b836897630a241b74baf89ba2e061d985ec95830ca424c89ca8913131c24443a7874e13742f64a3b9702209a34cc48f0b6214a451d422b891e2b02049c22b0d32024a558cab104012eb616880f5017d2dc65b8837e9253168c4944bab8652105a5d4caeb0ae6119a5c6c6bb0d6e1b5439d8b8c974f10fc0924a57870e0e2c52b859701d6029a5c5cb8b08ad2e961a8836a974317d45d0462b82de05c40948141023a2084315881e961713f45854ba386a20d9a5d0c5f712692e7e0478386973b15dc2334b9b888616625ccc36d003602f25cbc409172b0f6c1b54b938bee18925c8c29906d92b3e1978ace971f1c142334b8d86f615d44dd4b8b80420a925c4c5bf098e17a25c3c329096615625c0cb8110192e162fe8b8387b618524c6c5bf076626324e3c9c70f992de61f7841096ef205c5bb85010a222d9c5bc89bc8d7b119c38686bd0daa1cec1bc857516992e0632a859b0f9a2dec40c4b7f83aa09d2568c5c115a12df628e850913792dee5bb89c70a122d9a5bcc5fd0c292dde30986170bf62d9a5bac49b026214a40f78b5708d12d9e40b83db16cd2dce2de85f90b3126762858613133a163422b4b718daa1c325b7c63f0c692db631f85ea96d7046409082f296d310f42434b6787c626f25b2c3b506d92d8e064822e800307bc0f5800101a21a6404a4b618b820e7c48b41ab835606b431a4b5f8c920ff451f8b5d8b020e12365c6cb055d07660d281d88e23078c388491b8b3e246a0ecc10d030107160ec81c496b7170c10685ea934b07744d24a21825228825acc2af0d9a289a34bc46908ce04bc34b82ae96af1a5435c4089811202b25aac847060a21624f0c20b14f607fc100814513c12d4e2e780a10e112d460ef81e105012d3e2d2829708ba256e2bf895a969b16cc1f786249697170c1068afd0b0608025a4c5bf090e12045a3c1ad028d24ee49d84109257192c4954b458b02115a5a1c5390ad52d060698412967f10d42264b3d8aee11aa357ca27086e19ca0ddc6af0375189e2938626967728043a34b3986220c5c2aa4b37886e113a59ac43d09761162599c44108bd2cc645080130012004439447b1910e1ec2597c5a10a16184256dcb2915b52cb656b8511107d2cae289851d164d2ca62858517164f226400980090022005256dc8d111261444009800915b52c762898b1c964b1f9428587e08ebf1d7c3e74b23846a08cc3474b218c8a196c466493f927e211258fc311062e156258ec51911a12c6e14282870b312c661888315082d2c5e451864510612c5632d8659118d28262e584bb14112c4e58888450c8220fa588c6450cb22392587c5190b421862586c317062a18924e4c9c908bd1bbe3db86ee947f170451f4b0b89fe289a377c009002600443774b098a5216c43124b0789fa10d42274b058a4e13f42ab4b03913a185c30a85010a2217f44d94293852612ec22b4b018bf6141430c47b180121ec257fc27504de090c4d843838706080a57ec5c3041a17a256bc83315ad2bee2de85c310152be62198495089d2bde275854895eb1fe4009800900221c6a579c1ab02912bc621e84b908b12bbe2408487035a152a504c2b5087a282424081ad0a96051c275810508b11b9e31286e706f12bb614482ab058926ee2d989ba95d716c4294862695d316e4098849515c92b9e0988ae5886611aa571c3a7143926f600489bc95c313142414acb8a26185a4d9c0091365))) (q (ReplayFast.packedGroup 6 0x14043094a8186b22a0262bc20b040131562c885970c6611d41c24a6583c6111408a8a6481530d4448b80e9184600140544bbb886616e409881ef0d6a1ae44b386810d2a2eec2284b5596aa250228ac59f1165140e28a85031661314e0bc85030a6a13e25a2c593168931462ce8afc989f2b942f34c4d939a312e14b83b512b5312647f8c478b460f6c30845638b92158a5acc27b16b126262ce8988822700340894b5f87462d7a063c00b018d2f1630286010c0626f2291c31b063e121228fc51f05d6148a55bcb39156d2eee2508bc48ac7158c5dd4c1b84f2306a567c311159d2ef618a8bbc983316ec0f64671805219c252ec5c914b92dd62da8b7495bf0c5456f4b59862a2d62549c607152527262d089c88147002c051466b84f219aa2b0c5630ac1044e107811292e330844b849f3897a27ca603c5af0ba92d7e2e08b5e8f1b07943c640c78c12031a4eec5a513b907de2c581f68dcf08443734be989aa30625b9c64d180d28962e78a24945b10f451644898b7e1222569c59b16e50a4e21e8292931f1704569402b8056263a519c35914652b765948adc8ebb017c3ae4a2b8b9e28aa052c5cf01492f8e2608be2931b167c4c64bbf8a162fa2595c219177d2c062d08b0095e316745784b298a122caa590c505165124fe590893e964b2c745924ae38b822b8a565c65915952b1e3ec8ac6937b205c4de49b3913a26ca4a0c60712811da618487688ea700cc3a9473980661ce215dc03305750ae601982b8904b28ec4124857914a002442b4c45821a0522572c5bd15ca22d2606c65112c52e760ba8226806b023c01a80bc95cb16f460685bd15ca1f245ce87a5000a17042e185890af6010410d8b9915f7036c0564ae58b7a311446b85bf11be10cc5ce85c111822bec2d385890af604c424a8c0d06da0a2414c845111061bfc156870515c931165ce85bd0b1215ec1508c0d06d9310e03e8050988305e41164c3f8a12184a606c3b70f492e762de85850af623ac3f58ad90c2a184c28483db07c6215a5b1c29706d9215e452801300221bc224cc8b106a222f2117c22f01c22d8a063c0c703ca003c00282f510ae3034116437d89320ab43728705173a0df261ec5870af6116261dc1e10e3d2ff60ea8bfc987314640c84c37847207740ff4c358b9e2fea5acc3ef07da2d624eec29709aa27724e4c2a108be272421f83db07c600225b4c4bd16d130ce282861283ef165c0fb838e985b08e42ff8c2c856f00cc15b4c3194f6029c036424b83ba04f412581fe985f0fbc5d54c2d83ba049c5fd82009703167c5c04c2b8b2e0e1201fc1d5007e05c2614c4990a521af25eac5c117a92b962498ae4814b0d64052838e97ab167c5ea4c278656105a51ec493086628f260dc28b11f52ede10180e703fd0e0e2e18bb7028200cc1c182b6920324042334c1785d6305a055c1e10155265e2de806d04aa265c0748c1a984b18d431980eb080d2ee62ce8bb898470db41b58305054d308601780310405307e0b5801902dd307608d81708dbb077c36e4c1b8bd215f431b4c19808a0a6c16b4bfb810e2fea60bc2f507c930563f4863f0fd529fe53f865f0caa238a53fca7f107d197632e8661107d304e15a82d8982320d432a88b2981f26bc4654c0d834e0602605c23904d930262cd863f0bd1301e123853f0c693016219848f089d300e4d3814a980316c41154a2f8b3628ba051c1e101452ebe2cf8bae814729ec051806c97ff10cc24784688147028c1004bfd809605c25fdc0e101552fce221853509152fbe0ef814304052f6620483c517a50b4616880bc96fb077c1414aa3800a003c0924a9385ea13d41168a8b810e032253fc651108528ae0f08a2a8c5f165422181ff0c5e152a4f9c43d023e045c141848692eb0eac398c39f0f291b9e2df84c70e6217b20fec97503f91af615685b307260fbc35e85730aee1b9a494c351073624a24c2c0d913e525062ff860916611d3628c892c8d8b004c008800905ee079c58d466d875a25021a7c34f0f0d18ae1f684128af304a40b4434f8af220343e681c9104e2fcc40e8a3b104a205c3a68215069e2a8c5f7866d009a1b142e987230e0a1cdc53f8a8b104618ac264882108662612315c16f0c5605045494a8b8392196428984db0ade0cfc53d826c930b085455181c90a5211a40948169130a046c40881e1013207f410182310b9e274440d4a7f904e20a43228bd88d8b28ec412848d092205bc0a088208cdb20342bc8bf3103a08541a78bef1546209c51d8825102612a42e9872d0df62064409881d0d8a191432c8823065220745fe841107d22a2c2e7835114fd0d3e406882717e6207451d882510321b1432c8823069e19fc409434f97e61fb440c880d104e1b14322865910462df451d88250b5e128c2ea872d0df62ff45b384e91052183c2d18579042a1f340e4881d0e96203c40a82bd009a2fec08d811510220d3c4a888f5013619b25fdc18902d205c4264873496fb28ec41285af0f9a209c5f9880d0d8a191432c88230946175439686fb17fa2fec2d188170b1e0d4c5be861897fb20741c883a1076a2a2c5d5881297f7209c357c5a306d510d621a86ae840b08540ea81c314f601b404e820497f302644a84bf78142173c1d08708954728ec41285a70b5616b42d48821103620a40a080a115452fbe51d88250732) (q (ReplayFast.packedGroup 6 0x165c0f1848b071e060444a87d9111507de172894105da01a40fb889911421cb437d87b700d60bbc371888b1516148c2648cb910e606041cb861b185e223a545c2ed00d601a4177889519861f6644c85290e5a1bec391873711421edc425875b0c36223c65789d107de2d3431582350466105c2fa8ace8dc70c6c1768069063a0e3c1ac80c8861f0bb40348a8b05ca25043db831b00d601a4177831d045208942cb81e301120e140c080b112c9060e40b87230cea005c3c9830f0e6a1fe409481eb03063284443430f85ca25041768069044a07de11381e50191060e44588a1063e0c7464288a50ff208cc11a88990e561a7439686fb0f6e2a5c425875b061e0bbc39a81d91926186c449888f10d6128c1f7862b082e0cbc567868d1609005e44c88a1196e22943db8209197a225429484970e461cdc3828017025211a4236857316121e4c3db8209197a22544508cb7114a060c44583ef055a223c439865b07722a420c1c31b063a02840fb8c56802f22644508cb7114a1edc1048cbd112a14a424b86dd0e4a259c391831b00d60bbc18c8c3703fa07fc0c1808f0b2e0784371801711262fa44398793194e222c1cb837c802f1edc21987d90392046c63a801702d132f63db831b063e05040ff85950915324e3db831b063e32f2393c7b7192616ac2d685af112a222c3fc80a10e4d32f621e84bd090132463db831b063213546484bdf8f6e12f4291831b06320a5c5ef89ec8f6f2a5c3db4c99855a0de2647c49713a52a6e54b87b70282131c29149bd85de0bb417289bd063a0c7c5e2823f0c791c9e18d831d063e1c9a54bca9b113a32f43fc85af1066228444c84b106360bb403482ef063a0b9418f89bd190a17fc45289d30e4619d4647865b152e0e444358caf0f2632641c3858b0462026c54e4a9791420bbc17682e5137a20cc647865b111e2a6c44e8cbd0ff22264258831f063a321445289d30e5a1bec39187370e0a19d42d7884b0eb62a5c44a813111ee14a411a823308d215cc21c8b0907da2b3c20c4a9791420bbc17682e5137a17fc66387d90a3216844198c8f0cb6223c54d889d197a1fe444c84b1063e0c7464288a513a61cb437d87230cea16bc0a6831b00d63324439832908220fbc4458c99152e08c43888146999301ac59a84bb0232051c2914cc78f26224c44c8cbd0ff22a6c44e85af1066228418f831d05de0bb417289bd190a229425889d30e461c141158cc7112908ae098822a998f228417782ed05ca26f44438a9b113a22642588833063e0c7464288a513a6323c32d888f0e5a1bec650888b10d632c61f7841292a325444434c8f8f2632c454d889d113212c441988a1063e0c7417782ed05ca26f464288a513a61cb437d872512ce17fc64786150c260f9427d8cc7112614643ec4cc7911e2a6c44e889909621d6c6028453166e225433f8ca10cd621ac47a4c8f991e2282658ccb1106532f665e8816994f0c6c18e8ca6998b228432d8cb199622a4265ec83311420bb4035806905de08e42ff81dd0452089c65e8cc38302003c0644c3583fe30d40fe4cbd9066228411c85ff03ba08a41768069019220cc45081dd047217fc114814d00d6021c487820b0f2532e618d831f022204342454cb7863a0c7c2fc85c90c7932d62ba8b089537228454d865510652d761aa828495371e4c65a8a9b10661e4c5ae888b0b66226465c888f043232f411887f9196e21cc2f8848d09a213144498895086614a409884690e1e09b435481b31769330621b8102997f04340a34cbd906632f43c98b5d8b820c6c18e821907562d742f54cbd911632ec4478793197a32d43fc4cbd9066086454d8899196e21cc2f884c5112a247647b891d13a132de10c8899185222542df8cb6997732ec4194a9b9066229454d881699771e4c65cc3bb152132de4828886996b241c4434cb3811e0dfa658c3b1110d32be18d831d072221ac48b8886995b0ab44394a238b9e288a655c0250d1219da654c3b51265329e050838e994b023c651c3870742221a650c31b063a172c64dc3a1122d326618d831d063e23dc0f581ed112a04a40478726913322644194c8b832a054a44ccc8b11320c6418f8c9b193215aa64fc57b0c2532761ef8319063a109c1d88792993719644504c9983a21f62353c6a70ba9325e1ef84268e0716ac3814a9181f22a4264acc790e0d324e2d585af192525ae026896a992722540a087f899230a5c1694c8f8b46221a381c4910e05323630e825a99170bb41778add1141287e10c85c1143d1c0e38189c49913222c5b0888695370c7418f8a9a8e4f172c3934c8792461752642c23f1907191431c4c81835e153263fcae5063e0c74452863f0c652e065ea8b81056d31f63e18ab911c10b7615482dc95c316fc5704c7b8b86083461b4c7992ce2be2535ca6b0c5131de2e1821314151a964ff86a511ed299609d8a6498eb063427d844e85bb0b7416a84c5057531be2838c6e98e70adc2454c71907220fc4178845185220f2637c51b002512ce63784a7096621e2637c8d1095a21f2636c3ab077a0ada635c63f0bf231a6309830b0c29319e1ed83e315e931960db81b515bd213e11f884e98c716445b94c618ada0c0c2b34c5f8a02185a62ec9230ba5316e303823b02fa089a36cc219077617ba151c175030d048e27786d88047048c151802298b3) (ReplayFast.packedGroup 6 0xa72423c6010c060a744234cd78f2e16dc3ce4b6d8b362db266aca5710861e2431f89071069334e453839310e9334601e80c0999f308412a81ff0402051404e806c94af295c6674a5594aa16c42da8802999f21142da87ee94a7294c2da85b30ff92ede3d285b50f09276e02080bc8dcf131c26e82b88ccf050426382110f6e1b9c333858314c600cc15b8bb713b601b252bca571081331e1d088b098ef31dc23c8a2494af295c4214cc38142167c6638bd494af295c2d3859b0ca6330c51f82e5077633363d285b30f2d330e52b82130f4a16cc3cb89290f29295e52b8cc30f1233342d38a8b075602842f7899d05a20ae2666c9070b4e33241d58ccd0b0617aa666c3ab014231dc2f784791339330e66182130f45330e2d3859b14ae330c2f587890756332e4838cc9999222d252bc84314ae20f42d88844999316cc4534a578ca2330c2d387891992295c45383ab0142199c4ce847903ee203252bccc30f1233242d98a56999319442cd85a7076e199c42285b3106e0284663c35117ee2e6423c8b7d18ed2a2e54585b10b6622e2662c7a50b621e72661c2130f1132f620186368ea7122c3a98482997714244d94cb9942e23a265bc6450bf21b5a566c08f159932be282845e995b32b42d585ad117132b645e85b711b5329e2d186150c261f2c2848c66983f16540a08487183e2df2652c5f90b461914637892d0a121f9a651c3e31921327664e88d1095221f2650c24f03ba081a64ec4af094621e264bc3e310af0f6c42b4b7d83c22df263fc60118fd324e004801100261c4a648c0110012004c3994c8f896a12ac43c429d85420a7417b8c898022004c1404c858022004c004870a990716941f18517132531fe2a0897e98eb1ab42284c6f8b46185463483db136526de0ee89b698770a641b44c3180261baa617c1df18752cb641f85011659304e25a84b110f92fa63208b2e97bf144419a856497a300bc019838a93af15f42c189d68daf1b5c4bf4b8d914e16ec3fd4aff805e00c40fe4a9b89d60bda055c63708ee07f40ff80e901552a5e44089550fa92a2e54588de952304a411881fc951716dc4604a7b8c7e19244654a57916a18fc45949e1820a051a4e4c8ad0b6e229a4dec7fb0b7222b222dc3e315ad0d964de89c882170d9422d84570216165421f801105ee002458d49d5811e1c224dec5b91379272640185bb117126f62db87fc81530d44054838a93630794399496997a20e12485c11d087a242a305c60b10b222d2371c3510dc5005e00b89689353005c6374985802e26124d1c0171391081600b82048d8b005c36240a3802e028a4cfc0171861265e00b8996933b005c52b4563802e158a2b0c0170ac125ee00b899c92f3005c4f041c5802e07124b8c01715fd002600b80088023005c00848ed802e23b24b5c0171361044e00b81128027005c0094951802e25ea492c01714f5095600b8254914b005c4d448a1802e268a0e0c0170381227600b89709133005c4ea46b3802e1aca44ac01712f101b600b806c912710f428789cc911f1814412488b808a0a5460948878fde16e441e48738fde16ec41b486b802e2a9c47680091635212e1ed83e3136520ce21e8b0115dd0b962cd82e4902f01fc041816e8ff3291c22647d98352152a3dbc4c7063d1e4e1e785988eb7110c3038c528e4f09a413282008dc70e7442e461b894e113a291c4c106760b4a1c1c3c506d50c762ff86170c32166c334431b8c0e23743f488e30886314a18cc8b70a321f72176c08f03ef0774101418384222e242f785830705005e00b8183113a07dc2d885b5112a2a6c3fc4183802e1c9c3c94017910e0bb444e801711420c6c18c8643114a0c74439818313a50c76450831b05da227444c84af063a0e5c494888a863b0bb444e80170ba50c6e3c9861b05da227444c801706360c74291888b122e32842e38895191e2292291c61b05da227444c888f002e0e5452f88931922148a30dc2ed113a226400b83910f260ed4291c873095e174a18ccc9d11410bb64508319063a0bb44478653110e0ebc64b42ed9142166c3db82ed112a1e4c443838f898e16fc10d8924861f0fbc5c642ed85da07dc44c8c2910e60c3c3c9431f8422267a187c7b709ba0ef44b542ed86360c74644401791421edc00b889d05da22542df84c71066085c51742ed802e227418d831d05da3222177c59b0caa184a176c017113a07dc44c82ef111e14a4391873711422d34614857310e60bb441987010f250bbe00b889d1142194c65d42ed9132005c44e81f70a521c8c38287b7091a1374656846685cb194c2f541f7914222942fc8c7e802f005c41941839132125c251889517be224a035c0730ab1005e00b88a511420c7c18e8c85102d01a61978418802f205c00b806904621c8c33a82390ff207b43c9888b063a0c6c652406980d233143c9406986e6226400b82310e5a1bec39187370dca212c3ad888f10d626ec1f788170aea17d42fb857104720dec29687f901222b3c20840178f2601a400b88a480d3228418e831f1905005e00b872d0df6205c2c2858b05da01ac03482ef044e08a466188990f6e085445082ed00d2186c44780c9010e060c445886b07de2eac439804d12a1060e18d831d1945005e18d806b05de0c74172831f002e1fe40c18817137a25044528793061e07dc11482250b2a)))) (q (q (ReplayFast.packedGroup 6 0x83c1c882dd106e20d41da882f093a0ab410085d30e462566372870506f215d42bb8629152211aa30fc49d055a174c539837e8403127410044058ae6187c234420198ba1cea049c093080907de0ee81f715e60802495c59b181921ce45e83b7114d21ae0ee822703fe1c9e0d28c4484fb09ec13e885507de0de2049c35f072207a4418874f108a1eb441c883d093e175c391872d0dca1cdc37d82dd106e0fbc41a83b5105e0ab435e8c2706fe0de429785751376034404946d98e4e1b622ddc57b0b0a16ea401c50b099a1162398c51916651c9e103810d044d1b661038227034a0522367c4ab0ba50bb641b83ef0282173437287370d9e15d41bd82ed10191b5e41782b709522da441d46cf87de05042e689bb0c4a08c429281ff0b2a1d4a1afc4050ba21734421880d0bfe07743e7835f10691a8e36786a286bf168c1af85ba8ac30c142b0435f8b460f6c1f1835f0286166417b80090026004414345bb8c2a186428986688ac717345f74561977e142c1528021145911de2ff8612880b2104168c3b71069050e2fd8b9a8047008c2e88143195a16ac2d788030f3a028450b85a705a209141058c570b06165c0f081df043a22b2168c143004616ac41e42558d1200e210ec0a107422fdc5cc828283570f8c1b2414384aa008c2d7880905a2008c2d6821d04aa050c122820b15fe22fc05081ab116602841d080ba85a31e8c12ac143043a19142fc80230b5e09541688ca70ff50b46122820b15fe32da12ac2d10286087432285f9004616bc2d38785048a31fc12a836518d20e8e2d1879486cb00240098a5685a3050c10e86450bf2008c2d68a8d0f2e09141058aff0dad0876168821d0f120b761d0883485a3008c2d68836843b210c3c48143106a17e401185ad106e16bc3f780a10b4e0d442d18bd107120dac406840307c6093c0ee89b90e2221aa0d1c5a50345050e01185ad0b5228a43d2877f118202840a188450357082c03d814512dd050e01185a90f4a16b44608143004616a43d28a290356082c2d688c1014202ea0d5c0230b5221120a1c3a1116902ae107814103f9008e2d3821d00461ddc3d08143015632b446d85b10b7223a440382450416028410081fd0b22077c31b81ab029210144fa806c8157008c05588e6840b050410242558c0632f2055c0231162008c10e8ca500461e8447485b3117a331c10e80230f4216d4403820b0b6622f405080bb04161ddc07a892504aa02aa0c1c1db0add050e011821d0286236c2d8818311d10b3e0a0820502dd095607a80ef016201b40a281fc83470a841b64143804608740a181838c8a239a0afc2a1024221320a1c0230f4223a42d988bd198e008c10e87a111d216d4403820b0b6622f40508c550157082c3bb81fd028a02ec03dc0f501de01b2011c21d0b4e0b44011807b015608640a183bb0db203e40af836507fa2d7c21682cf0571057e10c83bb0bd616742be858301f21b64595824507462af46108c5712fe07fc0af8561034602742708549029201b419e82eb000e012416e4143843a0b44055802300f62cac0a183ab1391050e0558219004601ec59585a70bd617bc2c1857d137a09146108c5712fe07fc31b80a1013a06b4203806d05ea03d42a4856304e502ae0118cd710e6083412a407b8b4e26646628a8b14aa0eac05085eb0bde160c2c08c2118ae28944928bad0571008e055821900460eac2d3872716da050a011c72701562cac2d3802300f62e341dd8219048a060c4bf847703fa00bc36b41838b22180c66781ff00be11dc203863882872cac459407b81561c9c59585a712ea2e32011c0ab0e4e2cac39885a7171a0864495857f0bde31b424380310afa2fc42c185f10db22cac1228183132e050c31b8b4b00be03d404c80b3080e09cc17482f112d601ec01140ab815609543d1873101561c9c2cd898f14ba1e542f2859b041a169c054847512b208fc51d40ab8e4e169c2dd80ab0f4525d610685eb13ae17ba055c20d048a28bc2fc80ab12b11cc625c8927127a314410c87310b751c9e4cc8727126e25d41d5879492eb1c9c4cc85a70bd617bc2c185810b361e8c63b85a7133217ac2cd88eb0b6a2022393cccd1996294a168c21d0b4e1984325899912ea33145458a55075602844ce803305721c9c2c182d08e4f315c393892515a7012405f42d18756198432580a1133a0b442f64975843a192c5698975199a0edc6644ad3843a2b4c32589990caa2dba62ac26501752ede05089a496df23ac3d185b51012330c4594ad38c96195447585b3117d266610c820d176d221e08f81170e3d1ede2d0811d1331087642087b7043a221a439c7850b721e7210ec21d0f6e131c3c4894710e62f5441a4a5d8e62268252bc0110e41223e05d80c1013e011c03645bb8f0a16ec3cb421d8f6e087444344718b3a132c627421d94ae1edc447821d10e6210c1d585a70b3618fc2388c6b0c2628fe56b85090f9d23e6004801100261bf2238c9a10bf218fc201835718aa18cc2388ad2843b1e1410e85bb0f2e1cc447c49598bf22dba47cc5a716da1e8a3dbccd51081191e0e288f88c5f15143a944898106159a12ac9370f29084661082551141060e2638211136a060a108c141098e084432389590f6e31b424484870a8a18ba4acc57f0b0629721d1c3a307fa192410980a1147e16044ac4cd990c6) (q (ReplayFast.packedGroup 6 0x31c43288476882f1fbc3d684bf0b7e167c1b5836d08f60f6c1f18ad7101a0d2e1a581e5082e1c6225fc83707de167c41e8131123a23dc35a86b90d76259c34a86d5097e20bc1b686db0512263a25fc39309420ab459e431d906a087c4cc831d101a08c41a9858f0b2e167c53583690c320c1c0918ad6880b0fbc1c98baa83a71254219870503a618844e4431d81261624223883707de087c3d687ef106a2664202883b063a2032202c59f0f5a1fbc25f8551080a20f449e84b913e60adc14b8a71189912fe41f8a7f125d0c761a9858f0b3e191c41e84bf107e129c4fd86ff14d60da418e828909f6114a535c35506a6163c2cb83e30f9e1d8c54549fb8b12164c33a873703d615c409485251519191e2028a7f165a184a223c835043e266440685c106a2167c5e9836d07b60f8c56b834b082e1c6404b84091501105e010801f13ce1f3a1bdc6750e6e29ac0f6434b888e0c9a10fc84310822af441b839507de024c3d687ef0e9e20ac41888351332087c2eb87230dca105c118880d13f617fc2cb834b06a60d541bd808f0452032406c80ba882f0e542eb872d0df61c8c39b867507de26ec60c864703d615c42fa85f7012204b41718416957b20d41a880930f5a266410f8abd046220344fdc5ff0b460dac1ed83e30f9e1c4447687630e3208944fd8b98957b024c3f783510b460dac1b683db07c62b5c2fd82891082168c40687cf0a1211dc3348abd107612ac2ea87230e4a19d44b388f708a220f42188c52957b0a5c21f882f18a60e6441e85d71523240c47b4a8d95c231ca545c227142e08b2538c60f06d1297622283268a6313444e6432783c625d2171cacf0a620b8c38a83270cf9295e1f78395082529561ed829c944312ac2ea49f3897210f42df810515de1414578416d8a5205b2202c40513e50c3e18781ec942f038c0644405880a23da4a0c09f070d0d6e3948941166207941ad46b78a021ec2202c6b70e761ae434a8131093610145754a09856e1b5a4f9c8f70a521adc39d857093b704c424f846d12220aac5cf49c982622afa0cac19503d526fe2c589be92bf257c01082d8937f165c53881ec9007168415a85cb097610f45048105100526e62c58c2a9333266441c499d87b6328a4ccc83507420ed41db87ad106e20bc4208391096a176c4c4c72d0df632c2398c01f054d1b5e2df84b90dad04162438481020a2d1a36bc43d1692121c00381051311199e28c84768c8f19d447b45bb984600841b64093812621120f8c5a10e6105b6382873708d215cc584409383e2024c0b688350b76170c1078bc9175e13644ce45bb8b86266433342ed89b2285a0b6c16d1071071665a837a82db07c4107809310821d440e285cd0282266441b839505da1c8c2e986d7009a272404c809d02da191c4df41c58ea207c41078093107a16ec15d883707de0e54126882f009a20d4510883b0922174c39186e50e6e27240478099013a0dec0e28575161220fa126c49d055a0932100c2010ba505b60a085cd097a27cc0b649998282173410780a1133228ac4c189db0505071602684db038a27644dc4a538082308a512c04d14430a5c26a82d8942f07140b749d7805a02f24e4c04d041e02f24dcc9a712f9093612685d28b77083c04985ba849b0934391435f98521baa0f8c1f110710b3621f84f883e307c4421424d8dca32cc1af41f183e2024c41a82cd101a170c109859b0bd6093430789618f9e1474284896115ad09362ff81dd0c321f3c1ed83e315ae1d8c5538143045a09341aa89f6859b024c0f88835059a20dc2e182130b3617b424685eb0ca229fc4ce84d11076203441e843303ba17fc4dc86ff180a114427d87cf051225b430c854d07b60f8c56b876312b613e24cec2b918e2267441b49c186960de24deca3d07260ab45b849b98a521c1439b8bff14422742166c59f0426330c166499d8b86084c4ccc0a11339265e3ee87d518521f920f8c1f1107111ee0a1836b08b70f6c22d41f183e220d4406883d10862104049847b106e25fe1f78395121f175c39686fb08252276068837a88f7168c2e680a106a211ec1c4824d172d0d761e9835c88f717340ee80a1040e1c241a8847b12e907c641c81f110191b6e41f883b138225fa2ddc5cf0142267403e80bd113a0ae20f8c84310821eb424f809303e2077403e8837072a176c39289670e461cdc37283ef08c617fc3e786db12da18a4118886b121e08a42dd8099013a27da4acc297099a0b4a44ec04316f901f62e780a1017a02ec03e889c83e3203442181dd0f5a21045eb87230dca20d423180930bfe168c166883707de0e544ac808f013202740f8837b04520d2c4fb836a92b31eb441a884117ae1c944b3809308c6168c1668837072a0fbc2ff81dd0e461cdc37287cf0db626ec118895904522a9c2dd83cb08b51b6e4208835105620c42ba85f50bee0de4156882f132e20ec57c898105fa1b6a4cbc51912aa25fc33442cd81420b324c7c433092a11424bfc4cd18990b362e7870906a20ae41c4836b06da0f14166840901be02e24bac5ff0b4616624b7c5a516c525662ff86d983ba1b62049c84505a2024a350cc29115d024e04988388c3f19bc350813686bf1cdc4ac42018df61cb2049c09307de0b7441b409390820d7c41e83910126023c0508837106a0ed430f882e812721041af883d0126) (ReplayFast.packedGroup 6 0x32ce2fe85fb190932c62e38634995f09d41378243002d329e572864b0c6d04e610481391869329632a86531386020a651c5d30e4a259c2294ca196020a844f7800899132c3c3f14c5d8b4a0d9c599809306a63172641c9a9166531fe26085350acd31de35d884087f3008c1ab838507f2100c0414c7389862bcc48e4bff86b2026c1c54b038b462c0c5ff85fb109531c613a826d01ea225200dcc2306da001400d49c38bf2166c4e1409583de07ac0688094948b15ec5224c6f954604245a54b6d85320a4464449eb96da135451289eb022e0a0a635c3ad0b46182c1ef8c6b0c861852635c3ad0c160f7c2d18619075a0f7c1b485a306d6182c1488597167a14243f546ad8d5a175262ec51718551b5636a87ce8d5b1ab42264c2b85ee004c004801105020a141b34b3d8b4612fc1b58589163507162d986e50e6e0712295c52b025e11b2423c59f108e0f7c3298b3d1855211e2cf8449108e18fc6154c598c6a11c60d384f8821716f42cd861d0996042c23846d58a121b521c0c381056d00d634186a903de00d40a94c55899a25ea168c2d10f111aee35d88429203008c219849512022be2629c2311579112622487888c13181c304401b80362bea0dac1b7036a24d2628c605044e2eec31a4c4d867e15b25aec6070b312c8621e89ed10ba27ac08b8b5c8cdb0f7c19d86570cda109c06f8b2086ff0fbc1bf4bf1835618525cec5c917e115f62be858304762e720d5c3db035526ae24889aa98930edc3c44aa1876e2a82622c4a30ba9310628d8507002130c62a989fe985718543098c6907b6141456b4c27985220da610c39f056d307e2c282e50bf2020a60cc5ff0c2930361cf8ba29813181c5454c0587362e8a3aac4cf0ea92d163f386550f9d2bee57d80bc93af00bc4eb462f827e18ba51ec70b09221bf2069c0d3157d11ae2d682ad093a11aa490c3970b56248451e450d8a1a15ba594c4770c2a0f6c594436186c22d12310c5070c411c760f0871c9807147465d4be98b4630fc6374b71853a2dc2085cc830bf218742858be91892042a5ffc5a318b231ba5f4c5f917d12b765948add0a021f92590c3cd0819248649085d895b72c8456d850111a1273e26689ce97e3093c0ff4be7932a145c5f34bef8c6a18541e48bd198d2184c2758b1a977713d40d4854896370bdc0088b1a976f17e43028826975b03941e8840692730f4449c4ba98b921b725cfc4f503b105ce0b98cc0973710d42284b978c0e31025c5cb8b08b10c6e18d8b30972b002c0018720971f2e3c3914b918b9e25d25c6c3b309a22d3e14b82d905a601fc0278019169d2df652e8b7c967b163c2fd85fd16792e062fd899c96fb25d40f2828290c7181c4314b718a1a115a304c60905392dbe33a8abc96db13545a74b638bfe18625afc5ff161d2d4e1508368969700841404b3d853a0d9a529c5890d5d1126011808286bb0134529411189ee0444224408b81160d7258dc00900262c6a172c3bb05c904b633a812d03d51ede25e87b68d471a8c15749db8b72276a167c5cd059d27262dc89c8842317241084a41899229020f8c11903e12b862e78ae08e9b16843a6460b8bf2182a181c3010606185a1bdc02306f50b8e18b82e2859f0824167416d8b6205b20e9c5b103a510d613f8434937b16dc4de421d86a208721bec5b706f9272624a89c88423083c10842058b9a0812579c58b183d29061d48a4091171324445422b8b6208aa250c4a117752bae1da8b90947b16dc51e4ae7873a2d4a498c5a512612b861058bb6921712dc4854893896e224a55fc02303d92af601181ea8ccf1684333499d87be2672049c5a10125182e30588fe954316f45b64a9d8b9232824dbc5c9136d2a462de8c08871f167c1c742ef8bfe0bba546c7391701140e289850294e3166c635473186121cc2535c1a5197d1ede21e87b6949b1e84258878082ab12c40aa43318aae156417d83309417173c505494d84362532518c51308ed286e28b8ac693f700440048c3093e7170c50d49c7819602324ccc4db129d263e13d827f08cd25fe0ec892f85ea181c54e491d8b9a28c23aac50f0add1b86557830d154206a448446db8c2a17fc4e346d58a3a2b5a345c68b0dc11aee35d85ff10191aee41f892b0f9d15865978561177d194628481790311191e31185548c4310fc22c447b8a3a186212dc5f707da18a2041c083108900de01b86708107020c41c41d38a521c1439b8ba8812710fc6574083908620d40e980930b46096c41b847b076e086c1c78a4d06ea020c63844bf8b460d4c5ca447b84b620dc4bf8840882f26242eb425b906a074c1d0825b0436105a12dc093106a0e841a885a303a60dac1ed83e315ae17ec40687cf0ec614243098669039a06240c681150236014c12d8718888f20143fe8c290fe9020e10d83b7009a137452182db0522020a20bc3750b460d442e08b610e1203a45cb425b80c2017c12d88ec86eb1b9c3aa4083869201840418c03102d0d2e18b83150ae10c7608d81150e350a8e0de82a283a7074c41c421f95222f5a0e9c843063a087c41a8999101a074c2cf85bf06d60db423d83db07c60d2c56b41d38f5a024c3f7883d0262266441a821f088e0c7420b880d106e167c1b68289097e20ec24a843308a21bfc33a870503a607bc1ba8ae6897f167c1b583db07c62b5c1b682970a0a))) (q (ReplayFast.packedGroup 6 0x1c2a485c90b0e1524f62318cb8815702ac385492793361c2a487ca410e150b3e167870a8ea71d4c385488b91161c2a1c7c38f0e151afe35f870a906720cc385489391261c2a3adc75b0e152376532870a919f2fcc38548c595761c2a41ecaef0e151fe65f1870a8f832f84385477f945a1c2a3bdc98d0e151dce5df870a8edf2e24385476d97861c2a3b2cb490e151d5e4bc870a85270a4c3854751966a1c2a3a4caf10e151d06531870a8e7f118c3e04735941e1c2a36dc9ed0e1519b6501870a8c5b262c38545cd927a1c2a0a2c1450e1504fe09f870a88ff11fc385447988f21c2a09dc13b0e150ad615a870a8a7b14f438545458a8a1c2a2a0c5410e1514d629a870a8a87150c3854445888a1c2a0a0c1410e15138623184e088eb11d438544b989721c2a2e2c5c50e15172e2e5870a8b7f16fc38544c389861c2a25ec4bd0e15131e263870a8993132438544e388c6138a2a7c5cd0e151316262870a897712ec38544c189821c2a2a6c4630e69052623181488a93118c2a4414b88c6052a245c48b0e151216242870a8907120c3854487890e1c2a240c4810e15151e23185468a77118c46745238a761c2a239c4730e1511f623e870a89cb118c2a6444388861c2a21ec43d0e150aee23182ba89bf118c2a744b788c6137a15cc4630571113625b870a85ef118c2724269924e1c2a032c23f0c0a32c2031c1d7099e15ba02ec65b0c2d00c63a8803100ca018c02e802d005e250c39f83b112b900c60068003001600c43a2408384c2089a019cb7b00e2054a018c77b0b46020c2d780310bae1cb437d8033118a0e843b283b50eae0034001800b0e660194031805d0dda29b42ff841308320fbc1948b13165107ce2518558806700340198b9481ff123414482a7089a1324219870a80670034001800b0e8a00cc3b2800d0006002c39980ff0efe0fbc04185af0062243a07fc02d005e275c05c806300ba0034001800b03e603fc3bd8bb70dda0f8c13485a307b630fc17b41f38ea21dec32285a30db500ce0318033005e1c241c3857b0b8e10241e28cbe80631dec006800300161d140f9862d00621d5c1cb89290ec900c60f9862d0722148c3b680310e9212ac3a0452387be0e445d9403183e618b41ef85a30e561a74392896707220034001800b0cda1dbc0188b63102100c61ef85a309f6148c1448291089a10c41b58033006216241a98a9b0915148e0198031005a29141b3852305aa164c3b983211532122a336c3910e4a259c4948c6b0c3a0f7c2d1872b0d3a0194031805d006600b42198a6d16c613ec226828906ce0b54336832113961dca316c5a30e4a259c1c8806300660034001802f00161ccc1ca83990eca1d5c1a88709070e262c2c285c708121c2c1ed8ba30dc60a243b68a3d08661fe20f9c391010616bc032806300ba00cc018802d001a000c017800b0baa12344a181f30e6626b41cc87650eae18b416c8297147907ce02e806500c6020c2d785d512860e44019803103e61d243ab849d09520e5c3b7876d0eca172c5b44749891a00cc01682d9052e26643b684a30ee507ce04185af0baa07cc6358a768b4f16142bd865912c5020e3a4806500c601745368083005e00c4006800b0006077410382390e3107ce3a085a9006600b42ea85d71556123453b8391129e1dca041c749005e00c4031805d00ca29b454e800d0b4e20f411c81f3010523160068b94810723140418b94918b00344568b950762275a456c00d0006002c3a2483d8e922bfc006800300161cfc10587188e17237438588c5107a196c51a8ccd0b4622b251ac70b118a0f7c45649a1842a31c413781d51129265626985ee92db162400d487b809a028453a897700f520862cd85ea8fc717fc4a8896d00f51e7603d89508e17237443d870b07c622b2385c83d0f3a21ec51a87e310421c2c4ca8c848e1721ec661840f182e14240bc8b3d13421c2c63d800f174d31ee17a8a8b0b2a13e4640854d044a019c4fb4ba7967a05e428482f5000a23b4640826309f22e9c328470b82f2142410a81c90ca2063400e8115149e1c2c07a804703ca02dc0438b96967b191411f8a9f1679309611f8a9e967b191411f892d0b0615ec6284a358bfe20824d2c12108bd26862d183e3198126561ed88ac91bf08e40ee822691b70cbc0db855a90f71e7443d88db081e008c456859f17a60edc1b4885906d6165c2c4835311be020c46e8ccb132a184461284eb1679237e43d88db115a167c1db836b0b12103c0118a3919962372393c21918f6269411c81dd0e4e02644fe48d984362ee245cc02313421c04041487b915a1e7451a8cc3119e23742d188d9004632fc45c83950ba61cb437d8ccd0fc6208441e864516c6237c284851d080a321443d83b5097d28d651a88dc991301ec0588976944b0ed45124a35915a32242d2858f146a32ca66bc04d042a05c266ac23112c929d61d48a74999f09d413781cf1129333660c88209997195431f80828273078c11c8139024d33262ff86550c29329665286da998b168c5b14cc3907a330c410855111ba33144564cc7842a31c2662c5ff0b46185430983db15b9330e32c88dc98c707e405b42118412075c3268ac30b9227d403d8c63042133066598612997f0d441d0836a997b08641db85ee816b0b5c05a82d2997719044c9412d846604b265ac0e5080d) (q (ReplayFast.packedGroup 6 0x26742d186190a3a324406188c711922c3c46184a30b46186427d80231249088e119852d14c22af20abc839018601cc3de81c905d617ec284881d02f219440c6811b022a11943998053045a021c47e87988187168c32c851315962e0430940739192231c4c2898b00e6207421f85a30bf630fc17a82eb02f213e40ab8121112a1194476822d04c209941c0822300ee030c54980b70f31055e0bc85a30bf618640c786511346073c5274073903a232446389850b4624b44668aab0e5e262c2fd879911860bd4395869d0d521c8c38284b1029a008c3f181790ffe08ac096844309f214942a1896b0ca206cc4298bb502ae1564067812b00e61d9a4b5caa313c22a2c2c5859708ca25ac575836d09ce0e8415b848693172674662881c930b12c401184fb0a32142428e88c3192224962ea872512ce247648e84528e170ed4385491d851227ba42dc381045120ce0eb85e5008e08540b781f911f920b6390826d048201ea3f9c5e504e5084612282108ee3082c5614721841609bc13a81db0bc91ab62d08c328cbb16843a8860f1065192610a8263002e148604e81fc88cb078c4d843e7841e2472187c09d00d90a7e14f88a885c70ef44c5429f9196303c14f899d10721e641db8a5314710a7e2cd85fb187e1f7a0d2c217177102a60c38bd50dce02a45fb879e830f086c3cf40a9873e17042cf8bd5126e06144c886e701522d8404f81870cba2f620c3c59f0b820e7c5ea86e713222d8449b83510c9218fc2018bd306da308c14f83e6830b17041cf8bd50dce1c22038c131004607bc47b80d113fe054c0cb8071195503164c2892501de214a048c1d50c7500f6007817715150056411883f030a00f406288e505c60c3c2c985a31386332447081810bfe061c27d8465002a06940938229100a08c404888bb14661e7a0d2c7d303491196470870308890c3e4688b1d15b61104063801485c706144728823107e00f406289c30bfe1c843cf85a31386332447085a9030217fc0c384fb05c622ec232880504720c3a232c09104620c3e0c385ff04521f9456e87110fa50b8e1a885210b3102462d4877110c226b41ca83ef0e461cb418786750dca1cdc37d8091157a26ec2b885750bee17d40ce837908ca0b8c208452188960e842e58a450a7610cc14486ac89df0d442e58598830f078c0f28014807b031401e41818b46231c58a83df1831031617a8add11c500f60c0883f11c600142ff85a31386306446f80c504c20e0411e82650f3e00f441640c58bfe089c2cb82251386168c1b7885b0542008400f8b270a42031442981868303239441f84ef11c617fc4e187f3024e060465085210fc61e7a0c0c4ef000e0014174851d0302019c06447f389de270c2ff8007000a283c17483070a3a060403381a701921fca507c4ef1386168c593835306d60e4440285b51992238427d8ca106de23441448299193a328a4f6c07b0c760e044b249c387c60f6c59347f38fe608a20c2c83f1046061432288e28007000c65749a18006268243dc00310f51f8e00187e2933f000c64449858006333a4bec003198d084600182108e17000c385497180062db24b5c00318dd25460018b4a924b000c63842ed80060bb2456c003196d0816001820480f7000c03d488f8006223a167c003059d005e0018016914b000c4c248a18006267a44cc00316a122560018b6a8eaf000c3ab4867800625c23e9c0030fa5217e001885e90a7000c4b5478d80061e32140c00305010a1e001828685e3000c178484f800625f2179c00305e50a16001828485cf000c17346df8006219a359c00312a1179600189248a3f000c452441d800622820e0c00303810f2600188988703000c44a406d800601b20d4c1a1028d061641f823f0c0a061442782250b16079449c8636834b216c5934185907e08fc30281850c7218dc50485c4830b20fc11f88af030a2a7c1e88b2706160c1c1b48003107e08fc0d288af0702061407281a9076210741378271002e08820d4c83f115e06145d683a10f3d0616001823f0c0a19e4114863503c606a4534818504e201ec3cf4381847e2a7c302861d15ca329c2cf86350792147c2ca859703c60dac1cf83b3075e0e045d6822514d228240c2826d042e17943b2451f847e2a7c30e8ae50792181431a88530b3e329c36f884f13da0f445938307181a147c3598cb48a3f147c534810711590f2618583c890a7187457289c314e20f261e48b268d6706140ba86b28f3b0e5c50a46b380061acc54341a5907e1e7c00181dd04162e74091885303b206943ce49698142082c05d48ad8b3a10f425c845c907b168c1ef8c048e43168c59286188063197c2ef883c805f0e741c2402d8986153c0a08486801b25a41c5400b8a7e091c31c4003801a002c00188ad0e42003400580030e3200c4016802f076e086405e477789c216fa018c0310eed118e2318c7a8e4f118c393411188c60442504c46317751c2e590870a940731fc385462f8c5e1c2a4f6c46318a1278e639870a93af118c57b499b97ce1c2a4cccb7d0e1526364f1870a93172b24385491d923a1c2a3dbc7b70e1525e652e870a8ac3158438541f788c607da435c46310d51b6623186d8820b0414385496394121c2a36bc6d70e15200e401870a92bb2b9c38545638ac61c2a0a1c1430e150816102870a929f118c656494395e6) (ReplayFast.packedGroup 6 0x262a06fc25301bd072e10681ca86130854184444987521f7a048c0f5012110be105887a80070824001437980ba0de2005c64d001510b61da8c3a80af196402b442b8b6224f2207c40f0cc90efe20783be81fb103c07e43e5881e0f92214c40f0cd10d1620783448693103c1a44343881e0d0a204c40f0811101e20784068817103c2054073885a01ca213c42b00e5109621480728847109c0394421885e01ca07bc0f700e503ee07d807281e303c403940f381e601ca1ecc3d900e50f5e1eb807281f303e4039439b873601ca1d2c3a500e50ee61dc8072883f1084039441b884601ca200c41f00e50ffe212807286830d04039433d867a01ca19dc33b00e50ff620d807287f70ffc03943e1880201ca1efc3fb00e50f761fe8072866f0cdc03943bb87ba01ca1d8c3e100e50cce1998072875f198c03943ad876201ca1a5c3df00e50c5e1dd8072862b195c03943118c8601ca172c66100e50b86327807285bf0ebc03942938cb601ca02ec3ad00e5016629a89e4806b221401a883080af190432b8448806b168c172889b097a01744388035062e0c440118293091a130425d85d5112e2244391872d0e561cdc37d869d00b207cc02b81b307be0f8c1ed87d700e618fc61f8b19162e0e5440a834b111219440bc82310b960ad41a88aa3044a24e401742938b4601744388035052617ec22182e111220b7c02b42e18a0a273216fc3df00e60b9444d84bd0f6a01744388035004612ac2ea872d0df62c6440a83950f2222242e5895d062623141a88979168d0a4e2d182e5113612f43da80230526224425585d50e461cdc02c805707c60f6c31f4059862a0c5c2f985f90c4a228a02bc61505ca226c01184bd0f6a12ac2ea872b0d3a212417082df00b2015c3ac83110cb22c5c44b8a47156d0a4e02e8871006a0a4c14b89ef0c7d0a4e2d08517052512f62f885a1006a10f402e88710f22194c44283b5052e27ac1f183db097a0042329c05d10e21e4401a85f1110a1324385463f8026004400486c08be320c4172889b112201744388035004620543c884c90bd2225c2518c450e461cac39b869d163e06cc4be88330fae2c5c09f834b00f633522f4c65903ae25f21bcc58f0bf61cca189c5cb056a121a02ec88500ba13ec172889b062612bc0118b39190e1c5a02ec83106f201cc44f83df00b90c4e18987b5112e0de403987911062198c0eb821501f209d21bcc2e51136008c1cc863f0bad0c4e172889b06260c4425a87910bd20de4162888505ca226c01185d90e461b94144865300e617c444f465385ca226c01185d90c7f1cb437d8b188be3168c18a8313076220f41ef888913820d9a1bcc2e511360e641cb807311120de444245e980460b9444d84b50d3e1cb42ea43799252227a172c791006a16fc369889f05ca18fc1bc446f8b362a4451785e90ca611221bcc9051109042e10c864b0be100d63c8803502160e4444f888508de226c32983df06f2294c482437988de1b4c44d4035806a21c415c810b072211bc44d889f0b360c5c189802300e618fc1c98885111224dc48385c106a20e2c10d87f70bce023c3da8131091a11b45ab81ee806b042c1c8846f1136227c2cd831706261e440a787b5006a18fc45c84d11122240427d8477102900d6237889b113e1e440a787b502160e442cd83170626008c32989f30fee04c41bc848d08da1c3c01a86d3843220c21bcc89b0e0220c2085c10b1109053e26e83bd129a22e2085c46f113e042c03983df1136166c4188cc91029042e58c86f90d3a1bdc36986f30e0a1b94237889b113e103c31f802306f21cec57288a30b360c5c1898311189e12344a9846d086622440858a1d09a6225c43887b50ab2053c164437988de226c44f840f0c7e166c18a831706260c44011861d127615cc2ba895306f212344448ad105722f2a39dc3b70f2118fe32a863f089111be39d88a308de10cc44888310fae1d3444f492392d629cc3ce473b804611bc2b98b0d0e76248c219889117ae26143da446f804611bc448849112a62436382890c88df008c2378897092e254c3828723141911be4bf87b5062e0c4c01189850e461c144a9846f093a04a44388791099e20c44c5c1d71065261601187910baa175c24e888507222294438497f8046127c4a987050e462f5a4b5c3971931254e189831708cd24962cf877b1842179a42bcc690c2a142442b491b984e20ba15fc5ab135627e415f8ae8921315ec5e340df8c0a037a0e5c64b048a09ca0dec1cb037a01b23aec07b027a28444bb40df81be1d742c58636919b05e4283818e9197153c61b41a183422782464c97f11bd231e07a87569187132402682ce915316741de8952914b0a5c2d28a2514960aea41ccb7300d920ce10a8a5a8daf1db463686d6905b16fc222891b0079207641680ef07911ffe534848a8fbf0ad45ff47bd873a18b23ccc4c31066278a25ec505097a249a3b3c2090bfe302c11c812704de070c45247338b4626741b5407380e61f7a296c5fb088614d427c44658a0a2772184c0f5156502fe02380be853f179420e41578b12165c03d80f504821072061c3b513d502c632c8a5880e720e446588a90b460a7c06180730f7a055c4ce879908ca16442c785fd0bfe324428e836f042a0724184818d0322242408a895100ce069c48a826b0162271a232c83902ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2420fec09903f90596001815b041e059416782ed061e1bc42e48c3710210c3e05980ab0ba2000c08a8117096e08443f542ed859e059405582b917ee057400182ed0e2604543ee42ed841e07ec05980ab041e0932167c15d041e07ec05985d10156000c08f84b70422046c3f580ab0166000c08d82b917ee083c12687dc83f703e4167415d800621d40b281fb0dd6047c0ae41fb8006045c0ae41658132055a0aec00302c6083c0ae857b0b12055c2dd81fb133e09aa0aec00302b6083c61b8812816702cc0ae816510ea241c125c6551101072e32a882082cb170c00180ab041e013421784dd175e22a41de82bb12bd0576412815d016621fc001820f02ca254445883b5061e24241254157841e25dc0ab416583ba08e4001815d041e041c4fe897282bb02cc43f804d041e2fe445840b3841e02cc050897702b2055e03d80b681670af400180ab041e07a40a681fd011e026404e801702ae0e444cf80b302ba219445e894f055a221c4698433092622c41d681650e3e04044d384b70ee223a41f7837f137a1ba434a84670a5e187a0b2c15d0006046c3f3415d841e07f404e8157133e02cc17680ab002e072c18b83b702ba0592176c0170cbe0bb40fc827282cb21cc0abc1fd013a0af400180ab041e059432180f902ae03d403d85e5027a0c7c2e1899105da10742c18b5b0b76192c0ae88a6863f0594321807b0a6603d42f281fd02ae03e404c80030156083c45e831f083a1b742c1895106da22c218fc2bd0af617244748c291162238426785ba82cb07f404c82bd0006006402381650bca0c7c617871f083a045c2bd8589184622c218fc5c3063e160c20e4643841e03020fec97700f6083c05b81598006083c0ac80470bca07f20aec6a11169015602a830d1145000e0ae8643000519b61f7816c8c87225c3214649841e19b4139415d82ba192409e830e8cdb2fb400b430f80f6083c184830f0175192610786490c8605a4320c0470bca09aa317c24d052515e6023857882bb267c107862f002e192404e815d016d18be4cf820f04d617940238c6302d10f9e45d83e711810816382820511760f9e60088b6840b0fbc0b688ae840721f443c8c01110507d61e284068157083c0a0820503ea05a43368041008e1d5c2f285830b2e07840ef80ab01660d743a241f5840a083c0fa804702ca250c3ab41f583ea045410142cf875a0302101c8890f9907d60a0820f03ea282c1f382450a9e080c04c82cf00c2081432088890c5e046c3e6462f85e60a1c2a5875283eb0b3c07a820f03ea0b3c07a8205041e09aa167c2050a9e083c3ab85e50b2a160c2cb81e103be02ac4a8809d014201b4317826b01420b3c263848d040a190446180f9133e0db44808cd3004622c42e9872d0df622d443a8405114d2406444882291f70eb418441f583ea02da466c5a3197d03de17e82fb058903c607b80f100d90a161aa82848caf168c32b429986aa0a64142413b888a04ec18948cb958a0c4c35f81291173023c0f748a5808602e2451c2e9066e109c075840c913f0eb41a5891491370ee4554470b8d9a1c2a44bc1c300f5224632c897a882f0e542d78416910b1e543cf865908ee306428081aa8f6b01341da80c084030e542578201080913161d780f904e503f602b8a3081e70824149800301fa03cc00b826c8217131408545e3827e22121fcc3f90f69177e2ef85e308dd222610481411195221603d80c08ed305e428385a5087e23340c4845f039e1da243dc38104e1215e47f88570c2507be01181ee8d27054c34981ee87ff0ebc1ff48719452175242ec8b51093168c1a5861085ff0b6c17f82d88fbf13ec45788b5089622cc47f87fb1032184c2bd8835047e1f7c31a449d893a16cc1568b8e907b0e0411343b187b20ec43d8452b884a0c04039424d872e0fbc12641a7826214aa07ec5e501f6000a040c08101f9037606e81a6838307042b5483181e603ec036481d956a189240ac36f165d1ade28886b68fef0f9462f47df8bd622c4455849f0b56149448689c88bd717ac3ef47f380c20d123efc65f0f2a206406287da87ff0d041ff87f2834f069c03647d787b20ec456b47b5813e10223cec3d108111e661a983d710b91e4e03b8168805f172c1a8802e8d8f00ec363870a88c311843094791906a312442347358ce619da171c2e30e6a258a2f5c2190f2901c618b85ea806b00d4038475d806a2c2a0dac03503691d6601a88fa8e9b00d45cd4037806a00da39dc035174110d601a84348d1b00d43464733806a306a338c0350ce108de01a82368d2f00d434b4721806a2c8a38bc03512691b0e01a86c28cfb00d433e468f806a1a3a02dc03500b51c2e01a8a268cef00d433b46f7866e1082369c4af0f65198e1498662834b19540d2436f86de17fc40c429f8b0a164414f436f8bf617f414e85ff0b1e16845b3836e8d8313ec56045f18bfe1e1a1eac5f10e410f361e6879287a70f4c1ea85988cd316fc26285ec806b00d444f4665897610f44e6402f856a00ba331c3b10c2d19861a584230abe1abc2c486328cb70de432bc34b0c29194e1dc80f9084109362d8824c8063192c01845b78b6e248a096c5b50259187e014861e8c9f0ba45b84643842a1d72320c2150f3118fe1da88a48be3082c40e45b38b6e1e72295c493124112f624d852a86ff16cc1bf425389b6) (q (ReplayFast.packedGroup 6 0x3444580450b26165c16d895f062623141a48b9f01062ff201fc13b056a172c3e7890f0892013410a86ed12a20bfc16d803f069103860e287cb016603840e987230719074e24b81d281c302cc24b85290ba218741bf8551081e17fc0a681f906e60af43e781c50f9616bc3e88743046208d411981ed0fc20bc41c687230e5a1c1437d846705560abc07086d107d219f41cbc32f08290e3650680b285e302cc24b852913a610c43a1872b0d3a01d427d82f081c326e41c382270452247c070854d071907b624b85290c3a21c4391872b0e0a1cdc34e81ed0d3107e6059861d06fe0dcc15e81c50f961f443a1848d03f2053426a84c90fc214a421988710e461cac38287370d3a04d40e98699046a07b615780750d9a13f427f875d16b217dc58441d38e6e19d429485af03a607b4566857083f302cc2a881c50f961e9c1d5821f091a187405981c50f9621c43918675056a172c1bf87cf0f9a0e5c11e8abf011e07e435f43ab8f4e02cc2e8861d06fe154420781c50f9608c43e685ff072e0eac114829f077a0e1c1558158877b02cc0e287cb011e0b721d5c0b3038a1f2c2c5859705ba2f340ac4397816617441bf840f0bfe07143e5848d0b960ad443887230cea0e5c2ca859703c626e4316829f011e07bc11281290ffd0e5e1138229053e0e5c27a87d8872f172c1c289b90b26163c2458a6b044d0e3600b883282b316bc55587230e0a05621bfc7cf05261fa21bdc13f10650cf61dc80f9018106c63e787e50cb22b7430986170bf606c2199c2930cb50c7e1e880e5080d0c5e2a8895709b6159a187c4bf02bb172c0ae42f386a2172c1bd405d80ba1e62178c9cd0fb505ce33a81ef157a034434786ab02e619ba0aac02502a90bb65d8845285cf0a4c30b42dd82622f5c48181ee85ab16bc05b80c1011e0e445418abe859f05b41f489da853f03943ce42998882078c2cc417f82fe2a2a117cadd0c2d08461f485b6810b03d40ed8084840f02cc1cc820706961fa2103c0b3072e1f743c188cd0fd101d62ab80750aa907fe2d7849f123107f61b78bdc83f30e2c1ab8408838b07143e782390f9907160e287e50fd2015c3e783d50f0505761a8839d02b907160e287e880eb01d434641c58fb607e43f5820703fa02cc01181ff0b12153c2e789450e461cb439586fb0d3a0712107c2930cad07163ee80b30b461f3c3e88743038a295c1a541c58e6e14a424b86190c2a13ec14989cb0aae23bc1f789d1169a01d41928197038a034439d41ff83fa1f3c3e681dd044e084458081d903fe082c3c142078fb607e43f581fd0fc2083c05987cf0946274c39289670b4607f43e681dd024e089c108861909f6048c381844f03b210c40ff820709de082c5fd421183ba1f3c11381270b460f8c1ed8ac709ee16641aa892f01c2315c3c1420f8166128c0fc87eb13a61c944b38b070e5a1bec39187050fb6168c011854f0b9e14a44c087030d3210cc3ee82fd09f6127430c834b072a2d6420941fd8fd216142c6858f0b2225d43e641f983f217243e782450fb61f345e281dd0fd2168c3228bee83f307e42fc87e883f31f3c3ed87e90b461914634400b8c9a002c418842683630f8c563419385320da20b2c3e907de0d2c02e83150676108a0b1c4c90275057615a862d0282245a0adc44316b9056624d838c82af167c1d98668828303a42044137826207ba080c4b9124d032e2828a1a81671f6c3c187e70b3e0edc0658907020202cc3f284d709961f3c10c8a39143e25b2059c78301961fa405987ce820f0f6c4ef40b382021f9c48387cb0b3e02cc3d38b2b1472287c3f585850b7e195c09887dd0aa212343f389970cda134437f88250fc22be427d82ee82031f9c65e87ce81972d143f440b38fce02cc3f58c15019502ce08087e70166134c26e84d904361f3c08387db05ca0c5c001821b1472167c49b896c822f0d2c3574107932e17041d581cb0fd102ce3f3821b0fd22d1405985ee82031f9c1c787da819716f451b87da81670edc3ed40af80ae2c0a052c11d0f2630e2046c44309f101f63d087c501662102020c0af041e173c05089830006010438c81e114561c7403e814107520ae4046404180060284107804105ba02f2046c20f00fa0e940508359011a029407183d10f3a26dc06540af800620da02ac0411839000e107805502b2000c0b080af0c8102ae03d82650361015602a853300f6083c0ab809d002e05bc0fc826a8123090c29040558156000c107815b00aa10bc26d82bb0122045c1da8bf902020b5408383090bca0d241738301148a1b72083c0ab085e0aec1da82d5041e2fe407c833d06661794324841f148a1b740ff82f305e2160c6154101841e2fe426a84db0006056c0b1848d0512254444c8101020e057409b8245175104de059820f17f20af405581e9029a059407a807b053e17940c98977036214942a382f5045e207c2d5843313021bfc4b387050e4a119c23485d3026e0e543514165841e1ed20aec20f03f5045e45981098fb61f8c40c40918576008408d87db076a10b40fd830905aa0c041a440558006058c05985d10156083c0ae816503fa015408f801d096e055c10880a1116a229c12680f9098a03042f283ff0c75015600180b302b6058c2e880ab041e1d140848115022e282c25b88a7042222d412680f9098a0ebc2f2834100aa) (ReplayFast.packedGroup 6 0x37e641800c812b065c098849f04761c1406f83950b5e0e6423682af0da21a6c04a423b893e08ea0ddc7050475065e24f85af0d09037e0dd87230e0a07fc21d8675093e23dc098891101a2009c2d7898f01be12240a88197036e1cd2244c131093e16bc0a88033032e016a21cc519001906ee24f85af0bb1016e02d81ba84df0c5428584cd0676244c2b740df893e16bc55840818f4604c424f814d0b5e0e8c04086b90cea1a5439189c908da17645038a0d0f360aac1c887950f1e1e7c2668b4e810311a4391870513921e6c3c3836f11ee08c40f485d1029a08843c4808101be0bac17a8b010a0a047c32c800d02f223b423140df86de003421c8b0e81030e8c322826f04da037c0404469893e301a093c54f024d119e21985290b6a1c8c39587050e6e1a7434c813503620abc36886cd0d621d742aa8557065e06e20e8c51d0cb207443708aca87a7049c3d083d30f1208343ca8937185a1e1a220cc3f17e10f4e32a878883fb24ac0064127824e1e52012c687004a1a3c6458a48824f00340fe85a30f120f4c3cd81270f3e19642898acb0c2617ec0d543d38b460dbc14b8519161e07c40d5843f0126057c44a81e1850a07842cc41278f12168c09384fb0f0e08e455381ab16c5049e01184410ba229343c485d50e4a259c3c387810b4617fc11c81dd024e2a9c0d5847b07a507f622087810b461e2401183a30f1e07f43cd87870bfe08e40ee8127110a0b8c3928967001a2a9c0d58b6308f613ec1e9c36507a610c430d41fd8f0e1e240fe86450f4a0e8c233836f0b46008c0ee8469087a13bc100879688d31e24220836f024e077411c81fd0c8a1e941d184670f0212d41cc85a30db22fec1a885db10c61cac0d5869d0d821862233c5a3110a1e1a220c789085f01e43c343a387460a4c3c443a3874610bc60c8786820f168c083442b885e10ac288850106ca0f7c220800b0f111106288850106ca0f7c18a83410abe18e428f878888570c542fc842a887306ac3ca442f86961e52215c8490f29108e587800c83fb07f408f81aa883f143c006441d869618620ccc55b03321552078c33b01e10b3e40e85d2823b135408e8cd6825f126c2948329065e0c9437287050e6e06c420e816d0ae2189409785730aea17d439d84670d860b3c365441d893614a4194832f064a0fbc1f9869708722b7c5ac84bc851b0a3416240d787e608d45a080d68817074413843ff9622105c14943f18ee6168440a8a5504110ef62f588ae87570cec329439b8c2615ec3e04119823200321c6c013001200441414287888a0a1a1bfc5c1106d0b6e2dc8bce85230dcc15d865f05ca192c53f88eb185222cc44087a307661374521804d05220b6c184834886b3220432a888106de2a5a199c11d00190c3e2b68c6105ff0d1440b806100fe052e4d3814a85e31b9c5ea42e3895e2812167c3f1113903c6078807284771c8c603420986de1582103c217132908164d2800c83f3219c00641d9836a2e1a0eac4eb090104f62ce88d904d2084c171413983a20032058c3e3016103ce079840b022310241e28ba481e703bc07480ba81b313ec23b40a7917619fc43b407d842a01f403d8247038609b203ec26f04ea092400b407981e608244568003029a07743b38239111217fc32a88df024e01f461a80a701b2076417582f50a0a2c0421f83e500f227743d2878f0c5e1e5a053c003041208e40ee85ff024e30d4094814d0ece195403e88df115a2224215865901e6044429d82070ba61c8c382807907ce029c3f5866d0f3d029e3b386590006082411c81dd0bfe049c61a8129115a1954444842b029a01f429d80f311be044410385d30e461c1403c83e7154e07e4102866d1386005466240798006082411c81dd0bfe049c61a813d0ece04e445085cf014e075438e826b0192232403c87d307a6046c3068190840f07743ca88f106a22e420fcc0030f49036658781c9023a30e4186820903ba08e40938651151e09ac06c8011019107b642485fb0bfa2b5a0e2c39b122d06c61f68b92828312241a2413f8176310c05e413b882e1e5a091c8a7082e1fea08fc5fb0d59031e09f8168816717742ef4065865a156a006c7db0fd2019400687d5040e1f3c05981c50f9616bc3e685ff041e031c070c32901970dc42eb40c78f9e1f940d88659170500363f487db001a1f743e781c50f9602cc2d18083082e1fac32285f9125a185463483db158e30943e640838b460cca006c00d073a1f6a006c00d0fb500fe44b89a0801b0d44032800d0b2a162c3f487cd064e07943768aeb0f0500363e68065007e0032032c5a30fd100fe2ff87e8801b00343e780b3038a1f2c2d787e91832184c63483db01962b7456387e109d613b40918c4500ca13bc118872303a61faa006c7cf001a1fac32287e8801b1f3c00687e50cb21fa2006c0b3001a1e9c25881c50f9607e42e8861d06fe15442078aab0e461c9433a8967007e172c15a88030fc22c1c46581c50f9602cc555872f056a1aa4391812d0aa218743e787d10e860a7c3e685ff008a04a4242831309e2152c2ca823b045101165da81b702e500fe3828675096214a409882ce801b1f340fc80b30ba218741bf8551081e17fc07085cb056a04ec187803f0dda003408f865c807f0ad42e58359018e18b40a08384801b0dfc01f813b056a172c3e781c50dda))) (q (ReplayFast.packedGroup 6 0x2945274041916a23ac2be88450b46144c588872d0df60104441839906521062020c8eb0afa21142d185131622128c0cf872d0df61c944b38383004621b415e83b50b7a010458389ab072a0faa2dec04d033e085426485e3106515f61c181e9004621c42eb89ad0afa12441c888c102aa220a0c5c54d0315009633780248b730dbc30a811f192d0e0e40588eb108a20a427887a482bb0d441ce802f070605722dbc26707fd02fe118823f0702099455f840f011e02fa111c2230d1a156a05fc3ad042a02fa2dac293109116be2d28b3302ee078c304883d02fa06222d3c28516c915f62548a0487d7106420982f907d61b1a165c32907320b2a188c311109115d627d8b62886f107c3bf419b86a21ef208ec19f0239058e264804d02c61124427410381f208ea022c675086e04ac55e8103033601122b4c3af0755158626788908aaf000461889c48483082c0fc807b048206fc13640718b7a29ec03842698b7e10f43b68269006207543a4454784d609c410c840e8a77068c575836d0b761cc40c845338b0621ba297c23b03ba231a290c5a30a1d14363f9856881bf046406f4337866e143220ec5a3083907f629087a30be207f2290c5510d76197c51d84f7843203120ddc495037505be2fc84891091052e0a5816e88b301e43e1424b849620ba1d3c1cd08b5062e029818a8327064c1b5430b8bf613da183c3a708b105fe183830b06cd00360bf800c83a3074400644418882003208ec11d0019102e205800c80ab015400640a5814a003228ecc390019146e370800c83830704006447b88f6003228cc7690019057e0af800c8a27215c00640fd81fa0032287ca3100190316062800c8a1320b4006403d807a00320dec1bd0019141e4f6800c8a07237400644f7987e0032278c7e3001913763ad800c89b7169c00644d99126003226bc57d0019134e620800c89971d5400644bd97d20032151c2a3001912d6601800c893b2ca4006449b8c420032249cb97001911b65af800c88d3199c006443b8f6e003218ec31d00190ffe328800c83e307c400643e7921600321dec50300190e9e4d4800c86ef1c44006434794a20032198c89500190c9e3b1800c863323b400642dd92ca0032160c85300190ab6565800c85032a94006411382260032137caaf001908ee359800c8407299c00641ff954e00320e7c9e7001906fe0df800c82f305e400641cd8a1200320e4c507001905de0bb800c833f0724006418f831e00320c5c18b001906360c6800c833b146c00641978a3a00320c4c189001906460c8800c8237046c0064115822a0032090c1210019061e0e6800c82fb073c00640a98bfe089a03ec23910d501e6471879f115e20fc4118079100a02a4470803f07fe22ec03e85ff002a168c0be8618815320fc53f8197030e0ef42cf80a90f3e0edc48289b5040e25b20cbc0030f3d02a62cf8187074e02a20c0c073084a0c041a3417f86de25520bec3db07c60d2c2d185ff02fa003c0f1817f002505f610a835107420c241b680ef070205f40268aeb017a026c14040ef842a019c077888e82fb0e84204806d00ce0d4436f809b13ee19e41128c9b02fa0024141417582ea00320bdc3f3159d03fe2ff81e302f620f201fc03f12f901f6322807c8083008c24885d50e4a259c39187050cea168c10a844b0ba200340c080ff02d201040948c5304d903fe011811b022a26ac1428932808319142d182150082112c0b481290a9a07bc1f382030312023c1a88cd709f614743078b9901fe0d9a0b4c16902d6013425b41818bd20d3a06ac19d033e2af2069c0d501a500d601187230cea280401a872e82b30e543fe87fb07321fd440485a302b20d441c8836d00460a2414b89ab100105b64848bfe82b31fec1ca87fd06a20e643fa878502b22bac2d1880882b31e141ca87fd0ff60e643fa85cb08921c6c143880906a20c9c3f641558b96112415a804d0992058c4ec884e82a7173c1e940e58fde01043d640ad8a52000204ac5f50c4d020644680ad00be216a035c3a30f45000603583730262127c2d781e9032e301c59d87230e0a263c000406b82b2127c098815302b2039404a8131093e16bc04084690e461cac382869d08da01ac2ac82c102aa1a2c1984159893e16bc3534081830202540068081108620ec28c85a106de107441a40818102025407c818101ca07fc0d9821f046204c424f827105260b84475815915560b74391837702d907fe45f88b7106e0c642d0836f0526184a035c1b700d500060ff843b0001039615d8095010204c424f85af01ca1de445f88e3055a22041dc833b037623544ac88b2837727243878683006b1aa401a4181893e06ec4e440e581ca025441f8823030222ba072c095026216bc18a823b01ca09bc244881b08ee168c453426f893e0ab441788130bfe083c43a40e5812a127c2d780e504de1cac2ea426f82621a0434a826f139220ea072c095067602041dc861d062a03e41d5807306960f6420680eb01ca0ec435b85fb10320abe114858308ed08ee11d8095062a23fc244885c84770abc2448095062a23fc098849f0b5e212411d8493102a0ec415688750676273a156c2ad14f216ca249c095062a2124455423b83d208ea157c095062a23fc04082af114d1226289800c855f0c541d688490cc2140428883df192508ee4e487df1929) (q (ReplayFast.packedGroup 6 0x2da0a1c33f030504fe0e4815e823f068428689e0822f29ac27c4111896607f443f84ad11a5026e04d813e81e7002c44040f19092145c28280f281d716941dd89f080930a6c102400b80160f6415683a3022e002c25f88348017002c18a804915ae1f5c28888350b4621242c7836b075a0e8a024c31505d614040f68834801704440a183150a0217ec2da800b023e185c309857f0b0615ec0bf81c10272056c138816f038e0e8c1ea81e70092097407580f1056e07ec0fb87fa83f714042968a6b119d07de0fe800109c62a520f3c1fd08020ee42b5856f09c614d20e3c13902fe0e8c28085fb062a184c2bf861702b609c40b78583023e002c1ea83a5009209742c0857b07f627a20e0c17f0a0217ec2da87b88093056c13881fd070208f41a0856b0ade14d454984e3009202e20bfc31503ae053c1d1416f8a7211c20adc83108362d0a0a7c0f91509050e08885010bf616d40fe88b08223050c088866282870e8c07987b082230e8c28886b701e70d2c1d685a31855002e244800a81cf0d2c1d8400b81ce17e4188800b07620442005c5f90622039c1d8831501e6050c21585f903fa2cbc00583ab07c20f24036856b0ade148c31889f509c5044607983410a3e17e418a8cbb022215ec1f088388287071c5564117875a20d2088c5f90c6e18e42bd855f132503ce18a816f1069039e2fc83150a6e140423085010a6e0c541f081c107c214042fc831507fa0d0465d806d0afe15ec62c40df82360a8a04cc099027d02ae1a8839d12dd014614b805d01bd007e01186ce8037034c5d54015852204440a681fd002a0af40a7844b003e210c10c801b120a1ddc65e401b8ba2209400a82bd05220edc088814d0082007c4218051043207f4471814f00fe02ac45f8c29003614bc404401b889607a400d8b550b2e0d4c1aa8a8b010205d403d80ba815707f400f8015057a0a441db8111029a210c028814f089601fc10c80f30b820d445ea838916c2027c270847508f2112c16080ab0562151a00fc14f0896005415e802305220edc088814d00fe01040fe8117003e072c4828bc9183e26bc270815b03d220340a18ca501ce0f8c1ed845b0c1e16542cb81e503c60c9c38c84f9173211d45b0808682b7008c3f7880d03ba039a00fc291076e086400f8157935e12fc36a834b10b2212200fc0410ba2084c10c87ef18ee04440a68291002a0af40a7844b022e008c1db807f02ae007c15b84bf0daa203423b80e70bc216540f18764803f01042e8811105220edc00a814f029a0af42258117043231dc10987ef02ae008c03f8351003e1b7c4068143853e0a4403f8ca507c60f6c193840901d6089200fc3510432084c22582bd076e026c2dd8bd318460db422d8007003e050c0e781e682af0af415c8c2905e2128208bc3b70ba207f42c485bf09c2056c10c8157022d056e2df83b70ba207ec4a5815785aa31da0a7c291076e01fc0a7821902b619540e58585001a055a0adc015057a0a441db8111029a053c028821900fe07f42e8804111c623543b68c29057222fc2e0835116c21c245ff809f034610241e787290532209200ac291076e01fc0fe8015029e08640ad888111aa0a5c45484d1189614c42c487390bde05fc16982d904c60b920adc219076e01fc32a894b039616140ab84d106b1055e185861518d20f6c47c414f9086211c41d40158522005403f814f0496055c10c884300460226044880c829f16fc51c877b105d02260ab82190112039e2df8ca507c60f6c22d832702b60d5460440898b2e07940f18aeb0e31021e446822d044a039c0444015808201fc0888291002a07f40a68023029e210c3f782130b86241c60f880d03ba32941f183db0c1e116c193803d0926118c04381f6829f04440a685d1029e20242e1872710490bbe27f8758829f08642e88655029d005621980150a522dd401381ba802b17440fe883f11c6209400a82ee8523174441a8c11030b08640a7c0c51049044603f804103fa116408888b3182220d43dc8a1f04321dbc0a788a710ea30a407c815d833e09d2088c1fd08b201041db811110861eb410d838f029e0dd441781fb05aa30a441b818507f205720fdc3b7135e2f0408b4111808207f422c807f043207ec3e3838f022226d40cf8a1f110209d445f8c2901f107ee10c83b70caa072c4838a1f0b12161463486150c260f6c0fd8207839a1bba0fdc14f040e006a088c38f04320edc03f82e5052222fc0c2815d013e044203fc59b0a2901461728a390b7e162410c89370b3e17bc0fe84e1034603e40fd836b00a20f5c02f807f081a01ca178c9d5106d0b564178c2906fd0ac61c08cd1184502ae03d81750155098e03f834882bb0bc45b040418f4a22d4475804111d22b944228ad91471010602087a4808b0dbc2114041916a01043e4826311ae23ac2d1851300ae239449f84ab070607a4438872512ce2c1c39786a90aae1cb437d87230dca008c436877d008a19fc33d88830da2057415888c1072a0d3447a875884c723ac2d1838306de16e421c8423192e0f8c1ed8845105214640bc8331063208c4132826104c60e0416a80770319083e14d890e8187169414b80c306aa2d92020c8eb116a01041d6860b041e21120b1c3a90b96058a020c8b50706010446b88eb03d2211421d843906660dbc10a819f084606440c489a30a9a) (ReplayFast.packedGroup 6 0x122c2618146809f002c00283590cb20c1c1c783eb049208fc12283c9048e01b400c87f7005b168c08886130a021b1200cc511067215aa003c39d01d1001632c800b003200b4002804f0352006400282b5000d013e15a81fd0a9e0a62002c0050a9e172c003c02d001607f414c4005800a0ba401680190cb23154260804f0afe0644240853d04120214086821514d604140a38007055202d40a18053031d043600c84c1009e15fc240853d010a01ec32c813904e9021624480190982013c00285830bfa19640a186170796216c3c34059888a043a027c0050bfa19642448612808709b4138807b0441001600c84c10cb20434021800500b2050400883350a222f7c0a18617010a14f418282d7009e0f540a381910c2616342c28486832315fc2bd8486828317ec2808c9f1319016600c84c10cb2016423f8bdf071a140409c8a0280b304340218019098219640c880110cb2006419a84c10a22159423e8058821b006432c84c1028204340c881d0821b1304086847f044a2f7c00941418282111400c84c10cb209bc2428481021a15ec1128c69002509be00c84c10cb214d40e8c013066a09ba0a0c5ff0bf607440094059805a006400581fd056a0a6a021c02d003219642608141008601640c8829500110a6e1048299824622c214ac019066a130432c826f8a2204e42b742098cb206a61ea83d2832317ec280839a80b3130432c8059066a002429a85010272159a02cc4c1001619640fe80590012144414a80850ade15940d4847f07aa0efc16940438032196426085cb0ff20ad400483350a220a542b282d7010a14f4021819106260f4c0a341918afe16342ca8bd082831d14016c019001619642d18071022200b41f181410c2614040b28c93082e319c1ea81aa82cb066c215802e828319642ff8b76805b044400580710b4613042a88c5f0c2e18544b8851115b616342c785850be60d9c1c6848107220e742928c9302ca105c1678af5095600b437741118b462e1200cc659003214845bb406f80160dbc1f8850b089a0a6429a81408033122400c806f0bfa196409c86130f2a1ee410a874100f609d2037c87500321964104811103fa22c42448023001619641cc85d30e461cbc39686750df622ac42882ad07961e541a7829b048208c41c087fb157a01bc06b86708033006400582eb07ca0ab2042c4c31425006632c82090f621adc0e882ad027209bc181830d0ade05dc0ba81910986049400c8795010a01ec43d42298982313210dc83f0016210a109c5a3183107561ca8836820316fc25c81d50201055e0bc82f50926285c1134041849e0104504822680970b64169804b06910226044884281670c7c11440418622093c0204089906a1aec220808902ae02cc1d9839f123502ce04480b31069055e0ab88348167211c059883a811320d421482130f1220d441780230b3e0222109c14d04361e4401188350b3e0af43c483b7042620342ff829f0596116c2218765056e0d44168c36d0b76073e39881ce82af0b7c0ab421b906a167c16887890436178425f86d508ee2032074c19b005e03a425f840888830c1c56c88350b3e0e9e3af83a70c2502ce05984298f5a1e242e88947043502ce3c486bb106a167c219844112ce186c1a780d915b214a44d780b3091e1144144821b08521af4525883688831ad435d8835089214942948ae515b20c1c1f5823111ee1102224c707139220d4220c7ef0f12084e109821a87170e2c215c0e9081110a62e8874f128e084c3d681bb0fdd022e2cc808b0451108e30e8428881f187420744098c3a102220dc61d09c9103630e84de880718742a544018c3a1032020c63d00810fee319804087f318dc02043eb8c6a01021f0c63900810f7e1f0804085c30b8402043dd8a820102128c251008109261248040848f091c020425784ae01021ecc40300810f3e2a28040847f08fc0204245848a01021d8c53f00810eae29b8040871f148c02043898c620102127c24f00810e0e326804086ff191402043758c9601021acc5c500810d363018040867f180402043278b8e010218ac5c900810c463028040860f17e402040bf83f602fa17dc27907d504be2d8812e859f16a4167419584660652178c2eb0a350b560cf85068133001404c42cd8b461102165c1e30a1102960cf80a4840316b410040318bba00c2078c36f01e10ac625782ca855f04642d74269897209a2151c119060d0a7e2cd8ca4853717fc15742998b42266a148c5ab1355098e2d1849c84131684104408d8c0e0232028c5a500a102c62d180b083a30bac0e8403d83c600f20b6c3a102d902be0fe80ae84bb0ed4452424b8e7224920c3c187099501c60fe8b02802b01c400a41f78bf607da09fc43f027d03fe03080fe82031674080413d8b7e04f2048c20b0121042e0858014847b168c44f42378b961122112c5010a59086e5508014840b01e463e4111991e04420fdcb2b002901c610d807083ef141416641ed8c2a195c30981cd0761030e62580c2827b04f41db85cc83cf0f7c02041c78b460f8c23d40298b4a0bac3274027804e00a40f78746803b062400e8052811b05e404641c185f20bec22941a187ba01020aac3b502a9060e0eb83af029d00ce0198236828305042b2417f86a60eb41eb836a816b157c2ae80b482a319c40a8416f8e3e010c57d415b80ee)))) (q (q (ReplayFast.packedGroup 6 0x6e6020837f00ea22bc26d819983320d3a0d9c0410f7203be10a80ee830b01041bf8185116103be1bf815d068e03d40394019871e04e400c40cf87f209c41f481b305820e5c5da80cf0ce1031e29283eb046223dc35286b50aa631e2060c3a10b760d7407780c1002e031c03d41af89921ed403d81c3035d0666188825282e316441a68a23080d036e02684c912921ed406d8017035d04d610a82190f890246391832707420242072c35d0b7605c2059c3a1061102461a882da80db0ec402fc20b048a0c5403d81db012201b2020c843038a0524020878900f212245898307029a017c3f780e5062a0dcc41a85a303a9017e58980790912255c18381e9106a168c13182510c220f8c22d83ab062e15ac1a2805f04b20fac1f08327080d01062a88843038a052403a828d06e6066409a87ef101a0c5418381dd049e02cc020413583a6128c1ca8a5f0e461c1421981350e5a1bec415874f037213f427f8069177a104a0dcc70303a506660e9839514be1cac34e872d0d3e1c944b38789106a20342d181d309460c1c0a68275038e116c56b861913de12fc27d8289076a2cfc4178329056206642ad855517b60a3c0dc86b10e290a363c48843106a20dc1468075106a210c1d083510b46074c1b6828905210a363c48837101a168c13a845b197d09d60e68274838b07143d64207832e081a12bc1c70c26044410342298b46184c0888b2c84431c944b384ab123907d61ac822083ab184422d83ab07d60fec12b81f4838b1e244218075029220d40ea87ef045213ec2d183070c32116c0e2834e8453168c01181d309560c1c0e3834f0baa07140ee872515ae259c1a98229089d075641a81d509f6168c01181d309560c1c14686191626116c1a785d50e5e1c9435489670aae09d61ee808c83ab20d4183828d03a612ac41a80230e9e2c4c2ea87030e4a1cb41ac89670df619fc59b8453105e19ac13a81d511e90a362d183a684eb168c1a88aeb03a60d3c3818979046e1c62114c43108660d642cc41ed898e11ba086c3cf021905260a483a304ea08a407c8149060e08a4170827105820f7c1fc857b03d909d6114823f069e01d2102c5d100ea128c10241df98d21b120a4c27503be08a40a482e1033e09cc07c87a284eb08a40a4807300d623ec45941df8452052410a87a2829309d411482e100d6202407c8315048a082c13982c1037e07bc048c09d012205240ef8c5684eb09d411482e10f8e01ac07c828d11660eb413882c107be0f84212852507760f5c0008b3106b20cfc1ee83ea851b08fc413428787761bda076c3df01d909d647388b3045207ec03540158b3e0052137c5a30b3e239a135c80f0e961c5a119c58f028508a6421893f060e195c41a41d38112210203ac07511a900661c184c10452318400c41c5849e07fa0bac3f904e20f7c16040759076207c0e2837f0caa234c149879b04de1efc0018801082e22dc0cf865911a21dac2ff88ab0b4609ac1a883a1038e1c8c396872b0df61a7403a850302aa172c65f88790c1e0e645d5853b07d22a0437e4075833e125c29481d3046208d411982dd00ea03d403d84fb02ea0072137c81f038a1954469865911a20dfc555872b0d3a1cb437d869f0e4619d455c82930ed617fc2788801082e02b409688b71156168c0e38351074206a443c836b07320ca400d83db0c1e01a447c867d0056023436482c5051a149417e855484db13b427588c484a708fc1f541c584a607340cb81c511f109ae0118a0d05c6055443c42539156168c23b881e84a317f462341c5822222aa016c1e7005906561c4842680b7065402d41678a4a00041c740fb81f62dfa0b0c31104a2071200ec01d0319011e17080f9008e01cc13981d7002e070c0b3816107be0f844eb8549187a0cfc1fc4249872a2de2123c245062a0faa107c3630542226466c41e1887e04640af81e1066100661ac838f00e600641074243874a0f7c4a04225993a081446984a510fd08861c783ea83b7076c1c18272841f0e3c1c183ea84130914170827283df210c297882683a319fc44041c582ea089a0b1c20f02c5030e257888109621f1c25188d50f46030c45941af86f601ea05ec0230baa1c8c33a80bd1102000c40482150e5a1bec3928967104e067c45980c5035e000c40487790732105c20c862b117e0c8c3a683a101de0d44144830906da135c03640bd8006202410a85d1009a0cf420b88bf075202f404781ef104e04a40628253081d06be0c180f9017e09aa0c8c5a3032106a61a88aeb02ca00bc11b85cb10be0a1c1e641918bfe071c23b8111147d063e1e483af01f209d20a5c3ad089607f4271800b11021f1c1d788e70282202405a81a70a4a22fc2b2856706a20ff41e4809f0dbd051e00587a28283002c0a088b28287068419383fa82830f5c1de410f83420c9c0e2410d86b20faa074c0010ddd02d63e38001101102160d7840d0296011c039c249048e01b2027c3af01f209142f28243068201cc1e28969080100b618a824507f100661ac858d069a0cfc1c68480800b1964002838f06b20c1c1f582490792091c03680190452091411f823107f6002c0fe802d009e0f141ec8615056e334c2bf84810916123409488b100461fec2ec8b6f0e45013e32c8005071e0d6418383eb04920f24123806d003209140278009071a004400982870902) (q (ReplayFast.packedGroup 6 0x85439686fb0d3e19d422c8417035e21dc1cc803881c708541a880bf018102f6404801900ea038c24880bd0f8d038e3e38019002a105c45f801900ea055444084a9017902fe00a801900ea06a41a740078f2a001c05f8788818b03f42118190817f1e8c2d18075069e08e40ff8127035615d405f4007802a00642d480750f4617c43c282cd082e015c3cb879f040a311406283990f1e001c01a8466818b005400c85a900ea1e8c2f882cd00ae1e7c622872d0df61c944b38723040a1cf43c280c5025a104c583841907da05ea062c015003216a403a87a30be20b3402b879f188a08143c28417018a034e33f8466818b005400c85a900ea1e8c2f882cd00ae1e7c622872d0df61a7c3918675040a1e1420b87970e7a001c3c780398652006c5f580d309fa1d74062868900d200e2069c015065200642d48075188a1cac34e872d0d3e1c8c33a84170aaa088c29380d281b3005452b801881a72f6c062c01506520e6403a82c905620acc145870a8153129c176409f876a0e8443b40958ff6201c0fd878480cb06cc459405b8256005403a86710ce61d7446d403b825e09243cb402580b6054200ac0150f2a009400a88b103a60b9427b8818804b00642d48075002a00ec3b08851012a053425588b300160a4c4578aab069e1c8c39787250e5619d439b86a912ce1a743ca80c504821fec096809f08a6113c59b85730ce619bc03281c1051600942ad40658aee15cc00c80750cd610d403283c307ee19da04fc5ff052613ec06c82e70b06039c0bc815701522a8c12f83fe812b0054459803b002a1ee40cf8293029e1e52041c215033e0b7411883810af22af2035c0f90006082c3e3829303f1013e0cf81d48077005441a4037803201d43ac866f012a2c140db8720802b00dc0e98015006e086c421834b0b46006403a834f15562d8c27d82210da900de03581fb01c600dc03580f9075a00540a6809f001604e41d78287007615a419d83d702822cc42b58a030a4a02d4105804e807700dc04f806b01f20eb401d820b17ea063a01dc03700ea0d3c04f83af00d603e41d68287001600540a6807508160e041a0842107ae052c18d4037806e020c15e8019002a01d425585a900d603e41d6877910d20d3c55581030e461cbc392872b101219d439b86a912ce1a740568693025619ec339866f0d9203cc01d84ff05f2113c2ad8573004b06dc012872101a618a2079c07500322aac39289670e4621a4255845308a21d742b9857707860fa41fa802f117d00de03581fb0aa200540a684e7003201d425585a901f20eb41a78aab020603d4391872f0e4a20243bc8869110219d43548967015a2c1c5aa8693025204ac33d86730da200dc144873306d2256c48483c10bee0eec243848316620adc27a835105e60db41188583044d00de00c80ad00ea2aac396869f0e4a259c255845308a21d742b985770d220fdc3388037065a0b1a04fc09f11c5038e13788e70526043206ec607007902fe381807480cb06dc032409f85260d2c088822e80c303cc43e4015802a1eb400a87c705260d2c08882070c2d005600a806b013e210c1a5823d06f210b438c880d0b4600645b1878d02ee0ddc0898197045a038c0de8c8d04060184029401580d600541d68843069602fc662880c817f168c4b0401580d6005407c8215026a239c06e806b0aa2005411280be826b0a4c0ae40bf803201d400180f9033e15444e987230cea0b740a7834f052602fc404410d86960a0207ac2930696084a027c04f0989037622c800b04361f1c0c18146819f116445988350f72031c3ca40cb878e03261c58384818f04e410a8489055a19642f482f1068e057407a80dd0039027e07c8215113502460e988bd0932030203ec10b0f2901c6462826d062606b4201406d8956301a033c3b50b79017e47088b10cb201c2021c23f062217440a683830272059c02183eb0b16058201ac72f0d521c8c38284ab057e00d2020c05f00da019c123817107c1007e09a8781042e1e8200cc041029201d406380cf037207140a687a300320e0c1a788e3062208fc1bb801f10120c54105807d0a5d007e255802314421c944b38b070e5a1bec39786a9069e1de42ab867f1102007c45f839511e60bec065874c803f0d440cd8237005e027c39483d915d6032429940198f460064404820b018a0d3a00cc7a3003e00641a7867f062208fc0fa88e280330d640118869110200644718c45069e1cbc39683110219007e3d184ab086604c400f81a7140e024445f401f83d2053405a8525095600d400f8395117e0c9c0cc41c5818e033c0e287a283ab132466b41c5818e033c02087c7042a06e403a8023029207141c188e3188a1c944b3834f047e19fc16e888100f606bc0b084d71302165c65441c58f8e0854062882681970c9406541c386b2110c1ee84828373031c06780410367239c077c1fb0f45033e020837f060e0b342d1804106fe0c2c0888307038e0044009800904ee008c3098add09f618540a4807503f6090407784bd18ce095c622834f0e5e1cb4381823f0d521bec1ac80ce818f22cc0638794830b085c0f640c7830a01d40d9804106fe09040118307029221443fd80c706b200144578c45069e1cbc396810d847e1aa437d80cf821a01ec06740c780ea1fec183804106fe000429281b9018e0d3c381857b01b1) (ReplayFast.packedGroup 6 0x2a65c68006814f2d4c00340a192b2001a049c093000d027e0f88006813724c400340998346001a04ac29d000d02463718006811b268c00340819602001a03acae3000d01c6426800680db0724003406788ba001a02dc4cd000d013e0ce8006809b1154003403f88ae001a01ec45f000d00de21f8006806b107c003402f899e001a016c5a1000d009e14b8006804b1354003401f89a2001a00ec5a5000d0066170834d005900561d0809a8027001c1ac843d0b4a113420f838f086e00a408f8482801f001c21e815f0b4a0abc0468609050a11cc2cc4009800e10f433284bb09b201c2003c00910a2001c0e9886503f61e2a004c00703a6003c00488b1182209043ca4009801e001c0e98013002a07f42cf820d0b86007432a801f001204441858b26802b003c00388e70f42001c0e9809f00e9004e007800703a6153c00981fb07a60072009c075000e074c007803d0f4100262cf8019000e074c00a8655003e072c088830b126e004c004801107660d7c649400f801e1e5400388b100ea30440e984f7069d003e00381d3012a003c00381d303f6167c00e865502220c2c1b2801f800e074c0cb83e314310076003806503a5003e03a800f0866001c00c81d3002a1dd400e849511ce017c11585290e1e1c1c38681bb0d52259c37d832913f211441618418803b003c003801903a600543e2819f004a168c02f80af003e1e8400e887f096e30a424c88bd0742039200ec0070f42074c00f80250f8a01d41a780071292074c2ff81c7003a0c241c0837702de12fc18c401d800e074c2ff81c7007e067c466884b0c1e05e4059801c804b001c473400f800e074c04a800703a609bc00781fb0b7e009432a81110616009c2f881de804f001c0e9865503f617fc1664025800e03bc0e9400f80ea0d3c00387a1004a006401188e7002a05341378027117a0fbc007887f072600bc00a86f3082500be00a8019000e074c473805f06520fbc2ff84bd00ea129c3ba826f0e6e101437a86f9005e259c34e884b0c1e2c1c04685250ae206c42aa8559046a13fc0da402f8dea259c00381d300be01d45b184fb096a0d4c054400f8bfe001c0e98949005e00d400780ff02ee078c040807b15a620f201ac02f000e25240e9816f03262a8c04b884b05820ffa017c0071292074c2ff81c7097a099c1308377032612fc425860f063205e41ff8ad50319009e00c8007002a0d441d081a9174a0b44425402580ea0d3c003826f03a600940fd87a30b7e001c0e986550bfe061412b4025800e074c13780150f8a239c0cf80050bfe071c00f87a101b602441a18373004a27bc25a89b302f2021c47e801c804b001c0e98731054e037c16a400780ea001c13c882b004a1e2c1a782910a5d0096003882b04fe09e413d80190b5201d43f8878b004e1ebc01284910baa1c8c382880f10d21a642f48860804f12ac63a806c804b001c3f8878b1056214400c8015082e215443485a301c5001e03a8007004e20d401287fb069e13c44594025804e1d8400a80190b5201d420b802509221754391872b006a1c1439b869d019e30042948467026606c456084fd05dd009601380071166006400a8417114e1d8441a85a900ea00144578205188a1c8c392872d0e5619d439b89670df61a74017812d160e009443a83a9056a013420a8325065e05cc0958671006e08d412d404d802a00641f483ed07e60e1c02d88b8805f009c00c8015082e229c00387b9005e21d41cc8015004e20d400388b3000a22bc00c8417114e1ee40178875065216a403a8371188900be41a83a9009a013c15a84c912bd009e01385d1005d009e013800700ea019c04c809f89e20d3a04cc09900ea124400a80190b5222fc1ca85d30e5a1bec06c409980ea2b841a74067800e009c03a803d8a5e0d3a01cc00304160e844ae80a10132158c10e40278ba2009c017c843101a168c00a80c50031009e0038015003216a403a803909560d3c51087230e4a1cb4395867512ce1a7c37d869d004e00bc0ac88090b4603f44028b0700ce1ff401e85290e0604bc0f984ff18ca1042033c0190b52005403a8989144100f62d180fd100a01d400a801906a20e842e581a906d6032c3fa8c6705562eac19481cd011a0b141f683f30a4a0a2c0ec402f807200642d4801500ea28843918675004e0d3c0a68007082e00d4012809f16aa019c2d18005097e071c01e802f014e324c0e6830b011a05e42a1808700f6097405d81250b6d00be00c8015082e027c25f85a306a200bc1b685bb039e27ea033c019002a105c45f802f1101009600c85a9002a01d4510872d0df61cbc35487230cea12ac1cc867f0832035c1958024805f19d400a80190336059401780bf011e0f4455f82310a6500e60038015003216a403a85d1017a168c01c81590f52175c0cf8215018e1c8c22c870500ce300434c8129055605a418e829106aa0a245b2816d088d019e00a80190b5205642eb872d0df608542d180670fea10143fe8351018100e600380bd0b46005400c85a900ea105c01c84910baa0d3c07e80d308b100e600c8015082e001c05e85a30b5201d4002820508b21754391872d0e5619d434f86fb0d3a009c01c87bb06a20e842e580bf174a032c3d982ab07320ca400d806905922fac11182550eb900e600385a300ea00642d48015000a08142ea872301c6))) (q (q (ReplayFast.packedGroup 6 0x188c209401b8036239c00fc00903a1006e3d1802f042a01e40eb8005006a051c0c4854d02d50026004801b003e1c041d180050012006c32a80750576007c38080230f29002601c88b10012006c0168027076a04d408384b5007a048408c85a68073002401d80390212006a018c135004e00c201dc009003600ec0338047023a0082023c01b001a1964457403b801200e609a8027003600c60168133013e00c2004c01b0746006c00480668067053c03c4021800a1ee405687fa80131e54010800901561e843cf8781000a23c42d884970bb61c8c372827d0e5a1bec39e803a804b00141f183db01d2319a004c0270036016c0044021804e006c012800900421e842178070804304f4012802701220e741ed83e3071a012a004c0f5005a196424480b1018e0944004401b8f46006c459813500ba0ee4028804f0252011a00cc0f90416091418a8019041208ec0df817d0582028c01040318092169a00dc01b00571744032402381520ecc013801f03fa012c10b8baf14fa291200dc8b3000a239c00d88bf072a0aec4a787a301e60ed43e3849f0bb61c8c39686fb005600c4002820b01e6008c4134031800a0e5407987c7093e176c39786a90e4619d43bc8809016a04c409b88f701aa0344019402b800a0e54434877904920c8409780a111c500a61da80d8804700141228315062221aa00dc0ab116500262c3858d0b2a00dc58d4005800a022400285bf019e01fc00480e50046083457e85ed005600a400d402b800a002403e40238012008c3ca402998da120401882eb09d602ba011c0050b7e033c03f800901ca043408582190bda039c636803102920bac080811b05490086066809d01d900160048835000a008c010802900122062014c0f5005a153c00480e503ba2b8411c808a80470084002854f07a500160028021001220d4009c2930019001600488b1001220d40028067004100160048835004204cc0048005115e048c01685a90036004c43a839901c1004e0ac801280430024459401b80121e52009c5cb01ca037c15a810501c50026010800903f60222008c09301e10026004801100ee002409980fd0022006c2a780f5004200740728067007201142da83db07c6057401e81571096270c649820113f50046008880d0012004c008827508b6047a009c0110026203200dc05700dd004e004813301ea049c08f81c7083a108c1ed84dd15ad0046004801b104a002400d804507c60f6c09980f50b6a003403380e5025200840a8871f050a004c008401b808a03940338023026603d42da800501fa04ac010801d028a1754391872d0e5619d434f86fb0d3a00a43d588230fda204c5b38417025a0e641948bab003613a440d806917d60fa413583a109de00ac07b8647137d00a602283e307b604cc07a85b5001a019c072812900420544142801300221c6c20b87128023025c18c801105820e04130826502f20634043815a8027008407283a10b96266406440098052239c0048013104e00841ac804d1085013e027806d1661013607c80588027002400988e3009a0742009c01d0222035c009409383ce0f5c212405985c20c4411f8174809b00841da80df01b601341a98112808f0a140894009801200a60f78021805202243d180f5005216fc067801d01ca03bc01086550bce092c0828765090e026c02c40218b7e033c0fe801d01ca083457e8a8d0bda0dd40a484810062011c17a84eb020202ec0108899017901de07a854f003a011409983db08b605740ab8092805300a42a783d30f4500a601487a30f12019e1bf800c8053019c014407182761e12033c7a1074604cc07e87890f1e001433f879e805f00bc03c404d824204640a3835901ca00740828283018200fc04a833f07ba045c0e140098012210a014c78900131e8c00488e6801f030c4e940099012002407c83ad01ca0074007811902421ca4142882703ca025c075836d02fe2d5427782c10022013418c81790702021c0c680770171003e00480e5003a05fc413800f16620254038400f81ca019c00e806d027e00f406e872900da079400740098046105c45f83a106a202642e5800911020e642eb872d0d3e209c01488e301860ca41d08351003a32fc1b68aed019500a6072801d01a600a401a84dd02a20d6a0a2cc13028a1162033c01d00ce02cc04a414598261b4a038c04f00e1011e2a780e5090e12040a284f30805001e023800682bb083c003406f80de001a080c101000d05660b1800682af078400340298052001a075c0eb000d03c60788006827f04fc00340498092001a0aac1f7000d0546157800680c7018c003414f8ac2001a0a5c337000d05261348006815702ac003405180a2001a090c121000d051e1998006827b1194003411d823a001a09acc4b000d04ce21c8006825710ec003400d801a001a094c15f000d049e2348006824b0a8c00341198232001a08fc46d000d01160228006822725bc003411187ce001a086c13d000d0296052800681ff147400340fd8cca001a07ac36f000d017602e800681e718fc00340ef834a001a073c6d7000d039621e800681c71d4400340df8976001a06dc6db000d03665d9800681af136400340d3889a001a067c4b9000d031e5f28006818b317400340c189a6001a05fc187000d02f666c800681770d8400340b38936001a057cb8b000d) (ReplayFast.packedGroup 5 0x5400d80f900060b8400482b90002154400382f7001e004408781a1064e0e941c289b90a56164c2c0858f06ae2c6c05784eb0285003e00a800305c2006c07c8809001e1fea008c2e10012019c0028881016a1f1c45f85250262007a003c0150006006c1708215000e03ec0394007800a085400380010aa203e41708009057227d4139801707be090c1f081810a4a0e441d680b7011e001424b85ab001217643918005114e0df443a400f875a0042000c00505c2002415c8061001e0084000880900162012000c00502620004292801f0046068419383a504660e12011c8bf001622ea010c45900161f1a007c0f905c200bc10a8079001e29ba00fc0050b5616cc39186750e0a07ac23582310aee08441f0400f83ae0b84039834100c615b40a0819480070054001801b000a003c294814d0026007c05a400f8026238c09c83af002603e40078809003f040c413400f800a2a2410f4003802a006c07c8013001e004c22c87c7000a04e401a83af005e02fc0018215028e01540a58341031605aa007c06b0f8e20240a3800f104e1c8c33a80828037005400987a2802b005403388e7002a019c00f801b002a019a00dc8e7002a1e8c00d88e3000a091410580030706010200dc8e3002a1e8c00d88090f8e010c413401b800a0e0c0048215005e075c00d830f076201ea00dc0050706002410a802f03ae09cc18783ab010900560028009002a006c45888750042082c12688a715c2206200dc0050036005400482b900422fdc011887f117a30a402f4023800a002415c8bf7041613c4409824d10350086002801b002a00940108c2900450096019879e8047054c3cb402180121e3a00dc8b3002a1e8c47380050012082c15c8bf71102093445f4015803600b40138039002a22c401088af103219642874015800a006c013803900120ae4011855105ee005443f8c29117a126441280450742032c425858b02f2316c20d8154802b0014294855101ea00b40048133001a01140e383db004a00dc09f80b3024a00fc4a8803b088e1fb400a8261063100ee00280010cfe1eca011c01b00be006c0138039000a16c4004873f0baa1cb437d800d0cb2116443e8805043e00041cc80228073085401d8039116100ee10a803d001200ec33f8874807b00140048079005e196424482ad03ae15bc18082fe8077085401cc00501ea04cc0e3819f028e03fc046818900a6153405240278f42006c01380330f3e1e1400280ad0f0100ce32c800c804f1e8400d8795006603d40048045038e067c0a383db0cfe27ec1ff88128037006c47380050b62002439f85d50e5a1bec4408809016a1f1c1cc821f0047)) (q (ReplayFast.packedGroup 2 0xeb41a5823d014e1c6408a80c5003a05fc04080948007000400688410002000c00480110cfe20ba008c031000d000e000883f0002000c421400f8052001a006c001011100260008842800f00043c44003800203d42a8805704510006000802b0caa0032000c0150002004c4734001802a000c00d8019000a) (ReplayFast.packedGroup 1 0x3000220d2001c007000a00440a68003075a003400e817f0012002c1a5800f014e0dac4c382f7024a0a12008c0010f5a002400380010006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h58 h64
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u13 := (R u30 (R u14 (R u10 Z658 10) 14) 30)
  have u16 := (R u30 (R u14 (R u10 Z664 10) 14) 30)
  have u46 := (R u30 (R u14 (R u10 Z671 10) 14) 30)
  have u90 := (R u26 Z1288 26)
  have u25 := (R u30 (R u26 (R u10 Z1294 10) 26) 30)
  have u18 := (R u30 (R u26 (R u10 Z1305 10) 26) 30)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u30 (R u26 (R u14 Z1506 14) 26) 30)
  have u32 := (R u30 (R u26 (R u14 Z1512 14) 26) 30)
  have u22 := (R u30 (R u26 (R u14 Z1517 14) 26) 30)
  have u62 := (R u30 (R u26 (R u14 Z1519 14) 26) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4044,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1390,Z2418,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z368 71),(R Z4112 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2641,Z3335⟩,⟨Z811,(R u101 Z1933 101),Z2781,Z3776⟩,⟨(R Z1072 u69 69),Z2201,(R u121 Z2933 121),(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4060 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1444 u90 90),Z2475,Z3226⟩,⟨⟨Z529,(R Z4129 u62 62),Z529,Z529⟩,Z1758,Z2657,Z3500⟩,⟨Z909,Z2011,Z2802,Z3854⟩,⟨(R u71 Z1161 71),Z2253,(R u121 Z2977 121),(R Z3957 u12 12)⟩⟩,⟨⟨⟨Z181,(R Z4076 u32 32),Z181,Z181⟩,Z1584,(R u121 Z2523 121),Z3292⟩,⟨⟨(R Z598 u74 74),Z4146,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1825,Z2679,Z3613⟩,⟨Z952,Z2057,Z2843,Z3900⟩,⟨Z1212,Z2276,(R u121 Z3028 121),Z3994⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4095,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1639,Z2593,Z3309⟩,⟨⟨(R u71 Z742 71),Z4162,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 Z1879 37),Z2696,Z3696⟩,⟨Z1008,Z2145,Z2892,(R Z3921 u42 42)⟩,⟨(R u121 Z1277 121),Z2369,Z3096,(R Z4011 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1425,Z2432,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1712,Z2645,Z3353⟩,⟨(R u65 Z845 65),(R u101 Z1938 101),Z2788,Z3787⟩,⟨(R Z1124 u94 94),Z2219,(R u121 Z2937 121),(R (R Z3945 u12 12) u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4064 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1496 u94 94),Z2484,(R Z3234 u64 64)⟩,⟨⟨Z540,(R Z4133 u42 42),Z540,Z540⟩,Z1763,Z2661,Z3515⟩,⟨Z917,Z2028,Z2811,Z3861⟩,⟨(R u71 Z1171 71),Z2258,(R u57 Z3000 57),Z3982⟩⟩,⟨⟨⟨Z185,Z4081,Z185,Z185⟩,Z1589,Z2537,Z3296⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4150,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1843,Z2683,Z3641⟩,⟨Z966,Z2061,Z2855,Z3906⟩,⟨Z1219,(R u101 Z2310 101),(R u121 Z3038 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4099 u62 62),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1651,Z2616,Z3315⟩,⟨⟨(R u71 Z749 71),Z4166,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1891 101),Z2700,Z3721⟩,⟨Z1017,(R Z2165 u74 74),Z2908,Z3926⟩,⟨Z1341,Z2382,Z3100,(R (R Z4015 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4052 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1429,(R (R Z2456 u46 46) u64 64),Z3205⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1749,Z2649,Z3385⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1962 7) 37),Z2793,Z3820⟩,⟨(R Z1128 u94 94),Z2223,(R u121 Z2941 121),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4068 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1553,Z2488,Z3257⟩,⟨⟨Z579,(R Z4137 u42 42),Z579,Z579⟩,Z1788,Z2665,Z3551⟩,⟨Z926,Z2033,Z2829,Z3866⟩,⟨Z1177,Z2262,(R u57 Z3010 57),Z3986⟩⟩,⟨⟨⟨Z190,(R Z4085 u42 42),Z190,Z190⟩,Z1594,(R (R Z2565 u18 18) u58 58),Z3301⟩,⟨⟨(R u7 Z722 7),Z4154,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1854,Z2687,Z3651⟩,⟨(R (R Z992 u18 18) u28 28),(R u121 Z2093 121),Z2859,(R Z3910 u32 32)⟩,⟨Z1223,(R u101 Z2317 101),Z3052,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4103,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1656 u94 94),Z2621,Z3320⟩,⟨Z791,(R u101 Z1898 101),(R u101 Z2738 101),Z3756⟩,⟨Z1022,(R Z2169 u74 74),(R u57 Z2919 57),Z3931⟩,⟨Z1373,Z2389,Z3104,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4056 u29 29) u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1439,(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z3209 u94 94)⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,Z1753,Z2653,Z3427⟩,⟨Z897,(R u101 (R u71 Z1988 71) 101),Z2797,Z3829⟩,⟨(R u7 Z1139 7),Z2240,(R u121 Z2945 121),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z4072 u32 32),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1580,(R u57 Z2499 57),Z3261⟩,⟨⟨(R Z594 u74 74),Z4142,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1814,Z2675,Z3577⟩,⟨Z945,Z2053,Z2836,Z3881⟩,⟨(R (R Z1203 u22 22) u32 32),Z2267,(R u57 Z3014 57),(R Z3990 u42 42)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4089,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1600,Z2589,Z3305⟩,⟨⟨(R u71 Z733 71),Z4158,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1868,Z2691,Z3663⟩,⟨Z999,(R u121 Z2106 121),(R Z2884 u64 64),Z3917⟩,⟨Z1227,Z2358,(R (R Z3076 u28 28) u58 58),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4108,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2630,Z3324⟩,⟨Z803,(R u37 Z1906 37),Z2748,Z3761⟩,⟨Z1058,Z2191,(R (R u57 (R Z2929 u25 25) 57) u58 58),(R Z3935 u62 62)⟩,⟨Z1384,Z2409,(R u121 Z3132 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4045,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1391,Z2420,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z370 71),Z4113,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2642,Z3339⟩,⟨(R (R Z833 u18 18) u25 25),(R u101 Z1934 101),Z2783,Z3780⟩,⟨(R Z1075 u69 69),Z2205,(R u121 Z2934 121),(R (R Z3941 u12 12) u22 22)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4061 u29 29),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1487,Z2476,Z3231⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1759,Z2658,Z3505⟩,⟨(R Z912 u90 90),Z2022,Z2805,Z3858⟩,⟨(R u71 Z1165 71),Z2255,(R u121 Z2978 121),(R (R Z3958 u12 12) u62 62)⟩⟩,⟨⟨⟨Z182,(R (R Z4077 u32 32) u62 62),Z182,Z182⟩,Z1585,(R u121 Z2525 121),Z3293⟩,⟨⟨Z637,Z4147,Z637,Z637⟩,Z1833,Z2680,Z3620⟩,⟨Z958,Z2058,Z2845,(R Z3901 u22 22)⟩,⟨Z1213,(R (R Z2299 u13 13) u46 46),(R u121 Z3029 121),Z3995⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4096,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1641,Z2594,Z3310⟩,⟨⟨(R u71 Z745 71),(R Z4163 u62 62),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R Z1888 u5 5) 37),Z2697,Z3703⟩,⟨Z1009,Z2148,Z2903,(R Z3922 u42 42)⟩,⟨(R u121 Z1279 121),Z2372,Z3097,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1426,Z2433,Z3187⟩,⟨⟨(R u65 Z431 65),Z4117,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1724,Z2646,Z3359⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),Z2790,Z3789⟩,⟨Z1125,Z2220,(R u121 Z2938 121),(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4065 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1497 u94 94),Z2485,(R Z3235 u64 64)⟩,⟨⟨Z541,(R Z4134 u42 42),Z541,Z541⟩,Z1765,Z2662,Z3519⟩,⟨Z919,Z2029,Z2813,Z3862⟩,⟨(R u71 Z1172 71),Z2259,(R u57 Z3001 57),(R Z3983 u29 29)⟩⟩,⟨⟨⟨Z186,Z4082,Z186,Z186⟩,Z1590,Z2541,Z3297⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4151 u62 62),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1844,Z2684,Z3644⟩,⟨Z969,Z2064,Z2856,(R Z3907 u29 29)⟩,⟨Z1220,(R u101 Z2311 101),(R u121 Z3039 121),(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4100 u62 62),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1653 u94 94),Z2618,Z3317⟩,⟨⟨(R u71 Z751 71),(R Z4167 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1892 101),(R u101 Z2729 101),Z3722⟩,⟨Z1018,(R Z2166 u74 74),Z2909,Z3927⟩,⟨(R (R Z1363 u25 25) u28 28),Z2383,Z3101,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4053 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1430,(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z3206 u94 94)⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4121,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1750,Z2650,Z3386⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),Z2794,Z3823⟩,⟨Z1129,Z2228,(R u121 Z2942 121),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4069 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1571,(R u57 Z2490 57),Z3258⟩,⟨⟨Z581,(R (R Z4138 u42 42) u62 62),Z581,Z581⟩,Z1791,Z2666,Z3572⟩,⟨Z932,Z2048,Z2832,Z3868⟩,⟨Z1182,Z2263,(R u57 Z3011 57),Z3987⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4086 u42 42),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1595,(R (R Z2567 u18 18) u58 58),Z3302⟩,⟨⟨(R u7 Z723 7),Z4155,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1865,Z2688,Z3654⟩,⟨(R (R Z994 u18 18) u28 28),(R u121 Z2096 121),Z2863,Z3913⟩,⟨Z1224,(R u101 Z2320 101),(R (R Z3073 u58 58) u64 64),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4104,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1657,Z2625,Z3321⟩,⟨Z794,(R u101 Z1899 101),(R u101 Z2740 101),Z3758⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2170,(R u57 Z2923 57),Z3932⟩,⟨Z1374,Z2392,Z3105,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4057 u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1440,Z2463,(R Z3210 u94 94)⟩,⟨⟨Z523,Z4126,Z523,Z523⟩,Z1754,Z2654,Z3430⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z2798,Z3830⟩,⟨(R u7 Z1143 7),Z2250,(R u121 Z2973 121),(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z4073 u32 32),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1581,(R u57 Z2503 57),Z3262⟩,⟨⟨(R Z595 u74 74),Z4143,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1817,Z2676,Z3578⟩,⟨Z947,Z2054,Z2837,Z3883⟩,⟨(R (R Z1206 u22 22) u32 32),Z2268,(R u57 Z3015 57),Z3991⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4090,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1604,Z2590,Z3306⟩,⟨⟨(R u71 Z736 71),Z4159,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1869,Z2692,Z3665⟩,⟨Z1000,(R u121 Z2109 121),(R Z2885 u64 64),Z3918⟩,⟨Z1228,Z2361,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R Z4008 u22 22) u42 42)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4109,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2636,Z3327⟩,⟨Z804,(R u37 Z1908 37),Z2753,Z3762⟩,⟨Z1060,Z2193,(R u121 Z2930 121),(R Z3936 u62 62)⟩,⟨Z1386,Z2411,(R u121 Z3136 121),(R Z4041 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1392,Z2427,(R u121 Z3144 121)⟩,⟨⟨Z386,(R Z4114 u42 42),Z386,Z386⟩,(R u101 (R u65 Z1703 65) 101),Z2643,Z3341⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z2784,Z3784⟩,⟨Z1106,Z2217,(R u121 Z2935 121),(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4062 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1494 u94 94),Z2479,(R Z3232 u64 64)⟩,⟨⟨Z535,Z4131,Z535,Z535⟩,Z1760,Z2659,Z3508⟩,⟨(R Z914 u90 90),Z2025,Z2806,Z3859⟩,⟨(R u71 Z1167 71),Z2256,(R u121 Z2980 121),(R Z3959 u12 12)⟩⟩,⟨⟨⟨Z183,(R Z4078 u32 32),Z183,Z183⟩,Z1586,(R u121 Z2529 121),Z3294⟩,⟨⟨Z641,Z4148,Z641,Z641⟩,Z1839,Z2681,Z3632⟩,⟨Z961,Z2059,Z2850,(R Z3902 u22 22)⟩,⟨Z1215,(R u101 Z2304 101),(R u121 Z3036 121),Z3996⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4097,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1642,Z2613,Z3311⟩,⟨⟨(R u71 Z746 71),Z4164,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 Z1889 101),Z2698,Z3716⟩,⟨Z1012,Z2154,Z2906,Z3924⟩,⟨(R u121 Z1280 121),(R Z2377 u78 78),Z3098,(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4050 u29 29) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1427,Z2434,Z3195⟩,⟨⟨(R Z436 u74 74),Z4118,(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R Z1734 u2 2) u42 42),Z2647,Z3382⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z2791,Z3791⟩,⟨(R Z1126 u94 94),Z2221,(R u121 Z2939 121),(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4066 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1498 u94 94),Z2486,(R Z3236 u64 64)⟩,⟨⟨Z545,(R Z4135 u42 42),Z545,Z545⟩,Z1773,Z2663,Z3545⟩,⟨Z922,Z2030,Z2815,Z3863⟩,⟨(R u71 Z1174 71),Z2260,(R u57 Z3002 57),(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z187,Z4083,Z187,Z187⟩,Z1591,(R Z2562 u58 58),Z3299⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4152,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,Z1848,Z2685,Z3645⟩,⟨Z970,(R u57 Z2076 57),Z2857,(R Z3908 u29 29)⟩,⟨Z1221,(R u101 Z2313 101),(R u121 Z3040 121),(R (R Z4001 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4101,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1654 u94 94),Z2619,Z3318⟩,⟨Z754,(R u101 Z1895 101),(R u101 Z2732 101),Z3733⟩,⟨Z1020,(R Z2167 u74 74),Z2910,Z3928⟩,⟨(R (R Z1364 u25 25) u28 28),Z2385,Z3102,(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4054 u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1437,(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z3207 u94 94)⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z4123,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,Z1751,Z2651,Z3388⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),Z2795,Z3825⟩,⟨(R u7 Z1135 7),Z2229,(R u121 Z2943 121),(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨Z141,(R (R Z4070 u32 32) u42 42),Z141,Z141⟩,Z1572,(R u57 Z2493 57),Z3259⟩,⟨⟨Z592,(R Z4139 u42 42),Z592,Z592⟩,Z1799,Z2667,Z3574⟩,⟨Z935,Z2049,Z2833,Z3875⟩,⟨Z1189,Z2264,(R u57 Z3012 57),Z3988⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4087,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1597,Z2586,Z3303⟩,⟨⟨(R u7 Z725 7),(R Z4156 u62 62),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1866,Z2689,Z3658⟩,⟨(R Z995 u28 28),(R u121 Z2100 121),(R Z2880 u64 64),Z3914⟩,⟨Z1225,(R u101 Z2322 101),(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4105 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1658 u94 94),Z2626,Z3322⟩,⟨Z801,(R u101 Z1901 101),(R u101 Z2742 101),Z3759⟩,⟨Z1051,Z2185,(R u57 Z2924 57),Z3933⟩,⟨Z1379,Z2394,(R u57 Z3116 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4058 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1441 u90 90),Z2468,Z3211⟩,⟨⟨Z525,Z4127,Z525,Z525⟩,Z1755,Z2655,Z3467⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),Z2799,Z3833⟩,⟨(R u7 Z1148 7),Z2251,(R u121 Z2974 121),(R Z3955 u12 12)⟩⟩,⟨⟨⟨Z178,(R Z4074 u32 32),Z178,Z178⟩,Z1582,(R u121 Z2516 121),Z3263⟩,⟨⟨(R Z596 u74 74),Z4144,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1818,Z2677,Z3579⟩,⟨Z948,Z2055,Z2839,(R Z3895 u12 12)⟩,⟨Z1209,Z2269,(R u121 Z3026 121),Z3992⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4092,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1605,Z2591,Z3307⟩,⟨⟨(R u71 Z739 71),(R Z4160 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1870,Z2693,Z3666⟩,⟨Z1002,Z2112,Z2886,Z3919⟩,⟨(R u121 Z1274 121),Z2366,Z3084,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4110,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2637,Z3328⟩,⟨(R Z806 u78 78),(R u37 Z1911 37),Z2754,Z3763⟩,⟨Z1064,Z2194,(R u121 Z2931 121),Z3937⟩,⟨Z1388,Z2414,(R u121 Z3137 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1393,Z2430,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z424 65),(R Z4115 u42 42),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2644,Z3352⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),Z2786,Z3786⟩,⟨(R Z1123 u94 94),Z2218,(R u121 Z2936 121),(R (R Z3944 u12 12) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4063 u29 29) u62 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1495 u94 94),Z2482,(R Z3233 u64 64)⟩,⟨⟨Z538,(R Z4132 u42 42),Z538,Z538⟩,Z1761,Z2660,Z3512⟩,⟨(R Z916 u90 90),Z2026,Z2808,Z3860⟩,⟨(R u71 Z1169 71),Z2257,Z2999,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z184,Z4080,Z184,Z184⟩,Z1588,(R u121 Z2532 121),Z3295⟩,⟨⟨Z644,Z4149,Z644,Z644⟩,Z1841,Z2682,Z3635⟩,⟨Z964,Z2060,Z2853,Z3905⟩,⟨Z1217,(R u101 Z2307 101),(R u121 Z3037 121),(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4098,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1650,Z2615,Z3314⟩,⟨⟨(R u71 Z748 71),(R Z4165 u62 62),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 Z1890 101),Z2699,Z3719⟩,⟨Z1015,Z2164,Z2907,Z3925⟩,⟨(R Z1282 u90 90),(R Z2379 u78 78),Z3099,(R Z4014 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4051 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1428,Z2435,Z3198⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,(R (R Z1737 u2 2) u42 42),Z2648,Z3384⟩,⟨(R u65 Z851 65),Z1958,Z2792,Z3792⟩,⟨(R Z1127 u94 94),Z2222,(R u121 Z2940 121),(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4067 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1499,Z2487,Z3246⟩,⟨⟨Z577,(R Z4136 u42 42),Z577,Z577⟩,Z1787,Z2664,Z3550⟩,⟨Z924,Z2031,Z2824,Z3864⟩,⟨(R u71 Z1175 71),Z2261,(R u57 Z3003 57),Z3985⟩⟩,⟨⟨⟨Z188,Z4084,Z188,Z188⟩,Z1592,(R (R Z2563 u18 18) u58 58),Z3300⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,Z1850,Z2686,Z3649⟩,⟨Z976,(R (R Z2086 u9 9) u42 42),Z2858,(R Z3909 u32 32)⟩,⟨Z1222,(R u101 Z2316 101),(R u121 Z3041 121),(R (R Z4002 u22 22) u32 32)⟩⟩,⟨⟨⟨Z334,Z4102,Z334,Z334⟩,(R Z1655 u94 94),Z2620,Z3319⟩,⟨Z790,(R u101 Z1896 101),(R u101 Z2736 101),Z3735⟩,⟨Z1021,(R Z2168 u74 74),Z2911,Z3930⟩,⟨(R (R Z1365 u25 25) u28 28),Z2388,Z3103,(R Z4035 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4055 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1438,(R (R Z2460 u16 16) u64 64),(R Z3208 u94 94)⟩,⟨⟨Z520,Z4124,Z520,Z520⟩,Z1752,Z2652,Z3390⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),Z2796,Z3828⟩,⟨(R u7 Z1137 7),Z2231,(R u121 Z2944 121),(R Z3952 u12 12)⟩⟩,⟨⟨⟨Z160,(R Z4071 u32 32),Z160,Z160⟩,(R (R Z1577 u29 29) u32 32),(R u57 Z2497 57),Z3260⟩,⟨⟨(R Z593 u74 74),Z4141,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1813,Z2674,Z3575⟩,⟨Z938,Z2051,Z2834,Z3880⟩,⟨Z1201,Z2265,(R u57 Z3013 57),Z3989⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4088,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1598,Z2588,Z3304⟩,⟨⟨(R (R Z728 u13 13) u16 16),Z4157,(R (R Z728 u13 13) u16 16),(R (R Z728 u13 13) u16 16)⟩,Z1867,Z2690,Z3661⟩,⟨(R (R Z996 u18 18) u28 28),(R u121 Z2102 121),(R Z2881 u64 64),Z3916⟩,⟨Z1226,Z2356,(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4106,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1659,Z2627,Z3323⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101),Z3760⟩,⟨Z1054,Z2188,(R u57 Z2926 57),Z3934⟩,⟨Z1381,Z2398,(R u57 Z3117 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4059 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1442 u90 90),Z2472,Z3225⟩,⟨⟨Z526,(R Z4128 u62 62),Z526,Z526⟩,Z1756,Z2656,Z3477⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),Z2801,Z3835⟩,⟨(R u7 Z1149 7),Z2252,(R u121 Z2975 121),(R Z3956 u12 12)⟩⟩,⟨⟨⟨Z179,(R Z4075 u32 32),Z179,Z179⟩,Z1583,(R u121 Z2519 121),Z3291⟩,⟨⟨Z597,(R Z4145 u62 62),Z597,Z597⟩,Z1822,Z2678,Z3610⟩,⟨Z950,Z2056,Z2841,(R Z3896 u12 12)⟩,⟨Z1210,Z2272,(R u121 Z3027 121),Z3993⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1637,Z2592,Z3308⟩,⟨⟨(R u71 Z740 71),Z4161,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 Z1873 37),Z2694,Z3670⟩,⟨Z1003,Z2144,Z2888,Z3920⟩,⟨(R u121 Z1276 121),Z2367,Z3095,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4111,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2639,Z3333⟩,⟨(R Z808 u78 78),(R u101 Z1932 101),Z2765,Z3775⟩,⟨Z1067,Z2195,(R u121 Z2932 121),Z3938⟩,⟨Z1389,Z2415,(R u121 Z3138 121),Z4043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
