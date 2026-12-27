import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s1445055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (lf 59926672416781) (lf 14430134419) (lf 139104396091627)) (node (node (lf 82209907429036952849055752) (lf 3244381) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094058533) (lf 104576584825608357357961242) (lf 958547)) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (lf 1144019321196232862) (lf 140202833862815) (lf 17114816747)) (node (lf 1335331) (lf 8560262142083443769540) (lf 65428391780423) (lf 141304291786976))) (node (node (node (lf 13221568645) (lf 3309887) (lf 13221568645) (lf 13221568645)) (lf 6936768500368374268044) (lf 8117540287063797563540) (lf 9298240007368015970476)) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (lf 94905178115550791936065562) (lf 68725987057749) (lf 2007251)) (node (node (lf 121508719730843) (lf 138552693194836) (lf 121508719730843) (lf 121508719730843)) (lf 55530505183301) (lf 141302345490649) (lf 141304224653501)) (node (lf 6778363941) (lf 5436448781) (lf 62129454243941) (lf 3178761))) (node (node (node (lf 13490069641) (lf 3424585) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 9076798002144061571270) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 3211631) (lf 117108525670533) (lf 117108525670533)) (lf 499741) (lf 139103053766869) (lf 7852564565)) (node (lf 6375596059) (lf 125908377182341) (lf 7181492323) (lf 115457138711704186634747966)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 7449976939) (lf 3358995))) (node (node (node (lf 918828892453707908) (lf 3391829) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849709) (lf 6510288969) (lf 111225898279995991998988336)) (node (node (lf 1261025489326342152) (lf 3277175) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1564735) (lf 53332690034775) (lf 2023655)) (node (lf 2214846493) (lf 57729259986953) (lf 59930162274341) (lf 9408965512754617893054)) (node (lf 58827831894059) (lf 132506252353737) (lf 68726792478821) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (lf 90673421238057828838834188) (lf 102762974726248130400632900) (lf 139104127639725)) (node (node (lf 11879587985) (lf 3244383) (lf 11879587985) (lf 11879587985)) (lf 1387172460931465236) (lf 16846151899) (lf 974931)) (node (node (lf 120409073868947) (lf 109961632350236) (lf 120409073868947) (lf 120409073868947)) (lf 4228259873) (lf 1008928926708973726) (lf 16846119099)) (node (lf 6644080675) (lf 8560262142083443769480) (lf 108203214755541699262988326) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (lf 8707709974640019669132) (lf 9003002018649834291348) (lf 69826572574823)) (node (node (lf 5704425491) (lf 3359079) (lf 5704425491) (lf 5704425491)) (lf 7010609527555859234970) (lf 68725987057693) (lf 2023635)) (node (node (lf 8117288054694580748428) (lf 1884262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55531042086981) (lf 141302345441489) (lf 9445872513900345131228)) (node (lf 15369281699) (lf 6241755149) (lf 1621357445551800392) (lf 3178765))) (node (node (node (lf 24740957888517) (lf 3244363) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 9076798002144061472918) (lf 1144046262788374702)) (node (node (lf 2080563219) (lf 3375473) (lf 2080563219) (lf 2080563219)) (lf 8389107741) (lf 139103322218709) (lf 16980549845)) (node (lf 10805829787) (lf 1630279) (lf 15772459235) (lf 115457101795695841518534718)) (node (lf 1368229) (lf 62127843418129) (lf 7181459499) (lf 3326231))) (node (node (node (lf 148437157003280) (lf 3539285) (lf 148437157003280) (lf 148437157003280)) (lf 132503030833297) (lf 123709622509769) (lf 132507192107217)) (node (node (lf 1261056276323024904) (lf 3219847) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 8523341871) (lf 69825498701855) (lf 8389615723)) (node (lf 6509830173) (lf 48933703852041) (lf 107598678058756990325784612) (lf 8658083965)) (node (lf 10994736881380318601250) (lf 1080987069898621072) (lf 62129722662989) (lf 3211559)))) (node (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (lf 103915460059301) (lf 102762974726246480931749908) (lf 139104396091597)) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (lf 1564851) (lf 1810525) (lf 1007667)) (node (node (lf 1286173) (lf 1277980) (lf 1286173) (lf 1286173)) (lf 1441185969645944864) (lf 53332690051153) (lf 114852675792889672658419804)) (node (lf 11476983971) (lf 181426532859980) (lf 131407143526599) (lf 3285391))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 65427317907479) (lf 69826438291503)) (node (node (lf 5704491029) (lf 3506535) (lf 5704491029) (lf 5704491029)) (lf 9224218816401005428890) (lf 68725718491165) (lf 1859795)) (node (node (lf 8117414157133615890572) (lf 2080894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11953940565911115702276) (lf 9445746397716005191840) (lf 9335178535360133824700)) (node (lf 15369281669) (lf 14832771277) (lf 132506789404873) (lf 3162383))) (node (node (node (lf 95117487743109) (lf 3440973) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 48934106603593) (lf 62129856946225)) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (lf 139100906021037) (lf 139103322218653) (lf 8523800679)) (node (lf 10671579287) (lf 127008023060679) (lf 15772442787) (lf 140204578824415)) (node (lf 11879620745) (lf 62128917192721) (lf 16040943843) (lf 3490073))) (node (node (node (lf 11678236816) (lf 3490135) (lf 11678236816) (lf 11678236816)) (lf 417827) (lf 123159866687688) (lf 9445818464107210014896)) (node (node (lf 32437539397651) (lf 3441021) (lf 32437539397651) (lf 32437539397651)) (lf 11732696719070832476190) (lf 12913288357932669026334) (lf 8523833435)) (node (lf 794657) (lf 114912455614661) (lf 9003074085041039229124) (lf 70926889525345)) (node (lf 129205167038635) (lf 5704933395) (lf 62129722466349) (lf 3244331)))) (node (node (node (node (lf 4630814725) (lf 3440955) (lf 4630814725) (lf 4630814725)) (lf 103915728511141) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 68725718605909) (lf 111830139851395718072385586)) (node (node (lf 103914654638235) (lf 1523770) (lf 103914654638235) (lf 103914654638235)) (lf 1441222253663879200) (lf 106390194929471083827036192) (lf 114852565098911132447113276)) (node (lf 3020202019) (lf 15705260236) (lf 9076843046387410583718) (lf 3449251))) (node (node (node (lf 1188989885118226436) (lf 3227975) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 7449468971) (lf 103367511405016791359471638) (lf 140203907735787)) (node (node (lf 1946329093) (lf 3391851) (lf 1946329093) (lf 1946329093)) (lf 4094124061) (lf 105181121517887267174711324) (lf 2007157)) (node (lf 4228128799) (lf 125908377215173) (lf 1859683) (lf 70927023595583)) (node (lf 11745419427) (lf 13758931085) (lf 16175145189) (lf 3293455))) (node (node (node (lf 112711552868493) (lf 3227987) (lf 112711552868493) (lf 112711552868493)) (lf 7583703085) (lf 5973401673) (lf 62129454063665)) (node (node (lf 2214780949) (lf 3424627) (lf 2214780949) (lf 2214780949)) (lf 138551150198956) (lf 139103053652125) (lf 17114783975)) (node (lf 14966579351) (lf 1646665) (lf 59930162520101) (lf 9445881521099734106302)) (node (lf 1400875) (lf 132505178579145) (lf 1941613) (lf 3277083))) (node (node (node (lf 3288473609) (lf 3440987) (lf 3288473609) (lf 3288473609)) (lf 1466531) (lf 6241869907) (lf 9445818463007429755056)) (node (node (lf 10404369013426501148690) (lf 3359103) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200551866543) (lf 140202833862875) (lf 17114833147)) (node (lf 88521290514576) (lf 114912455614601) (lf 9003074083391570215076) (lf 141304359002353)) (node (lf 1417261) (lf 14430150867) (lf 68726792233005) (lf 3391789))))) (node (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (lf 90671650296583557193433100) (lf 14698569875) (lf 132507057873069)) (node (node (lf 9731940489) (lf 3277149) (lf 9731940489) (lf 9731940489)) (lf 7852040213) (lf 14967087323) (lf 958515)) (node (node (lf 120407060603027) (lf 3506559) (lf 120407060603027) (lf 120407060603027)) (lf 4228358193) (lf 140202699612375) (lf 17114816731)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 108203214782563847118798918) (lf 141304157569248))) (node (node (node (lf 10000375941) (lf 3326271) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486564) (lf 9003002018649834406036) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105016045559963) (lf 53332555767837) (lf 2007219)) (node (node (lf 103914654638229) (lf 1753174) (lf 103914654638229) (lf 103914654638229)) (lf 55531042054213) (lf 123710025179297) (lf 141304224522429)) (node (lf 6778298373) (lf 6241755205) (lf 57731273498697) (lf 3211529))) (node (node (node (lf 109960827576452) (lf 3457353) (lf 109960827576452) (lf 109960827576452)) (lf 11745452199) (lf 8191327264458147414166) (lf 140203773485231)) (node (node (lf 85771907383428) (lf 3285391) (lf 85771907383428) (lf 85771907383428)) (lf 1024061) (lf 121510733455517) (lf 958565)) (node (lf 4228112407) (lf 954875284611965060) (lf 6913024035) (lf 115457138711704186634616894)) (node (lf 1892519) (lf 1712209) (lf 7315742819) (lf 3211543))) (node (node (node (lf 253969) (lf 3424597) (lf 253969) (lf 253969)) (lf 16174686383) (lf 12691792317210438565960) (lf 111225898279995991730552880)) (node (node (lf 10330573015638220111880) (lf 3342711) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 4228341807) (lf 69825498701915) (lf 2023639)) (node (lf 270367) (lf 57729796874309) (lf 107598678076773038304280644) (lf 2105473)) (node (lf 58827831861283) (lf 123709085524113) (lf 59930565189677) (lf 3522845)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (lf 90673421238059478307602444) (lf 102762089264516544363790356) (lf 139104396091621)) (node (node (lf 14027071633) (lf 3277151) (lf 14027071633) (lf 14027071633)) (lf 1387172460260261908) (lf 14967070875) (lf 974899)) (node (node (lf 837756402579759250) (lf 125354795368476) (lf 837756402579759250) (lf 837756402579759250)) (lf 8657559601) (lf 1144037465621479582) (lf 9372081034554964132026)) (node (lf 6644129827) (lf 8560262142083443753096) (lf 108203214782563847118569510) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 1761367) (lf 62129856897071)) (node (node (lf 1946329107) (lf 3408231) (lf 1946329107) (lf 1946329107)) (lf 9224227824150620029098) (lf 68725718556749) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 1966192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55531042021381) (lf 141302345441441) (lf 9445872513900345131196)) (node (lf 125905692565667) (lf 7315496973) (lf 132506789404901) (lf 3195149))) (node (node (node (lf 9887652997286160605188) (lf 3260747) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040452263) (lf 9076798001593970114710) (lf 1144045712696983726)) (node (node (lf 5838659603) (lf 3408241) (lf 5838659603) (lf 5838659603)) (lf 8389107757) (lf 123709890928797) (lf 16443547861)) (node (lf 10805829783) (lf 56630687899719) (lf 15369789603) (lf 141304358985967)) (node (lf 1450151) (lf 62128917192777) (lf 109412288176133265261609002) (lf 3375385))) (node (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (lf 16174686353) (lf 123709622493385) (lf 141303419347177)) (node (node (lf 1261056276323008520) (lf 3375485) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 8523341855) (lf 69825364451415) (lf 8389615707)) (node (lf 53328528777233) (lf 57729796874249) (lf 107598678076771388835266596) (lf 70927023743073)) (node (lf 96218878664867) (lf 1728595) (lf 62129722662957) (lf 3227943)))) (node (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (lf 130303739125925) (lf 102762974726248130400518164) (lf 139104396091565)) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 1564823) (lf 53332555817045) (lf 811091)) (node (node (lf 85835946946058649289785356) (lf 138548935098396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1441222253663977520) (lf 106389051217826615441096736) (lf 114852675792889672658419772)) (node (lf 15235113123) (lf 1794253) (lf 9076870068535266394310) (lf 3293443))) (node (node (node (lf 1140924421) (lf 3547567) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 103367511432038939215151174) (lf 13503521126143666995246)) (node (node (lf 172037) (lf 3539303) (lf 172037) (lf 172037)) (lf 9224227823600260169882) (lf 105180088500219139439820828) (lf 1859763)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 9445746397716005126304) (lf 9445872510601273245884)) (node (lf 125905692565637) (lf 15906513101) (lf 16175145191) (lf 3211535))) (node (node (node (lf 112709673787525) (lf 3178833) (lf 112709673787525) (lf 112709673787525)) (lf 3288719405) (lf 5973401685) (lf 62129856913457)) (node (node (lf 14429642899) (lf 3539313) (lf 14429642899) (lf 14429642899)) (lf 139100906021021) (lf 139103053717709) (lf 8523800663)) (node (lf 12819095707) (lf 14362935495) (lf 1053968771944571042) (lf 140204578824383)) (node (lf 1908913) (lf 12396644407632368042000) (lf 16040943787) (lf 3522841))) (node (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (lf 417811) (lf 123159866671304) (lf 8892402629997261095088)) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (lf 12819325103) (lf 12913288357932668993566) (lf 8523833403)) (node (lf 6509830161) (lf 110514274869385) (lf 9003074085041039229092) (lf 8658067569)) (node (lf 129205167022243) (lf 6107619411) (lf 68726792429645) (lf 3309867)))) (node (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (lf 130304812916909) (lf 119311307415701) (lf 130307497500845)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 67624193450027) (lf 51133398294557) (lf 2023669)) (node (node (lf 121506840682651) (lf 138550948364346) (lf 121506840682651) (lf 121506840682651)) (lf 1441222253529661472) (lf 106390194929469984315408416) (lf 114852675792886373586534460)) (node (lf 55528357404707) (lf 1679437) (lf 9076870068535266164902) (lf 3514795))) (node (node (node (lf 9731907717) (lf 3260743) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 103367511432038939215052822) (lf 140203907735783)) (node (node (lf 5704491029) (lf 3506539) (lf 5704491029) (lf 5704491029)) (lf 8389107771) (lf 123709890978005) (lf 8389566565)) (node (lf 6375612447) (lf 117111478853765) (lf 6913040483) (lf 69826975096895)) (node (lf 1368227) (lf 15906611405) (lf 15638241481) (lf 3326223))) (node (node (node (lf 95118293049477) (lf 3277139) (lf 95118293049477) (lf 95118293049477)) (lf 7583703057) (lf 53332287332425) (lf 111225898279995991999184976)) (node (node (lf 5972877333) (lf 3539315) (lf 5972877333) (lf 5972877333)) (lf 138551150198940) (lf 8265136760400524181660) (lf 17114783959)) (node (lf 14966841503) (lf 40136939708425) (lf 55531981545509) (lf 9445881521099733975230)) (node (lf 32438747504683) (lf 132506252353741) (lf 62129722712165) (lf 3326235))) (node (node (node (lf 5435957257) (lf 3490139) (lf 5435957257) (lf 5435957257)) (lf 1466515) (lf 6241869851) (lf 974965)) (node (node (lf 87421711769747) (lf 3383707) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866527) (lf 123710025195679) (lf 16980599019)) (node (lf 123156108132508) (lf 128107668906183) (lf 9003074085041038983332) (lf 141304359002337)) (node (lf 59926672416811) (lf 14698586323) (lf 110016382146554406048989228) (lf 3440941))))) (node (node (node (node (node (lf 141839281831940) (lf 3309873) (lf 141839281831940) (lf 141839281831940)) (lf 90673421238059478307651620) (lf 981902380739747986) (lf 139104127639781)) (node (node (lf 10805715085) (lf 3342685) (lf 10805715085) (lf 10805715085)) (lf 1387141673934684180) (lf 16846135515) (lf 1007735)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 4228358177) (lf 140202699612319) (lf 17114816699)) (node (lf 2885984291) (lf 8560226109437932765320) (lf 108203214782563847118798886) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (lf 8707655931444491223180) (lf 9002984002601856041108) (lf 62129856929895)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 105015911211163) (lf 68725987057741) (lf 2056439)) (node (node (lf 121508719763613) (lf 1835104) (lf 121508719763613) (lf 121508719763613)) (lf 46734143692805) (lf 141302345490641) (lf 139104664527069)) (node (lf 10773348923200854310916) (lf 7315497029) (lf 62129454243913) (lf 3227913))) (node (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 9076798002144061571222) (lf 140203773452463)) (node (node (lf 116558232961156) (lf 3309935) (lf 116558232961156) (lf 116558232961156)) (lf 4094009373) (lf 139103053766813) (lf 958549)) (node (lf 6375596055) (lf 1026932878649892996) (lf 7181459491) (lf 115457138711704186097745982)) (node (lf 15503515811) (lf 53331750395977) (lf 7315742763) (lf 3227927))) (node (node (node (lf 385041) (lf 3473749) (lf 385041) (lf 385041)) (lf 11879686289) (lf 123709622509781) (lf 111225898279994892218925104)) (node (node (lf 1261056276323024916) (lf 3449251) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 4228341791) (lf 69825498701911) (lf 2056315)) (node (lf 6509830175) (lf 44535120437257) (lf 107598678076773038304280612) (lf 70927023841393)) (node (lf 10994520702001000833058) (lf 132505178546321) (lf 68726792478765) (lf 3359011)))) (node (node (node (node (lf 10872832132) (lf 3424565) (lf 10872832132) (lf 10872832132)) (lf 97318390292645) (lf 102762974726248130400632852) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 3293535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950563344404) (lf 14698569883) (lf 1007715)) (node (node (lf 981871590655615122) (lf 126454307012636) (lf 981871590655615122) (lf 981871590655615122)) (lf 8657559585) (lf 1144036915530088606) (lf 2072701)) (node (lf 87650737709102135901454371) (lf 745549) (lf 108203214782563297027211302) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 52232641470487) (lf 69826572574767)) (node (node (lf 5704425491) (lf 3424615) (lf 5704425491) (lf 5704425491)) (lf 9224227824150620029082) (lf 51132995575837) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11953868503918762827780) (lf 9445746397716005191888) (lf 9445872513900345000124)) (node (lf 11611185285) (lf 100344827939109294114897932) (lf 128108608659657) (lf 3244301))) (node (node (node (lf 9887797112474236461060) (lf 3293515) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 1777753) (lf 1974385)) (node (node (lf 5838725143) (lf 3441009) (lf 5838725143) (lf 5838725143)) (lf 8389107741) (lf 139103322218701) (lf 138554908639444)) (node (lf 12819112095) (lf 179226167279687) (lf 15772475619) (lf 141304358887647)) (node (lf 1368201) (lf 53331750363153) (lf 16040960235) (lf 3408153))) (node (node (node (lf 1433745) (lf 3408215) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 123159866687700) (lf 141303419347121)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 69823216705583) (lf 69825364418591) (lf 8389615675)) (node (lf 6509830173) (lf 99135754527527676485877828) (lf 107598678076773038304034852) (lf 8658083953)) (node (lf 102816082665643) (lf 5839167571) (lf 68727060930637) (lf 3309863)))) (node (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (lf 130304812884139) (lf 119311307530437) (lf 132507057627309)) (node (node (lf 5570224147) (lf 3408225) (lf 5570224147) (lf 5570224147)) (lf 1368215) (lf 68725987057755) (lf 811059)) (node (node (lf 85837127663781805736280084) (lf 131952938975276) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1441222253663977504) (lf 106390194929471084095537184) (lf 114852675792889672658288700)) (node (lf 8338730055520019054755) (lf 1925325) (lf 9076870068535266394278) (lf 3326211))) (node (node (node (lf 4899020805) (lf 3178821) (lf 4899020805) (lf 4899020805)) (lf 7449485359) (lf 103366625961301253300994070) (lf 13503584176538450182190)) (node (node (lf 5704425477) (lf 3228009) (lf 5704425477) (lf 5704425477)) (lf 1548349) (lf 105181121531399715726983196) (lf 1728691)) (node (lf 2214846491) (lf 125907840344261) (lf 9445746397715736690848) (lf 2089087)) (node (lf 1368103) (lf 14832738501) (lf 15638257865) (lf 3244303))) (node (node (node (lf 95118293082253) (lf 3211601) (lf 95118293082253) (lf 95118293082253)) (lf 7583703087) (lf 53332287348809) (lf 62129856716849)) (node (node (lf 14429708439) (lf 3359091) (lf 14429708439) (lf 14429708439)) (lf 139100905906333) (lf 121510330736797) (lf 7986798679)) (node (lf 14966579355) (lf 15436677319) (lf 1876069) (lf 140203773386943)) (node (lf 1908873) (lf 12396716465226405969936) (lf 15772442795) (lf 3195163))) (node (node (node (lf 1140957193) (lf 3227993) (lf 1140957193) (lf 1140957193)) (lf 3959840803) (lf 1794139) (lf 9445818464107209818288)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 12819325087) (lf 12913288357382577635358) (lf 8255266875)) (node (lf 123705863954589) (lf 119311039013063) (lf 8707908163813707907236) (lf 8658067553)) (node (lf 1053937981860438178) (lf 5839151123) (lf 68726792429613) (lf 3326251)))) (node (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (lf 103915460010125) (lf 121510330671253) (lf 139104127393965)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665770) (lf 68725718605853) (lf 2056437)) (node (node (lf 86322065875085) (lf 1638472) (lf 86322065875085) (lf 86322065875085)) (lf 1613893) (lf 123710025212121) (lf 141304224768237)) (node (lf 6778298403) (lf 5436448837) (lf 9076870067985174806694) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 3342663) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 5704425477) (lf 3539307) (lf 5704425477) (lf 5704425477)) (lf 8389107771) (lf 139103322218715) (lf 8389566549)) (node (lf 2080595991) (lf 125908377247941) (lf 7181475939) (lf 69826438225983)) (node (lf 15503515811) (lf 14832738445) (lf 16175145161) (lf 3457297))) (node (node (node (lf 112711552966797) (lf 3342675) (lf 112711552966797) (lf 112711552966797)) (lf 11216124826914795126800) (lf 6510288981) (lf 111225898279995991999184944)) (node (node (lf 2214764553) (lf 3228023) (lf 2214764553) (lf 2214764553)) (lf 1135011022429847708) (lf 9298167940976811278492) (lf 2089207)) (node (lf 1318945) (lf 57729796874311) (lf 57731139018789) (lf 9445881521099197104318)) (node (lf 32438613270563) (lf 123709085556881) (lf 68727060930667) (lf 3391773))) (node (node (node (lf 3288604689) (lf 3178845) (lf 3288604689) (lf 3288604689)) (lf 12550824099) (lf 6376087579) (lf 1007733)) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (lf 17114325167) (lf 140202833862871) (lf 16980599003)) (node (lf 123156108132496) (lf 119310502125705) (lf 1892455) (lf 141304358904033)) (node (lf 59926403964965) (lf 14295916691) (lf 110016824881924623630434348) (lf 3457325))))) (node (node (node (node (node (lf 1204357) (lf 3326257) (lf 1204357) (lf 1204357)) (lf 90673421238059478307651596) (lf 1744981) (lf 130307900350637)) (node (node (lf 10805715081) (lf 3162463) (lf 10805715081) (lf 10805715081)) (lf 1387172460931465252) (lf 14832853147) (lf 974947)) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (lf 8657559613) (lf 140202699579551) (lf 16846250171)) (node (lf 3422855203) (lf 8560262138234951729288) (lf 108202919607636519910162470) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486540) (lf 9003002017000365523092) (lf 69826572574827)) (node (node (lf 172051) (lf 3457381) (lf 172051) (lf 172051)) (lf 138001260044443) (lf 53332555702301) (lf 2023651)) (node (node (lf 121508719730829) (lf 1867876) (lf 121508719730829) (lf 121508719730829)) (lf 55530236715013) (lf 141302345490593) (lf 139104127525053)) (node (lf 11611185315) (lf 7315628109) (lf 62129454227529) (lf 3326217))) (node (node (node (lf 24740957921293) (lf 3195211) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 9076770979996205891734) (lf 1080995317913796782)) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (lf 8389107757) (lf 123709890928845) (lf 16980549861)) (node (lf 6375858207) (lf 1026937276964839556) (lf 15504023779) (lf 115457138711701987074490430)) (node (lf 15503581351) (lf 62128917192781) (lf 7449960491) (lf 3277079))) (node (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (lf 16174686381) (lf 119311441764553) (lf 132507192107241)) (node (node (lf 1261056275651919880) (lf 3187075) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 8523341883) (lf 53332690001951) (lf 8523849851)) (node (lf 270365) (lf 57729259970569) (lf 107598382910851810972958756) (lf 70927023841377)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 68727060930661) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (lf 130304007577771) (lf 102762974708232082422267924) (lf 132507057823917)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 1387172460931350548) (lf 9224371956933029675162) (lf 1007699)) (node (node (lf 981886983952621714) (lf 131951865233436) (lf 981886983952621714) (lf 981886983952621714)) (lf 8657444897) (lf 1843297) (lf 70926889607261)) (node (lf 11476967587) (lf 876635) (lf 131407277777123) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719403) (lf 52232641372183) (lf 69826438324327)) (node (node (lf 237589) (lf 3457383) (lf 237589) (lf 237589)) (lf 9224227824150619963546) (lf 68725718556701) (lf 2056371)) (node (node (lf 8117414155484147122316) (lf 2064508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11953940561512800755716) (lf 8302034753247350751392) (lf 9445872513899808129212)) (node (lf 15369347237) (lf 14027432133) (lf 15638257893) (lf 3326221))) (node (node (node (lf 9887797121270329483268) (lf 3342667) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715651750) (lf 53332287348821) (lf 62129856946257)) (node (node (lf 1252047977422446610) (lf 3457393) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 103916399599773) (lf 123709890863261) (lf 2023543)) (node (lf 14966595743) (lf 179227241136199) (lf 15504007331) (lf 141304358887615)) (node (lf 1908903) (lf 62127843385361) (lf 15906726059) (lf 3424537))) (node (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (lf 483379) (lf 119311374647496) (lf 9445818464107210014928)) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705567) (lf 12913153249393756520478) (lf 8523833451)) (node (lf 270353) (lf 99135164195684672269221896) (lf 134706081112293) (lf 8658083937)) (node (lf 102815948431523) (lf 6107603027) (lf 68727060930605) (lf 3195179)))) (node (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (lf 130303739125901) (lf 121510330785989) (lf 139104127590605)) (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1107989973884518550) (lf 53332555816989) (lf 679987)) (node (node (lf 85837127663781805736230924) (lf 1409068) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11806492702015303843872) (lf 106390194929471084095471648) (lf 114852675792889672121417788)) (node (lf 1351717) (lf 1925339) (lf 8781695141208057757862) (lf 3350935))) (node (node (node (lf 4899086345) (lf 3227973) (lf 4899086345) (lf 4899086345)) (lf 4228243499) (lf 103367511432038939215151126) (lf 132507192090855)) (node (node (lf 696341) (lf 3359083) (lf 696341) (lf 696341)) (lf 499771) (lf 105181121531399715726917660) (lf 9224480056518695862450)) (node (lf 2214846487) (lf 112713432342661) (lf 9445746396616225063072) (lf 70927023726687)) (node (lf 161631296610338) (lf 15906480325) (lf 132506789388489) (lf 3260687))) (node (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 6510288983) (lf 62129722499121)) (node (node (lf 117658348609682) (lf 3391859) (lf 117658348609682) (lf 117658348609682)) (lf 103916332482716) (lf 139103053717661) (lf 1684415537855905878)) (node (lf 12819095703) (lf 15436792007) (lf 59930162520133) (lf 9445881521099734106334)) (node (lf 1044931881714614408) (lf 123709085556937) (lf 9224444023324234498218) (lf 3244315))) (node (node (node (lf 3288473613) (lf 3359067) (lf 3288473613) (lf 3288473613)) (lf 1532083) (lf 6376104027) (lf 9445818464106941382832)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114325179) (lf 123710025195735) (lf 8255135803)) (node (lf 123705863938193) (lf 128107132035271) (lf 9003056068993060733092) (lf 8657969249)) (node (lf 1053944579064422562) (lf 12470404365078758055954) (lf 59930162339885) (lf 3375405)))) (node (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (lf 130304812884133) (lf 9003002018649834406084) (lf 8855504637150434525356)) (node (node (lf 12013756563) (lf 3539297) (lf 12013756563) (lf 12013756563)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 2007267)) (node (node (lf 103914386186381) (lf 1736788) (lf 103914386186381) (lf 103914386186381)) (lf 46734412161093) (lf 123710025179345) (lf 141304224653533)) (node (lf 3020201989) (lf 6241787981) (lf 1908841) (lf 3383707))) (node (node (node (lf 13490004101) (lf 3408201) (lf 13490004101) (lf 13490004101)) (lf 12819243183) (lf 119311441649815) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (lf 499757) (lf 123709890977949) (lf 1024117)) (node (lf 4228112411) (lf 117111747289221) (lf 6778806307) (lf 115457138711704186634747998)) (node (lf 1433767) (lf 15906480269) (lf 1925227) (lf 3490065))) (node (node (node (lf 918820095555379332) (lf 3375445) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702701) (lf 5973385289) (lf 111225344864161882050265136)) (node (node (lf 5972959253) (lf 3252619) (lf 5972959253) (lf 5972959253)) (lf 138551150084252) (lf 1826911) (lf 16577781975)) (node (lf 2214846493) (lf 44535120453641) (lf 64328745918501) (lf 9445881518900173848766)) (node (lf 58827831877675) (lf 132505178579089) (lf 62129722712109) (lf 3440925))) (node (node (node (lf 5436219409) (lf 3195229) (lf 5436219409) (lf 5436219409)) (lf 12550824083) (lf 6107586587) (lf 958563)) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (lf 17114325151) (lf 123710025162911) (lf 16980598971)) (node (lf 123156108116112) (lf 128107668906181) (lf 57731273252903) (lf 141304224686305)) (node (lf 59926672416805) (lf 14698602707) (lf 132507057873125) (lf 3522861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a49ac2590625 0x138428a49378672 0x129c28d4939892e 0x13641cc493b878e) (w 0x1a04209493d898a 0x1d5433a440b8816 0x5dc0ba80708827 0x1ec4473880082eb)) (q (w 0x24fe477880a9003 0x25061f3826b0ced 0x1ca23ccc7991019 0x237c42449438992) (w 0x251600283910f16 0x251e25e84cd0731 0xb5a4a4c8ef10c1 0x134c1cc494b85ee))) (q (q (w 0x20c24a7c4c1129b 0x234445348318f3a 0x1e2a4a9c80f12a3 0x1e36002878b8f1a) (w 0x45402780f10f5a 0x23a43d947ad822e 0x255600280690f12 0x22a24abc8e51055)) (q (w 0xf9c299495991f6 0x257647788ec92b7 0xc5438a895f9052 0x258e477882892c3) (w 0x25824b2c95f0629 0x63c0fb496182e2 0xa220c7c22b044e 0x1e6c433496784de)))) (q (q (q (w 0x25a63cc88f090cf 0xa1a4b5c31d081d 0x14524b6c2cb0342 0x1e5c3dd496f8952) (w 0x154115479780d2 0x1ec447387a08f77 0x3a24b8c0690072 0x235434c49738062)) (q (w 0x25d6257871491ab 0x1f324bbc8671021 0x202e405897991de 0x204a4bdc3f90881) (w 0x23ec41348138f3a 0x21be472886e92fb 0x16bc2ca497f91fe 0xff435b49818a8e))) (q (q (w 0x261647d88f89307 0x22b24c3c0ed053d 0x25f447c48ad91ca 0x232a4c4c74112fb) (w 0xfe4223498b92ba 0x263e414831a931b 0x23b647688ef1129 0x227444d49918a2a)) (q (w 0xc6a4c9c82f1137 0x1324211499592be 0x266626b872c932f 0x15da4cdc4cb0845) (w 0xc6a20ac6b1082a 0x23a4423499d9062 0x267e03483910f66 0x4324d0c8fb1191))))) (q (q (q (q (w 0x262418949a382aa 0x229647288a49313 0x14da4d2c3fd0145 0x1ac420f49a787c2) (w 0x26a636583390ae2 0x123a4b1c9630fb9 0x23a43f749ab89f6 0x26be1608310935b)) (q (w 0xa144d8c93f1051 0x26be16089af1367 0x26d636386190e55 0x1fee40688e50ff5) (w 0x20a43fcc8ef0ff1 0x26e647487d4936f 0x1b6c22249bb8f86 0x26fe1f6840e937b))) (q (q (w 0x270616684a9022d 0xe241c383af068d 0x228e47788a29387 0x23443fe49c59196) (w 0x218447788ca8ffb 0x1f8e3ce87e2938f 0x1c24e4c1a90aed 0x23d20a6c23f029a)) (q (w 0x234443249cb913a 0x254c2b449cd914e 0x75a4e8c28b139f 0x6e60d3825f0372) (w 0x274e36583390aed 0x1f7a4eac8d111e5 0x1c524ebc86311ca 0x1bb438a49d98d1e)))) (q (q (q (w 0x1b9c2fa871293b7 0xd4436f844693bb 0x278638282b293bf 0x1d6241dc8c31075) (w 0x1be439449e38c76 0xedc1da872893cb 0x14dc0a7817893cf 0x184c33c49e98a5a)) (q (w 0x182c2b949eb84ce 0xc6c4d8828e93db 0x1f7647787dc93df 0xc6a4f8c6190ae5) (w 0x1b1448f49f39362 0x27de4bb840e93eb 0x22a24fcc1bf00e1 0x261447548a99342))) (q (q (w 0x11ec28b49a18e86 0x1bf41cc49fb88fa 0x14da4ffc6fb13fb 0x1ac42114a0187ae) (w 0x28163cc87de9407 0x1cb2503c775125d 0x97c0384a0985a6 0x283627287429417)) (q (w 0x24ca502ca050225 0x108a499c6ff0e0a 0x283e26b86c907f2 0xa7a508c1ef0561) (w 0x11123cfc79f102a 0x69c0ca4a138d5a 0x13f436d875a942b 0x1c250cc77b142f)))))) (q (q (q (q (q (w 0x26ca17cc2f905f6 0xbee4f7831b0d06 0xaaa3cdc79b0fc1 0x211c1c847e185e6) (w 0x27be1a8844a9367 0x104250dc6ab0e61 0x15c250ec3ef0932 0x7b43f04a1f8672)) (q (w 0x3f417a82ac8fc3 0x1f84511c0711443 0x289e3488714944b 0x1cca514c62f0e7d) (w 0x218a397c72f0d3a 0x218e478873391ca 0x28ae31f82630ced 0x2892516c953050d))) (q (q (w 0x28be351869d00aa 0x28c634586910e85 0x1d12519c6f30539 0x10a3a2c7470d0a) (w 0x6e0eb801b0106 0x117c1448697081d 0xfb421b4083816e 0x554245850a8e8f)) (q (w 0x5ec035817e946b 0x180430889fc82f7 0xaaa0bfc72f0e5a 0x1734324824d048e) (w 0x28de0a9810a93fb 0x1c4a51cc8e511e1 0x122c3b04a3b8dce 0xf443324a3d855a)))) (q (q (q (w 0x23a43c44a3f84b6 0x9bc15b82869483 0x1e1c42283909487 0x21161f280708f0f) (w 0x278a522c333083d 0x70c2cc49e38df2 0x29262a48570948f 0x2022131c26300e1)) (q (w 0x107a47cc8f911f6 0xffc2204a4b87f6 0xd042bb4a4d89ee 0xe62527c6cb0362) (w 0x1bec37e8a51867a 0x15da52ac41f14a7 0x295e2a383390b5a 0x295252cc3fb084d))) (q (q (w 0x2240384a558d5a 0x230c40f4a5b829e 0x297603482f10f6e 0x297e35f82cb050d) (w 0xa3a435c8fb10d5 0x2962530c6c5016e 0x26543894a598982 0x2622531c77502e2)) (q (w 0x27724c4c6910d16 0x1a3438949dd8d76 0x257c1894a658aca 0x26864d0871294cf) (w 0x1b7c1a885ad0b31 0x7c41144a698a8e 0x255c3e74a6b85a2 0x15244a3872892af))))) (q (q (q (q (w 0x1f42536c6c70d56 0x5440874a6f913a 0x90c0c881f694e3 0xccc233841e94e7) (w 0x8aa53ac6ad0d3a 0x1e444254a7780ba 0x212e44187918722 0x158a53cc5bd0cf1)) (q (w 0x103a516c1a1145a 0x16ec2b94a7b816e 0x102a53ec6ab0d3a 0xc8c4df4a7f8646) (w 0x116e22d8a7e9503 0x29fe2b48693081d 0x29c2541c4a308b5 0x5c40724a71813a))) (q (q (w 0x1be44984a8588ba 0x2a2629d8562950f 0xc52430c97910c1 0x21241c8497982ce) (w 0xae615c89789093 0x15ca4bcc3cb0a35 0x1741144a8b8b56 0x14dc1d7841e951b)) (q (w 0x43a547c6ad0d3a 0x14ec2c14a918136 0x3aa54ac34b1527 0x1ecc0344a979016) (w 0x1e763ce87d28f67 0x1c4a3e7c8e50f9d 0x2a6635d87d38bce 0x229a3e8c9cb0fa1)))) (q (q (q (w 0x272e2b188a793aa 0x1992400c80100d1 0x10324eac7131316 0x1af438c886390c6) (w 0x31c26f844a9537 0x2a7e34b840c953b 0xc8c5444aa18516 0x259e15e89669513)) (q (w 0x1032551c68f0819 0x2512552c6bd0942 0x2512553c5410a86 0x27342b14aa98c4a) (w 0xfb42288323081e 0x2aae4538564939b 0x108621086a10851 0x276a214c2e1052d))) (q (q (w 0x11ac21049db857a 0x13042474aad8996 0x2ac60e68296955f 0xa2253dc6c514f5) (w 0xa22559c26f056e 0xaca55ac0eb1016 0x255c18d4ab783ea 0x6d414b4ab981d2)) (q (w 0x117405b8ab49577 0x2afe40580e0957b 0x1a0c5134ac18512 0x213e4278390944f) (w 0x1c52561c0af1569 0xfe42384ac58952 0x135c563c4270842 0x25dc2064ac98d92))))))) (q (q (q (q (q (q (w 0x2af2566c2891597 0x153c35b4abd8d8a 0x18ec2c94acf8db2 0x237c3d24ad18db2) (w 0x20de46f88368f4b 0x2b4e47387850009 0x2b5637387670e85 0x1a7c31d85b10b29)) (q (w 0x1a7c5234ad78d36 0xaf41464a478d36 0x18f42ca428d84de 0x2b6634d869f0382) (w 0x6f456dc1ef0329 0x2b76351869f034e 0x2b7e0d381ef0441 0x2b8636381b10ae5))) (q (q (w 0x1112571c5d303e9 0xe2a572c0c709be 0x28e438a4ae7863a 0x151c568480d901a) (w 0x2ba640682889473 0x2bae34586891599 0x1652576c5b70ae1 0x19920e0c1c10c8a)) (q (w 0x1a7c2ba4aef8796 0x2b9c2b5457b8af6 0x1d7c352875c95cf 0x1d7e05282888ebb) (w 0x2bc617e82ff00e1 0x2bce1da83b10701 0xeec57ac5cd0731 0x203257bc6770cf2)))) (q (q (q (w 0xfb4206480d8dce 0x6bc2a3857495f3 0x2bee1a884408aeb 0x13f42348a130eb5) (w 0x180c33a4a138db6 0x18ec33b4afd8c72 0x1b9c3a14aff8b62 0x2c0e30a86749603)) (q (w 0x2c1624284870559 0xaa615786af0551 0x1c52157c8c30f6d 0x1aa422447b78dce) (w 0x188c33144438886 0xb3405d8ae88893 0x19043ac4b078d7e 0x13b4275899e9613))) (q (q (w 0x2c36307857a9617 0x2c3e1d883bb0ce9 0xaaa588c6390eb1 0x9dc589c70703e2) (w 0x9dc1678b12962b 0x218e43187149627 0xa3a58bc4fd0ec1 0x2c6e38a8b1992d2)) (q (w 0x1d6a58eca9f0511 0x79a242c4850906 0x1f543f780f70006 0x23a446047d591d2) (w 0x1fbe1c88633108e 0x1f5a423c3e30a5d 0x1e2e07b80050f16 0xaaa460c7070555))))) (q (q (q (q (w 0x9840384b1f83de 0x23ec46a426184d2 0x2c86132807091ab 0x13f41f084690a59) (w 0x1e1447387e69647 0x16523c2c005034a 0x2240a64b258d56 0x205647d8814829b)) (q (w 0x206a593c29f1012 0x15bc35b481b9066 0x23f22b7c6e10b2a 0x12594c81711de) (w 0x1c143b047898f12 0x12bc5834b2b8dba 0x1452087c2960f 0xabe15780688f87))) (q (q (w 0x13f42984a418f8e 0x18a429d8584965b 0x2cc61f18070965f 0x2962571c24715c5) (w 0x1b2c52b4a598d92 0x2cae17b8b2a94af 0x287256cc5b315b1 0x9dc3f04a1d8d7a)) (q (w 0x29ae3048a6a8fc3 0x276a4b3c6bf12cd 0xfec55749db8d7e 0x15d62d78574955f) (w 0xa320e0c6d90381 0x1aec4b6428d8d7e 0x28fe3bb8a3e92db 0x28f2547c4c7151d)))) (q (q (q (w 0xb3c5174a3d8e12 0x273636089cc945f 0x2892575c67b15d5 0x1b140414a2584ee) (w 0x29fe3608a7e8107 0x122b7c5470add 0x1e3c00247958f2a 0x163c980048f1f)) (q (w 0x1a23c9c7b500d1 0x1ee403447b18f62 0x1ed63df808080d3 0x25a040c7bd0101) (w 0x1f940c640978f82 0xe464268390831b 0xfda1d6c8510759 0x21741fb47b990b6))) (q (q (w 0xfde42c83f68f7b 0x12023dfc87b0901 0x21e424047c190ee 0x1f9645c85ca8903) (w 0x172a426c8bd0b95 0x22ec2e54851916e 0x216646b86988b97 0x1a6242dc8d90d31)) (q (w 0x238436b469991b6 0x21de47186d690bb 0x25a36bc8dd0dad 0x23ec0c6409791f6) (w 0x1f0647d87c0831b 0x210a428c8fb10a1 0x2344457484391a2 0x21ee46888ce90f3)))))) (q (q (q (q (q (w 0x21c2040c8d10101 0x22743da4871913a 0x1efe44e87be8f6b 0x1f9240bc8ef102d) (w 0x23bc42c47e591de 0x2106472884090b3 0x1ffa42dc8e510b5 0x239c44347ff9066)) (q (w 0x1ec647387b09067 0x21fa3d5c8e90f55 0x23a43c4487f91d2 0x221e47489b28f13) (w 0x1f1241cc8df1071 0x237c3f547c591be 0x21d646f88748fd7 0xfda44ec8df1169))) (q (q (w 0x237c36b43f791be 0x1e3e461878e8daf 0x12446c88f1119 0x223c0344005911e) (w 0xe46447839080d3 0x1eba3d3c8250f4d 0x20943e447af904a 0x1f6e41287da8f93)) (q (w 0x201a3fac8250fe9 0x20944114807904a 0x1e5641287949047 0x2892412c6fd155d) (w 0x7c41cc488f859e 0x21242f981a4915f 0x696569878d0fce 0x323f3c27d0019)))) (q (q (q (w 0x1a9c2cd48b58212 0x1ad421345978b2e 0x1ab421248b78d46 0x9f415848b98d3a) (w 0x12c437488489177 0x22f638d8713093a 0x26aa461c6cb0af1 0xfec38481070976)) (q (w 0x233e01d808c820f 0x9dc17b87050555 0x3f417a82a891a3 0xeec1db842691af) (w 0x9c4139878c91b3 0xf5c26383c091b7 0x1b2c49b48dd8666 0x1f9e13f87e691bf))) (q (q (w 0x238613b82f713c1 0x238e36585490d6d 0x110c22286df06a9 0x239e27b848e91cb) (w 0x123a474c7090212 0x23041cc48ef8e12 0x99450548fb83de 0x26ae34f8a02926f)) (q (w 0x1eea4d9c7971121 0x1df433c47bb859e 0x17744cf49e187ce 0x1df429b4a0384aa) (w 0x1ab42114a0b87ce 0x1541104a258d3a 0x5b408a4aaf859e 0x19042c94b338952))))) (q (q (q (q (w 0x255c0754b358db2 0x2cde26f875a92af 0x18741cc4b3985c2 0x1cbc37d86fd1677) (w 0x1fcc0f34b3d8e5a 0xffc1cc4b3f800a 0xf1c4cf4b41888a 0x164e3588592878f)) (q (w 0x164a319c8c50c65 0x110e22184470e9a 0x164e36280b70511 0xe623a6c3f10819) (w 0x245648a88c58c22 0x2d0e27184e9133d 0x249a5a2c6130e5d 0x18a43a04b478d8e))) (q (q (w 0x1b4c5064b498da2 0xf341e28b42941b 0xc4c4be8b48878b 0x213a5a1c6f305ce) (w 0x10ca5a5c493093e 0x10324bfc73f12fe 0x2d3622e80b10946 0x2d3e06a850b0881)) (q (w 0x1f2a5a8c9c50cb9 0x2a1421b8b5390d6 0x35a5aac3ed08ba 0x17343234b578132) (w 0x1bcc1738a0c96b3 0x185c302839896b7 0x20fe451883e96bb 0x2d7e17482eb0f25)))) (q (q (q (w 0xc525a7cb4f088d 0xadc0b88b619362 0x27ca5b1c2e71566 0x2d825b2cab3056e) (w 0xa5a5b0cab305ce 0x4b25b3c1b5018e 0x1d62548c1311522 0xb9c15c4b698c46)) (q (w 0x2db64d8828696d7 0x1cc25b7c77b1249 0x248a5b8c6fb0c0a 0x14e42b24b738da6) (w 0x1640c74b759146 0x2de6022808c96ef 0x1d0a19ac33515d9 0x124c20642ef85de))) (q (q (w 0x31c0724aed87de 0x176c29e856496f7 0x146432a874496fb 0x18a4368873e96ff) (w 0x2e0e2ec87289703 0x2dc5b0c2b716c1 0x286c2bc4b858d8a 0x103c19587889437)) (q (w 0xbb43168740970f 0x13a417742ed8de6 0x1f0c06742ef8de6 0x2e2627280ce8f87) (w 0x10325c5c0b71565 0x3925c6c3ef08ee 0x1cc25c7c163028a 0xc525c8c6190d8e)))))))) (q (q (q (q (q (q (q (w 0x13ba5c9c16305ca 0x220c25b4b95971a 0xe8c2074b978f22 0x2e665cb83a3881a) (w 0xc525cdcb8d081a 0x1fc40f44b9d82da 0x2e860b780ea973f 0x164a5d1c8db1091)) (q (w 0xf842994ba584de 0x2ea61ed8532974f 0x2eae363860b0e51 0x1d0a5d6c1710629) (w 0x2a42074baf89be 0x213c3ca8bb187e2 0x17a62f485db0ac2 0x1e325d9c05d0781))) (q (q (w 0x171c0f34bb58302 0x2ee61d1884e976f 0x2eee34786f50dee 0x13f44ad8af10eb9) (w 0x2efe13a88d4977b 0x1e4a5e0c54b0af1 0x21ac21c4bc382de 0x2f1e0c98220978b)) (q (w 0x3aa4f7c6df13dd 0xffc35b4bc9806e 0x151c2d685729797 0x93e0f5824e979b) (w 0x1c4625585ed0e21 0xc6a425c84b0965 0xe4445f4bcf82de 0x33c07445fb8bf6)))) (q (q (q (w 0x212429f878c97a3 0x18e4380875697a7 0x2f5e2a088d497ab 0xa7a5ecc2350fdd) (w 0x4d61728315026a 0x4de09b81450a29 0x21220a2c0290019 0x1df45de4bdb873a)) (q (w 0x23c43998408977b 0x2f7e350857097bb 0x258635e84a112c1 0x452552c45d1549) (w 0x2be20afc0ef02be 0x114c4df4be188a6 0x34c20089de937f 0x12645ee871497c7))) (q (q (w 0x213a5eec6bd07de 0xa7c2e280f70fb6 0x1a4c2044be5853a 0x25a414344098ac6) (w 0x262c32d4be78e26 0x139439f4be98e26 0x23cc3894beb8da6 0x262c32e4bed92a2)) (q (w 0x1c6a5f8ca3b17df 0x1ac42124995932a 0x1b745884bf38d3e 0x2c46383877d05ee) (w 0x2c0a5fac4fd12f5 0x2552581c26907be 0x325fbc0cd0196 0x25125fcc27904f6))))) (q (q (q (q (w 0x28925fdc3f307ea 0x14c245cc8b9076a 0x2cc25fec4bb09f2 0x2cc629885370a02) (w 0x2ffe26383db0a6d 0x108c600c02b0689 0xf841c54c03883e 0x3945728514980b)) (q (w 0xa2a603ca6f1136 0x25240414c0993ee 0xd7c3314c0b927e 0x1f3c43d858301d6) (w 0x209c415882d12b2 0x160c327836c8cc7 0x217c43289591086 0x1b541a589cd137e))) (q (q (w 0xc8c360853b08be 0x39460587cc8c9f 0x117c05881670582 0x27363b78bac9087) (w 0x7d2131c26b04c5 0x40415641f58322 0x9f458f4bad84fe 0x4c00a8c08963f)) (q (w 0x1b0c0d1828a9813 0xa2c00c8a7a981b 0x3ac3e6893f1292 0x7d2604c0b31812) (w 0x4c4ab41f58486 0x90e05982fb0636 0x1d624abc3d90781 0x2e92607c2490496)))) (q (q (q (w 0x20b2608c3151362 0x5c455e4c1390f6 0x30564bb8288957b 0x198260bc1650629) (w 0x27b24c5c7171316 0x1bec35b49ed8b72 0x306e5438baa9833 0x21ca60ec5470b31)) (q (w 0x2d4c072499d933a 0x23544044b53886e 0x103443080e4983f 0x24fc2c9486182ce) (w 0x308e4a4886c9843 0x30961f6840d0866 0x2faa613c6fb0e55 0x21c447f84330d1e))) (q (q (w 0x22c62c188b1115a 0x103247fc2fd0c8d 0x26c41444c299292 0x14644c983189857) (w 0x1d5c3ac84df05c2 0x279c0168342985b 0x19bc120864a985f 0x8dc52e4c318cf2)) (q (w 0xf1e1e883c69867 0x160a61ac4c10845 0x1bc44cf4c378d26 0x30ee1fc841e9873) (w 0x30f617482550631 0x30e261fc3ed0865 0x304c3304c398dde 0x1ea40264c138632)))))) (q (q (q (q (q (w 0x264c28c4c418f62 0xf1c37787409887 0x30ac4e64c458caa 0x311e1e585189857) (w 0x9e437081c5052d 0x312e16383129893 0x313627284e714b9 0x2a52627c93f051d)) (q (w 0x2cba628c6d30c52 0x18a45494b2f8b42 0x2752549c5a10da2 0x22524eac5e70b4e) (w 0x1c2c35b4c299852 0x1c2e1c983950a9e 0x7da0b4c16912dd 0x16c11582210b9e))) (q (q (w 0x23b438a41f7835a 0x25be409828691db 0x1c5256ac98515a9 0x189c4cf49919322) (w 0x33452e4c538c5a 0x1c4a62ac25b04aa 0x280c4cf8c578dd2 0x177462b4c5984aa)) (q (w 0xba4175899e98af 0xc744fb828e98b7 0x151c5e68571032e 0x222446d88d4979b) (w 0x1a3c5654c5d954e 0x2dc51387150b26 0x204c3998b1c9597 0x2dc56588f711e2)))) (q (q (q (w 0x236c05382889597 0x317e3d987930f12 0xa1c630c0b311b5 0x2a5c1474c63851e) (w 0xa3a632c0af02ce 0x13844cf4abf957e 0x12544244c6789ce 0x31a638a8713074e)) (q (w 0xdb2635c6eb0e29 0x267a41fc563107e 0x2d43c44c6d8932 0xd4422140b58152) (w 0x31be2768b008887 0x280e12d85ed1405 0x204c638c19d050d 0x1ecc47b878918e7))) (q (q (w 0x31de4be89cc98eb 0x12843ba89d91549 0x28ea4ecc95d1292 0x1dd418d4aa5914e) (w 0x17943894c7982e2 0x66462f4c7b8dd2 0x31fe4098c5e98fb 0x19da640c3cb12e1)) (q (w 0x3fc2474c838786 0x1d5c0ad875881ff 0x287a642c63b0db2 0x1df43ab4a1f8d96) (w 0x16ac51c4c8789fa 0x2bfc64288449473 0x32261f08676908b 0x1652645c26714ed))))) (q (q (q (q (w 0x1cc2646c6370a9a 0x109a647c4d90c22 0x1b1c2b84c918996 0x16ae2d58c938a8e) (w 0x1e3264ac1a104b9 0x2ac1444c97833a 0x6740d188db0f12 0x1de436c89e28157)) (q (w 0xc54063842893c7 0x13f436d84408853 0x250e36489429933 0x145403f81470f25) (w 0xa3a64dc2330a36 0x107c052831d139e 0xe9419649cf8846 0x75a1d2c5690aca))) (q (q (w 0x1a443894c9d836a 0x6842fa8a5f193f 0x31ae24e8c6a9943 0x2f4a555caab13b9) (w 0x138c28a4bd38a7a 0x1a4c2b14ca3892e 0x17843894ca5881e 0x11ac4d34ca78dd2)) (q (w 0x2b363628acc934f 0x32a6201809b091d 0x2f2e38186db1795 0x91612282490329) (w 0x123a124c7090731 0x32ae1f5868f175e 0x1b7c2da83510b35 0x184430083988b37)))) (q (q (q (w 0x2d0e3b68b428dbf 0x119436484c91805 0x1a4c4bf4cad87f2 0x115427288b10d1a) (w 0x1c6222ac34b0da6 0x24fc4ae82870d22 0x6a400648b18d7e 0x1b9c562497f8362)) (q (w 0x32c62548990995f 0x3042659c23f1641 0x841a34c11856e 0x13e4381875a868f) (w 0x265e2328996996b 0x78642481e10f25 0x32de059803501d5 0x32e62ca837b0b39))) (q (q (w 0x248a0a8c15101ad 0x1b74371893109ca 0x3dc37a829e9977 0x32f615787d9133e) (w 0x2142506c76f1419 0x32fe1e386558caa 0x330629d85a10b09 0x1592614cc290a29)) (q (w 0x179c661c53b0b42 0x179c5528cc58d76 0x218e35e8862954b 0x1cb2663c2c713b9) (w 0xc744df4cc98922 0x2c425788629997 0x2a9635d8aa4999b 0x333e35d85e717e1))))))) (q (q (q (q (q (q (w 0x30a60b684a31851 0x1b4417486310e81 0x54604e81508c63 0x33461e180310709) (w 0x15c2669c5ef1475 0x174c1594cd58bb2 0x336613287ba99af 0x1c5a66dc8a90cb9)) (q (w 0x109a38bc71b0cfa 0x1c6e52780c10d62 0x331266ec897188d 0x23825f6c5e717da) (w 0x229c38b4cc582a2 0x108c18e84910ac6 0xcfc01748a7884a 0x3386261839899bf))) (q (q (w 0x1c6c2a48ce389aa 0x2a2238dca4f0682 0x12fc2474a898d82 0x1ccc452840899cb) (w 0x232204c71911e2 0x112a673c5230a3e 0x1a3c2194ce9946a 0x31a2675c4e5141a)) (q (w 0x4ba676c6bb194e 0x1462677c2cf0202 0x5cc28d4cf1879a 0x34c2254cf3879a) (w 0xff42134cf58802 0x32f61298cbc99ef 0x1152541c0b11505 0x11562d286290ed6)))) (q (q (q (w 0x1b0c0d085eb1985 0xac04c800c99f3 0x311a67dc41f0846 0xd042bd4cfd9136) (w 0x204c44f4cff8362 0x30762d78c1c9a03 0x15e450d8549129d 0x2fc0064a1b8682)) (q (w 0x2922682c0c11a07 0x15c2524c3390b76 0x69c0064d078b76 0x112c1bd84449a13) (w 0x70c3708c1c86f7 0x15ca686c9291a17 0x10e2353c6a70d36 0x30de4358959186e))) (q (q (w 0xa3a687c5a50696 0x432142c2850d06 0xab404683c10236 0x7c108820d0426) (w 0x7e0288007005a 0x46e29d85a30ac9 0x83648f83f91245 0x14d4296808915ed)) (q (w 0xb0c565421187ce 0x117436287750942 0x32fe32b8cbe8d07 0x24fc21c86810511) (w 0x3943e587cd10d6 0x15a2340c34b08b2 0x344636183270346 0x12ec689c4c70731))))) (q (q (q (q (w 0x345e4b487169a2b 0xdb61e585a506d9 0x1caa3b8c7710e2d 0x7c41584d198c12) (w 0x162e454858a9a37 0x32430c4af10c1 0x1c1c12448a98202 0x2cd62a68b348493)) (q (w 0x2dc268ec6091675 0x182c2d54b718d8e 0x33d63718cf48b57 0x23a248acd1d1229) (w 0x1dbc5ad48e98802 0xcd6306833496b7 0x2a2a4f6c6c713d9 0x1b6c6434a8b8a8e))) (q (q (w 0x265e3648996990f 0x329a544c5a31511 0x1b2c5244ca78d76 0x2cce1648b329493) (w 0x1c425c5c6c51715 0x1bac5ee47118d7a 0x30f63b68c3c97bb 0x3142645c6151915)) (q (w 0x1b2c38d4c518b42 0x2a963b28aa48e37 0x2d3a47dc27d11f5 0x16943274b4f8dc6) (w 0x276635e89d88c9f 0x7da632c2c118c9 0x1b6422141f78012 0x33ee3588cfa8887)))) (q (q (q (w 0x333a5f6c6bb17d9 0x1b1c50d4ccf8eca 0x30de36a8c369437 0x2fc25ddc67d1775) (w 0x1b1460447658eca 0x25863ba896097e3 0x2752565c6bd1595 0x1b0465249d58d76)) (q (w 0x32963698cea9813 0x2a82655c6891955 0x1dac5bf4aa18d8a 0x102635e840896ff) (w 0x1a02430c6bd10c1 0x1aec45346818daa 0x2f362d68bcc914f 0x198a2afc55f0bd1))) (q (q (w 0x96c62c45e98b4a 0x31163b58c448cc7 0x33ea4cbc3f9132d 0x2c44304c598d3e) (w 0x8463be821090c3 0x198a5e6c6c51799 0x130439446638ee6 0x2f7a675ca870d92)) (q (w 0x4144774bdf8d62 0xfb42278acc91df 0x175a67dc4a30176 0x175e0f886030c6e) (w 0x9f42a781a715b5 0x1d0434582868c07 0x209c4148985127e 0x31846764637862a)))))) (q (q (q (q (q (w 0x24fc4ae828f050e 0x267a56dc2c30d76 0x28ec38a85f3092a 0x7a630c6e7194e) (w 0x318a00fca7707be 0x209a631c2c30d7e 0x33a56ac9cd15aa 0x34861578d1f8f8e)) (q (w 0x2302691c6010e55 0x41415645cf8b9e 0x25a438c48c18e12 0xa3637686bf051a) (w 0x22ea692c5ff0ae5 0x68414648bb8e0e 0x1e7a146c2cb0bea 0x16c115479f81da))) (q (q (w 0x34a6300872e9a4f 0x4b2695c1dd0f19 0x18e433a4d2d820a 0x67c46d45ff8bfe) (w 0x34c62db8bde9a5f 0x34ce3658427158e 0x19c269ac3550895 0x1cb269bc6770766)) (q (w 0x1d3269cc4d1150e 0x2dc20640a98152 0x1c243f38a108e9b 0x1cc2508c2cf020a) (w 0x34ee16a86190dfa 0xa2205cc0b911b5 0x24fc4ae8d3d944e 0x1df44954d3f8d7e)))) (q (q (q (w 0x1c4a6a0c931124a 0x1cb26a1c67b0d0a 0xbea6a2c72b0776 0xa226a3c0af02ce) (w 0x135420f4c9f993e 0x186c1cc4d498666 0x353630483989a97 0x22ec122815300e1)) (q (w 0x2abc02e83990aa2 0xb3c13e81a715be 0x9160f780091422 0x1541cc8707111d) (w 0x15460048a1100ba 0xe626a5c6071a95 0xb3c09688bb09aa 0x22ee0f780091422))) (q (q (w 0x26626a7c4cb0a5d 0x9126a8c6ff0d92 0x179c4974245829a 0x2b7a6a9c9271256) (w 0x91445d81531966 0x2b7a0a9c551059e 0x17407e8245926e 0xb3c0a988fb0552)) (q (w 0x54e0f780091422 0x1e820dec1bd0c05 0x904324460395a6 0x15440d382288c93) (w 0x24ba114c2cf03de 0x2450882291a3a 0x1a5445285648013 0x202c072422991e2))))) (q (q (q (q (w 0x2c06b8c489017 0x25444788a649177 0x302247dc80f0f32 0x28ea49bc9491146) (w 0x50c0724a118ed2 0x154446b824494cb 0x27720f7c2cf03de 0x9161638c4b12be)) (q (w 0x17ac67c85a116a1 0xe6246bc2590aa3 0x1fec1024adf898a 0x2d4612b899e8ff7) (w 0x290a508c2c31421 0x8c1154c499026 0x6b46934cb3835a 0x35560b987969a4f))) (q (q (w 0x28a6abc4ef0e7d 0x35660808bad0526 0x2e726adc8db0f25 0xb4c3974b9d8582) (w 0x18bc2fd4d5d89a2 0x63629f818c9abf 0xa126b0c4910f6d 0x79c15040b98172)) (q (w 0x35962f687169ac7 0x280a6b3cc0b11f9 0xd2c2194d6988f6 0x35b612d831a9ad7) (w 0xafc49a417382e6 0x35be18e8384926b 0x1cc26b8c7eb16bd 0x271432d4d7385a2)))) (q (q (q (w 0x271615b83148cb7 0x24626bac32314f5 0xadc49789111aa2 0x35de15a82c30582) (w 0x1b2c4978683123d 0x120c62c4d798d8e 0x119c4ef897b169e 0x277e2a786b106a2)) (q (w 0x1eea4e2c2e71389 0x34c447800d035a 0x2942008d589af7 0x65c0d6828b001a) (w 0x35f613b868b0cf6 0x35f46bfc7bb111d 0x244448b81bd0c26 0x94415a82c1057e))) (q (q (w 0x204c4188319062a 0x19ec1d24d7d8dfe 0x184c39843a58d0e 0x245c49586c90dfe) (w 0x244a6c0c91f125e 0x247a489c92119c6 0x33a489c913129e 0xe7c28c49218f8a)) (q (w 0x135c4974d838a2a 0x249a6c2c91f1222 0x24a4491891d14d2 0x19ec5b6831a94d3) (w 0x1cec18c4b6d8d16 0x1f6407b4d878a2a 0x145423e878f09d2 0x20bc40a889b053e))))))))) (q (q (q (q (q (q (q (q (w 0xadc4e280a7104e 0x1a2c33d8b6105ce 0x36260b8876f0d0a 0x264438a873b12c9) (w 0x1dbc342867b0586 0x20c444b8d869b17 0x19ec3a688690e66 0x361e0b8876f0d12)) (q (w 0x2fe26c6c7810e5d 0x363e20f84230056 0x2d3c24484830d6e 0x1b241a889df12f6) (w 0x83448f892f123a 0x2e425a7c9291246 0xafc48c89170dfe 0x30626c8c2b5056e))) (q (q (w 0x29341cc82790a9e 0x2f8c1a88333001a 0x30664cb802b0d92 0x2a3c06181230e5d) (w 0x32b401583b713ce 0xf5c1c04d93932e 0xc7466a4d95866e 0x219c478840f1422)) (q (w 0x164c22f88110f32 0x1a24345867b016e 0x59c5614cd58586 0x3dc4dd80ce9587) (w 0x1bec68c49bb8126 0x133425e83991b2f 0xffc4774d99967a 0x263414a85989b37)))) (q (q (q (w 0x367e23388de9b3b 0x36764ef83511b39 0x2746052831d13a1 0x175e2a687070bad) (w 0x107a406c80d050d 0x119c5a784c91832 0x8344918929123a 0x2d3e49786c9080e)) (q (w 0x19ec20f89d10845 0x1ada4e8c6870d16 0x341cc854f0912 0x107c015833317f2) (w 0x96c64044898846 0x2fc4075851b026e 0x5c461e8a851b0e 0x20c43b580b70d16))) (q (q (w 0x1ccc44b88690f3a 0x117433d86890e9a 0x1dae2a38cd4826f 0x1a2433d845f0e99) (w 0x9644f985929833 0x279c60049f3857e 0x253c600c41f0846 0x1bfc35b85470a9a)) (q (w 0x283c4884c8184ee 0x2d8a66ac0a5015e 0xac2114b638ede 0x2b94623402b883e) (w 0x33f44084ae581ca 0x19ec61582890e76 0x5c43b784610d16 0x35461698d5099fb))))) (q (q (q (q (w 0x35dc67e80af1222 0x1c345a7864d0f02 0x1b3c39a86d10da6 0x244c6c04cfd924a) (w 0x244e15a82bf0582 0xa5c5bdca6f16f5 0x30ac14482e11022 0x70c34586cf0cf6)) (q (w 0x361e0b886d11252 0xb4010866d03ad 0x2b24398817f068a 0x24446c282d3191e) (w 0x244c6c380a5015e 0x153467e892b0b66 0x9dc37f86b70a8e 0xd6410689290386))) (q (q (w 0x247c5a7892508c2 0x1cd436886d30e1a 0x13a46c1466d8d9e 0x21f43ec84b901ee) (w 0x3624569878f08f6 0xa7414f8a43030a 0x20bc40a893f1136 0x2bc05388271052)) (q (w 0xb9c15b89c50166 0x5c4336891916c6 0x1a14345867b0ede 0x247c5a7892508c2) (w 0x1cd436886d30e1a 0xb4448b466d8d9e 0x169c4e887310342 0x151c6568927076e)))) (q (q (q (w 0x1b3c13b86ff0d6e 0x1194264841f06b2 0x9e42a78a1490fb 0x2fc0ec8917001a) (w 0x20ac488829d126a 0x20243cc8167102a 0xb9c15b8ab316c2 0x19ec3b6887d1232)) (q (w 0x24a40e186850d16 0x1cd4368870d169e 0xac66a89970d9e 0x248c33684650992) (w 0x21f648f86d3041a 0x364c2a7897f0329 0x244e2648465001a 0x184c126823f0ce1))) (q (q (w 0xa5c16b84ff0602 0x244c06980bf088a 0xac20f89970386 0x5fc2328c810b66) (w 0x300211fc4c90efe 0x76411f86af1756 0x20241738815053a 0x35dc64082891232)) (q (w 0x19ec43e892b0efe 0x83449486850d16 0x1b443868b4f06b2 0x335426486cf0e6a) (w 0x248c48f866d08ca 0x1e04664423f8da6 0x1bfc39a864d026e 0x246413b8d87056a)))))) (q (q (q (q (q (w 0x117405b867b16c6 0x1cc209bc925047e 0x32343098c8f15be 0x244409b892b0b66) (w 0xad415f82c1122e 0x246413b86ff1b0e 0x70c367867b16c6 0x117405b86d11252)) (q (w 0x3209bc23f124a 0x15342a783991b2a 0x2f8c1a88a4d0b32 0x9360e185b508d2) (w 0x18741cc84f71b35 0x244426887310c12 0xad415f82c1122e 0xffc5ae466d8dfe))) (q (q (w 0x16bc2a38c930d6e 0x29ec6ba831d124e 0x19b42c9881110ce 0x1a2434582770dfe) (w 0x4dc126891d08be 0x1b4449486d31246 0x123a336c23f0d9e 0x2d7427b83ff0dfa)) (q (w 0xc7449385af1926 0xa7c53d8d7501da 0x2bac40a88670922 0xb9c15b88091022) (w 0x1a2c33689191716 0x117c05b86890d0a 0x248c09b824d123a 0x1b3c36889290da6)))) (q (q (q (w 0x16d46ce4137847e 0x24942268461123a 0xcf412486b6847f 0x272c50842498a8e) (w 0x19ec3268d530b4e 0x19b6493892f0d0e 0xbac39d8cf118c1 0x20ac47889cd05d2)) (q (w 0x19ec40887991136 0xd1239dc1710ece 0x99c0eb8c8b0042 0xa1c48b8197059e) (w 0x24ac2d9873b12da 0x247412489270cda 0x108c2138467063a 0x19ec13b8d87014a))) (q (q (w 0x70c491868b0d9e 0x247c16186d11252 0x12443698683041a 0x5c46c584a91222) (w 0x69243ec137125e 0x28440c285c503fa 0x24fc4ae829d050e 0x29c4138829102a)) (q (w 0x2d8c17389c50166 0x362c24a887d1232 0x5c4161891f047e 0x1a2c367867b0d06) (w 0x1b4449487350d0a 0x24943b386d31246 0x69211fc137125e 0x6142e281fd08f6))))) (q (q (q (q (w 0xa7c14387b71422 0x205449f895d053a 0x2cc05388271052 0x5c45b182e7138a) (w 0x1d9c342868b0cf6 0xb843a241fd857a 0x21f6222829709be 0x3433980d30c46)) (q (w 0x16cc48b81bd04ce 0xd146a98cc7075e 0x107c0158249124e 0x1edc50884910bb2) (w 0x20243cc898511e2 0x1b4c49186cf0cf6 0xb0c36889290386 0x244e13b892f0ed2))) (q (q (w 0x294057899b1221 0x11ec117899e9397 0xa7414f83130b8a 0x2844173816f074e) (w 0x24644e28b930f6e 0x244c40a882b11e2 0x272c14488090f32 0x19ec48f820d08ca)) (q (w 0x8fc12686850d16 0x1b4449486d31246 0x24bc3b482c30d9e 0x16bc3b54913826e) (w 0x20444338d75124e 0xb0c489845f0b26 0x4dc49786890d16 0x248c11f824d123a)))) (q (q (q (w 0x1b3c36889290da6 0x16d41a88a46826f 0x223c0398b5e847f 0x33b447b8831139a) (w 0x67448b89110f1a 0x25b425480b3014e 0x362c6c38919050e 0x19ec16181fd0e76)) (q (w 0x1a7435186850d16 0x247423081710ede 0x24a43698923047e 0x4dc6bc89270da2) (w 0x311c6be892a83fb 0x111414b84df05c2 0x1e7444b8a85018e 0x35d448c88690e66))) (q (q (w 0x247c23980b7170a 0x249c0fe892f0d92 0x1dbc0b88d7908c2 0x70c34486cf124a) (w 0x8fc48e86a10d46 0x24a43698923026e 0x7406241fd8da2 0x4b409881d70136)) (q (w 0x28bc447817504ca 0x1cee34e87e10386 0x74c2b185d91afd 0x2444268873b0b3e) (w 0xb040cb8919122e 0xa2c55982b5057e 0x219440989510b26 0x117c6ba832310d2))))))) (q (q (q (q (q (q (w 0x1b1c48f8927016e 0x1a1c345867b0d92 0x8fc48e869d0d12 0x24a43698923026e) (w 0x10820e9c1fd0da2 0x6b40eb8021003a 0x34069887c803b 0x2b742ca8623003a)) (q (w 0x124448b85b304ce 0x28443db89dd1aa6 0x20243cc898511e2 0x1b4c49186cf0cf6) (w 0x1a7c36889290386 0x1da416186a10d46 0x863658927125e 0x3402d81750261))) (q (q (w 0x132c1678d590fc2 0x2bc48b891115ba 0x84144896d014a 0x1b44494868b0cf6) (w 0xb0c350869d0d46 0x7f423281d3125e 0x1b2c49386d31246 0x17cc4254021826e)) (q (w 0x28443db8ca708f6 0x20ac478829f16d6 0x19ec4048799102a 0x7f428786850d16) (w 0x74c49787690586 0xb9c09b86cb124e 0x1cee48f80211232 0x4a41808a71052d)))) (q (q (q (w 0x6c0ba839300d6 0x740eb83450086 0x24ac2d98ad904ce 0x132c210831d0cda) (w 0x2bc0cb89171222 0xa24521896d014a 0x249c01089190e76 0x19ec48f84650d96)) (q (w 0x70c39a868b0d9e 0x4dc11f891d0d46 0x1b4449486d31246 0x74c49782c303fa) (w 0x1d140b184ee8037 0x1e44170888b062a 0x245c0698c7b052e 0x17642bd857512fe))) (q (q (w 0x29ec5088623063a 0x219c41588f10b2a 0x20443cc85af130a 0x1b3425584991012) (w 0x101c22f8acb0b26 0x24bc16187690036 0x19ec0fe850f03a6 0x70c344868b0d9e)) (q (w 0x8fc48e86a30d3e 0x24a43698923026e 0x2dc542401b8da2 0x10e58a83988043) (w 0x108209bcb050731 0x11120e9c0c1067e 0xfe46cf41fd946a 0x267a336c4cb0603))))) (q (q (q (q (w 0x1dd4562473b98ae 0x31f23b5c6850cf6 0x105c2bc487d833e 0xb544cc44178d62) (w 0x310c18a49138df2 0xd9c2b249d182e2 0x1a2c33d8ac2942b 0x2b1622f8d749587)) (q (w 0xc6c0a1823312e1 0x2a145f8831502e6 0x5c43bb845d157a 0x204453780b70d12) (w 0x1a2c2c987991056 0x5c43bb831a95b3 0x1e4a56fc25915bb 0xc5412a81430dae))) (q (q (w 0x5c43bb8add02e6 0x2d3e0a882ac960b 0x2d8e2a381af0aed 0x315c252825518cd) (w 0x146c6238c7902e6 0x1e6444d882b11e2 0x32061e581711022 0x226c0728431188d)) (q (w 0x19ec144881114de 0x2ce418a44318d16 0x1e6444d882b188e 0x2ce63bb81711022) (w 0x2b124bcc77712f1 0x2a1c4cc497792ee 0x32364338ac49333 0x1f4a649c1751661)))) (q (q (q (w 0x1f4e342867b0ee6 0x141c664c63f00e1 0x33f6578875b0eb2 0x230c13c827b0289) (w 0xe645ae854911c6 0x367c21284d30982 0xfe423386c90672 0x36146c841458d9e)) (q (w 0x2eaa461c70d0582 0x17645f34d598ef2 0x151c52b8a1f032e 0x1a14345867b0b5a) (w 0x12440528ae897cf 0x8342338d9f084a 0x2f9c49486d51246 0x1a2c33d86cb0672))) (q (q (w 0x109a574c4070d0a 0x1ada5f3c4d5067a 0x246c4998d7d84ee 0x35f248dc2c3056e) (w 0x16c456849338e0a 0x325e64b8cec95a3 0x13141cc81f111a1 0x244448b891909b2)) (q (w 0xb0415f82b71b22 0xb4c48c4d7d856a 0x18ec2d8866e9aff 0x362625e83989b0f) (w 0x248c10684651395 0x11942204d8b923e 0x1b54491820d09fa 0x247c367892906aa)))))) (q (q (q (q (q (w 0x244e36489129b27 0x14c404c81230185 0x265c4de802b0e5a 0x13f41fc84650992) (w 0xa1a6cac6c90df2 0x11a457d4d9d91f6 0x361e1f08d869b3f 0x14b26cac77b1b29)) (q (w 0x18ec6434da187ae 0x351426083989b47 0x23426d2c6c90e5a 0x287c48c89170426) (w 0x16b415a82bd0596 0x16b6574854714ae 0x340e9c4d503a5 0x36a631c83989b4f))) (q (q (w 0x326d5c4d30982 0x245c06080bf02a6 0xb2c21289111232 0x1b2c19c82cd057a) (w 0x186c2bd40c195d2 0xaf45664425867a 0x1c1449789190942 0xaf6344868b0df2)) (q (w 0x134c250c61713c9 0xb345664dad8d96 0x13342504daf895e 0x11a429a44a18d8e) (w 0x1a243458dae9b63 0x131c2358a009b5f 0x11945288c3a9b67 0x36de20086b69b6b)))) (q (q (q (w 0x35261fc84671a91 0x260a6dcc01b1261 0x295c527897f17f2 0xa5a6ddc5b50a8e) (w 0xbdc13b82ad02a2 0x36f615a82b71232 0xa5c0eb81ad17f1 0x2b7c0638251122e)) (q (w 0x29bc41580e50636 0x2ad440887990062 0x1a2c367867b0512 0xab26dfc77702e2) (w 0x2140be4dc185a6 0x370e095812f0296 0x2db60d0825916d9 0x371614b81511b85))) (q (q (w 0xe6452c833b17f2 0xb54398861d0c12 0x29405789111b0a 0x115c36484071b7e) (w 0x1be44918dbd124a 0x36fe3678db9125e 0x75c49f81971485 0x246402082651052)) (q (w 0xb8417b8af1062a 0x249c5b689171b7e 0x5c433d85b51b76 0x36f449287770d92) (w 0x36e449786f90386 0x1d3c6e24dbf8d9e 0x167435a891305aa 0x2db44d58423122e))))) (q (q (q (q (w 0x2bc49389111b0a 0x11c42188c1d014a 0x36f46df891d06a6 0x1b3c49184570386) (w 0x36e437c8171080e 0x24943bb892f0d92 0x140c4a684888e9f 0x16d45f18441166a)) (q (w 0xfe4364846706a2 0x293c5fc86b68913 0x10a4a6c5af0a8e 0x9dc156861d020a) (w 0x361448b89190e62 0xb0415f82b71222 0x20fa021c92f056a 0x2b24398831d0bb2))) (q (q (w 0x2bc4888d8505aa 0x101c343867b014a 0x2474230892f0d92 0x2c14072483f924a) (w 0x20443cc8a6f1056 0x2db448b883f0512 0x5c400d868b0cf6 0x1ddc6dc892f0df2)) (q (w 0x169c49283cb08c2 0xbdc48c4a4f923a 0x249c52782b70086 0x20ec1a78489129a) (w 0x101c00d86cf10ba 0x24bc3648db90df2 0x10e1fc842b0afa 0x18241cc850311dd)))) (q (q (q (w 0x245c48c87310c3a 0xafc15b89111b0a 0x24bc37c82b50582 0x10e021874e869f) (w 0xbf42cb884506a5 0x19c436f85030386 0x278c642875704c6 0x24ac2d987790c76)) (q (w 0x24bc37c86cf0086 0xf1c28b40439b72 0x3cc44883c789ea 0x4fc2df8a5d0f2e) (w 0x134c26081150732 0x24bc20384911b0a 0x23c09a89548913 0xb5416880c31232))) (q (q (w 0x68c2b185d90e62 0xac4e7831d033a 0x954244841f0846 0x20ac18d8173062a) (w 0x20543cd889b12a2 0x2024408880f0f32 0x16845b68289122e 0x514233892719aa)) (q (w 0x1a1c342868b0cf6 0x24bc36481710036 0x101c36a820d1246 0x2a7462344898eee) (w 0x29bc44d80e50e9f 0x1b3c33d82891022 0x33d241dc4610d16 0x152c1cc800d0a06)))))))) (q (q (q (q (q (q (q (w 0xcf45fc86b711c6 0x196c2b1485d8682 0xb542c087310bb2 0x249c5b68917107e) (w 0x3614564831d10ba 0x20ec05280af1222 0x24741aa83cb0b4a 0x1b3c33d87770912)) (q (w 0x1be449281710d0e 0x1b54491820d069e 0x101c49786c91252 0x25442b544899b72) (w 0xc7448b880f0342 0xe2c4f582890bb2 0xf944938cd50cf2 0x51423385bd0082))) (q (q (w 0x9ac343868b0cf6 0x15c42e88398828b 0x16e46d68ceb0ce2 0x9ac364860b10ba) (w 0x160637c877919fa 0x45c0bd83c316f1 0x12446c284d70a26 0x137c28186df13ca)) (q (w 0x226c07280c70896 0x20440188a6f0f36 0x1a2c33d8289156a 0x11841aa826b02e2) (w 0x1b3c67e8145123a 0xd3c244892b0ef2 0x248c20386c9041a 0x1be402189290daa)))) (q (q (q (w 0x196e492892f1b72 0xc7448b85d91459 0x3614564891313ca 0x196c05280af1222) (w 0xd542c089270b46 0x1de467e8145123a 0x8341a784891256 0x10c49486d51246)) (q (w 0x19ec49786f90d92 0x6c343868b0d9e 0x25ca021c4071b72 0x65c0ce81d717ee) (w 0x1e7414482870166 0x94412a825b1026 0x354c3e98a6311ee 0x19ec2d685b5124e))) (q (q (w 0x1c340b886850d16 0x70c22b87750586 0x51649586d51252 0x1e4c44d84e7188d) (w 0x1e3412a825b11ea 0x249c0ce89d50fa6 0x307405980a7050e 0xd4c1e584311902)) (q (w 0x19ec4958145123a 0x5c4342868b0d9e 0x70c22b87750586 0x51649186d51252) (w 0x29bc415842901c9 0x19ec14488110f32 0xe921a7c68b0d9e 0x22743c685a9033a))))) (q (q (q (q (w 0x25444788ced106e 0xe96342880f0f32 0x75c1be837317e5 0x25b40cb891704ce) (w 0x2cc05383a5050e 0xd64493834f014a 0x16541a986b30a8e 0x19342d9863b0b2e)) (q (w 0x115c49481c3028a 0x1b3c33d89230daa 0xb0c0b884070d16 0x1d7c21041458eea) (w 0x23dc1998af31026 0x2cd428187d30732 0xd442da8441124e 0x1b3c33d846715d2))) (q (q (w 0xdce1fc82c30d16 0xa241a786af1671 0x5c434586cf0cf6 0x34c14b437d88c2) (w 0x1abc3a9800d074b 0x151c4a6871b0b2a 0x70c1fc85af1af2 0x169c0ce8d9c8853)) (q (w 0x60421489271aa6 0x2bc05389110f2a 0x70c43b837d0166 0x6c34586cf0cf6) (w 0x15f421582c30e1a 0x5144958373123a 0x10c38687830eea 0x23da1b9cdb9124a)))) (q (q (q (w 0x33b43ca837d98e6 0xd3c49380b3014e 0x2474359854708c2 0x1b5c43b859b0b2a) (w 0x1a2c367867b0386 0xb0c0b8801b0d0a 0x18ec2be842b0eea 0x10c0a283730b66)) (q (w 0x20ea1a7cdb9124a 0x354c574891d06aa 0xa243cc88f10e26 0x1c34342868b0cf6) (w 0x161a1b9c92b07f2 0x6dc1a682e116d2 0x20c43f6883d062a 0x1e5412a869d12b2))) (q (q (w 0x229c47588f7000a 0x2fb43e9819d14c6 0x2ba44938d530b42 0x1b3c33d835908ce) (w 0x1c340b886870d0a 0xfe421587750586 0x2b1a214c92b028a 0xfe442e88e319c6)) (q (w 0x29442bb443197f2 0x10c435587010e06 0x23b44bc44318e36 0x11063ba86850cf6) (w 0x217438087030731 0x24946bc8ac7067a 0x2aa45f4433d87f2 0x249c6a98bed033a)))))) (q (q (q (q (q (w 0x12442528495067a 0x11841e585a50882 0x29c214891d06aa 0x1e0c1b980a50166) (w 0x1a14367867b1256 0x1dd4161870d02e2 0x36e44928043028a 0x358a1b9c34f1252)) (q (w 0x38406789bb0006 0x974031807905e2 0x213c3fa88071046 0xe9c2fa84950f8a) (w 0x1dac6768ca70466 0x31e418a87130e2a 0x2054537882b11e2 0xa2440488110f32))) (q (q (w 0x6c342868b0cf6 0x10a63ba82c302e2 0x1cc14b80fb13f1 0x3412e80d30146) (w 0x60440386a30676 0x1e3442784230842 0xe9c2fa8491092a 0x33b465382e10466)) (q (w 0x31e418a87130e2a 0x1b3c33d882b11e2 0xfe43ba81710d0a 0x18e43b0444188ce) (w 0x145c1cc84df0e02 0x352421184910986 0x1112244c46707f2 0x6fc14a80710a0e)))) (q (q (q (w 0x18fc127429583ae 0x1c401f800d037e 0xa5455880d301aa 0x1cc03f84890d46) (w 0xc54170823304ba 0x23d4418889b18f2 0x99c4028ced11ee 0x67448b80050f1a)) (q (w 0x1e64143896d032e 0x2bc05389110882 0x249c21480a50166 0x19ec2338ae90b7a) (w 0x5c4342868b0d9e 0xfe421587750586 0xa8201fc64d028a 0x29744cf89bb0b8a))) (q (q (w 0x50c11983a7092a 0xc5438987150ed6 0x20ac47880e518f2 0x1e6401b881514de) (w 0xa2455a88091022 0x6c342868b0cf6 0x11843ba82c302e2 0x18c01b8bd0849f)) (q (w 0x213c403829584ba 0x33b465385f50f8a 0x124424a833d124e 0x1c4c38a8233074e) (w 0x20ac4788c79062a 0x19ec408879914de 0xb0c0b886850d9e 0x29c05284610eea))))) (q (q (q (q (w 0x514215891d049e 0x10c219ec9251b72 0x10a64928d790b72 0x31e418a82330529) (w 0x33b447b88310f3a 0x1e3c3c688050f8e 0x249c4b6819d000a 0xcf414381970852)) (q (w 0x2cc05780a71222 0xd54230824f014a 0xdcc326803f123a 0x1dd40a2842b069e) (w 0x24940b880430586 0x1a1434586cf0cf6 0x9dc14b40059b72 0x1de4396403f85ee))) (q (q (w 0x5161d385fa8087 0x1b7a127c4950349 0x6bc48b42958a06 0xcf62ec85ef0ae6) (w 0x24a21a7c2e10ec1 0xe621b9c9230daa 0x18142bc44298c1a 0x245c3bb89f28863)) (q (w 0xc742d58b631256 0x164c408886714f6 0x1a0c6bc892f1afa 0x1174344868b02e2) (w 0x41459d44418b5e 0xfc15682651af6 0x9dc58a81bd111e 0x244448b891905ee)))) (q (q (q (w 0xb0415f82b71b7a 0x2112244c1c3056a 0x278c642826305fa 0x247456c892b0ef2) (w 0x164c4088867158a 0x1a2434586cf0912 0x249c05b845d057a 0x247c341892f0882)) (q (w 0x11066dc8925000a 0x12261cc861d0f75 0x9940068105035a 0x244478bad055a) (w 0x246417b8277162a 0xafc15b8911122e 0x160649782b50582 0x16f43ad82950cf1))) (q (q (w 0x1de467e826b07ca 0x1b3c1ac8ad91256 0xaf43418581125e 0x2f7a14ac0b708ba) (w 0xffc14b8b5d039e 0x2b1422389270d6a 0xa5448e835508e6 0x31c49783730d9e)) (q (w 0x29ec18e8a6f0042 0x16042c9881110ce 0x2dc15e84410d06 0x247c22e868b1b72) (w 0xa563448925000a 0x246414f813d1375 0x8414a82e105ee 0x128c249881514de))))))) (q (q (q (q (q (q (w 0x164c57588091022 0x1a1434586830b02 0x2dc492845d057a 0x10ac6dc8005123e) (w 0x246a002c44106e6 0x1aac34e86ad0df2 0xaf61ee8398852b 0x1b3c14a82c30b01)) (q (w 0xe2a14ac01b1262 0x169c48e846b0082 0x203c4a885650b3e 0x249c48b81a1050e) (w 0x1c41d989e70c3a 0x1904322839916ba 0x1d6465a892b0a02 0x1b3c33d89e30eb6))) (q (q (w 0x176436486870d16 0x11063bd86f91286 0x279c2c0cd4d1295 0x14b41c5817709f2) (w 0x16d402083e31662 0x1b24396894308d6 0xbf437c84c90ef6 0x15342ce458795e2)) (q (w 0x18ec495459b8c82 0x16a62cf85a70b2e 0x187446c8d051295 0x1ac42a784f90732) (w 0x1cb44a1859d0eae 0x1be4264877b0d92 0xecc29945ad8b36 0x187e16a81750c3e)))) (q (q (q (w 0xfec148858f0d6d 0x87c018839903ae 0x252c561861d0436 0x18ec3aa861f1222) (w 0x116460e859b0b5a 0xbf42c3891d06a6 0x1b244a1872d0882 0x1be40e186cf0992)) (q (w 0x86e49180050ef6 0x82c10281db1881 0xb5c12881a10222 0x176430e808d122e) (w 0x2464394872d00a6 0xa5c01f86a317f2 0x148c21a80c7019a 0x1041c2838b0692))) (q (q (w 0xc8c195891d0b6a 0x12841ee8073124e 0x1904322839900e2 0x1d6465a84df0a02) (w 0x1be40e186cf0eb6 0x2bac24880050ef6 0x203c3fe880910d6 0xc7433d80b70746)) (q (w 0x164c408886714f6 0x86c48f84530d16 0x1a2449182951b72 0x19042a68cb88523) (w 0x78469589168883 0xcac06680cb0c3a 0x13e449384350732 0x32e43ab854709be))))) (q (q (q (q (w 0x114c3bd86f90d12 0x75a291c6cf0882 0x5dc0a6894b043e 0xd2429187550a66) (w 0x1041f183850716 0x246418e81c30b6a 0x1ca4578807305ee 0x148e37c877b0e5a)) (q (w 0xd4c5628c1d124d 0x153634486cf123a 0xf0430e8259122d 0x57404283990622) (w 0x24ac3aa8533091e 0x1a8456b84410b2a 0xf8c291838b0d3e 0x11ec2a685b50082))) (q (q (w 0x246414e829f01da 0xa4417082f715e2 0x20ac1d18a7b063a 0x124440a886b10ce) (w 0x2bac40488110f32 0x247c05b84530b26 0x1b3c33d89230436 0xa5434486850d16)) (q (w 0x36e43bd86f90386 0x3bc25b421b800a 0xa7c1d1847b03c2 0x2bac40a8867053a) (w 0x1cc22f88091022 0x220405b85931232 0xb8417b8af1123a 0x285c12686d7123e)))) (q (q (q (w 0x19ec10d842b1b2a 0x1a24342868b0d9e 0x15f414a850f0036 0x36e43bd86f90e1a) (w 0x2fe46db421b800a 0x151c2bb81b112fe 0x344c6da42918b5e 0x148e32083988883)) (q (w 0xfec55685950666 0x2bc4e589110d62 0x1c22c3c46b014a 0xf8464289411456) (w 0x143c4958d410c76 0x13e46a745ad8b6a 0xdc40ba86410732 0x2ab40e085950666))) (q (q (w 0x161c488869f148e 0x11ac0e180a5015e 0x1f4c49341c18b6a 0x1b3c2d68dbb0b0f) (w 0x1d442638da08c3f 0x1c0c2ca83990e96 0x196e23586ab0e02 0x187c3e986cb124d)) (q (w 0x1e64478865b0b5a 0x19ec2da81c10512 0x1400d868b0d9e 0x324448841c18386) (w 0x158c05280af063a 0x23c440988a50512 0x24ac6a987d311ee 0x16642cb86b10c76)))))) (q (q (q (w 0x14343868b0cf6 0x1b3c60e8927125e 0xf0410a81948c3f 0x4c401783c3001a) (w 0x1740ea8be902ea 0x16741cc86230c8a 0x22dc35883fb07fa 0xc7448884cb084e)) (q (w 0x2940578197122e 0xa24143896d0ac6 0x23dc4788813114a 0x24ac6a987730fa6) (w 0x1a2c33d861f0b66 0x166c00286870d0a 0x1b3c60e89270b52 0x24bc0e0891d06a6))) (q (q (w 0x58c074459b8386 0x9543c68bf70f26 0x1974053819d06ca 0xa241438d110ac6) (w 0x204c3ce88a510f6 0x23dc47888f3079e 0x354c3b987d317d2 0x16742d986231256)) (q (w 0x16a42cd869f148e 0xd4c22c8c1d124e 0x1a2c367867b1246 0x24740e186870d0a) (w 0x2cdc92f0382 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1835127),(4,842268249014116476),(13,1040503),(14,574470677118448055489593131141),(15,12555680973090837332392359946497614183779656799573017430728837),(16,153938138144790),(21,9003002018649834406021),(31,1148553157460410518),(33,77078356178967970356887740),(52,222654191878160),(64,128451320029296518781566984),(65,12545173125541868896316),(75,124824616366432827151122451),(84,12544308438262711230483),(85,983043179518085898077542326301),(90,216059739389973),(92,14648101936199385776157),(96,567041827846222197710759370871),(127,75566055071195379098968221),(131,1013430326977323167),(141,107598678076772488548261924),(154,792376530542399079339147018271),(155,70730314827175176548343986),(162,33853944816854227898548268),(166,12819243169),(168,14362566807),(169,959369536578281629),(175,85837127663796649277497364),(180,106390195055573523063570461),(185,11806492730055333478417),(186,123706736386205),(189,15033704604),(191,9445872510601608790204),(198,124825317342716425280978979),(199,584378427639960483573290868876),(210,2535571103424877847793002120101892),(220,1044931332428554376),(222,127006143783075),(224,77077544355571893638455356),(233,972894631258988677),(240,119686976898087566174306320),(247,102815948365981),(250,128654404575399),(251,56826376503412194704334981),(254,628947897159993720095984803990),(262,14160674900),(264,631422266376478403784141897873),(269,16980435063),(276,115154464449364470645809188),(287,134705678311625),(289,4722762832625424138245),(290,38690312263668338736365613),(292,4990076947061397840777950975713458),(294,1108012517027406025),(295,20771398479258716757117045040199385092),(304,132503030833310),(305,16174686366),(322,169328817504276),(326,4612140932571246993428),(328,75566940623003906559631556),(330,974909),(340,855787295844155546),(343,220455168622608),(348,1441222253663969309),(350,1053966022494265489),(374,115457138711701987275530287),(375,115457138711701986201788447),(380,140200551866512),(381,4722636725237982691348),(384,1031445275377049801),(410,9003096601389707141321),(414,73753035317191148760342637),(419,1026937276964839561),(423,9408965512754617892927),(438,812122821726079750339444654148),(441,15436791927),(445,74357535088955371766227094),(446,14056941457252817453091),(456,222658218901580),(465,102762974708232082422341652),(466,9076766462650535428243),(470,126941195970631135958433804),(482,38387305919409498815537198),(483,32156938825935116556159698609514964321845406597150),(507,14647120165776485146642),(516,20771662155537440301522509057554415676),(517,12544200349672429617172),(521,633902378027508749007809142960),(522,73753035317186206864400548),(523,73753182891140995564069028),(528,990910679573102740),(530,8560320691627646886052),(532,1085497818029531354),(536,76473561160205087243010212),(544,73753109104166900084695253),(545,636378257774015594384877756566),(548,111229993524735998929010736),(554,4685981958111478079561),(557,102762421346446116274118676),(576,126941712488478997090025498),(578,9445881518899032973502),(580,5132029051555615219236817939439761),(592,9445881522747860590797),(657,1148549312122929356),(678,102767218026885816223981653),(680,38689795687281382587236397),(687,56494482003045594499138172182635757572),(695,619041959473754356245882880166),(698,1062976521021980845),(701,1062977070777794724),(704,631425893338373153313953128604),(707,14020552385461763317820),(709,111527760786504077349011494),(713,169330495422514),(715,1071984270166769830),(717,77078319199894935463452732),(725,1139543212379906244),(726,77078245412924687133950064),(741,129359564199774646644260906),(743,8744815141316982169778),(747,1085496718316232877),(756,3579443848544433657200439893245059794297159700),(765,33853944816854227697106988),(767,77380661380310577234706608),(769,145687572529156),(792,14093889002893577347119),(793,14905473675745592918062),(795,2596462902913909939156410884718624),(804,1144046262788374705),(807,34155954888303855178162196),(810,8376937257833864900649527250657322),(817,7707625169460474244519336627019806),(822,8449622213886928822429),(832,255041944922859833042944573460),(833,8389402709),(844,130568490055422470280331314),(851,1112518865903722660),(875,1787998329285427286),(879,139104396091610),(901,42208100642531451512387927189237416099),(904,114852675792889672456904781),(907,14020102025498287898684),(909,1044961021926809733),(919,1153060608667254972),(921,3449173),(925,517250467903347459819344035779537195483152),(930,14093889002892771967038),(931,103367511432038939215175702),(934,12544308438262711230546),(935,3925266028517702059357660664317983352045174807),(942,1153061708313116862),(943,1387190606631501874),(946,2576175539736601717350269737992240),(952,114852565058374337016070204),(962,3689546993468761587716),(963,213862125879372),(964,216056316706820),(965,27202085455049552476389380),(966,218255339962372),(967,220454363217924),(968,220459195646028),(969,217706389553168),(970,224852409729028),(971,224853215133712),(972,3449141),(973,3514653),(974,3547417),(975,124827309915346555676090418),(978,3252489),(979,3350793),(981,3219725),(982,3166831054731258442075770483596567635896172548),(983,3350797),(984,213858098855952),(985,215507366297616),(986,129660245848911147956273160),(987,114852675801898521180471356),(988,14757800630218742456338),(989,71333523232275341860118673),(990,15052948535398095282194),(991,129661795582611912733114394),(992,124826092304153396034289690),(993,3172993119559591542788),(994,3252503),(996,3350807),(999,3449113),(1000,3121433),(1001,14020088511401206521916),(1002,7971249444725963217195511197171739),(1005,3350811),(1006,3416349),(1008,1126003273486426285),(1009,3547421),(1010,126035018195834416413818922),(1011,12550824068),(1013,3252519),(1015,33854018603831622046941230),(1020,3416365),(1021,93393504332192393950740516),(1022,3481901),(1023,3547437),(1024,167678610489360),(1027,3350833),(1029,1391660665516769300),(1030,316951038064038601416197423140),(1033,3547445),(1034,3383611),(1035,3416379),(1037,3547451),(1042,1139532766214004890),(1048,3547457),(1049,3187039),(1051,3252549),(1052,3252551),(1056,3449161),(1057,382846105064546326),(1058,633902378359572664730294550702),(1059,68010268698602296885641361),(1060,217710416576588),(1061,32040076413534074370097180),(1062,130568490019389275818967082),(1063,224307486343244),(1064,124826092376219787239112746),(1068,126035018231867610875183154),(1069,127243944051482240049889330),(1072,4612082381929343852566),(1073,2596457951152867254853227287904276),(1075,3514709),(1077,3383639),(1079,3449175),(1080,3514711),(1082,3252569),(1083,1837537925186502742),(1084,3481959),(1085,3481969),(1086,762606125262379552753427136528),(1087,3219805),(1091,216061149134924),(1094,3318111),(1095,1126002722790940816),(1101,3514721),(1105,3416421),(1106,3449189),(1108,842262201297494148),(1110,3449191),(1111,981896881503576235),(1112,15385147566806989766692),(1114,986391133604241540),(1116,1130522268021661844),(1117,1040449174418776222),(1118,980563363789814064093692657693),(1120,8080529691580627828893),(1121,139103589531709),(1122,1139543212782600410),(1127,7674638256168252833925),(1128,140200350539946),(1130,124826092412252981700476978),(1131,4722875450107590647853),(1133,26642636804),(1134,8707876629818814046348),(1135,8449599696438547857609),(1136,140200283291802),(1137,75566940582470409327886514),(1138,8191327264458147430550),(1139,75566165751659821692240026),(1140,8302025745498272915603),(1143,8191345281055680061597),(1148,3137845),(1149,6267581517961635212378278287867940),(1151,9408920472909785120959),(1162,9335119983066211024940),(1168,1787976333079535634),(1177,9408947497255791378619),(1178,1441222257086545965),(1179,1032474637598514423531754258452),(1180,871548476862213607912668135453),(1181,871548477452536439868466921501),(1182,139103926198429),(1183,3416373),(1184,9445818464106941522065),(1185,9445872513899808170197),(1186,3911115109376611991556),(1187,139103926231261),(1188,3416405),(1189,1148522921024913564),(1190,75566940623003906559615186),(1191,139103926198485),(1192,3481957),(1193,2924853),(1195,72846488485888830138253452),(1196,3383655),(1197,77380144799411771899379857),(1198,3416445),(1199,3121473),(1200,4612235510913945813052),(1201,2629917),(1202,1715941830933577760),(1203,169333179768852),(1204,3121461),(1205,102765963206874462404886548),(1206,1387177411485253677),(1207,1950122414352777252),(1208,2656538328690782707716),(1210,940873120095352198416231268381),(1211,1391667815899611209),(1212,106389641527147773028802592),(1213,9076798002144061595846),(1214,3137857),(1215,15369281682),(1216,1108016365720871078),(1217,75566940623001156706517139),(1218,3383679),(1219,94906395879884483602112562),(1220,38690312196092903714873392),(1221,21270183535850636224070942279229472816),(1222,9076770979996407218326),(1223,1873567817757229088),(1224,21270183535851542438757256940415844384),(1225,2892097),(1226,316950433269051371977819160608),(1227,1139534415213011092),(1228,77380587606832983898824830),(1229,73752777004220180549836948),(1230,1544805044959182880),(1231,3911115109377417396240),(1232,21270224108100204141402147512174231612),(1233,1004422574141300882),(1234,7859114700806403817619),(1235,77380144799410671918325920),(1236,71335183677958597983772873),(1237,1022438076189417620),(1238,3219755),(1239,18740195094626698633912340),(1240,2629941),(1241,192967377928208),(1242,9445872513899338105005),(1243,2629933),(1244,3219739),(1246,9408839395470833500310),(1247,12544308435513730695188),(1248,85838345315523856779345932),(1249,574473094970082794893887996036),(1250,1441222258026045472),(1251,3023189),(1252,9003056068993060733091),(1254,1441221706256990268),(1255,332152148266247925845140497940302237499428),(1256,38689205319405182097276988),(1257,8560320698775009566884),(1258,2596457951153642076648368861839408),(1259,2793757),(1260,15385147560759206051860),(1261,1711438235534327867),(1262,114852675801898520173576237),(1263,628947897418297681671957946569),(1264,77077913394053208400593041),(1265,1148557009375518910),(1266,9445881522748867313884),(1267,9445872513900344877253),(1268,77379554481080115716653200),(1269,9445872508951737270445),(1270,1139543212245663908),(1271,8523395679382683590806),(1272,76473561146694288360710308),(1273,4722875436360138072096),(1274,1736821),(1275,93393799606218706318295060),(1277,106390194929469434022330395),(1278,628949106676212739968446455986),(1279,16980598988),(1280,77379554481080115515695264),(1281,4612194985114704683038),(1282,93391733318650081631698956),(1283,16912490593),(1284,77380587633871626241007773),(1285,77077913344507014825640081),(1286,14093884496543493054526),(1287,9335025397028340605076),(1288,1711437685778710636),(1289,77380661308241986201305238),(1290,7220825053633832692439775388663817),(1291,9445881521098324631742),(1292,9408979025751650787518),(1293,76473265985269511482540165),(1294,12544348970109400285204),(1295,8707908163813708046537),(1296,9224218816401005338781),(1297,75564800543957036741927056),(1298,1130524467246309524),(1299,14020102025497213894707),(1300,945824880326280696911654346846),(1301,9445881516150992011439),(1303,1103484724654088333),(1304,14093889002891697963059),(1305,94905362591999278646181930),(1306,139653010940059),(1307,860289793879400594),(1308,1148550411634647238),(1309,114852675801898521180602428),(1310,631423777755086811763161129138),(1311,13577312604388730871825),(1312,153384959328272),(1313,169332575789092),(1314,73752592536779443454714057),(1315,134705745551558),(1316,1062978720045375689),(1317,9003002020299303198916),(1318,9076811514592278274246),(1320,1053968221517553861),(1321,1139548709803696325),(1322,76473819455154515420578005),(1323,1040457422299799716),(1324,1139531116543770772),(1325,122607426191521),(1326,4648863265240255807504),(1327,1387177408062660644),(1328,169330495422500),(1329,37783433390988083753091120),(1330,10330573032681321521172),(1331,1715941830933577776),(1332,747653619948109896),(1333,9335110950025413558412),(1334,9445872506202757030113),(1335,3514649),(1336,119859250946199),(1337,128655344099495),(1338,9261256435132012273865),(1339,71334187369106840803901597),(1340,9445818463005819084976),(1341,1531272257522516036),(1342,1130533264211648676),(1343,7221379649562506678158901750562836),(1344,841834289289466078668469641236),(1345,12544240887016878317597),(1346,1261061227682119700),(1347,16980598910),(1348,13134568225872584286281),(1349,9003096605238333579428),(1350,71334187369105191335133341),(1351,77380513734289947086135456),(1352,544759510679549847462653173900),(1353,13208440776058035019846),(1354,886400735498763035597402202185),(1355,1391660665516752904),(1356,114852675792889672457035836),(1357,2535603290470436162648534027829268),(1359,102762974726248130400378900),(1360,102770058275972434868076564),(1361,102763233088753752615854100),(1362,38388006967746293205008420),(1363,3800475185030400983044),(1365,174245675893542014023137665439092047192100),(1366,8301994210404001357972),(1367,56523776100114064710279313),(1368,1107989973884387465),(1369,169332575789076),(1370,35062095666024686528135176),(1371,5071181814282179479670321510105242),(1372,38688873124867474540642312),(1373,1107989973884387367),(1374,436895897126060040),(1375,35061062540260271460614152),(1376,35061062603310666243801096),(1378,1531279404348096585),(1379,73752740128746430969446548),(1381,4722929483406507679804),(1382,27808540860944496229498900),(1383,77078245471474781429055651),(1384,9408924972110828871878),(1385,213857293451268),(1386,38388006990260992337231932),(1389,126035239624324991517728804),(1390,1441214009675579440),(1391,1441214009675579437),(1392,9335115478367811158149),(1393,131403183644834),(1394,32156158460481401055048560388250043296984716279828),(1395,484600642488809652730803653654652585263140),(1398,102762974748767778006278164),(1399,911162558709718157058575507504),(1400,17114325136),(1402,131407546106060),(1403,77380144830936419401334960),(1404,102762974726248130534875156),(1405,74357461301979627019452617),(1406,77380661380310575825158317),(1407,77380661380308376802107568),(1408,115457138711705835902058558),(1409,9445818464105129156753),(1411,4722929499898980483101),(1412,77380661420849021597835454),(1413,38387305910397901178519568),(1414,8892375604548789969060),(1415,9445818464106203160752),(1416,1148550411903049915),(1417,1058450378587480221),(1418,1058450378654703789),(1419,77078245480485829981429950),(1420,1715935233729396756),(1421,316950433490448329659352645652),(1422,841892318282227918028407275540),(1423,9224227824150619988131),(1424,97318457417886),(1425,77380661380305079072645321),(1426,9261373541367982907558),(1427,93394020850040255082283034),(1428,3137851),(1429,140203706269883),(1430,77380661308244735987212448),(1431,108203546859990918712041510),(1433,10478313637148706947092),(1435,9445881521099733712991),(1437,1139541013557887149),(1438,9445872510600199241901),(1439,32038231518424479794610180),(1440,74357571982444069276713110),(1441,4685981958108994822192),(1442,9445872508950931800237),(1443,16980549732),(1444,115457138711704186299146302),(1445,1837526928593756245),(1446,12544308441011288948765),(1447,75565759788165166951448727),(1448,32039854976021453651419166),(1449,292182262275129503884385632276),(1450,35666890770368059739914260),(1451,117658348609685),(1452,1080995318115123374),(1453,1720444883154165819),(1454,139104127590618),(1455,217711825641488),(1456,4722938503797955362836),(1458,4722888932865234698260),(1459,1107989973883478039),(1461,1441222258026045469),(1463,141304359002208),(1464,1139539913710731452),(1465,14362337399),(1466,126038892039111492982579236),(1467,4787228084364564846807963481251985),(1469,1932127259175682068),(1470,107598678099292685909925924),(1471,63477776521381144031128456706700746784),(1472,115457138711704186299146334),(1473,9445872513900345000045),(1474,576530576996524064),(1475,65305221599431851562506965088433504274),(1476,84025030373112842538901522),(1477,20670226491),(1478,102762974739760578751537172),(1479,1261060128371892244),(1480,9335178527112722612397),(1481,1441222253529751583),(1482,58160621122086417846642413886219993108),(1483,37480611550193828399513628),(1484,3791295483080154831550815563234998074369867796),(1485,462804624399432962835866693401405840130068),(1486,1441222256012804125),(1487,14610298719827390717986),(1488,1261056275517677576),(1489,477431043625213956),(1490,169330495422523),(1491,77380144799411771899715744),(1492,77380144799411771899748512),(1493,9445872513900143747292),(1494,9224227824150619857043),(1495,115460643597584540124495934),(1496,12544308436063486509075),(1497,71334740861516989100040349),(1498,218263997005828),(1499,10994759392781251469346),(1500,8276064952579355475497633100480532),(1501,123322977940653436698058772),(1502,77077913403056559029412000),(1503,1022575349041176426090307477539),(1504,9003074083389556687011),(1505,217706389577758),(1506,124825944703176459210506262),(1507,68613477031630573636182156),(1508,10330573038178879569937),(1509,9408938480160462266546),(1510,40546241092103912486792272546697281556),(1511,1441222253529661457),(1513,3726688208735562776580),(1514,9445881518900375281886),(1515,1022575349041176431039519277106),(1516,33854018603831622046941233),(1517,1783483732595449925),(1518,38690238323562511285649468),(1520,12544308438262644121620),(1521,1040450275608436883),(1522,3501383072076922298810711849723603158101622802),(1523,73752924564660321741152404),(1525,115457138711704186097770583),(1526,316950433490434824910536146980),(1527,115154907193743536816980016),(1528,3247009808024540020741),(1530,77078097811945552831226054),(1531,3209940653101562331140),(1532,1466500),(1533,3911101602428839280644),(1534,77380661308244186231382176),(1535,77380144799408472895103136),(1536,42540427933790804335931922703894331592),(1537,604183656060523895077528502472),(1538,72846340934460285912645768),(1539,583965419778733641545224476661479385595924),(1540,7221379650771543236786418746949652),(1541,1878047778757181500),(1542,1387164213922922501),(1543,9445881521099733590183),(1544,576507485708836896),(1545,316946806270231592608844873760),(1546,1535791248634691604),(1547,11806492721256891645983),(1548,1531289300422533193),(1549,9445872508951536042110),(1551,93394021102272623158116402),(1552,229253879136306),(1553,2810197),(1554,2393611563733162676467502080901140),(1555,9445872510601273368764),(1556,2596435660676447532393141599707156),(1557,38387674854272829655236628),(1558,348491517940618170127999490393093551030304),(1559,633901773896676357769161908389),(1560,633902075796053851399440351440),(1561,4648863265240054480912),(1562,76473561088140345507201172),(1563,1022571721747150195846537592854),(1564,4686026979260921790480),(1565,9003002018649968648388),(1566,1441221707330609184),(1567,103367511432038939215175750),(1568,22971287808256118655918084),(1569,97021019827457707723063328),(1570,519972560543231194711066258474409803497502),(1571,871548477452536443167740338208),(1572,238052052525092),(1573,11806492736650054336557),(1574,29319956398876568391630864),(1575,1878064820314734612),(1576,108203546837467422882717769),(1577,38387564236874176417480720),(1578,38085332673869283452133399),(1579,114852675792886373922201660),(1580,8375812720143709257879),(1581,4685950425765851422736),(1582,562204792506451565382842850950973510270980),(1583,762606125262379546705643307012),(1584,517250467943934562854454801128565548236816),(1585,218273728667684),(1586,522465937702756360),(1587,32040113316027771239383056),(1588,8032775076166156840081529150119996),(1589,114852675792886372445421597),(1590,309517049787042101860742971408),(1591,945824880326294207709193945119),(1592,11363716822491222917155),(1594,63306836308852665708635613541940985860),(1595,1724948482781331516),(1596,1441220606745346096),(1597,114852675792886373519163437),(1598,6247269378149413296156075102437380),(1599,1072091135083724615430424363012),(1601,9445818464106941120593),(1602,9445881521099398504607),(1603,9408965510005838848215),(1604,77380144857964064949215408),(1605,8892253984817319018653),(1606,1932099771184070729),(1607,76473782561672964064379037),(1609,633902377437140877206304964765),(1610,91882494816274831703842832),(1611,63140926257734657162267600567106945028),(1612,9408852906269715611846),(1613,8032705751522923705994622194294816),(1614,1044931881580167207),(1615,940927521867928831971775971348),(1616,940927521867928831971306209325),(1617,871548477969045275582340005917),(1618,945889557857517473087800000574),(1619,14020102025498220863548),(1620,9224371956933029175443),(1621,7748499505113581238418908828557374),(1622,76472970819351034809909448),(1623,940873120169152685510756892701),(1624,21270183535851542438757254739513311261),(1625,8707709976289488314501),(1626,9445881518899301408958),(1627,1261056279074570245),(1629,16576684127),(1630,28682973269609045925811978197376837690829333217296),(1631,562166743172481012388667231381406129405982),(1632,108203214796077944535818278),(1633,107598678099293235598630948),(1634,1148535565274398871),(1635,14020102026598940450861),(1636,1148550412170936464),(1637,12544673243026600665108),(1638,316950433490322225022972166173),(1639,314474553079809160784839671856),(1640,8560194582591138570249),(1641,940873120169152685511830634541),(1643,75566682328031935172329626),(1644,8707705471039989588113),(1645,108505815185863076356096048),(1646,1039908322795348160554021232672),(1647,64382863798220936614838405),(1648,1053963823135424669),(1650,75566165760667020611002522),(1651,68010305578557651431817352),(1652,628947897159989213746773057686),(1654,980563363789814067391758082108),(1655,66497819940297229112336524),(1656,871548476862227118710610722833),(1657,106390194929469984315351057),(1658,122060220711059),(1659,9003002016999425605779),(1660,1603343596663906349),(1661,3579060210200505368605),(1662,77380661420849022000357520),(1663,1062977070777933957),(1664,2892085),(1665,959355791609077892),(1666,117108861280405),(1667,9003074083391570256068),(1668,95118829961348),(1669,15504023750),(1670,15369551974),(1671,8376927354313624386563727231098902),(1672,13134550210374361751557),(1674,128657961754837),(1675,11400664367031531569212),(1676,77380587633871627247648941),(1677,75566534542408513138040986),(1678,139104127500461),(1679,1801487131961647122),(1680,3173047162755119988752),(1681,77380587633871627650687164),(1682,73753367385609378811625636),(1683,8707709976289488380037),(1684,9445872508951938695356),(1686,66499000599488434414002316),(1687,218256481034277),(1688,8892393618948306313412),(1689,596758434008528268658766020756),(1690,74357424408490929508909206),(1691,9445818464106941358256),(1692,77380587606839580968591486),(1693,76473561133178541206511773),(1694,940927521867928831970702229524),(1695,15385161086951720714260),(1696,141295700803680),(1697,14020102025499026227260),(1698,9445872513900344877244),(1699,576493740873777181),(1700,9002979499001893167261),(1701,130307497607341),(1703,68010268680586249578479773),(1704,1153060607123480733),(1705,138554573095021),(1706,1842025576995758110),(1707,520009612976472465155459667866028526452766),(1708,9408979025752724644060),(1709,229708871776731140),(1710,9445872506202488266909),(1711,2576143351784275417462649838469164),(1712,114856106900800930900246588),(1714,114852675792884723245228092),(1715,1724925391426584636),(1716,37783101318061310030888987),(1717,846786653983331405525146026057),(1718,11806492730052850221073),(1719,8560226109437932273733),(1720,162186488438800),(1721,76473782561670216291934381),(1722,12544240882069076066377),(1723,17181614141),(1727,139100905775162),(1728,66497856896817626956333100),(1729,106390194929471083827011616),(1730,121504357056540),(1731,77380661380311127124877513),(1732,1139539363686490316),(1733,1099002009908576277),(1734,76776124679023917602144444),(1735,9003002018649834406067),(1736,139103590645821),(1737,9408875429214647410772),(1738,1148557008301646037),(1739,9445872510601205874861),(1740,9445872510600534786221),(1741,8191345281056015605917),(1742,2596457949340068893308030885969956),(1743,74357461315493724436447433),(1745,9408965510005369086167),(1746,9445872513899673854140),(1747,7969952819273970983058),(1748,1148550412171428044),(1749,9408979020804788035797),(1751,4612221995167261106196),(1752,77379554490086765215948960),(1753,9445746392767196111008),(1754,604185469781335246593536483541),(1756,2080887),(1760,76473782318448895560229018),(1761,67707963312574717930692756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1445055,get4 s1445055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1445055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253438087030881 0x2c94643444187f2 0x249c3e9892b0c76 0x11060e186cf0882) (w 0x16cc2d785871255 0xa243cc88f10882 0x14345867b1b16 0x1e52220c42b080e)) (q (w 0xa1c68880a7033a 0x23c440988a50512 0x19ec2d387d311ee 0x24aa2c3c6870d16) (w 0x1b2c49385871b46 0x10ac43b84410d3a 0x6c0e0891d0b36 0x706497857d000a))) (q (q (w 0x1c4c220c7731255 0x16542ec863b0b0f 0x1b3c33d8547179a 0x2c922cdc6890d0a) (w 0x1f4c49585ad0c76 0x114c2da859b124e 0x6c36789230a9a 0x204443380b7000a)) (q (w 0x1a2c2c9879911e2 0x1d4c1d2897e8a9b 0xa442bb85950d5e 0x249c18e85af0a8e) (w 0x247422f8ac514f6 0x1a24367854d049a 0x204443381c3000a 0x1b5a148c68b0b26)))) (q (q (q (w 0x245c42485751996 0x315c2ec85ef0932 0x1dcc3888d430e2a 0x16bc2ca863b1256) (w 0x23c4148869f0d9a 0x164c408879910ce 0x24bc0e0891f016e 0x1a1434586cf0cf6)) (q (w 0x70c2be82950036 0x165a0e0cdb90436 0x1d5a10dc5b30c76 0x306a148c6f90ef6) (w 0xe963238399097a 0x104448e831d1a0d 0x15244f284911832 0x204443383a50c0a))) (q (q (w 0x247c17e80b70b26 0x12843638291142e 0x19ec37c877b1b2a 0xa54344868b0d9e) (w 0x6c498837309fa 0xd3a1d2c1c1000a 0x280c0d7831314fa 0x17642f78499122e)) (q (w 0x1dcc09a8d430e2a 0x1a1434586cf0cf6 0x1d744a08af0869f 0xd3c4958d410a9b) (w 0x2cac48c850f0b76 0x16563808398869f 0x1d8c26384bb0eae 0xfe46c980c111be))))) (q (q (q (q (w 0x13f4367840708ca 0xb8c4cf459b86e6 0x280c5b2831302de 0x1dcc09a8d4318ae) (w 0x16a6342868b0cf6 0x24ac6a085b90a99 0x30641d184990b52 0x23c41a7891d08be)) (q (w 0x1e6440a88671056 0x2dc2c988091022 0x2cac48c859b123e 0x143c344868b0cf6) (w 0x24c41b984fd052a 0x24bc0e080050036 0x36a4495434f874a 0x237c3b984c70976))) (q (q (w 0x11941fc8d930182 0x223a060c373080e 0x6bc48c870519b2 0x17bc24c89170b52) (w 0x350c38a89110bb2 0x19ec3b98711160e 0x202440a80b70d0a 0x164c3cc88f11056)) (q (w 0x24bc1a780c1123e 0x70400d8931074a 0x131e3458295000a 0x15ec60281d10cf1) (w 0x104438c831d0bb2 0x11a41f0852d0922 0x16e434486850cf6 0x166e65a839883a3)))) (q (q (q (w 0x256c2998af107b6 0x36bc248891102ea 0x74448e845f1832 0x24ac6a086390c7e) (w 0x1e6443388f1098e 0x247c05b85931022 0xe94497834f0182 0xa54287868b0d9e)) (q (w 0x6c498837309fa 0x267a060c1c1000a 0x57c07983290b7e 0x24442088399045e) (w 0x124426684bd0622 0x14d4296815d02ea 0x2b1448e846907c6 0x219c415829f053a))) (q (q (w 0x20443cc88150f36 0x164c48c80731012 0xbdc17e8af1016e 0x365450b891f05c2) (w 0x1a2c33d86f90ef6 0x13f414a86890d0a 0x1400d893106e6 0x74606089270382)) (q (w 0x2bc18e8aad1221 0x22941448563014a 0x1f4c47b88f11026 0x19ec4958d530b42) (w 0x249c00286870d16 0x16f4644434f925e 0x3541a7877d04c6 0x11941fc8d93088a)))))) (q (q (q (q (q (w 0x13f414a86cf080e 0x1400d893106e6 0x74406081c11252 0x35042de854c874b) (w 0x2b143e9891d1256 0x20443cc886711e2 0x1a2c1d2891f0b26 0x13f414a850f0d12)) (q (w 0x1400d893106e6 0x24bc06089270382 0x12ec29643a583a2 0x16f41f080710422) (w 0xd3c06a877d0c7e 0x11941fc8d93088a 0x13f414a86cf080e 0x1400d893106e6))) (q (q (w 0x74406081c11252 0x99c48b4211874a 0x1c642ec85f50cf2 0x16f41f0852d0922) (w 0x24744958d4108d2 0x219c4788ac50fa6 0x247c2c988110f32 0x249c0e8892f0422)) (q (w 0x1a14345867b0182 0x13f414a850f0d12 0x6c0e0893106e6 0x18541124005800a) (w 0x30626681368037 0x1c4a0e0c8151465 0x238c52841d197de 0x7160e285988423)))) (q (q (q (w 0x181c1cc84bb1495 0xa5636585790c36 0x1caa1a7c1a1124d 0x6bc4f843a585a2) (w 0x140c3ab44118d8e 0x1c145d644bb8e06 0x1c0c2818760898f 0x16a63808b088a9b)) (q (w 0x1d822d6c3e515fd 0x28a303c64505fa 0x6743c4461f8202 0x19ee5b989308cb7) (w 0x28a0e2c54f0389 0x9ec20080d303fa 0x1a1636f873083fb 0x1b840e382f3052d))) (q (q (w 0x1a5c43141c79446 0x1a1e05d86e7160e 0x2642345c6bf1b39 0x1a7e37384a90d7e) (w 0x1b5e58a894f1b01 0x2a2a3b5c9b11485 0x16ac3058343005a 0x1f4e0b285148f8f)) (q (w 0x1fb639886130f01 0x1cb23fac05b0019 0xed43e347ed8fda 0x2e605c8286876b) (w 0x2e423e3c2eb182d 0x5ac678482385a2 0x1b2416a899882d7 0x128c05d8af89077))))) (q (q (q (q (w 0x5b41648cb08177 0xa5c0c882aa907f 0x217630c8bc08323 0x21de30585b70ae5) (w 0x1e02440c2570635 0x24f41cc872d191e 0xaac082869b03e6 0xb4c37f8dc10322)) (q (w 0x1cb430587808323 0x14520f9c6c70e62 0x252458e489d860a 0x2712453c6c5127e) (w 0x22de48c8b5b12fa 0x290a1d2c6ff0749 0x12bc34348d9983e 0x23b636089268d0f))) (q (q (w 0x1632489c40713e9 0x1dac4e242318462 0x255603f85189237 0x25ce37f86c90d6d) (w 0x25f66c18939133d 0x10124bfc9b10509 0x50c21b4405891a 0x26661f28388891b)) (q (w 0xa1a4d8cd3f11f9 0x20a44c2893f1462 0x300a4ddc315104e 0x9bc46c49cb87f6) (w 0x26662de899891b3 0xb441d286091b49 0x18a446b49f1922e 0x27e6623891c91af)))) (q (q (q (w 0x2172511c6c11501 0x1bb446c485d8d8e 0x187e200861e945b 0x292e2008ce90145) (w 0x32476c8ed123d 0x1f44aa4a4f83de 0x187e13f861e80fb 0x109a013c0270689)) (q (w 0x2dc435686fd14a2 0x1eda4aac6c903e6 0x5946aa496592ca 0x2596164896482cb) (w 0x201412e4a818d7a 0x201603f8069188a 0x2b3254ec05b14d5 0x29ac1cc4aa987e2))) (q (q (w 0x131426c805b0366 0x2b0e37f82d31722 0x9fc0808d1b0731 0x2b5e16a8b449593) (w 0x314a56ccb7f0631 0x2ba63a287430de2 0x2bae6298c390e81 0x2592579c6bf125d)) (q (w 0x25960b6876f0952 0x5b60b682c90629 0x9f62a7827d12e5 0x3415581d3115d) (w 0x1ad435683fb07fa 0x31820a9c153059e 0x19fc2b6454f8d76 0x1afc40645678ace))))))) (q (q (q (q (q (q (w 0x23e047800c8adb 0x2ec233fc1ad03ad 0x264c18b480d8d8a 0x303218bc25912f2) (w 0x59456c48af817a 0x127c3a28b4b0fde 0xc6403e825c8fdf 0x1fbc40381650c52)) (q (w 0x2aa20b2c7451696 0x8d440247ef815a 0x1f4a402c3190a36 0x27dc45747d389d2) (w 0x59205ec0bd0656 0x19e249806709d2 0x59642780130f29 0x1e22403ca350565))) (q (q (w 0x2ac05c48af8332 0x30d2055c7b30f26 0x10c24c9c6c907f6 0x58405544318a92) (w 0x27de5948a3282c3 0x1b140568c151019 0x25b42fa8d16901b 0x2be63eb80f89553)) (q (w 0x1bc4271889d0e85 0x2b24006489d8ede 0x364456184d9098a 0x246400486ff056a) (w 0x221a561c70d056e 0x156c3d188d50dde 0x2c166ba8a7b0072 0x8d43e48b890e89)))) (q (q (q (w 0x127c3778c391696 0x33c11a8a409613 0x28365848a0d0e82 0x27bc494863112e1) (w 0x1454063807b09be 0x2a1407587d30a36 0x20444c28a6f1136 0x248c195891d1012)) (q (w 0x116c55083eb0d1e 0x5c43a68be10816 0x27be22e876f016e 0x1f145af88050e81) (w 0x9cc03d84e5019e 0x1f4c28d85150d22 0x22741458a8501d6 0x20c4409879d112e))) (q (q (w 0x217c4348733130a 0x2dc0b889f513de 0x249448f845d0ede 0xafc48b8ac3124e) (w 0x172a03dc2c11222 0x18bc07581d914de 0x9944948039155e 0x2474447823f00e6)) (q (w 0x21242df893d0fda 0x248c19485610f46 0x1e343c4868f0d26 0x1d345f0840b08b6) (w 0x117405b8aed0152 0x5c45c289190dfe 0x6740cb89250ede 0x1a84477423f8346))))) (q (q (q (q (w 0x24f430e87ed0732 0x1541328a6b0f76 0x137c44783298dfe 0x8fc39988970a2a) (w 0x2b0c493807b032e 0xb0415f8911122e 0x1bfc22e89f5056a 0x1dbc0b88b851232)) (q (w 0x1fba03dc91f124a 0x1f14067823f84e6 0x2a1428a8c9b09ca 0x22543e389cd0636) (w 0x1ec45388290f9a 0x11743b780b702e2 0xe203dc925123e 0x35d422dc7890f46))) (q (q (w 0x172e34b827104e6 0x1bbc11a8067133d 0x127c22e87430e8a 0x226c40489850926) (w 0x1e6441583191022 0x23a033c1710ede 0x13a41948a0d035a 0x20ac18c806709be)) (q (w 0x5c44048799130a 0x1c3400482d30ede 0x245c37f888f00e6 0x249454284a31222) (w 0x23e1958a7a80cf 0x19c14586970b96 0x117405b89f501d6 0x124416981f3124e)))) (q (q (q (w 0x246437f888f00e6 0x245c3b78171170a 0x1ec2518911057e 0x356a033c925123e) (w 0x29ec27482350656 0x1a4434b8a310e82 0x24fc415828b0632 0x1f2c3e687cf130a)) (q (w 0x117405b89f500ce 0x124416981f3124e 0x246437f888f00e6 0x245c3b78171170a) (w 0x1ec2518911057e 0x7a033c925123e 0xe6430e8d8d04c2 0x3704155800d020a))) (q (q (w 0x1c340048bad1626 0xb4c3f686a31442 0x2832004c6ff111e 0x2a141398a3109d2) (w 0x204c3ce83190516 0x217c43489851062 0x1cc05b89f500ce 0x2417086ff111e)) (q (w 0x128c48882bf122e 0x2e1448c807b0922 0x247c492876f02e2 0x2dfc5828892803f) (w 0x19e0d1845d1956 0x25c401c80c90c05 0x19c481889b188e 0x6743b78319187a)))))) (q (q (q (q (q (w 0x2dc0758a850346 0x2c12033c17108ba 0x19c41389851956 0x1dbc05b817101d6) (w 0x2b62033c1a308ba 0x261441580c9912e 0xa2e3b787cb0f9e 0x1ccc4c288310191)) (q (w 0xa2c033885f10d2 0x28d428586131256 0x99419487bb09be 0xb8400f81970502) (w 0x288444780730012 0x124c24f845d13ea 0x1fb435181f3124e 0x244416982bf122e))) (q (q (w 0x1bfc03d84910946 0x1dbc0b88b851232 0x82200fc91f124a 0x7642f1800f1882) (w 0x6441558917001a 0x2eb44cf82770012 0x31c03c82e105d2 0x2a1407587c7139a)) (q (w 0x1e6453787fd1056 0xa3c17d8811101e 0x7cc493845d016e 0x246437f891105a6) (w 0x24943b78171170a 0x209c4c28a3080cf 0xca418a8c2b09be 0x5c4004888f05c2)))) (q (q (q (w 0xb4c37f89250ede 0x19c0cb81a1122e 0xb4c0f98927003e 0x128c24f84931222) (w 0x246437f807b0922 0x5c405b876f170a 0x264fa8925123e 0x7e37081c31301)) (q (w 0x244928683125d 0x18743984009923e 0x1444609406789b2 0x314c5758ae904aa) (w 0x200412e407b8ede 0x212431387e48193 0x8262628d2c8323 0x97630481f10445))) (q (q (w 0xa062c98d2f14c1 0x1cc43c685d90321 0x1a4434a827104e6 0x124424d84ad002e) (w 0x229c089859314c2 0x64605b87dd127e 0xb9c3cc882b1269 0x16aa145c76d1716)) (q (w 0x32da194cbab076a 0x315c63643b5889a 0x5bc47887b70e22 0x1db453082fb0f32) (w 0x124e16186e7016e 0x34fc14484991745 0xc0674511927e 0x223c13487ba8b57))))) (q (q (q (q (w 0x1eee2578a808c07 0x18bc2fd81a30a21 0x1d0450884990956 0x20a44c2895d1a7e) (w 0xb0c3738769104e 0x257463d85108f8f 0x236c0538c2a8fa7 0x1f960ce81a3034a)) (q (w 0x28223f7cc7b16a1 0x185c39848018dfe 0x7f637181fc8c2f 0x1a14402c4c51b35) (w 0x365c49e46858dfe 0x19f45514893967a 0x27be11a80c8913b 0xb1418d89630229))) (q (q (w 0x28260088c4092c7 0x54629831f0071 0x22765cc889c863f 0x185a506c9b309dd) (w 0x16e4493461789b2 0x10040698444946b 0x290617389188803 0x5c405884a312c5)) (q (w 0x1cd4203800892c7 0x1ab42018ac894d7 0x370c67780a300ba 0x5bc3d944038202) (w 0x28cc0fd87129503 0x205e373881712ba 0x2a8631485a1199d 0x27b2551c4990e29)))) (q (q (q (w 0x35aa561c60b14da 0x25d256cc3ed08a2 0x334a164c6bd0592 0x2a244934975858e) (w 0x1af438988f1114a 0x182c536857095d3 0x2bae363877f0b72 0xd0c1ca83db1861)) (q (w 0x182c5758a6d15c2 0x1694493892b0efe 0x24a41ac859f0b46 0x2b0e3bf8ac295c3) (w 0x12f41cc86df184d 0x1ca2582c17f099a 0x1b7c1cc8b09899a 0x1da43b6892c963b))) (q (q (w 0x2c9603b80c8925b 0x28e06880fb0145 0x19dc33c86010c95 0x3ee6b881b681a3) (w 0xb22594c4cf0261 0x59c3dd495f92be 0x257462b85108f77 0x1f4407245118d7a)) (q (w 0x302c19285108fa3 0x117c56584ab016e 0x2b2438383989657 0x2cc625f84cf1593) (w 0x287459ac01911b5 0x23c440987330b26 0x1af424c871511ee 0xf4c3304a1d816e)))))))) (q (q (q (q (q (q (q (w 0x23cc2d2887b1673 0x316c2ee8c570eca 0x2d7c3cb8857143a 0xba424986290dce) (w 0x3823b2c2eb0d7a 0x12643c884531a3e 0x315c00082430026 0x25742888d3f0f9e)) (q (w 0x5bc18d88291056 0xba424980b70eca 0x2e023b2c2eb0d7a 0x114c47e83c9141a) (w 0x17b45658d3f1316 0x1b9c3b2838d0956 0xbac17480b70c52 0xf264b48284871b))) (q (q (w 0x1af424c8a1d1635 0x9c42c94765816e 0x1504428881303ca 0x198c44388eb11ee) (w 0x1ecc4d682590d7a 0x2e020f2ca0304b6 0x2b2c4c2845309de 0x79450884ab11d6)) (q (w 0x1e5c44887651406 0xbac1c6825b16be 0x1b9c35e82e705d2 0x58c0f2438d8c52) (w 0x796388849904aa 0x1c460808b310255 0x2f0a42bc1750259 0x68c0d2498b82c6)))) (q (q (q (w 0x331c653827104e6 0x23c42c98a611476 0x1af443487331026 0x163250ec2c30ed2) (w 0x5bc5854abb9576 0x18c43a083150c5e 0x21ac4c2883115b2 0x2002585c8eb11ee)) (q (w 0x18743974b1b89a2 0x18a42f44b31899a 0x1fae3f581b68bd3 0x2cbc3a0818301f5) (w 0x96c12a8959130a 0x28ec5528aa111d6 0x3ee31485e70dce 0x5820c1c4511445))) (q (q (w 0xc4c18a825b04aa 0x35b20b0c8311026 0x114646d8c5f1316 0xc52511c1631501) (w 0x257469f831303ca 0x2d2448288fd1062 0x2dc16186e70c52 0x2d2447c8ba483cb)) (q (w 0x79616186e703ca 0x1da44ee81a11631 0x288c18a49dd8586 0x1e644c2882b0c62) (w 0x221c42482811012 0x1b9c3b486bd18f6 0x12fc4774a818586 0x1d0418e8d669543))))) (q (q (q (q (w 0x2c663b68934954b 0x1d040b1816f18a5 0x1a3c44e4b2f862a 0x1bbe37786f1113b) (w 0xb1c12c8a6712e9 0x1d0432983128de3 0x23ac47b89851062 0xe6402d8b288ca7)) (q (w 0x7b40f8800d02ea 0x7bc46082ab175a 0x5bc12d831880b7 0x2e3c5c6899e8633) (w 0x204c5e78c5e94cf 0x23dc0cf81991062 0x1af412c89750926 0x124e17582e90586))) (q (q (w 0x29a2228c27108a1 0x640418a69937e 0x164c53084510346 0x23c441888130e66) (w 0x8aa041c0b711ee 0x2c4c19e8649145e 0x151c4c081af059e 0x17646a989110b5e)) (q (w 0x245c0418a110592 0x24a40e186e10926 0x29ac2878919071a 0x1b9c35e8735125a) (w 0xba417382e10586 0x188c00f422b85d6 0x18b4041401f9252 0x2c043a083150276)))) (q (q (q (w 0x23ac47b89851062 0x79416186e70d7a 0x25245958a688277 0xc74311874111fa) (w 0x179c6a985751302 0x1b8409d8a110bb2 0x245c16186e70386 0x24a405b86bd0de2)) (q (w 0x24ac496822b03ca 0x59c05880e48277 0x8ae1d18c3883cb 0x8aa19ec13b125d) (w 0x5c46d422b8d1e 0x1f8c05c82890226 0x2cd4144438d9026 0x35403840b98172))) (q (q (w 0x2b4139828888a3 0x242c5c88906815b 0x15d636386168927 0x7a30bc6e11251) (w 0x1a444c489271692 0x24fc14282890342 0x9644138829130a 0x104200fc76d126a)) (q (w 0xee401345478a8e 0x71637081c4804f 0xfa1dcc6d90b51 0x1b6c25d403f8dba) (w 0x153636d854c8977 0x10c2250c77b0941 0x1b8c20044318d8e 0x16a62628d3a8803)))))) (q (q (q (q (q (w 0x2842324c769198d 0x1b74499490b8d7e 0x24ce3be8d86925b 0x105a303c6dd0c0d) (w 0x1b2c20a44178d42 0x260637f8dc0882b 0x2b22021c6f90085 0x1b1c43b4989859e)) (q (w 0x2666020899890ef 0x2b62508c2771441 0xb4412e4a218daa 0x826169820884bb) (w 0x28a033c2d500cd 0x1b1405640a384f6 0x1d36362874c815b 0x36d20b9c77702e5))) (q (q (w 0x1d9c6574a698d96 0x2ee36280ba9593 0x20320b6c77502d9 0x1da44ba480d84e6) (w 0x224e16a889292eb 0x2c1246bc76d11ad 0xb3c3884ad98efe 0x1b5636a8d0e8e23)) (q (w 0x277a582c2c11a8d 0x1da412249df8dc2 0x23ee35d88fa848b 0x33f2126c6e10499) (w 0x1b844a64b298dba 0x20fe3ba883e929b 0x2822343c2cd0d0d 0xb2c5544a0980ea)))) (q (q (q (w 0x2f636080bc9553 0x2772360c7690f75 0x1aec65047bb8d76 0x2cf63648c0093bb) (w 0x28b20e3c277038d 0x1446c4a2d8d7e 0xb36166869e91b3 0xc5a342c2d30d09)) (q (w 0xb3c02d43178eee 0x1a7e37386ee80b7 0x2aa377c6c3139d 0x19f444e40ab8d86) (w 0x5863618160913b 0x1fba3e9c6c50fa5 0x1b1c2d447ef858e 0x21760d5885c8b53))) (q (q (w 0x253205dc44f0175 0xb2c4ee444f8d96 0x273e0028a2c929b 0x1a7a166c7670599) (w 0x1dd456d469f8cfa 0x153e3b3854e93bb 0x1f4a0b0c2c102c1 0x94c3f742cb8596)) (q (w 0xb4c16889068ecf 0x151e2d785468fa7 0x187a3dfc3ef0f7d 0x1419e461f81a6) (w 0x2dc41cc47ef8c9a 0x1344516c8c10aea 0x2842024adb8dfe 0x101627b88048143))))) (q (q (q (q (w 0x154a5a2c46906a9 0x13c5024b518326 0x26fc1d180b9002a 0xc7a05cc0b107da) (w 0x1cfc11f880d0936 0x39405c8b951a42 0x143c3b6822b01d6 0x1eac3d2825914d6)) (q (w 0xbac3cb88910f66 0x59c1c6890510d2 0x2d7c05889130582 0x3045c840b984b6) (w 0x9344948a93124e 0x114c48e834d1246 0x1bfc58a827708be 0x1f3405c40c185a2))) (q (q (w 0x20e453580c10322 0xe3445982ab03b2 0x245c16882ad01da 0x1bfc13b82e104b2) (w 0x244c16081670fde 0x30612d8b5f0162 0x126c61c8c531aad 0x2e408a8453095a)) (q (w 0x2ac4088a6f0f36 0x241406086c7124e 0xb4415680ed071a 0x2d7c3cb89171122) (w 0x9dc18d825b04b2 0x29ac28789130582 0x2c43f786ff0eda 0xbac1708167187a)))) (q (q (q (w 0x59c3b68315000a 0x126c07c40b98582 0x2d7c0238113022e 0x2c40b382810fae) (w 0x30617582c1015a 0x249c31385db1099 0x126c3ca8b91109e 0x45400b8491095a)) (q (w 0xab40ec80ed0226 0x30448b82d10556 0x1fbc37f829905c2 0x29843ee883102ce) (w 0x1a54348826d015a 0x20a449f828904e2 0x2c416086c50172 0x114c2758bb88323))) (q (q (w 0x24743ca824d1246 0x151c4938ac50346 0x1d0448b89290c4e 0x64400f8a311692) (w 0x2b4348869704e2 0x24fc4a48a610512 0x2e44138829130a 0x1436280090582)) (q (w 0x1fbc3b68735080e 0x24c69040b98162 0x2cec6594191827a 0x16c58a822b801a) (w 0x94412c891703de 0x9dc46086ff175a 0x994115431f85a6 0x223c0f7805b162a))))))) (q (q (q (q (q (q (w 0x9dc46086ff175a 0x1fec147422b85a6 0x245c15f81a10bd6 0x764493831f0456) (w 0xb4c13b82ab15b6 0x29ac4898911016e 0xb8405c87ef0dfe 0xa455747a5800a)) (q (w 0x4c408082a5018a 0x5dc02a8265025a 0xb4c37f888f0456 0xafc00f402989a2) (w 0x244405b8029122e 0x1fbc2038a6b1226 0xa600287a50172 0x2e637081c3052d))) (q (q (w 0x1f52062c0291481 0x1d0c23e8a230c4e 0x28cc14f82ed0e82 0x59c0b18815130a) (w 0xadc145826f1012 0x24645c58b850de6 0x1406280290eda 0x31625f83988053)) (q (w 0x21b42c18737187d 0xe9c5f241019156 0x1da436880fa8457 0xd94332428b8d76) (w 0x1b7c5128942854b 0x1b864c984c90efe 0x1e6439bc8f11215 0x1f5638382b28f4b)))) (q (q (q (w 0x107a3f7c0270251 0x1ab4383870914a2 0x1fee37988d88e13 0x245c48886131ab9) (w 0xadc15f82c11232 0xb44397480d8efe 0x22ae6c4872e909b 0x1dfc2eb82d11662)) (q (w 0x281639e85829227 0x312c46d88591051 0x67c63d81ff1092 0xd5242cc2c3000a) (w 0x1aa437742498492 0x18a42d285828d53 0x250c1fd86de9483 0x2a4e264877f167a))) (q (q (w 0x208a557c77f1755 0x272c1cc48238dfe 0x272e364861d0c12 0x349259dc6ff1ae5) (w 0x17d45554b638a92 0x11e44254aab8d76 0x1a5c345856d0bc2 0x318c46d8c1e88f3)) (q (w 0x18545d9456d800a 0x17cc23c4b6987b6 0x11dc1f9843288f3 0x2dce2728ad496db) (w 0x1c2a41fc4e5107d 0x341a28bf903de 0x266c61d802b017e 0x20fa385c3f90996))))) (q (q (q (q (w 0xac681483f8dce 0x2dfe265899b16f3 0x25fc18a4b8183de 0x2e024bfc167015e) (w 0x17b4425415382a6 0xb0c0028b729703 0x15b423c88fa96e7 0x3245af8b0518c6)) (q (w 0x1afc3738035006e 0x2aac14582e905d6 0x1da42d182c30a76 0x242c114868a8517) (w 0xb0c3b485e70b4e 0xf3c4ea42298d7e 0x236c340447984b6 0x2e261748bf716be))) (q (q (w 0x21ac4ac8a050865 0x3ac55a87cb0d2e 0x13b462f4a05800a 0x204c3a087430c5a) (w 0x242c47588f7130a 0x1da400285e708f2 0x13b635f86e70586 0x329c63582730349)) (q (w 0x24fc4ae82891216 0x2bc18a88290c5b 0x1afc161876902ce 0x2e3e0ce81a30342) (w 0x1e3401b80a71569 0x1afc1618c5b11b6 0xdc5024b959092 0x14ec1a585a31712)))) (q (q (q (w 0x2e6622c86bf0586 0x3225d2c6150cf1 0x1da43164bab80fa 0x68c0d086bf0586) (w 0xdc064462d833a 0x1f3418d80e11763 0x318a5d9c62d1052 0x95c47b87931026)) (q (w 0xba462f4bb98c92 0x2f0635f82c305d6 0x24625e1c0a71a41 0x54e17082e702a6) (w 0x108a5e6c3df0781 0x116436a4b7996f2 0x29344718a688dab 0x29c1154bd187f2))) (q (q (w 0x242c4ed814108fa 0x257414f8b0112ce 0x20a440a8985127e 0x143738769104e) (w 0x50613782e70586 0x8ae0b380af16c1 0x31ec63585f9133d 0x2d7c1c688f71216)) (q (w 0xbac35f82c30ed2 0x25040384bdf85d2 0x32dc198836e97cb 0x227c44b879d1082) (w 0x20dc01b83cd0a32 0x2eaa198c849133e 0x257444d8c7918f6 0x241447e89031062)))))) (q (q (q (q (q (w 0x1afc11581409757 0x18342b841418ed2 0x2bc3e88ac897d3 0x2eac5f547d18d7e) (w 0xd2c22a83310c5e 0x13944c88495094a 0x1da435f86e702e2 0x1c245e843318586)) (q (w 0x29ec5ee8a1c8e13 0xb0c3b4832307da 0x318c4c54bab88b2 0x20c4409831b17a3) (w 0x19240d088f71772 0xba417582c30ed2 0xa2c0ce8b9897d7 0x59c0578a05006a))) (q (q (w 0x2eac22c82c30d76 0x2e661a585a30a76 0x2fe00680bf19dd 0xe64645805d035a) (w 0x132c58981ef1182 0x24ac5cc8911059e 0x143c35d876901f6 0x247c161800504ee)) (q (w 0x2fac48b82e11756 0x24fc31682849733 0x59c05780e50f9a 0x17442b4bef8586) (w 0x2304154839903da 0x244416784cb1626 0x2e4063815117de 0x2fac48b8b991252)))) (q (q (q (w 0x247c22c827705c2 0x2aaa154c9231756 0x2e3c4bf48578342 0x2122555c2c30ed2) (w 0x228c631811b0be6 0x20a4275862f127e 0x1da418a89bb0c6e 0x17ce16186bb0dce)) (q (w 0x322c09681ad1151 0x18de0f782cf00ba 0x9dc58988c10731 0x22a40964b8f859e) (w 0x1c41f38055119e 0x18dc5c782f505e6 0x18de0f782cf04ce 0x65c454cc8b171d))) (q (q (w 0x5740ba85f305e6 0x215c48b82cf0c6e 0x14ec2d180fb1256 0xb0c00286bb0ed2) (w 0xaa455589110996 0x17ce4918bab123e 0x94c5dc898518dd 0x19240d0824511d6)) (q (w 0x5d25ccc0050ed2 0x16cc31b85970c7a 0x6742764bf38386 0x2fcc49582290346) (w 0x17cc4948b99122e 0xaa455589110996 0x248c1a98bab123e 0x2f22154c92f123a))))) (q (q (q (q (w 0x1f3431b8c5b02ba 0x124425589110bc2 0x1a1c5748c0b17ba 0x117c1918acb016e) (w 0x24ac5f589170dce 0x1da449386bb01f6 0x2afa276c2c3000a 0x59c16186bb0516)) (q (w 0x59c0578bb3015e 0x3ec5f582e905d6 0xb0c00287690d76 0x7bc6d38b8e8517) (w 0x31c069828b1222 0x247c1068465088e 0x24742be835509da 0xaa4371842b0a1e))) (q (q (w 0x249c5f5891705c2 0x345400e428b925e 0x24ac12885d70b66 0x763b48229160a) (w 0x3243cc85e70e6d 0xc6c07080371782 0x67431688290f9a 0x113422f891f003a)) (q (w 0x1da40b380af17de 0x245c17482eb0586 0x74a00ec00f17d6 0x322c19e891f08ca) (w 0x7448882cf171e 0x31c069800d035a 0x24a40e180b9037a 0xb845f589170516)))) (q (q (q (w 0x1413b892f123a 0xc5200ec9270552 0x1244414863702ba 0x117c1918acb1816) (w 0x1f840ba428b8586 0x132c5bf86370d3a 0xa2c48f820d08ca 0x24ac48b82cf03de)) (q (w 0x14ec2d180fb10ae 0xb0c00286bb0ed2 0x3ee55589110856 0x4ec14587bb122d) (w 0x24440028769016e 0xc52145c92f1556 0x94c5dc883102c6 0x19240d0824511ee))) (q (q (w 0x4c2122c2c30ed2 0x28bc3f081751a0a 0xb3c0f7870b0d3a 0x11942658245122e) (w 0x3ec494828b123e 0x1b8c00e8aab1222 0x24bc48e87350552 0x27dc3a0401d924e)) (q (w 0x3ee0648235045e 0x68c0ce8c7f11ed 0x179c11482551216 0xc4c0b780fb0d76) (w 0x9bc12289c51726 0x1b9c3b480050282 0x8a648c82bb05ce 0x24744978927003a))))))))) (q (q (q (q (q (q (q (q (w 0x1740e980be803b 0x2fe5c781ef09aa 0x244448f8beb122e 0x19ec238883f14d6) (w 0x249c35d87351246 0x744928461125e 0xd520e9c2e1123a 0x137c063844b0172)) (q (w 0xa2e37182cd0fa2 0x5f404381ad19bd 0x4bc098800d01fa 0x17426a8d050c3e) (w 0x24440f782cf171e 0x2fac1fc89170516 0x74c00280090586 0x249c497873505c2))) (q (q (w 0x74492846102e2 0x28ea043c277123a 0x27746768ca70fca 0x2b5441484e312ba) (w 0x141618245062a 0x1aec3738769010e 0x24940b8892f124e 0x1b9c4b0401d803a)) (q (w 0x247400e8228810f 0x218a00ec92f124e 0x1c220e9c49907de 0xfe43658c3b0492) (w 0x1c1c471422988ca 0xfe41148d150493 0x17e42f2884e8453 0x4c438887f48553)))) (q (q (q (w 0x212a15dc1ef059e 0x28ec3db8c7b074e 0x236c2a08c1e859b 0xdc5af899f0502) (w 0xcf617482eb006a 0x2dc60583250595 0xa044b48c7a89db 0x5bc4c585d7933e)) (q (w 0xcf427687cd01d6 0x1af417482eb0dce 0x2b2c2558499016e 0xb3c454433d8ed2) (w 0xcf42f0c917035e 0xfb409d8ccd1222 0xb8449786e70ed2 0xcf622c82e71232))) (q (q (w 0x150c07c83f30ad9 0x2f7c3ec80030332 0xdc5af82af1712 0xbac17386e7006a) (w 0x2bc0b386bf05d2 0x20ac4408b888be7 0x31943e78271033e 0x2bc2f980eb156a)) (q (w 0x1afc22c876902ce 0xfcc47882cc8be7 0x150c143856d0f32 0x1afc37387690332) (w 0xfd45e2456d91b6 0x2fdc5e0878d1012 0xd401b8b5f0ada 0x17cc1a5845905d2))))) (q (q (q (q (w 0x2d7c2b68bf68c93 0x1e7418d80e904ae 0x15b617487691062 0x23dc3db8b6d0599) (w 0x32dc2b642cd90e6 0x15b63ce85f308b2 0x1c1e0cf81991781 0x15b40b7898b18c6)) (q (w 0x17cc32482cd1026 0xd2c22c82e90ed2 0x32418d456d8d7e 0x1e644ac882b1482) (w 0x9c42a182891012 0xbac01a80371712 0x2bc0b3834b05d2 0x17643538aba8be7))) (q (q (w 0x242c2cf873d018e 0x257450284330872 0x1a5434b886b12b2 0x3ac55a87cb0f9a) (w 0x1da40b380af0be6 0x1afc1a5845905c2 0x16c153812e8be7 0x341430d805d151a)) (q (w 0x132c16781ef171e 0x245c0d785f31222 0x247c19889250ada 0xb842aa892f067a) (w 0x246413b82e905d6 0x116439a867b05ce 0x342c494891d1246 0x1a1a153c01d06a6)))) (q (q (q (w 0x175c5af43318ed2 0x1af417482eb0ed2 0xcf401b8ba0867b 0x126405b84ed0f9a) (w 0x117c3b48acb0956 0x24ac19889110bc2 0x2464161802908be 0xaa2198c2e105ce)) (q (w 0x1da448587b7092a 0x31f4631433d8d7e 0x1e5c19e88f71026 0xbac01a803716be) (w 0x2f0a2b6c6bf05d2 0x31e407580e904ae 0x175e0b888310f3a 0x90c55c85ab1729))) (q (q (w 0xe9c24a87c90ece 0x242c3db8c7b067a 0x1da42b685d711ee 0x11840b882e905d6) (w 0x34145f3433d8d7e 0xcf448b81ef171e 0x5c4230828b1222 0x8343658229124a)) (q (w 0x10ac3718331123e 0x246413b82c3054e 0x24bc48e82e105ce 0x2a94586428b803a) (w 0x245c2fd81af0b82 0x12ac585890b1502 0x4ec2dc8acb0932 0x24bc37387690052)))))) (q (q (q (q (q (w 0x2162153c4590aaa 0x12c4072842d0d2a 0x2c04144890b18d6 0x24fc4ae8d3f0f9e) (w 0x209c414882b130a 0x59c057897f062a 0xcc635f86e70ed2 0x94c3c9887d18c5)) (q (w 0xc54189816302de 0xcc416688311026 0xb365b986bf0ed2 0x242c63584b11abd) (w 0x257469f87411692 0xc544138829130a 0x1b9c3b48167015e 0x18bc0a243318d7e))) (q (q (w 0x2d2448587b709d6 0x26144ae8b010e82 0x1b9c3b488271052 0x18c406441458d7e) (w 0x8c4064433d9692 0x212c33185c30b82 0x242c3db83a716da 0x24044ae887110f2)) (q (w 0x5bc19e88fd1206 0x51418a831302c6 0x1afc5b982cd0662 0x24bc3738769054e) (w 0x1cd433d828b0aaa 0x342c494834b08b2 0x248c48e801d06a6 0x5bc1298a0c828b)))) (q (q (q (w 0xc541898b0102c6 0x12ac276882911fa 0x117c0438acb0932 0x8a2043c0050ed2) (w 0x259448c892504ee 0x1b8c14587690456 0x1afc00e82c3028a 0x2945634231925e)) (q (w 0x236c4778c2b14a2 0x32dc1d384911092 0x1f3c48587b718f6 0x20ac26f84e312ba) (w 0x5c44e68ad51052 0x1b8c1248229124a 0x2fe4365820d000a 0x16e411889110e36))) (q (q (w 0x1da435f86f11256 0x5142158087123e 0x247449782c30516 0x11d453442a7803a) (w 0x2c040d484ef16c6 0xabc47e8b7f1116 0x94c40b84650996 0xc54189892502de)) (q (w 0x5041378b93139a 0x16e4002842b0586 0x1da435f86f11256 0x118449242cd8d96) (w 0xb3448c8229054e 0x8c4488871b17f2 0x16e4043891f041a 0x1da448e86f11256))))) (q (q (q (q (w 0x514371842b0516 0x24bc35f801d0586 0x58c0b789ee810f 0x23f418a83130e82) (w 0x2c3418e8c0b1052 0x1da4014813b0b72 0x4ee0d780050dce 0xd044ae8d61158d)) (q (w 0x187c4e6800d1052 0x7bc1148d05124a 0x514371876904ee 0x8c448886cb0d7e) (w 0x21c48b813b123e 0x24bc00e82c30516 0x70440442a7923a 0x2940ca828903b2))) (q (q (w 0x266c0dd82790a96 0x2734492846516fe 0xa9c48c814104de 0x83436582311222) (w 0x245c0d7813b123e 0x51421586bf010e 0x74161891d0516 0xd2c494401d925e)) (q (w 0xaa427789a0810f 0x94c15787971116 0xc54189816302de 0x1b9c4b086bd0ed2) (w 0x173c0fa82968277 0x260439882ab02a2 0x9dc37f84d705a6 0x70654b8284828b)))) (q (q (q (w 0x2f4c1b583650ad1 0x360c65185190196 0x29bc44d895101ca 0xa1401a8811101e) (w 0x139436180af0382 0x9640d08b048463 0xa9e63b8b5a8517 0xb364c28baf11c9)) (q (w 0x209c43589851949 0x31443148cda8663 0x2cc412e88aa86cb 0x245c133861305a2) (w 0x204c53081970342 0x2b143bf880d10d2 0x7401483ed1256 0x1db414543a7923a))) (q (q (w 0x14e450a856a89db 0x46c1fd861712e6 0x1dfc4a185d90dbe 0x254413b84ed1256) (w 0x2bc6328285101e 0xb4c48b89110342 0x247422c82b505a2 0x13be00e86ff0d86)) (q (w 0xc0c40980ab1221 0xd94459831f04b6 0x54405c892918a2 0xb8417582e9055a) (w 0x1cc42ec872d0ec6 0x24ac2d386ff0992 0x247c36484ef15b2 0x249c00e8923074e))))))) (q (q (q (q (q (q (w 0x1672181c277123a 0x185c41481c316ea 0x68446b8b191252 0x114467431f8d86) (w 0x24a408981bd001a 0x22cc4148c510fba 0xb040578161062a 0x1c4488826502ce)) (q (w 0x41c08480ed020a 0x14a42908399104a 0x182430e87e10a56 0xc0c18f89171396) (w 0xd4c39a827713fa 0x1cc42ec872d0ec6 0x24ac2d386ff0992 0x247c36484ef15b2))) (q (q (w 0x249c00e8923074e 0x341415d4109923a 0x6843b58b1882c3 0x244416a8917037b) (w 0x1b0c00e876d0456 0x25dc5c5430385ce 0x46c319431f87da 0x77c0ed81fb00d2)) (q (w 0x20ac14e87410626 0x1e6440a898512a2 0x58c0b78809101e 0x245c0d0891b1486) (w 0x74115891105aa 0x1bcc17386c3123a 0x7ee181826f056e 0x236468885f717f5)))) (q (q (q (w 0x254429d85a30236 0x1b0c0d08a43101e 0x109c0ba87ee86cb 0x1664682863d0d62) (w 0x16cc0e181c50b2e 0x3b41b289290c2e 0xa7414f81df03ba 0x6845218809102a)) (q (w 0x1b0c1a9891705ae 0xc7c48f826f056e 0x247449189271232 0x24a43118a9486cb) (w 0x19d44ac859f0b66 0x2acc1ed880913d6 0x1bec37e80af0732 0x184c16a89431222))) (q (q (w 0x24ac3bf836504ce 0x1b0c39a867b0606 0x132436486f305ce 0x42448c831f123e) (w 0x7448e8923124e 0xb9c36181bc86cb 0x213c1908566837b 0x1d0c5be865109d6)) (q (w 0x203c4c289510e82 0xb9c3618a431012 0xc862d3876d0de6 0x15642ad835f0759) (w 0x235421c8b2f096a 0x21ac4c28a6f01ce 0x29c1fa809701ea 0x12c40488110f32))))) (q (q (q (q (w 0x67462f8bf70f12 0x1eac43f83210346 0xc4c12a87b30f2e 0xb9c22c83191726) (w 0xc7c13782b70de6 0x6f4361876d0456 0x2cc0ce8b3e8097 0x2acc5218627014e)) (q (w 0x24fc14e82ed0e82 0x209c4148815130a 0x24ac3b681bd0096 0x247c364836515b2) (w 0x1bcc15b826f063e 0x143c084891905ce 0x248c48e801d0e1a 0x249c36187350cf6))) (q (q (w 0x24440d082308097 0xad416882d3122e 0x1aa40a2409788b2 0x68411889111b0a) (w 0x116438681f9057e 0x243648a6b08e2 0x168c29d87350cf6 0xab40a880b91252)) (q (w 0x5c43b780970dfe 0x74491804b124a 0x2474493827705c2 0x39c36b891681cf) (w 0x54405c892908aa 0x1c341708277055a 0x1cd433d8a6b0012 0x5c43b780970dfe)))) (q (q (q (w 0x248c493804b124a 0x2742073c01d123a 0x19341e587811aee 0x6844dd40f5924a) (w 0x8c2084c6c3057e 0x361412e82c1032e 0x245c6c08267129e 0x39c07a892b0212)) (q (w 0x116400e870d012e 0x29ac0048927123a 0x1dbc0b887350cf6 0x248c025892509ca) (w 0x24940b8876f116e 0x1ed2025c9230096 0x2e2401b83cf008e 0xc6c1218199105e))) (q (q (w 0x59c22c8259160a 0x250c1a14097815e 0x2b0c3bf89e70362 0x25c4958aeb0c16) (w 0x248c48e8d0b1252 0x1bfc02586c706a6 0x24441688917056a 0x3092073c01d05a6)) (q (w 0x247c4fa8329010e 0x182c55789430922 0x1d8c3b687391256 0x116439a867b01ce) (w 0x12c363891d1246 0xb4c48880af0dfe 0x2d2449440e7803a 0x24ac00f8d0b0cfa)))))) (q (q (q (q (q (w 0x209c0cb89851586 0xd4c00e831512fe 0x2bc0b389170096 0x1a545708100803f) (w 0x229c4948acd0696 0x124448f832907da 0x24ac3058aaf1286 0x39c00f87630eda)) (q (w 0xb441698911015e 0x24744918459056a 0x7437f804b0d8e 0x24a2073c7350cf6) (w 0x7d4488856f012e 0x9dc15589fd15b6 0x1cd4491891d05c2 0x245c5b888c30eda))) (q (q (w 0x1cc45ae83fb1046 0xa448f86ff0992 0x1b1c0738ad91256 0x1d7a04bc01d0096) (w 0x1d0c51889930cfa 0x261449f84df0a42 0x2444413882911de 0xfec04b801f1632)) (q (w 0x1cb4398891716ba 0x247c46184c91046 0x2b6449580290eda 0x1bfc02586c701ce) (w 0x7e39a867b003a 0x10cc4be868f1451 0x204443589851136 0x226204bc4e51012)))) (q (q (q (w 0xf34023816b0102 0x11e0b8803704ae 0xa140cf81991711 0x5c417582e9012e) (w 0x1394023834b015e 0x2e72023c4590ede 0x24a41a580470662 0xb4c48b89111a16)) (q (w 0xd4c00e82b505a2 0x12c48e892308b2 0x24943b787350cf6 0x2bc08a4047803e) (w 0xab448b80ed058a 0x1f8c1708277162a 0x13943b78515113e 0x227c4188b9d02e2))) (q (q (w 0x12444a78d850a2a 0x139448f804703e6 0x249453581710ede 0x7438686ff003e) (w 0x248c22c87350cf6 0x25aa00fc04b123a 0x24ac4088aeb10ce 0xa41f68b8b016e)) (q (w 0x116400e891f13ea 0x2464025891d1246 0x2d0c6864047803e 0xadc025835304b2) (w 0x2baa040c01f1232 0x2044958aaf14a6 0x1344025801d008e 0x7c00e81f905ae))))) (q (q (q (q (w 0x61401b8bf6812f 0x32dc07580e50472 0x26143e7829d0e82 0xae4413882b102a) (w 0x1bcc173845912fe 0x2bc0b3826f056e 0x15e410e83c081cf 0x1bf41cc8a5107b6)) (q (w 0x11c26489430df6 0x1d8c3b68a6d1256 0x186416a891101ce 0x248c48e8097122e) (w 0x12c36387350cf6 0x11e00f8919003a 0xf0204bc2e7054d 0x294452a805d0a52))) (q (q (w 0x16a45b88b910732 0x132448886191b32 0x20448f80e7122e 0x2b6449580290eda) (w 0xadc04b8925008e 0x12c363801f1232 0x7439a89230cf6 0x1a143c0401f923a)) (q (w 0x2f645338748808f 0x178c62d89af04a6 0xfbc25685a30ad6 0x172c53f868f0d26) (w 0x219c4a88ac50816 0x204440787cd11fa 0xa146058035006e 0x140d0832318ca)))) (q (q (q (w 0x59c05b845f0052 0x2bac6178ac28097 0x244402589270d8e 0x1bfc16882d3122e) (w 0x1dfc4fa82b5123a 0x2448f80291256 0x20600e80050e6a 0xfbc2b585f7172d)) (q (w 0xc8c562840b0d26 0x39e05b845f0342 0xd0c1f7839b172d 0xc740168a7b0816) (w 0x39c4938aeb1586 0x7e40ef82d70222 0x247422f89f50e1a 0x2464287891f016e))) (q (q (w 0x40611780c881cf 0x3bc55a8311006e 0x245c16a891102ce 0x20ac14f829d01ce) (w 0x1e6440a886712a2 0x2e2c4048811101e 0x246417386f304de 0x117c05b892b0102)) (q (w 0x247c4fa80090052 0x1448e801d0e6a 0x11945494081856a 0x44c100811a81cf) (w 0x9dc05c81911252 0xb841748257018e 0x11844e68b0501ca 0x20ac07389250ede)))))))) (q (q (q (q (q (w 0x1e64537879b12a2 0xa144958811101e 0x249c0d084ed0d86 0xad400f842b123a) (w 0xb4448b86ff0102 0xb4c48880af02ce 0x1b8c11440e7803a 0x265c01580c304fe)) (q (w 0xfe436484c908ca 0x74169801f0102 0x9642f4414581ce 0x5ae230876f15be) (w 0xa5c22581f5100d 0x3210ec2770dc6 0x182c10e80d319fe 0x152c0b5892b0b72))) (q (q (w 0x238c49483550a72 0x1b8c13b844f12e6 0x1448e873505c2 0x7c04083f9056a) (w 0x59c16889170dfe 0x741698911015e 0x5ae0a2892501ce 0x13a42488b8300f5)) (q (w 0x3d418b893b0f02 0x1b2400287350c9a 0xb4448b86ff0102 0x226c6518827130a) (w 0x3ac01b876f105e 0x5ac4e6882b0f9e 0x5144928461056a 0xb4c4888167015e)))) (q (q (q (w 0x292a03dc91d003a 0xd54006898d0836 0x2a2c359854b0682 0x182c4f686a70af6) (w 0x31c03d892b0b72 0x20ac0cb87cf01ca 0x11840b589cd12fe 0x39c0a289250ede)) (q (w 0xb4c4888167015e 0xad400f891d0e6a 0x1ee00e80810d92 0x1d2416b86231605) (w 0x13fc0918179130a 0x14b45ff880909be 0xebc49587630512 0x32b418181fb0d86))) (q (q (w 0xb9c15a8005124e 0x1ec48c826f0de6 0x13243648465083e 0x7c4cb80a507f2) (w 0x24a2073c01d0102 0x9645a180f5889e 0x1ec48c83f9056a 0x119452a8aaf1256)) (q (w 0x20426486c9003e 0x209a0a2c01d01ce 0x30c5b58099059a 0x51448b82d51222) (w 0x2954557892b0eda 0x11944cb802b01ce 0x7436480050992 0xb9c00f808107f2))))) (w 0x20603d89190de6 0x24e053809301c9 0x77416b81110f15 0xe783f2))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,119),(4,1144037464882536566),(13,72845344589580282275070092),(14,16913072255),(15,14362935423),(16,153938138144790),(19,125357748953229),(20,8523751509),(21,9003002018649834406021),(31,140200283259030),(33,9408979022454189686972),(35,42706601723101162559862660991811018909),(37,314471832553880563064301264925),(45,619038028730648479348733223060),(51,9335178535358053064861),(52,222654191878160),(61,109963847884927),(62,106390194929471083826782225),(64,123708481446015),(65,63307850496198537699583935663428714526),(67,126449676263495),(71,12544240882069076066309),(73,1261056276323065875),(75,572010484828962875),(80,117661972979867),(81,945843343459516563),(84,12544308438262711230483),(85,93091014622870604204974096),(86,169330495422483),(90,216059739389973),(92,127006345150614),(93,1531277205459083293),(94,3726638666391285547013),(95,7969952811029311627421),(96,762656902618842723338326220829),(98,1053966022695551133),(100,4132291374184401190928),(104,5192925808548235067940539735605422),(115,31406784151451957095659699162354696196),(122,1126025815219912806),(125,11693429362044733482338162169015426772282451935248),(127,75566055071195379098968221),(128,4132291373084822454288),(131,1013430326977323167),(132,38690312155578099388751904),(141,107598678076772488548261924),(154,792376530542399079339147018271),(155,70730314827175176548343986),(157,53171696006936975132121113566640570413),(160,176480140107835),(166,12819243169),(168,14362566807),(169,604182749218571698723298992191),(175,85837127663796649277497364),(176,557139516457655171958430761117),(178,32039854976014855776124937),(180,106390195055573523063570461),(182,1441220606745362461),(185,1441214009675579409),(186,123706736386205),(189,15033704604),(191,9445872510601608790204),(193,12544240881519320178708),(198,124825317342716425280978979),(199,584378427639960483573290868876),(200,387334858533429264),(210,2535571103424877847793002120101892),(220,1044931332428554376),(222,572019281861500973),(224,3246897192743880261640),(226,127558852591779),(227,75566386968455922052153488),(232,21270183535851543029125133690326188080),(233,316950433490335737471323045908),(240,119686976898087566174306320),(242,1261056279879852054),(247,102815948365981),(249,76776124724056065585152188),(250,128654404575399),(251,56826376503412194704334981),(254,9371954914522668630163),(260,9335038892430503157900),(262,14160674900),(264,619044377030187124733630783666),(269,1148550411634393254),(276,609135718633583256971215593650),(277,576530579076898845),(287,414379549934452755),(289,4722762832625424138245),(290,572025878931292205),(292,74357608907455764484284594),(294,127008694264009),(295,20771398479258716757117045040199385092),(302,9335110950025614958756),(304,132503030833310),(305,16174686366),(318,76473634929158186404896931),(320,1788098382561509421),(322,169328817504276),(325,576522881488756765),(326,4612140932571246993428),(328,9408979023553500029150),(330,567044850603520120252123160740),(338,7464243680950011142610656149504009),(340,1837537374759501869),(343,220455168622608),(349,68010194762983572092723348),(350,1053966022494265489),(356,14020102025499227365405),(357,1032480683002303683579636514820),(375,115457138711701986201788447),(380,140200551866512),(381,4722636725237982691348),(384,1031445275377049801),(399,454911396825079867),(404,5192923331761572853466408125366472),(410,9003096601389707141321),(414,63473233261632646361264417692809674768),(419,1026937276964839561),(423,15301189669),(438,812122821726079750339444654148),(441,15436791927),(445,74357535088955371766227094),(446,14056941457252817453091),(454,1072176064188650928680621785108),(456,222658218901580),(465,102762974708232082422341652),(466,9445872510601272975533),(474,1261127197574561797),(476,1153061708111863998),(482,38387305919409498815537198),(483,32156938825935116556159698609514964321845406597150),(484,209460991918100),(507,14647120165776485146642),(512,122060287959187),(513,4543804501661673148192130451275923),(514,9335065931624144658589),(516,20771662155537440301522509057554415676),(517,12544200349672429617172),(520,1139538264443338925),(521,633902378027508749007809142960),(522,8560320693827207323812),(523,8707894648615906992292),(528,990910679573102740),(530,8560320691627646886052),(532,1085497818029531354),(536,1139539913710534820),(544,16107184253),(545,636378257774015594384877756566),(548,111229993524735998929010736),(551,1126026915805307090),(552,118209178165392),(557,2656484278898184495108),(572,316950433490434823809145470993),(576,126941712488478997090025498),(578,9445881518899032973502),(580,5132029051555615219236817939439761),(582,846786653651262990050518360095),(585,626473225859542488353142571036),(592,1148557008570163405),(605,1153061708313092311),(611,9408695264887715373203),(630,572019281861386269),(648,8458081755155904834101951825346564),(657,1148549312122929356),(675,139103724937389),(678,1148548761561784510),(679,7707630123940271789831983196258320),(680,38689795687281382587236397),(687,56494482003045594499138172182635757572),(691,13134568226422339960868),(698,9335178527111715979421),(701,1062977070777794724),(704,631425893338373153313953128604),(707,114856807863562183597981756),(709,111527760786504077349011494),(713,169330495422514),(714,140204578652364),(715,1071984270166769830),(717,77380661402828025347276990),(726,77380661380308376332140689),(765,33853944816854227697106988),(767,77380661380310577234706608),(769,75566756119510179430826141),(771,1148555359436914863),(779,2023526),(783,968376734759157907),(790,126035202730825294931009556),(795,72846082657509311044124829),(807,34155954888303855178162196),(809,7727915010029239798679623826915388),(810,8376937257833864900649527250657322),(813,1769970181376983044),(817,7707625169460474244519336627019806),(822,8449622213886928822429),(829,17047404663),(831,8560081978854546145413),(832,255041944922859833042944573460),(833,8389402709),(835,4722938508747704279069),(837,316950432973885457347759194148),(844,130568490055422470280331314),(847,841837614647162787488694763540),(864,572025877857550365),(874,124825760334823710345732118),(879,139104396091610),(880,9335137992516784791700),(887,40545916536407217510339082344980774948),(888,38690312263676588496240685),(899,93091974146305759736274960),(907,14020102025498287898684),(909,1044961021926809733),(919,1153060608667254972),(921,3449173),(925,517250467903347459819344035779537195483152),(930,14093889002892771967038),(931,103367511432038939215175702),(934,1531274456747122770),(935,3925266028517702059357660664317983352045174807),(942,1153061708313116862),(946,119990610526251844973011004),(947,7707632599820903731398343183933470),(952,114852565058374337016070204),(962,3689546993468761587716),(963,213862125879372),(964,216056316706820),(965,27202085455049552476389380),(966,218255339962372),(967,220454363217924),(968,220459195646028),(969,217706389553168),(970,224852409729028),(971,224853215133712),(972,3449141),(973,3514653),(974,3547417),(975,124827309915346555676090418),(978,169883070341228),(979,3350793),(981,3219725),(982,3166831054731258442075770483596567635896172548),(983,3350797),(984,213858098855952),(985,215507366297616),(987,114852675801898521180471356),(988,14757800630218742456338),(989,572025878931152916),(990,15052948535398095282194),(991,129661795582611912733138970),(992,124826092304153396034289690),(993,3172993119559591542788),(994,3252503),(995,3579442488578141896664406425862201086289682452),(999,3449113),(1001,1139514622123278364),(1002,8670825501388973621402),(1005,3350811),(1006,3416349),(1008,1126003273486426285),(1009,3547421),(1011,12550824068),(1013,218256145440802),(1014,628950013739534843267977281709),(1020,3416365),(1021,4685995466160574259236),(1022,3481901),(1023,3547437),(1024,9445872510600199233693),(1026,9335052420825262547101),(1029,1391660665516769300),(1030,139104395993149),(1033,3547445),(1034,3383611),(1037,3547451),(1041,1139536614571597997),(1042,1139532766214004890),(1048,3547457),(1049,3187039),(1051,3252549),(1052,3252551),(1053,9445872493554614640766),(1055,38388006981253792680042525),(1056,3449161),(1057,382846105064546326),(1058,633902378359572664730294550702),(1059,68010268698602296885641361),(1060,217710416576588),(1061,32040076413534074370097180),(1062,9445872506202152722605),(1063,224307486343244),(1064,124826092376219787239112746),(1069,127243944051482240049889330),(1070,1139536612960870563),(1072,4612082381929343852566),(1075,3514709),(1077,3383639),(1079,3449175),(1082,3252569),(1083,9335137994716479037604),(1085,3481969),(1087,3219805),(1091,216061149134924),(1094,3318111),(1095,1126002722790940816),(1097,1153060609203740829),(1101,3514721),(1102,56494705144215067146147939322301743124),(1105,3416421),(1106,3449189),(1107,15384998937023700500500),(1110,3449191),(1111,1769939395051405316),(1112,15385147566806989766692),(1114,986391133604241540),(1116,1130522268021661844),(1117,1040449174418776222),(1118,980563363789814064093692657693),(1120,8080529691580627828893),(1121,139103589531709),(1122,1139543212782600410),(1128,140200350539946),(1130,124826092412252981700476978),(1131,572019281996062765),(1133,26642636804),(1134,8707876629818814046348),(1135,8449599696438547857609),(1136,140200283291802),(1137,75566940582470409327886514),(1139,75566165751659821692240026),(1140,8302025745498272915603),(1142,15302557813),(1143,8191345281055680061597),(1148,3137845),(1149,765085634516765142389776416804),(1151,9408920472909785120959),(1157,208915733127276),(1161,76473450484245344057516205),(1162,9335119983066211024940),(1165,4722938503797955395616),(1168,1787976333079535634),(1174,1148552060566388923),(1177,9408924974859943682249),(1178,1441222257086545965),(1179,1032474637598514423531754258452),(1180,871548476862213607912668135453),(1181,871548477452536439868466921501),(1182,139103926198429),(1183,3416373),(1184,9445818464106941522065),(1185,9445872513899808170197),(1186,3911115109376611991556),(1187,139103926231261),(1188,3416405),(1189,1148522921024913564),(1190,14020912675081622954029),(1191,139103926198485),(1192,3481957),(1193,2924853),(1194,628950012964681517980135686292),(1195,72846488485888830138253452),(1196,3383655),(1197,77380144799411771899379857),(1198,3416445),(1199,11843386224801500274717),(1201,38689205278850792869306394),(1202,4686036008453831901213),(1203,169333179768852),(1204,3121461),(1206,1387177411485253677),(1207,1950122414352777252),(1208,2656538328690782707716),(1209,76473634906640188268044466),(1210,14020097521899197571117),(1212,106389641527147773028802592),(1213,9076798002144061595846),(1215,576494841190711325),(1217,75566940623001156706517139),(1218,3383679),(1219,94906395879884483602112562),(1220,8043699253277296402579),(1221,26575487009),(1223,1873567817757229088),(1224,21270183535851542438757256940415844384),(1225,1139531116745236628),(1226,316950433269051371977819160608),(1227,1139534415213011092),(1228,1085486270942593169),(1230,1544805044959182880),(1231,3911115109377417396240),(1233,1004422574141300882),(1234,7859114700806403817619),(1235,77380144799410671918325920),(1236,71335183677958597983772873),(1237,1022438076189417620),(1238,3219755),(1240,14130782489939471204372),(1241,192967377928208),(1242,9445872513899338105005),(1243,2629933),(1244,3219739),(1246,9408839395470833500310),(1247,12544308435513730695188),(1248,85838345315523856779345932),(1249,574473094970082794893887996036),(1251,3023189),(1252,9003056068993060733091),(1254,1441221706256990268),(1255,563003834994483236),(1257,8560320698775009566884),(1258,2596457951153642076648368861839408),(1259,2793757),(1260,15385147560759206051860),(1261,1711438235534327867),(1263,76775312963731281552253129),(1264,77077913394053208400593041),(1265,1148557009375518910),(1266,9445881522748867313884),(1268,77379554481080115716653200),(1269,9445872508951737270445),(1270,1139543212245663908),(1272,77380587633871625771245612),(1273,4722875436360138072096),(1274,1736821),(1276,871570238670763887947879743520),(1277,106390194929469434022330395),(1279,16980598988),(1280,77379554481080115515695264),(1281,4612194985114704683038),(1283,16912490593),(1284,2804112281281264459785),(1285,77077913344507014825640081),(1287,9335025397028340605076),(1288,1126003273486295197),(1289,77380661308241986201305238),(1291,9445881521098324631742),(1292,9408979025751650787518),(1293,76473265985269511482540165),(1294,12581251484148845723733),(1295,8707908163813708046537),(1296,12618036868861838139465),(1297,26307051553),(1298,1130524467246309524),(1299,14020102025497213894707),(1301,9445881516150992011439),(1302,5132068668962635903513352436334749),(1305,94905362591999278646181930),(1306,16175145060),(1307,860289793879400594),(1308,1148550411634647238),(1309,114852675801898521180602428),(1310,631423777755086811763161129138),(1311,13577312604388730871825),(1313,169332575789092),(1314,73752592536779443454714057),(1315,134705745551558),(1316,1062978720045375689),(1318,9076811514592278274246),(1319,842268248611373188),(1320,1053968221517553861),(1322,76473819455154515420578005),(1323,1040457422299799716),(1324,1139531116543770772),(1325,122607426191521),(1326,4648863265240255807504),(1327,1387177408062660644),(1328,169330495422500),(1329,37783433390988083753091120),(1330,10330573032681321521172),(1332,70730610069672442763862229),(1333,123153826103381),(1334,9445872506202757030113),(1335,3514649),(1336,119859250946199),(1337,128655344099495),(1338,9261256435132012273865),(1339,71334187369106840803901597),(1340,9445818463005819084976),(1341,1531272257522516036),(1342,1130533264211648676),(1343,7221379649562506678158901750562836),(1345,12544240887016878317597),(1346,1261061227682119700),(1347,16980598910),(1348,13134568225872584286281),(1351,77380513734289947086135456),(1352,544759510679549847462653173900),(1356,114852675792889672457035836),(1357,2535603290470436162648534027829268),(1358,76473228902608187870650501),(1359,102762974726248130400378900),(1360,8302034752697192112285),(1361,940873120095352198416634126396),(1363,3800475185030400983044),(1364,4722929488354578153517),(1365,572025878931292189),(1366,8301994210404001357972),(1367,9335178533710396661980),(1368,1107989973884387465),(1369,169332575789076),(1370,35062095666024686528135176),(1371,5071181814282179479670321510105242),(1374,436895897126060040),(1376,35061062603310666243801096),(1378,1531279404348096585),(1380,114852638899398225428971549),(1381,4722929483406507679804),(1382,27808540860944496229498900),(1383,77078245471474781429055651),(1384,9408924972110828871878),(1385,213857293451268),(1386,38388006990260992337231932),(1387,9445872508950931677341),(1388,1139544862318403772),(1390,1441214009675579440),(1391,1441214009675579437),(1393,131403183644834),(1394,32156158460481401055048560388250043296984716279828),(1395,484600642488809652730803653654652585263140),(1398,102762974748767778006278164),(1399,911162558709718157058575507504),(1400,17114325136),(1401,2064501),(1402,131407546106060),(1403,77380144830936419401334960),(1404,14610226662232278917138),(1405,74357461301979627019452617),(1406,77380661380310575825158317),(1407,77380661380308376802107568),(1409,9445818464105129156753),(1410,70371965698077),(1411,4722929499898980483101),(1412,77380587633871627315060941),(1414,8892375604548789969060),(1415,9445818464106203160752),(1416,1148550411903049915),(1417,1058450378587480221),(1418,1058450378654703789),(1419,77078245480485829981429950),(1421,9445872510600534778013),(1422,633901773896676373714362441946),(1423,9224227824150619988131),(1424,97318457417886),(1425,77380661380305079072645321),(1426,4132291374184401190925),(1427,93394020850040255082283034),(1428,9445881521099398373520),(1429,126035239624320042641465404),(1430,77380661308244735987212448),(1432,9445872500153832145069),(1433,10478313637148706947092),(1434,218257689042981),(1435,9445881521099733712991),(1436,500951474279872621650486660753044017643536),(1437,9335151509363249078445),(1438,5192923331760982463072209833967816),(1439,32038231518424479794610180),(1440,74357571982444069276713110),(1441,4685981958108994822192),(1442,1035951623917723847),(1443,16980549732),(1445,1837526928593756245),(1446,12544308441011288948765),(1447,75565759788165166951448727),(1448,1053968771944571051),(1449,292182262275129503884385632276),(1450,35666890770368059739914260),(1451,117658348609685),(1452,1080995318115123374),(1454,139104127590618),(1455,217711825641488),(1456,4722938503797955362836),(1457,9003096604688644874404),(1458,4722888932865234698260),(1459,1107989973883478039),(1460,72846082657519208192385181),(1463,141304359002208),(1465,572025878663061566),(1467,4787228084364564846807963481251985),(1468,73752592536779443454361757),(1469,1932127259175682068),(1471,73752777004220180549877917),(1472,2535581007852477025574502607257628),(1474,576530576996524064),(1475,65305221599431851562506965088433504274),(1477,20670226491),(1478,102762974739760578751537172),(1479,918838790138994845),(1480,9335178527112722612397),(1481,1441222253529751583),(1485,462804624399432962835866693401405840130068),(1487,14610298719827390717986),(1489,477431043625213956),(1490,77380144830929271703077037),(1491,77380144799411771899715744),(1492,77380144799411771899748512),(1494,9224227824150619857043),(1496,33852616394546051947937801),(1498,218263997005828),(1499,10994759392781251469346),(1501,123322977940653436698058772),(1502,77077913403056559029412000),(1503,1022575349041176426090307477539),(1507,68613477031630573636182156),(1509,9408938480160462266546),(1510,72846488485888829802291340),(1511,1441222253529661457),(1512,1387177407794151457),(1513,3726688208735562776580),(1514,9445881518900375281886),(1515,1022575349041176431039519277106),(1517,1783483732595449925),(1518,38690238323562511285649468),(1520,12544308438262644121620),(1521,1040450275608436883),(1522,77380144857964064948994206),(1524,73753367372096930460573892),(1525,572025878931300397),(1526,316950433490434824910536146980),(1528,3247009808024540020741),(1530,77078097811945552831226054),(1531,3209940653101562331140),(1532,1466500),(1534,77380661308244186231382176),(1535,77380144799408472895103136),(1539,583965419778733641545224476661479385595924),(1540,7221379650771543236786418746949652),(1541,1878047778757181500),(1543,9445881521099733590183),(1544,576507485708836896),(1549,9445872508951536042110),(1551,93394021102272623158116402),(1552,229253879136306),(1553,2810197),(1556,2596435660676447532393141599707156),(1558,348491517940618170127999490393093551030304),(1561,4648863265240054480912),(1563,1022571721747150195846537592854),(1565,9003002018649968648388),(1566,1441221707330609184),(1567,103367511432038939215175750),(1568,22971287808256118655918084),(1569,97021019827457707723063328),(1571,871548477452536443167740338208),(1572,238052052525092),(1573,11806492736650054336557),(1574,29319956398876568391630864),(1575,1878064820314734612),(1578,38085332673869283452133399),(1579,114852675792886373922201660),(1580,8375812720143709257879),(1582,562204792506451565382842850950973510270980),(1583,762606125262379546705643307012),(1585,218273728667684),(1586,522465937702756360),(1587,32040113316027771239383056),(1588,8032775076166156840081529150119996),(1589,114852675792886372445421597),(1592,11363716822491222917155),(1594,63306836308852665708635613541940985860),(1596,1441220606745346096),(1597,114852675792886373519163437),(1598,6247269378149413296156075102437380),(1601,9445818464106941120593),(1602,9445881521099398504607),(1603,9408965510005838848215),(1606,1932099771184070729),(1609,633902377437140877206304964765),(1610,91882494816274831703842832),(1611,63140926257734657162267600567106945028),(1612,9408852906269715611846),(1613,8032705751522923705994622194294816),(1614,1044931881580167207),(1615,940927521867928831971775971348),(1617,871548477969045275582340005917),(1620,9224371956933029175443),(1622,76472970819351034809909448),(1626,9445881518899301408958),(1627,1261056279074570245),(1629,16576684127),(1630,28682973269609045925811978197376837690829333217296),(1631,562166743172481012388667231381406129405982),(1632,108203214796077944535818278),(1633,107598678099293235598630948),(1634,1148535565274398871),(1636,1148550412170936464),(1640,8560194582591138570249),(1643,75566682328031935172329626),(1646,1039908322795348160554021232672),(1648,1053963823135424669),(1650,75566165760667020611002522),(1651,68010305578557651431817352),(1654,980563363789814067391758082108),(1657,106390194929469984315351057),(1658,122060220711059),(1659,9003002016999425605779),(1660,1603343596663906349),(1661,3579060210200505368605),(1664,2892085),(1666,117108861280405),(1667,9003074083391570256068),(1668,95118829961348),(1669,15504023750),(1670,15369551974),(1674,128657961754837),(1675,11400664367031531569212),(1676,77380587633871627247648941),(1678,139104127500461),(1680,3173047162755119988752),(1681,77380587633871627650687164),(1683,8707709976289488380037),(1684,9445872508951938695356),(1688,8892393618948306313412),(1689,596758434008528268658766020756),(1690,74357424408490929508909206),(1691,9445818464106941358256),(1692,77380587606839580968591486),(1694,940927521867928831970702229524),(1695,15385161086951720714260),(1696,141295700803680),(1698,9445872513900344877244),(1700,9002979499001893167261),(1701,130307497607341),(1703,68010268680586249578479773),(1704,1153060607123480733),(1705,138554573095021),(1708,9408979025752724644060),(1710,9445872506202488266909),(1714,114852675792884723245228092),(1716,37783101318061310030888987),(1719,8560226109437932273733),(1727,139100905775162),(1728,66497856896817626956333100),(1729,106390194929471083827011616),(1730,121504357056540),(1735,9003002018649834406067),(1738,1148557008301646037),(1740,9445872510600534786221),(1743,74357461315493724436447433),(1745,9408965510005369086167),(1746,9445872513899673854140),(1748,1148550412171428044),(1749,9408979020804788035797),(1752,77379554490086765215948960),(1753,9445746392767196111008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1445055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb540c2897f1221 0x24c0738917167e 0x32dc2e3823909c6 0x28cc17787410e86) (w 0x20544c287cf053e 0x11844e688271056 0x20449281710ede 0x246417386f304de)) (q (w 0x247400e82b500f6 0x101436f407b800a 0x112a040c77f1aba 0x244c1aa84470a3a) (w 0x31c48b86130e5e 0x20448881e50096 0x1dfc22f89f5003e 0x302c3e686a10d36))) (q (q (w 0x2b6436389270646 0x24ac406891d00f6 0x2400e891f0052 0x1b7a025c0050e6a) (w 0x3b4248872f11ce 0x2054433829f0816 0x9bc5c588091022 0x12c48c82e70de6)) (q (w 0x1a8436389270646 0x203456c877f0d3a 0xa422f80b71256 0x7439a891f0012) (w 0x1ec002801f123a 0x23a440280c28097 0xedc6568b5d09ee 0x265c398841f0056)))) (q (q (q (w 0xfe436484c908ca 0x10fc2cb40818dfe 0x1e0414b866b18b2 0x36942a981f50e62) (w 0x64c2ea8ae3129e 0x25cc37f86c90556 0x39e1fc82770dc6 0x24446c280471aa1)) (q (w 0xb84084897f09be 0x1cd449381a101ce 0x5c436484070e1a 0x12c04089250ede) (w 0x7e400e801f00f6 0x10740fe4047857e 0x6a42b8800d0832 0x1e044f685b90362))) (q (q (w 0x253c5ae85490e56 0x1cd402381f30982 0x12c04086ff0d92 0x11e00e801f00f6) (w 0x1cc17582e90191 0x6b402f897f160a 0x99c1118227032e 0x135c26989250ede)) (q (w 0x101c6c282c103e2 0xe943c0864d0e1a 0x1bfc3f6894f0c12 0x20402389170d92) (w 0x7400f807b0096 0x295407a40478e6a 0x6f412c89271686 0x11c48c82b707f2))))) (q (q (q (q (w 0x24ac00f84650992 0x12c364807b15b2 0x1e7c096405f803a 0x2d84488880902ba) (w 0x9c361822b0512 0xadc37982e7124e 0x107c023891904de 0x2941fc84c908ca)) (q (w 0x24ac3b6801f132e 0x12c364807b15b2 0x29545c84081803a 0x119402f89170102) (w 0x1b2403d801f0992 0x212200fc01d0096 0x17e3c5878d094e 0x1b0c0528955124d))) (q (q (w 0x17c0c28a43050a 0x138c1e2851b0922 0x32dc04985c70472 0x28cc17787410e86) (w 0x24fc3e7889b053e 0x20ac4178815130a 0x11844e688271052 0x7c49281710ede)) (q (w 0xb9c37982b704de 0x1ec02580471232 0x1cd400e891d000a 0xbac12d80aa803b) (w 0x59c555831b187a 0x2a6447b88131062 0x6745db401f8dce 0x26143458a330e82)))) (q (q (q (w 0x2a644758653102a 0x1b9c3b480050bce 0x26644f4404784de 0x2bc1e4404b87c2) (w 0x270202fc6bf1592 0x1f8c18d80ab00ee 0x34fc47b88291026 0x1ee05784a91592)) (q (w 0x44a040c0971231 0x56c15940f581f2 0x154c1cb85d50a16 0x26c04c86b7088a) (w 0xb4c061800b04fe 0x3e650880d68133 0x812096c077022d 0x1ea0a2cadd136e))) (q (q (w 0x1ee17482eb02e2 0xe240068337068d 0x2f8c2d881c50702 0x2e3c48c415b86a2) (w 0x5d20b5c2e105ce 0x64e5c7863705e6 0x32440a822f1465 0x58c0b783131012)) (q (w 0x2e140a08ab304de 0x5ac0c989190363 0x287453d831d16d2 0x2b2c0e989110922) (w 0x1da422983ed0d0e 0xa449586bd0dce 0x2dc3dd89170586 0xc6c09680aa8327)))))) (q (q (q (q (q (w 0x23dc41888130fc6 0xb0c0b382c9095e 0x7b432540ab816e 0x17430a82270ce6) (w 0x24440b582cf1626 0xbac17489190156 0x1da439a82e105ce 0x99c00e85bd0dce)) (q (w 0x24ac05b87bb122e 0x12444d840ab8052 0x58c0b78637067a 0x1da418a831302ba) (w 0x4b648b82c30dce 0xa441487c7189d 0x2dc16180050d7a 0xcf447c8ab2838b))) (q (q (w 0x4b40b1816f1232 0x24440e283150626 0x93449480ab0d82 0xf8435e86e70ed2) (w 0xb0c014892b003a 0x64c49180b70f76 0x2ae493891f125e 0x2ac096c6831249)) (q (w 0x2c92055c91f125e 0x1f8c18d81170182 0x12bc47b88311026 0x1b9c3b481670592) (w 0xba417582e70052 0xaa43d240c1816e 0x2d7c3cb87650502 0xba417586e70ed2)))) (q (q (q (w 0x34fc25582ca8327 0xc6c17d8829033e 0x1da40c9816f04ae 0xb3c53b4193816e) (w 0x6bc133860f02d6 0x3044888193122e 0xa449582e71232 0x204c14040c18586)) (q (w 0x94c3b3879311ee 0xc54189816302de 0x644df41938d7a 0x252416581c594c2) (w 0x12ac0c98829127e 0x1af422981d31596 0x1d943c941dd816e 0x4ec0b1816f04a6))) (q (q (w 0x77400283150626 0x212209dc7690dce 0xa0463d84990956 0x20a449f895d1a7e) (w 0x2dc35e87690276 0x183c53e86028277 0x7409d8917035e 0x244416180291256)) (q (w 0x6c20eec0c10d82 0x77448c80b70276 0xb0c35e80290ed2 0x24bc055891f0182) (w 0x24a41068afa8157 0x1b44369867b09be 0x1cd43a087450d9e 0x4ee5f582448183))))) (q (q (q (q (w 0x9cc24e88db15f1 0xa2408b81130346 0x1aec40987e3050a 0x192c0f887d48363) (w 0x52c0a4806f0172 0x1cfc26f852f02f2 0x12442ec86730c46 0x23dc48287b71216)) (q (w 0x32403980770362 0x1435d86e70e6a 0x2bc0b3891904ee 0x99c00e85bd07c2) (w 0x24443b4801f1256 0x7e09d89170586 0xc6c582862d1051 0x24440b380af003e))) (q (q (w 0xbac1748919017e 0x11ac3b482e105ce 0x245c161801d0156 0x7e493892f0276) (w 0xbcc68281750575 0x52626580bf03de 0x95451189ad008d 0x50418983150276)) (q (w 0x5bc07d82c30ed2 0x9bc18a83131726 0x24440a489190282 0x1b9c3b4801f1556) (w 0x1400e80ab08d6 0x24bc09d89170586 0x34c446f401f924e 0x28ec248892b0bb2)))) (q (q (q (w 0x11ac3b487b712ea 0x7c19c892f0586 0x1c1a023c0ab003a 0x2bc18d828f04ae) (w 0x272207dc76902ce 0x237c0a5cd050d62 0x3ec48884cb155a 0x23dc41888130b76)) (q (w 0x24bc161846b008e 0x7400f83390d96 0x237a0d8caf30156 0x11ac35885491a2a) (w 0x245c0d7829483bb 0x77419c846b0362 0x6c600e80ab003e 0xc4c0cb823517a1))) (q (q (w 0x204c2bb80c1062a 0x23dc2db89851062 0x1bc4023892b11d6 0x11ac20386e70ed2) (w 0xce4365892f0586 0x74055801f03ba 0x2442023c1b115e6 0x344bf83fd16fe)) (q (w 0xa540d981ab032e 0x1da40d88047122e 0x1b2c49782c308d6 0x2ac00f81dd0672) (w 0x100c48c401f803a 0x1da44c880970922 0x244427281710dce 0x7c492892f107e))))))) (q (q (q (q (q (q (w 0x30622b883e808f 0x23dc46d819712dd 0xf42a78b5f005e 0x3c07e817d00e6) (w 0x174006812f0262 0x9dc68280470666 0x12440f782cf02d6 0xbac17489111232)) (q (w 0x2dcc41f80971322 0x1134233892309ca 0x5c43738769003a 0x7c49282c30d76) (w 0x24bc09d89170156 0x246405f8910805f 0x1da417082e700f6 0x7c49282c30d76))) (q (q (w 0x24bc09d89170156 0xa4c05f403d805e 0x137c65d8919088a 0x248c10681411222) (w 0x2dcc18a896515aa 0x4ec48b802f007a 0x249c35d80050586 0x2ac203892f0ed2)) (q (w 0xbe00f892502e2 0x274c213854b1a09 0xf619c86cb082a 0x6a46828cf70019) (w 0x1b2c2dd871b007a 0x2444248803d8672 0x248c27280c11322 0x1da400e844d08ce)))) (q (q (q (w 0x24940b880ab0dce 0x24bc01782c3003e 0x854159404795e6 0x1aac48b80ed026e) (w 0x3ec08a82490776 0x1b8c180857b13a6 0x16ec41488130fc6 0x34fc47b8923041a)) (q (w 0x2bc56480c1032e 0x101c3b484a900be 0x24bc161892502e2 0x2ac00e802f0672) (w 0x9dc1708af3003e 0x338202fc2e71232 0x1b8c1808d490492 0x1b2c2038923041a))) (q (q (w 0x52c210407b84ee 0x13944c8849111be 0x24442dd807b08ae 0x1da4173891900be) (w 0x7c49281710dce 0xce4365892f0586 0x2bcc055801d005e 0x1ec48c4047808e)) (q (w 0xc544b281411222 0x74579804716e6 0x24940b880ab0ed2 0x24bc01782c3003e) (w 0xbe0588c28803f 0x95c433808f12e1 0x29845828c651022 0x4dc39740478342))))) (q (q (q (q (w 0x184c1688b151662 0x1b7a02fc2770efe 0x1ee1698d5d1182 0x17c48b80471222) (w 0xbac174891904ee 0x741ac82e105ce 0x7c014892b0efe 0x245c2de89ea808f)) (q (w 0x2e9a047c9270342 0xc543a1815d09be 0x2614433882b0d3e 0x2024408879909a2) (w 0x23c4bf8a611222 0x11a449183ed008e 0x2dc287877f07c2 0x7439a80050012))) (q (q (w 0x249c014892b003e 0x11e226891f11da 0x1cd4002880d0011 0x247c014892b003e) (w 0x16f41c24047808e 0x30fc53d8349063a 0x2044018886b10ce 0x2dc53081c11012)) (q (w 0xc1c1868739011e 0xf843b1844d003e 0x1cd433d80291256 0x2494234892307da) (w 0x247c00e80470ede 0x1e412989708157 0x245c309884c8183 0x2f4c3fd89190182)))) (q (q (q (w 0x126c18880cb019a 0xd640b38c6503ca 0xa4495801f003a 0xe8c3cc882b14de) (w 0xcac3a68491016e 0x2984408886714f6 0x33406040fb87da 0x3060e080e50622)) (q (w 0x1b7c10580450411 0x2f4a09bcd5d0bb2 0x9bc3fd829f08f6 0x10dc06581371232) (w 0x5741878ba709be 0x1a7c56b89170182 0x124419580fb1222 0x20ac3a68a7b0746))) (q (q (w 0x21ac53788670ffa 0x20444078799102a 0x2dc4068a611012 0x19ec1f680ab011e) (w 0x24941f084691246 0x113402387630ede 0x7c00e83590e6a 0x23b449380291256)) (q (w 0x1b455b4047923e 0x122c27d83571176 0x14b402589e909ee 0x19e436f8601097a) (w 0x44458282510b7a 0xf843bf82770dfe 0x1dfc03d40ab80be 0x6fc0e580d080f7)))))) (q (q (q (q (q (w 0x1b8c0ad8297039e 0xc741a483828183 0x30449189bf187e 0x31940f28031018e) (w 0x247c05b800511da 0x29bc404886b011e 0x15aa068c81110ce 0xe2c33c831d0bb2)) (q (w 0x38401885bd04c6 0x24a406380d50a76 0x114c491815b0182 0x203c537895101a2) (w 0x59c47689271022 0x1ec48880ab0e72 0x1dfc1f0808f04ee 0x1439a8009016e))) (q (q (w 0x11c17082e71232 0x7c48f80291256 0x2034530407b803a 0x1dfc1f0808f00f6) (w 0x7439a80050012 0x247c014892b003e 0x2ae1288a7880f7 0x2b9a060c45301f5)) (q (w 0xc405585d90b7a 0x13dc5a040d18a76 0x2ac36f86110c02 0x38406383e10efe) (w 0x1b8c0ad892901a2 0x59c18880c11246 0x1ec02388ed124e 0x25444088a6f016e)))) (q (q (q (w 0x29843cc882b101e 0x743bf83e1011e 0x24014892b101a 0x247c0028735003e) (w 0x1d24229869e8183 0x19dc27b86231246 0x94405585bd0dbe 0x14b40ae84df0622)) (q (w 0x30448884d10a6e 0x1e644c288671056 0x23c53088091022 0x2034287877f07c2) (w 0x1ec0028009016e 0x7c00e8735008e 0x2648f80291256 0xe6417080ed19ad))) (q (q (w 0x124425e8311022a 0x1e64557879b1056 0xb5c53086ff1022 0x65c10c802d17f2) (w 0x21dc19a857104a2 0x29b433c866f056a 0x1b1c3bf83e115b2 0x242db801f0c16)) (q (w 0x44400e80291256 0xb648f80b102ce 0xb4023c00514d5 0x27fc557402d923e) (w 0x1dfc53684d1066a 0x2444023860b0d8e 0x24ac004801f005a 0x2600e891f0052))))) (q (q (q (q (w 0x1b243568a4513fd 0x232014c46b0992 0x85c107802d8082 0x26c1f185270562) (w 0xac06180711952 0xe641fd8993020e 0x1f846cc86090c3a 0x246413b82d11676)) (q (w 0x2bc2768b61122e 0x249c364876d0d86 0x11ac26481670222 0x7400f80090052) (w 0x14ec30b8972808f 0x203c4a8856b0a72 0x23c16b86c3051e 0x107c015831d17f2))) (q (q (w 0x176436f861307f6 0x2b640528943056a 0x24ac370877f07c2 0x13242358029008e) (w 0x7c00486c9003a 0x25ca023c111124e 0x101c491820d0dc6 0x1e0427689f080f7)) (q (w 0x2436487351256 0x3d2055c01f0dfe 0x248c4b880cb0092 0x119c6328ca301ca) (w 0x2400e8359089a 0x226c3cd8a6f16c2 0x1ecc4dc828f1022 0x95c129897f05d6)))) (q (q (q (w 0x59c05782c105f6 0x277c04c40498ede 0x1ec37184230056 0x1b242038923041a) (w 0xf5204cc2770dfe 0x115c27285191b06 0x1c9c2e886708183 0x1ec04c894f0e46)) (q (w 0x1ec442980490182 0x95c12982eb1136 0xbec4bf881104a2 0x245c0d085bd051e) (w 0x741ac873505a2 0x9dc1608009003e 0x2d8448c80ab0c9a 0x24943b78167015e))) (q (q (w 0x12649380470d86 0x248c03dc8530181 0xbac44d80e70f62 0x204412b825305c2) (w 0x68414782fb12fe 0x741ac873503f2 0x19341608009003e 0x2bc5b089190156)) (q (w 0x1b0c492876f02ce 0x2660248927008e 0x25fc130819704b9 0x253c58a82e105ea) (w 0x12404c89171b02 0x2d8448c80ab0c9a 0x1dbc36182c1015e 0x1c340b38047124a)))))))) (q (q (q (q (q (q (q (w 0x249c0048407003e 0x1dfc09189a6808f 0x245c0de892b0dc2 0x7c16982d51232) (w 0x12600e800908d6 0xa1c18e86950ad5 0x29449f88a3155a 0x1b0c18d82fb1052)) (q (w 0x1b2413e8b7e8133 0x71c1f18d4e8157 0xfec1fc80d70a1a 0x2640ae80ab07fa) (w 0x24a430b89191422 0x68446b82bf037a 0x24ac235873504b2 0x1d8c39885d915b2))) (q (q (w 0x249c48880490e5a 0x1c3420380471b0a 0x7400480290d92 0x137c4124099803e) (w 0x261414f874301da 0x2945598809102a 0x1bcc15b826f1326 0x19c30489190732)) (q (w 0x26448b81530292 0x124398872d0ec6 0x11ac01480050d86 0x244449386c9003a) (w 0x2420380471b0a 0x246a014c01f0e1a 0xb4c48c86c30342 0x24943b78171003e)))) (q (q (q (w 0x137c17081088093 0x1b7c1fd88ef1182 0x9dc6a887310f02 0x68448d89190dfe) (w 0x1b2439a80490d86 0x11c6c28911124e 0x7c3868009080e 0xa4492876f02e2)) (q (w 0xccc02e89568093 0x1fb43c0871d13fe 0x12448b82d51126 0x11c4888d850052) (w 0x101c386801d0e6a 0xa600f80090d92 0xfec023cb5d1a0d 0x132423581dd11be))) (q (q (w 0x202024c3390d92 0xc040f989230dfe 0xa402489250e6a 0x20600e801f0012) (w 0x3ac28c835719a1 0x65c3e7889b14ae 0x2b7c582882b105e 0xafc0b8833904b2)) (q (w 0x226c03d4099815e 0x94c40882eb0f62 0x2c14142897f04ae 0x24ac305857b032e) (w 0x244405785bb0132 0x139404b891905a6 0xce41ac892308ae 0x124492876f02e2))))) (q (q (q (q (w 0x7400f80090052 0x1c9c524407b857e 0xa403d8301129e 0x1ee00e801f0012) (w 0x13044a78b5d1491 0xa415f807b0102 0x1ee00e801f0012 0xc04055c431129d)) (q (w 0x25c4bf8923032e 0xb44488891905ce 0x124492876f05aa 0xce403d89171186) (w 0x24203801f003a 0x16dc3c040978052 0x27fc2a489b5143e 0x25c04084d3129e))) (q (q (w 0x1ec48b86191186 0x7439a80290092 0x260048407003e 0x184c48a88c1120d) (w 0x763e98d290e5e 0x1e3446d819914bd 0x9bc60f8966803f 0x1ee03c80c88053)) (q (w 0x2a8a040cb3514c1 0x12ac6b240978dd6 0x25e35e80968183 0x34637584990f7d) (w 0x39e09f807714b9 0x350407dca171245 0x248c36d8b16820f 0xd8c1e94109924a)))) (q (q (q (w 0x19411e86610cba 0xe41b382a48247 0x18c0a180e3002a 0x38e207812305e2) (w 0x4de032823d1671 0x13209dc5d303e9 0x5061038205002e 0xd7427880d90869)) (q (w 0x48c09b8bdd137e 0x1ea43d5883310aa 0x197400b83a1009a 0x21ec10382050cc2) (w 0x23cc43587ff0e66 0x1af447588f711e2 0x8f422983ed0bde 0xd7409b404d846e))) (q (q (w 0x232c21986610cba 0x13c43fb87f910d6 0x1ebc429888b0282 0x8f442787870f22) (w 0x1cc3c94123846e 0x275c5f041378f1a 0x2c42578107022a 0x50635e8911124a)) (q (w 0x31c01f8b1103e9 0xfb422982b310c2 0x24ac0a0810701da 0x5060048911124a) (w 0x2a420a5c48b1345 0x1c41cc84cf00ae 0x54e31f863902ea 0xb20adc2510059)))))) (q (q (q (q (q (w 0x5ae237802d84c6 0x1d6465a850102a5 0x143c6a0892b0eb6 0x6ae02b812882a7) (w 0x21844888175099e 0x1c4063815116ae 0x267c3318bce8363 0x6f662b80c10367)) (q (w 0x1d6c3ac85011991 0x2fb449341c78efa 0x7d63e68a8483e7 0x1a943568a131a69) (w 0x133c4ad41fb89fa 0x18fc0ba41fd82ea 0x133c104c75d0a66 0x1df427e821787b6))) (q (q (w 0x1d4413086748433 0x267a10ec77d0a02 0x6ca111c3990736 0x2dc56581d30956) (w 0x6ce3b986bd18ae 0x90c18d85111051 0x2dc0b7825b03a7 0x89e3b98acb0956)) (q (w 0x8ae09c814316a5 0x2b2c25580b703a5 0x2044df41d38ee6 0x23c440987330b26) (w 0xd32118c0b711ee 0x8d62c6858506c2 0x282a122c50f020d 0x5d41ed805702d6)))) (q (q (q (w 0x101c1cc8911038e 0x1d6c2808a17196a 0x1df43ac86390c7e 0x1244257816b8dba) (w 0x2412284531596 0x2882122c2c305c2 0x24aa0c1c1831846 0x58c39d4245848a)) (q (w 0x31c3cc80e511e2 0xfac34b844b0b26 0x12ac24c80b70d7a 0xa2124c2c31596) (w 0x297412ec6e90a82 0xe541c980050446 0x4e609c8a6484fb 0xd54116824904f9))) (q (q (w 0x1af400486471252 0x2b2c24c864d0dba 0xe5405b81390586 0x88c0418c5684ff) (w 0x1972147c2c30d7a 0x342c6a989270b4e 0x11441ee852f087e 0x8cc1718919007e)) (q (w 0x19140e18175051e 0xe4c1ca827f0afa 0x188c27e864d0e1a 0x244424c849106b2) (w 0x4e41618acb095e 0x267a13fc0b708be 0x241248a5d04ba 0x89c00286dd0d7a))))) (q (q (q (q (w 0x4e456584ab0932 0x117c1618b2b0f9a 0x17bc48b425d816e 0x191c32e89191626) (w 0x974116823305c6 0xb8449483550b4a 0x232c1ac86230c9a 0x2b2c25789111656)) (q (w 0x6ca12ec2c308be 0x246437682e30106 0x70c1cc83ff11de 0x9fc12e857d0c82) (w 0x124425789110272 0x89c41487cd1196 0x1af422f8b2b1596 0x6ce27e82c3016e))) (q (q (w 0x1e6412ec8f10cc5 0x1bb45c58b650eca 0x1af4004879314ba 0x245a13fc2c3016e) (w 0x24fc447881d0502 0x2d94414891905e2 0x57413f825b0636 0x1af400484cf0a5e)) (q (w 0xa061cd82c3016e 0x9fc48c825b16c9 0x2444086816711c2 0x91405b86bd0502) (w 0x14ba13fc39b0726 0x238408681210232 0xb9448c82770556 0x1b4037824704fe)))) (q (q (q (w 0xe541eb8647045a 0x91432682e10726 0x20ac47881bc84ff 0x20720dec2c30d7a) (w 0x9c4178858d0fd6 0x22b42c98b8b0d2a 0x1400481bd0f32 0x19fc00642818586)) (q (w 0x14bc1bb83790372 0x414243817905be 0x246413b82ab11c2 0x9041a4828105ca) (w 0x1b4037824b048e 0x191c23a8a4d045a 0x1b7438682e10732 0x9fc49486230c9a))) (q (q (w 0x2474234824d0802 0x41627e82450366 0xd3427980d10501 0xc6c41c888d105e) (w 0x96c40e882101da 0x297417888e102de 0xb0c28780091232 0x23c404b81bc81a3)) (q (w 0x3445c587990373 0x211c03840d18586 0x48608c80fd0242 0xc6c120cd3f1051) (w 0x4844888167095e 0x246413b82ab11c2 0x2dc170823305c6 0x484086424b8586))))))) (q (q (q (q (q (q (w 0x246413b82ab11c2 0x92c068813305ca 0x4141cb86430ba6 0x11a412684011252) (w 0x13f412281b3123a 0x143c08486231246 0x28449640d185c2 0x4162e985d111c2)) (q (w 0x29740de87991715 0x21b4510410d8012 0x271c32e41219656 0x16ec18e8d53137e) (w 0x1041c483830b3e 0x8cc0388121123a 0x8ac086822d047a 0x137c28085250a42))) (q (q (w 0x1c3417087610eb2 0x2dc00286dd0d7a 0x2b2c24c83ed0c9a 0x114c1618245044e) (w 0x24a4068842b06ae 0x4ce0a3822a8243 0x2c4c48b85ef0245 0x8cc48882e10b7e)) (q (w 0x193432381208367 0xb8c48c81b3045a 0x2dc0998227021a 0x2b2c24c84ab095e) (w 0x91406883ed08a6 0x2428780050586 0x6ce13b80b88243 0x17bc0268c570245)))) (q (q (q (w 0x54415682cf122e 0x246413b81210366 0x43411982e303a6 0xb840048911044e) (w 0x10ac122850f0d7a 0x2b2c25784ab0932 0xfb422981330586 0x13600280b701a2)) (q (w 0x248c48882190731 0x34638087031256 0x17ec0b7876716c9 0x25c05b86bd133e) (w 0xb0c5c5879911e2 0x26fc01485c30aae 0x2c1c05b80d107da 0x2044433826f000a))) (q (q (w 0x23c438987150956 0x1c1448c8b8b0f32 0x43635e86e50586 0x434090c2c30371) (w 0xb8c1728b8b0f32 0xb8402687051232 0x143c0048106809b 0x9bc24c8acc821b)) (q (w 0x48e35e8a5d04fa 0x18540b581110281 0x73c0e586790776 0xb8c48c8277007e) (w 0xf9c49483990246 0x71c31d863900e6 0x32d428780091256 0x2d4c06381330eb2))))) (q (q (q (q (w 0x1dcc086845307da 0x1405b830d0586 0x1343b1875b09be 0x1c2086c6dd05c2) (w 0x297401f8073181e 0x25c2091c6dd1232 0x1cc22f81b98022 0x31c22880e51582)) (q (w 0x1d7431f863b03f6 0x34427e84af022e 0x1af4170892b1246 0x1dcc3b182c3016e) (w 0x9bc17282e3061a 0x2e2c408879b14de 0x13408687051232 0x2a9c0e18928837b))) (q (q (w 0x126406380cb052e 0xa45f883a301ca 0x6f41f6845317c2 0x9bc4088a6f10ce) (w 0x1b9438289191716 0x134186810d0d5e 0x1af41708005016e 0x9a45d2404d8dba)) (q (w 0x5bc619410d87be 0x13409641bd82c6 0x24bc026c0091262 0x1a3c3498cbe83a7) (w 0x311c4b88015081e 0x2bb407584f50a32 0x201210cc2af1116 0x286449242278a06)))) (q (q (q (w 0x14602882248457 0xe6430884cd13c9 0x34e2122c779196a 0x8ac491424b8ef6) (w 0x351457a872a849b 0x1d64396848504d3 0x184426c89e484fb 0xa064d984f484ff)) (q (w 0x5fc39584c50dbd 0x2b64495417f8ef2 0x2410c428f924a 0x29bc40486c5016e) (w 0x5c4408889b10ce 0xa5613887c28433 0xa02152c8db1841 0x19e2140cc47006e))) (q (q (w 0xa9e14b81cf0396 0x8aa154c2610119 0xb8400481d3150e 0x207415288288457) (w 0x297417881730066 0x172446a40338012 0x26b400183f103ce 0x1e5c69082191776)) (q (w 0x27cc03c88670f66 0x9bc5b288091022 0x1b1400280331716 0x2dc07580e50272) (w 0x2b414a85928007 0x90c18d8829127e 0x24a437a8bd68067 0x8fc4f188091696)))))) (q (q (q (q (q (w 0x24ac056827307e2 0xc3cb8d2114ba 0x3ac019823300f2 0xb84004813901ca) (w 0x140e986c5016e 0x32542ed86548007 0x51c2ba8519124e 0x16fc178839900c6)) (q (w 0x2514401881d03b2 0x230400c808111a2 0x24441198a7b05a6 0x1a5434b82711232) (w 0x128c18d826d0d22 0x164c5c58aed093e 0x20ac44b80ad14c2 0x1f3c49f8949114e))) (q (q (w 0xb8400187cb0f9a 0x74c54386c5016e 0x5ec15440038012 0x9a413f805305ae) (w 0xa9c351827717f2 0x39407580c70062 0xf7c36f85071432 0x140c3ac86390732)) (q (w 0xce59486db0eb6 0x246400e8c1b069d 0x2e2c24884a304da 0x24fc4538a610b26) (w 0x1ddc49580330f9a 0x2dc17080030ec6 0x8ac00481d3150e 0x18741328d268007)))) (q (q (q (w 0x2e3c44784c7001a 0x244448b891903de 0x1224038405385c2 0x3f401f81c90396) (w 0x18e15581f1055a 0xb0415f82b700a5 0x74c5438003056a 0x932001c9230012)) (q (w 0x5c4492405388ba 0x2454380530006 0x248a001c2e103a6 0x2a1c17080031432) (w 0x1422001c00903a6 0x122c0aa813b00be 0x1b743bc875b0eb2 0x17e13b82ad11a2))) (q (q (w 0x1d640f8c77b0a11 0x2304031813b0ec2 0x6fc13b86dd1422 0x1d62031c8d1007e) (w 0x4ec12c896316de 0x8660048a87122e 0x1d6451e815503e1 0x86458a86470ec2)) (q (w 0x17c49580631222 0x2a1c46882ad01da 0x6cc13b86dd0012 0x27820f8c03f037e) (w 0x122c0e382198dbe 0x4ec01788e1124a 0x1de43ad875909be 0xbe36e8009150e))))) (q (q (q (q (w 0x126c07185df1289 0x229c43d83a3169a 0x207c3d088531292 0x1e3c5698829105a) (w 0x96413882430636 0x245c017892b13e6 0x7c416982d11222 0xa6401f81cf0396)) (q (w 0x74c36282e10012 0x32c06383ed0856 0xc22980b701ca 0x267c23d82a0805f) (w 0x2eec46a85450316 0x219c5fb87970746 0x2fc45668079102a 0x9bc5b288091022))) (q (q (w 0xbc48c82e31716 0x4cc36280e501d6 0xc229800507da 0x2074178402f816e) (w 0x26fc18d80810466 0x252441585931716 0xbc3e687cf127e 0xfb409986c50012)) (q (w 0xc05b8453000a 0x17c2e98646805f 0x193c48e405f91a2 0x339c36389c3124e) (w 0xe542e88061125a 0x1c10c892b0c8e 0x5540a580710a12 0x4ec47080a10916)))) (q (q (q (w 0x72c02f82d305a2 0xd5c0e681cf037e 0x101c0d9803f1252 0x17f42b2405f8856) (w 0x22fc0c682030afe 0x267c1c8819d00ea 0x1bd437b829b128a 0x24a4493853b11aa)) (q (w 0xb8432689e31836 0xe12050c26f000a 0xe6414b83b3039e 0x1cbc39685cd0d46) (w 0xe1428f838681c7 0x6360e782968277 0x282448b81a10415 0xb5a101c11105aa))) (q (q (w 0x249c10183990c3a 0x27942ec85cd16ba 0x38c09d818d0d46 0x24ac3bb8925196a) (w 0xd6c18e891d0142 0x30fc4df83a30692 0x1ff44a880310922 0x2fc4566886b10ce)) (q (w 0x2024408880f156a 0x24641718b8b04de 0x2d4c06380cb00be 0xc2c3ad875909be) (w 0xb8436e802f0ec6 0x74c54386c5009a 0x141f681330012 0xbe00180b708a6))))))))) (q (q (q (q (q (q (q (w 0x2b3424888c50e51 0xfb405b826d0d46 0x3e40f840a188a6 0x2a1c4888919175a) (w 0x2b5a071c42b0012 0x1de400e40f98ef2 0x1494236401d8c9a 0xe141c387610eb2)) (q (w 0x193c66089090c46 0x18c487890d0926 0x6341ab81b5003a 0x101c13b81b3007e) (w 0x7636e842b150e 0xc1c16082b701c5 0x74c170802f056a 0x35c02f402f8006))) (q (q (w 0x38e21582d3175a 0x249c48e86c7008d 0x62c5fb80bd064a 0x235423d85390542) (w 0xe8c5dd831d096e 0x21ac4338747137e 0x2044566887f102a 0x9bc51187971012)) (q (w 0x38c48c82e31716 0x1d6c3ac84df0a02 0x2444492877b196a 0x2a1c362804d05c2) (w 0xfb4099800903a6 0x2dc0018453000a 0xc140b8816f02ce 0x1452001c6dd005e)))) (q (q (q (w 0x18744f2402f912a 0x642026c4cd008f 0x79408a811700ea 0x2c40b3879d0fc6) (w 0xc004893080eb 0x1e7403a80ea8007 0x2c408a40758162 0x9bc56640e382ce)) (q (w 0x4ee3e781e48267 0x74e49789d91249 0x248c50b8a071249 0x245c12c8d4083e3) (w 0x30404b86628407 0xe642678ba8812f 0x249210cc7570c72 0xeec299422b88ba))) (q (q (w 0x9361ff8ce4847f 0x14c2068c77301a1 0x2502136cba708de 0x1c0410c42958b7a) (w 0x256c0fe84bf0732 0x34450b429b82ea 0xa6c57840d18ec6 0x248c27e80d105fa)) (q (w 0x24943b189110dba 0xa6e3b9892b0eea 0xa961ed86150439 0x86610c84bf12b5) (w 0x86205ac0b5170d 0x1d6c31f82f902ea 0x1d544a042198eae 0xac638282188553))))) (q (q (q (q (w 0x1ab41ff8da9190d 0x32411684510896 0x256c299819307b6 0x2b2c24884990956) (w 0x19341aa86dd08be 0x57418984fd0efa 0x8b6001831502de 0x24445c582b11231)) (q (w 0xac63be8829127e 0xac418a81630459 0xc27e891d0536 0x71a116c9230dba) (w 0x1b741cc8af10e02 0x282c27c83db0567 0x57415cc5310a6e 0xc56583150922))) (q (q (w 0x10ac23784530efa 0xe62164c407045a 0x2c4465a816b099e 0x2e2c48c870505ee) (w 0xb2e488877d0dba 0x32c192870f18b9 0x2f841d18b8d09e2 0x219c219843914f6)) (q (w 0xb2c404881110d6 0xb24494891d0696 0xfb428786bd0012 0x1405b822d08a6) (w 0x247426f8a208593 0x209c43582b11252 0xb2a158c22d0dba 0xb240b180cd1016)))) (q (q (q (w 0x2dc11684530562 0x29ec0408592845b 0x9244c588130e66 0x95447b88f10f9a) (w 0x24ac04b84fd1656 0x58c18986bd1246 0xc220831502de 0x8c44c5408188be)) (q (w 0x1af44958255012e 0x20404bc1630882 0xc18a8313123a 0x24aa040c44106aa) (w 0x298460580190a22 0x20a469f84ab127e 0x8c648e8019816e 0x1b7411684410102))) (q (q (w 0xf8427e8db08103 0xdfc33c422d8efa 0x2bf41cc8b690c2a 0x9444888193122e) (w 0x13e41f085370626 0xc540ae877d174e 0x124424c84ab0006 0x8b449184531596)) (q (w 0x64e001831502ba 0x5aa124c77d1645 0x24640b5c70505ee 0x24fc69f8b8b0922) (w 0x64e05b81931052 0x344116817715e1 0x3da068c9111246 0xcbc0008bf102c6)))))) (q (q (q (q (q (w 0x213c3c387db106a 0xa414f853b0a82 0x1c3c0b5891904de 0x26fc1d184910932) (w 0x204440a886717c2 0xfb422982cb1012 0x2dc0c9892901a2 0xd6435e8003000a)) (q (w 0x3c52740d18102 0x2e2c0c3878d1232 0x1e6463180ad0b26 0x95448b81211316) (w 0xc54189893502c6 0x293c48b41218006 0x2464288800f033e 0x25745308b8b0182))) (q (q (w 0x10040908829127e 0x2dc49184fd08d2 0xc5404b8312801f 0x144204bc4410006) (w 0x20a449f8949038a 0x114c56584ab012e 0x1af4488892b001e 0x344007c0b70882)) (q (w 0x11bc15c40818102 0x71a060c77d177a 0x304457889190e0a 0x1244060815d02ee) (w 0x244448e845f1596 0x64c36e8003080e 0x249a060c0810c76 0xb2c51c8811191a)))) (q (q (q (w 0xfb4215891d06a6 0x34604080c10536 0x10cc29c834915a1 0x14cc48c84df0052) (w 0x1244387815d02d6 0x20ac1288be10622 0x1e6457f886b10ce 0xb2c1f088091022)) (q (w 0xa6c1f680d108a6 0x1df400280b70182 0x30604086bd0006 0x95433181c30105) (w 0xc4c24c84ab02c6 0x117c00c8acb062a 0xc495800f123a 0x66220857d0d7a))) (q (q (w 0xa2040c0810182 0x20409640298dda 0x20e02083848103 0xc52040c081125d) (w 0x256a060c1710eee 0x91457884f902ee 0x180413f86dd0732 0x2272068c4d113ca)) (q (w 0x24aa0b5c6f50dee 0x932068c08101a2 0xf741cc816b130e 0x14c429985cd089a) (w 0x286427e8af10522 0x134428786dd0e1a 0x76c23d899e830f 0x5ac14e829f03be))))) (q (q (q (q (w 0xfb42298be10746 0x58c0b781871246 0x245c12c831102ba 0x24543870d0006) (w 0x2054433882b0a1e 0x9bc40488110f32 0x279406889191716 0x92c2688b1b05aa)) (q (w 0x1b1405b80090102 0x47c0ad40d19222 0x123c22583550232 0xc44063863b0cd2) (w 0x8425d83ff0a06 0x249436f8b2902e2 0x2454380031256 0x24543872d0dba))) (q (q (w 0x1e644158a6f13ca 0x200448c8b8b1022 0x32f20c3c0d10102 0x1e406580cd0746) (w 0x8457683ed0622 0x24944918171157a 0x9bc3628003122e 0x29bc3cc882b102a)) (q (w 0x8ac4088867016e 0x61c0c9cb8b1012 0x1cb440082d51232 0x3440048081150e) (w 0x144c1e1808c830f 0xc4426f803104a2 0x4940938bd501d6 0x5fc49e8b2902e2)))) (q (q (q (w 0x124436e892b124a 0x5fc0c98d7e824b 0x225409288931256 0x124445388290f9a) (w 0x2dc068822b030e 0xc0408009150e 0xb4c17b827c824b 0x30449241278dba)) (q (w 0x2e2c3cc882b030f 0x4940e2c0031232 0x240408a87024e 0x24aa068c91101a2) (w 0xd2c19741258ef2 0x18942c682351982 0x20d441e81b51252 0x251453d803f0366))) (q (q (w 0x9c40638ad30f2a 0x3ac00986950d2e 0x164c576849f0042 0x229c3e780ad14c2) (w 0x20ac4ac893f1292 0x5c406088271052 0x4940e282f7124a 0x1b14068877b0456)) (q (w 0xc0408005016e 0x27841df83988103 0xa542de802d0c72 0x98c1f38a0b08de) (w 0x9b427c850100e2 0x3464af8314805b 0x17642fa8a3513c1 0x19bc0a6823e845b))))))) (q (q (q (q (q (q (w 0x18ec2d98d370eba 0x2d14222423587b6 0x9163088b08847f 0x20c403a82530621) (w 0xc7448b840b10d2 0x59c00183c1031e 0x168c204424b8162 0x176430689270646)) (q (w 0x93416d824a849b 0x256c48e814d010a 0x10ac25781110492 0xbf436e84fd17aa) (w 0x2ca41f38da31252 0x285c17b89190dda 0x24840f0424b925e 0x252420680a907de))) (q (q (w 0x1f3c14e815f03ca 0x20a441588150fba 0x1af40588003104e 0x28d2054c6ed095e) (w 0x24640c78917051a 0xd520c7c2510cf2 0x63a0f0c44b06f6 0xef4054831105b6)) (q (w 0x444001824b0776 0x20425780b102ce 0x1b7427e8bd50856 0x2ca41f3807305fa) (w 0x24bc50b82f71232 0x443d6424b8736 0xc44075811704a6 0x20c43ce87e300ea)))) (q (q (q (w 0x1a5c13a840d10d2 0x59c001839b0496 0x24bc25786bd0162 0x2ca4039842b0102) (w 0x92e50b82f71232 0x45c063813b0fbd 0x63c33c804503c2 0x12bc058816704a2)) (q (w 0x45c1d587188277 0x20a405487dd12ba 0x12bc35e80b102ce 0xb6c09d40a98dda) (w 0xa720c7c92f0222 0x23dc40a8075045e 0x63c2ec871911d6 0x59c00180a90622))) (q (q (w 0x1cc21584af0d7a 0x63e49789190dda 0x31c11fc23f0895 0xffc0c7869710c2) (w 0x24bc040824b0732 0x368c36e84fd17aa 0xf9c50b82f705fa 0x16f457b418f9652)) (q (w 0xa4c4de424b8726 0x534125839907fe 0x117c29a852d123a 0x2ca41f3818f089a) (w 0x1b7427e8bd5142e 0x8bc2e28222831f 0xc4414e815f0e32 0x2a440a87dd12ba))))) (q (q (q (q (w 0xfbc3e587cd00e6 0x21840f280710d2e 0x1d7406380d50c7e 0x2c40b3800303f6) (w 0x2f5421584af0d7a 0x1c0c37286dd09fa 0x24720fdc7051232 0x4ec587824d0492)) (q (w 0x1b9435684af04a2 0x1c0c1cc83db0e0a 0x24a436e84fd17aa 0x2040fd875305fa) (w 0x2a44a48a9e8277 0xb7409d83111052 0x2bc43a980731606 0x59c088800303f6))) (q (q (w 0x24bc25786bd0162 0x1c1448c842b0102 0x13f45ea87030732 0x1c0c1cc82350dba) (w 0x2a636e84fd17aa 0x3540bc80890495 0x14d429689bd123a 0xf6c054844d08be)) (q (w 0x63c35687030732 0x13f45ea80810222 0x73c08640898dba 0x9dc01f8141038e) (w 0x143c0b3811105ee 0x114c43080c70dba 0x204497892307da 0x1eb2054c92b0112)))) (q (q (q (w 0x2a9c10088d504ea 0x246437680f31536 0x32c42f839b0152 0x1e407183ed10c2) (w 0x4400188310622 0x45c229879d01d6 0x248c5f088690fc6 0x24bc25780b10d7a)) (q (w 0x2241b9808102ce 0x166a054c9291256 0x4ee36e8b1105ee 0xeac3d68aa7177d) (w 0x1bb40798a9b0402 0x24a4054813b1232 0x2184065885f06e6 0xc4403c80e307da))) (q (q (w 0x3ac00880031062 0x1f8c08b84530f3a 0x2244918be110d2 0x12bc05886bd1256) (w 0x2a60408167125e 0x1bb433a85d91535 0xbdc578891907ce 0x1b74054863b0eb2)) (q (w 0xc44128845307da 0x248c5f088691062 0x2c435e892b0112 0x2040b3892f095e) (w 0x8bc3d840a98006 0x13c13a87a9053a 0x246410083ab0f5a 0x2a437287051536)))))) (q (q (q (q (q (w 0x3ac08b80790022 0x20c43ce87e30622 0x217c43480cd102a 0xfb42298be110c2) (w 0x1af425780891246 0x2c40b38003125e 0x252a044c92b0102 0x12f465a89e50c26)) (q (w 0x9844a540a98dba 0x1ac1f387590cea 0x1b7c58e82b30c72 0x2454382450dba) (w 0xa3c05480810222 0x204088892b0112 0x167c4f040898a1e 0x1b7457881c68153))) (q (q (w 0x33d42c88bca8283 0xffc247810b04f6 0x2bc43228758831f 0xb5a0e7c6dd00e2) (w 0x8060e181fb807e 0x24645f082f701f5 0x20a437286ed1292 0x12bc3b9831501a2)) (q (w 0x59c001892f0d7a 0x9540c840d18162 0x1e6c18881e501c6 0x229c40888290f9a) (w 0x2c40b380031716 0x1cc2e687290922 0xbdc57886471232 0x13f450c875705fa)))) (q (q (q (w 0x2a1c32686dd0856 0x24040808901a2 0x303c02681fa81c7 0x9a432686470732) (w 0x245438759196a 0x124409940fb8dba 0x173448c872903f7 0x2d4c06380fb020a)) (q (w 0x101c3ac875b09be 0x1b7405881670222 0x20404480d1150e 0x248c1f683730012) (w 0x66c22d40fb81c6 0x26fc66180eb0656 0x32c4a488a30f9e 0xc445a988291056))) (q (q (w 0x1d5c327825909be 0x191c4768927122e 0x101c1ca84a1009a 0x1b7405881670006) (w 0x2240688a870c9a 0xdcc49480090102 0xbf4071892307da 0x41607d8af100e6)) (q (w 0x16020cdc6091295 0x916040811109f2 0x4141228b590ead 0x1b7439689e50bb2) (w 0x2240688a870c9a 0x3ec17e80090102 0x3ec17b891903f6 0x2c4071892307da))))) (q (q (w 0x6b468440e38102 0x2e2a07dc2d7044a 0x4161888829127e 0x53404280fb0e55) (w 0x14d432385cd0ba6 0xf8c27e84010eae 0x248c17e82f715e2 0x117c2298053123a)) (w 0x1b7408880e3089a 0x2240688a870c9a 0x71c0090102 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,696383),(2,119),(4,127),(7,631421963886660943368616902684),(12,631421964108129958644188413980),(13,72845344589580282275070092),(14,147285464718838258407850328433494697210094115671338353118033444884),(15,14648101971933110878212),(16,153938138144790),(19,125357748953229),(20,37783285817029995511898132),(21,9003002018649834406021),(22,5192928280800945829994851951034528),(23,125733008043305150890836000),(25,381158791419957118544722867611388220801044),(30,8449599696988303597725),(31,140200283259030),(33,9408979022454189686972),(35,77380661434358719961473197),(36,1139536614907355337),(37,633898146196772226004193689756),(38,77380661434358720297017517),(40,71333117390393272100331653),(41,77078356178938273341292629),(45,619038028730648479348733223060),(47,347130056165918134353443748756085193482260),(49,5172640922156814148690814986068118),(51,9335178535358053064861),(52,222654191878160),(58,8782511165947943057881217894711325),(61,4132291374184401190921),(62,106390194929471083826782225),(64,1148552051102810140),(65,8560226109437932765329),(67,126449676263495),(68,77380661393815870705934396),(71,77380587593330432696459301),(73,1261056276323065875),(75,11806997139809997856828),(76,2587198177238821402233338765096357209603153949),(80,42540427933789897862919113067851325500),(81,945843343459516563),(84,77077913394049356821307497),(85,9335083947122031624356),(86,169330495422483),(90,7971828808524395942688838511771666),(92,127006345150614),(93,1531277205459083293),(94,3726638666391285547013),(95,7969952811029311627421),(96,1441214009675595836),(98,1053966022695551133),(100,4132291374184401190928),(104,633902378433287518552123211805),(113,77380661393818627068305468),(115,38083487868849825916346381),(122,386607625934602947442883108186377607593996),(124,9408979020803512574109),(127,75566055071195379098968221),(128,4132291373084822454288),(130,3136225748696829394976),(131,631424986201160440897220640854),(132,9408965508353349124182),(134,9445818460806594273425),(141,107598678076772488548261924),(144,792329080868089049133099950140),(145,42540468498584016856035558084435099678),(146,141304359002224),(147,77380661434362020106821789),(150,15033409621),(153,27808540860944496229572628),(154,792376530542399079339147018271),(155,5349762965652340097028),(156,1261056278403473428),(157,9445881516150522216635),(160,1148555360108028048),(162,279807093454564129783513694244),(164,8302007727799349387421),(165,122606016749714),(168,14362566807),(169,42374213577179614782784782005397602416),(173,7674750846158937096241),(175,85837127663796649277497364),(176,557139516457655171958430761117),(178,32039854976014855776124937),(180,106390195055573523063570461),(181,6896326311549321842825740188614676),(182,1441220606745362461),(185,1441214009675579409),(186,123706736386205),(189,15033704604),(191,77078356178967970356625565),(193,31133566520765790011596820),(195,1441275033644679228),(198,1108013614189920406),(199,2843685335725877328339875977555634475003789468),(200,387334858533429264),(201,67707741879548650650558492),(205,77078356120416224043049116),(210,2535571103424877847793002120101892),(213,66498483964537087903039633),(216,37388878324713950592900686921234817106),(217,127006345224342),(220,2656538328690782740489),(222,567488191557623841),(224,3246897192743880261640),(226,1008908578696372284),(227,77078245480487479248666768),(231,9445881521098726817936),(232,21270183535851543029125133690326188080),(233,15385719587730870468628),(238,1031449124338835657),(240,74357535124988017411506326),(242,1261056279879852054),(247,102815948365981),(248,77380661429858416855097430),(249,564539348152596593198838022180),(250,1873550777004507156),(251,56826376503412194704334981),(254,633898146196781227154322202769),(256,9408879913021186736278),(257,1157519670690709553),(260,5192928280800945839005349472354461),(262,14160674900),(264,619044377030187124733630783666),(267,633902378027459208861950918813),(268,5192928283521803781960503555219613),(269,1148550411634393254),(270,631425289023118374929354588333),(273,70730203705302985696591888),(275,9408979008708549238941),(276,609135718633583256971215593650),(277,15033114709),(278,631422266118003268033027350573),(280,97025152362019674462527548),(282,77380661380308377943130317),(287,74357424422005577017344150),(288,11843386224799486803988),(289,4722762832625424138245),(292,9408924968811891450057),(295,20771398479258716757117045040199385092),(302,8518921553606541061477226678460446),(305,16174686366),(320,32154463440493660401572159488797844210853353865225),(322,169328817504276),(325,576522881488756765),(326,4612140932571246993428),(328,9408979023553500029150),(330,9445818464106471563409),(338,77078282351448832303800493),(339,633899657944414607844620779670),(340,633902378027490735709817921681),(343,220455168622608),(349,68010194762983572092723348),(350,1053966022494265489),(380,140200551866512),(381,4722636725237982691348),(384,1031445275377049801),(399,454911396825079867),(404,5192923331761572853466408125366472),(438,812122821726079750339444654148),(446,14056941457252817453091),(454,1072176064188650928680621785108),(465,102762974708232082422341652),(474,1261127197574561797),(476,1153061708111863998),(483,32156938825935116556159698609514964321845406597150),(507,14647120165776485146642),(517,12544200349672429617172),(520,1139538264443338925),(521,633902378027508749007809142960),(523,8707894648615906992292),(528,990910679573102740),(530,8560320691627646886052),(532,1085497818029531354),(536,1139539913710534820),(544,16107184253),(545,636378257774015594384877756566),(548,111229993524735998929010736),(551,1126026915805307090),(552,118209178165392),(572,316950433490434823809145470993),(576,126941712488478997090025498),(578,9445881518899032973502),(582,846786653651262990050518360095),(592,1148557008570163405),(605,1153061708313092311),(657,1148549312122929356),(675,139103724937389),(678,1148548761561784510),(680,38689795687281382587236397),(687,56494482003045594499138172182635757572),(691,13134568226422339960868),(701,1062977070777794724),(707,114856807863562183597981756),(709,111527760786504077349011494),(713,169330495422514),(714,140204578652364),(726,77380661380308376332140689),(767,77380661380310577234706608),(771,1148555359436914863),(783,968376734759157907),(813,1769970181376983044),(822,8449622213886928822429),(832,255041944922859833042944573460),(837,316950432973885457347759194148),(844,130568490055422470280331314),(874,124825760334823710345732118),(879,139104396091610),(887,40545916536407217510339082344980774948),(907,14020102025498287898684),(909,1044961021926809733),(921,3449173),(931,103367511432038939215175702),(935,3925266028517702059357660664317983352045174807),(952,114852565058374337016070204),(962,3689546993468761587716),(964,216056316706820),(965,27202085455049552476389380),(966,218255339962372),(967,220454363217924),(968,220459195646028),(971,224853215133712),(972,3449141),(973,3514653),(974,3547417),(979,3350793),(981,3219725),(983,3350797),(984,213858098855952),(985,215507366297616),(988,14757800630218742456338),(990,15052948535398095282194),(992,124826092304153396034289690),(993,3172993119559591542788),(994,3252503),(999,3449113),(1001,1139514622123278364),(1006,3416349),(1008,1126003273486426285),(1009,3547421),(1011,12550824068),(1020,3416365),(1022,3481901),(1023,3547437),(1033,3547445),(1034,3383611),(1037,3547451),(1041,1139536614571597997),(1042,1139532766214004890),(1048,3547457),(1051,3252549),(1053,9445872493554614640766),(1056,3449161),(1057,382846105064546326),(1058,633902378359572664730294550702),(1060,217710416576588),(1061,32040076413534074370097180),(1063,224307486343244),(1064,124826092376219787239112746),(1069,127243944051482240049889330),(1070,1139536612960870563),(1075,3514709),(1077,3383639),(1079,3449175),(1082,3252569),(1085,3481969),(1087,3219805),(1091,216061149134924),(1095,1126002722790940816),(1101,3514721),(1106,3449189),(1107,15384998937023700500500),(1110,3449191),(1111,1769939395051405316),(1112,15385147566806989766692),(1114,986391133604241540),(1116,1130522268021661844),(1118,980563363789814064093692657693),(1120,8080529691580627828893),(1128,140200350539946),(1130,124826092412252981700476978),(1133,26642636804),(1134,8707876629818814046348),(1135,8449599696438547857609),(1136,140200283291802),(1137,75566940582470409327886514),(1142,15302557813),(1149,765085634516765142389776416804),(1151,9408920472909785120959),(1174,1148552060566388923),(1177,9408924974859943682249),(1178,1441222257086545965),(1179,1032474637598514423531754258452),(1180,871548476862213607912668135453),(1181,871548477452536439868466921501),(1183,3416373),(1184,9445818464106941522065),(1185,9445872513899808170197),(1186,3911115109376611991556),(1187,139103926231261),(1188,3416405),(1189,1148522921024913564),(1190,14020912675081622954029),(1191,139103926198485),(1192,3481957),(1193,2924853),(1196,3383655),(1197,77380144799411771899379857),(1198,3416445),(1203,169333179768852),(1204,3121461),(1206,1387177411485253677),(1208,2656538328690782707716),(1212,106389641527147773028802592),(1213,9076798002144061595846),(1215,576494841190711325),(1217,75566940623001156706517139),(1220,8043699253277296402579),(1221,26575487009),(1223,1873567817757229088),(1224,21270183535851542438757256940415844384),(1225,1139531116745236628),(1226,316950433269051371977819160608),(1228,1085486270942593169),(1230,1544805044959182880),(1231,3911115109377417396240),(1234,7859114700806403817619),(1236,71335183677958597983772873),(1237,1022438076189417620),(1244,3219739),(1246,9408839395470833500310),(1247,12544308435513730695188),(1248,85838345315523856779345932),(1255,563003834994483236),(1257,8560320698775009566884),(1258,2596457951153642076648368861839408),(1261,1711438235534327867),(1264,77077913394053208400593041),(1265,1148557009375518910),(1266,9445881522748867313884),(1268,77379554481080115716653200),(1274,1736821),(1276,871570238670763887947879743520),(1277,106390194929469434022330395),(1280,77379554481080115515695264),(1281,4612194985114704683038),(1287,9335025397028340605076),(1288,1126003273486295197),(1291,9445881521098324631742),(1292,9408979025751650787518),(1293,76473265985269511482540165),(1295,8707908163813708046537),(1297,26307051553),(1298,1130524467246309524),(1299,14020102025497213894707),(1301,9445881516150992011439),(1302,5132068668962635903513352436334749),(1307,860289793879400594),(1310,631423777755086811763161129138),(1311,13577312604388730871825),(1313,169332575789092),(1315,134705745551558),(1318,9076811514592278274246),(1320,1053968221517553861),(1323,1040457422299799716),(1324,1139531116543770772),(1325,122607426191521),(1326,4648863265240255807504),(1327,1387177408062660644),(1328,169330495422500),(1329,37783433390988083753091120),(1332,70730610069672442763862229),(1335,3514649),(1336,119859250946199),(1337,128655344099495),(1338,9261256435132012273865),(1340,9445818463005819084976),(1341,1531272257522516036),(1343,7221379649562506678158901750562836),(1345,12544240887016878317597),(1347,16980598910),(1348,13134568225872584286281),(1351,77380513734289947086135456),(1356,114852675792889672457035836),(1358,76473228902608187870650501),(1360,8302034752697192112285),(1363,3800475185030400983044),(1364,4722929488354578153517),(1368,1107989973884387465),(1369,169332575789076),(1370,35062095666024686528135176),(1376,35061062603310666243801096),(1378,1531279404348096585),(1383,77078245471474781429055651),(1385,213857293451268),(1391,1441214009675579437),(1394,32156158460481401055048560388250043296984716279828),(1399,911162558709718157058575507504),(1400,17114325136),(1401,2064501),(1403,77380144830936419401334960),(1406,77380661380310575825158317),(1409,9445818464105129156753),(1410,70371965698077),(1414,8892375604548789969060),(1416,1148550411903049915),(1417,1058450378587480221),(1418,1058450378654703789),(1423,9224227824150619988131),(1424,97318457417886),(1427,93394020850040255082283034),(1428,9445881521099398373520),(1430,77380661308244735987212448),(1433,10478313637148706947092),(1435,9445881521099733712991),(1437,9335151509363249078445),(1438,5192923331760982463072209833967816),(1439,32038231518424479794610180),(1443,16980549732),(1446,12544308441011288948765),(1447,75565759788165166951448727),(1448,1053968771944571051),(1449,292182262275129503884385632276),(1450,35666890770368059739914260),(1451,117658348609685),(1454,139104127590618),(1457,9003096604688644874404),(1458,4722888932865234698260),(1459,1107989973883478039),(1467,4787228084364564846807963481251985),(1468,73752592536779443454361757),(1469,1932127259175682068),(1472,2535581007852477025574502607257628),(1477,20670226491),(1479,918838790138994845),(1480,9335178527112722612397),(1485,462804624399432962835866693401405840130068),(1487,14610298719827390717986),(1489,477431043625213956),(1494,9224227824150619857043),(1496,33852616394546051947937801),(1498,218263997005828),(1501,123322977940653436698058772),(1507,68613477031630573636182156),(1509,9408938480160462266546),(1510,72846488485888829802291340),(1513,3726688208735562776580),(1514,9445881518900375281886),(1517,1783483732595449925),(1520,12544308438262644121620),(1521,1040450275608436883),(1522,77380144857964064948994206),(1524,73753367372096930460573892),(1530,77078097811945552831226054),(1531,3209940653101562331140),(1532,1466500),(1534,77380661308244186231382176),(1535,77380144799408472895103136),(1539,583965419778733641545224476661479385595924),(1540,7221379650771543236786418746949652),(1541,1878047778757181500),(1549,9445872508951536042110),(1558,348491517940618170127999490393093551030304),(1563,1022571721747150195846537592854),(1565,9003002018649968648388),(1568,22971287808256118655918084),(1569,97021019827457707723063328),(1571,871548477452536443167740338208),(1572,238052052525092),(1573,11806492736650054336557),(1574,29319956398876568391630864),(1578,38085332673869283452133399),(1579,114852675792886373922201660),(1583,762606125262379546705643307012),(1585,218273728667684),(1587,32040113316027771239383056),(1588,8032775076166156840081529150119996),(1589,114852675792886372445421597),(1592,11363716822491222917155),(1594,63306836308852665708635613541940985860),(1596,1441220606745346096),(1597,114852675792886373519163437),(1598,6247269378149413296156075102437380),(1601,9445818464106941120593),(1602,9445881521099398504607),(1603,9408965510005838848215),(1609,633902377437140877206304964765),(1611,63140926257734657162267600567106945028),(1612,9408852906269715611846),(1613,8032705751522923705994622194294816),(1614,1044931881580167207),(1615,940927521867928831971775971348),(1620,9224371956933029175443),(1626,9445881518899301408958),(1627,1261056279074570245),(1632,108203214796077944535818278),(1633,107598678099293235598630948),(1634,1148535565274398871),(1646,1039908322795348160554021232672),(1651,68010305578557651431817352),(1654,980563363789814067391758082108),(1657,106390194929469984315351057),(1658,122060220711059),(1660,1603343596663906349),(1661,3579060210200505368605),(1664,2892085),(1666,117108861280405),(1669,15504023750),(1670,15369551974),(1674,128657961754837),(1675,11400664367031531569212),(1676,77380587633871627247648941),(1678,139104127500461),(1680,3173047162755119988752),(1681,77380587633871627650687164),(1683,8707709976289488380037),(1689,596758434008528268658766020756),(1694,940927521867928831970702229524),(1695,15385161086951720714260),(1696,141295700803680),(1700,9002979499001893167261),(1701,130307497607341),(1703,68010268680586249578479773),(1705,138554573095021),(1708,9408979025752724644060),(1716,37783101318061310030888987),(1719,8560226109437932273733),(1730,121504357056540),(1735,9003002018649834406067),(1738,1148557008301646037),(1743,74357461315493724436447433),(1745,9408965510005369086167),(1746,9445872513899673854140),(1748,1148550412171428044),(1749,9408979020804788035797),(1753,9445746392767196111008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1445055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a42d38323126d 0x9642348311123a 0xf7449389170a5a 0x176427e84a1009a) (w 0x63c1cc40fb93ca 0x2bc417b82ff01f6 0x13f43ab86411432 0x1d5c32089470dba)) (q (w 0x80207dc6dd09fa 0x20ac3e781e5018e 0x13448b82590622 0xc088816701c6) (w 0x3440048a870e5a 0xee20a6c0810112 0x13e40a683990336 0x2a1c396811101c6))) (q (q (w 0x22406889e50012 0x16d448e414d8102 0xc449381d7063e 0x2ad410f85470386) (w 0x9444fa82d704de 0x2c40b38111080e 0xbdc48c81051232 0x1cb44f2814d0eb6)) (q (w 0x38c07d89230dba 0x2240688009150e 0x20408881670162 0x4cc48c41058006) (w 0xe641dc814d85ee 0x41424884cd097a 0xc07d892307da 0x2a1c05881670222)))) (q (q (q (w 0x24040808901a2 0x133429140fb81c6 0x13f4526852d0eae 0x248c578835107c6) (w 0x117c2298053123a 0x1b7407180fb089a 0x20404480d1150e 0x20a40b640898012)) (q (w 0x2c4001892f03a6 0x154c5e540e3924a 0xa8c51b800b04f6 0xffc281848f0eb6) (w 0x279460d86010dbe 0x1f32005c6dd0e5a 0xc407580fb914e 0x4161d883bd011a))) (q (q (w 0x59c203850309b6 0x4440bd822b0162 0x24ac59489250946 0x20404480e3150e) (w 0x4120b6c2510012 0x94425180b102ce 0x11cc1ba8678820b 0x63e4de844b03c2)) (q (w 0x63c06380fb03c9 0x101c082839907fe 0x128c0bd822b0162 0x4440058b29124a) (w 0x38c5438bd504a2 0x1b7400480810112 0x9464e858c81f7 0x56c1c280610692))))) (q (q (q (q (w 0xc74344891d0082 0x22cc2058b4d1506 0x94c29d807510d2 0x199c48b88ed124e) (w 0x184c308860b0cd2 0x5b43ab862301f6 0x2c40b3840704a2 0x2494251817b0456)) (q (w 0x2ca421589290dba 0x38c543892b0016 0x2404081110112 0x1864538828804b) (w 0xc01280758622 0x128c11580b102ce 0x960408089124a 0x45c54480cd0371))) (q (q (w 0x1f8c4a881e501d6 0x95c43488650f3a 0x249c48b8be104a6 0x306c2ec861311da) (w 0x59c004840713ca 0x2494251822b0162 0x3ee040808901c6 0xe541d880a1054d)) (q (w 0x142426d82ff02b2 0x24ac36e84070906 0x5343ad40a19246 0x44411580b10142) (w 0x38c54389250946 0x1b7400480810112 0x9449180fb07da 0x2472050c92b1252)))) (q (q (q (w 0x21944cc89511512 0x249c2428be115e2 0x176430586df11da 0x128c05880fb0142) (w 0x1b7404080e3124a 0x101c23689291256 0x941ab89230112 0x2c40b3800300ea)) (q (w 0x22449284a30456 0x320c28940258102 0x2a0c39988970b66 0x211448e8329124e) (w 0x98c31d84a3080e 0x321417e875709be 0x24ac01289e30c76 0x2a1c492822b02ce))) (q (q (w 0x24040808901c6 0x18418a40258dba 0x249425180250eee 0x8ac05881670006) (w 0x29e2012c0810112 0x12bc69f406187ca 0xc54414877b125e 0x2c4001876302ce)) (q (w 0x249425188a680eb 0xc5441480750456 0x1d8c05881670006 0x96012808100eb) (w 0x367a040c2410629 0x256a044c6a10d36 0x2860ba81fd018a 0x2f5434e89110282)))))) (q (q (q (q (q (w 0x2c6012869b0efa 0x316350869b047d 0x8bc2e283ab133d 0x57c188871901e6) (w 0x23c414f829d022e 0x1e6440a879b1056 0x2e2c13788091022 0x1cc17b89190dda)) (q (w 0x2c40b384af00e2 0x9435c8003016e 0x285c31f80c502ae 0x1df427e8da3190e) (w 0x2c609680250d3a 0x244400782310241 0x342071c92b0882 0x34c062407580ea))) (q (q (w 0x24ac03a801901c6 0x13f4058870d004a 0xc8c4214019825a 0x24444938249123a) (w 0x24bc05086c7128e 0x1c4063869b17aa 0x285c0ab8c870c7e 0x1a746d180c50efa)) (q (w 0x302c0fa40b189fa 0x24742238323018e 0x1a6c203847306aa 0x34605b89250d42) (w 0x38e28186df0825 0xe414f87a71775 0x15ac247832b01da 0x176439286df04de)))) (q (q (q (w 0x944071818f1232 0xcc18880c705ee 0x219c4a8882b0042 0x203c3cc881514de) (w 0x70453088091022 0x3441ac83e5011e 0x1a6c20389290a76 0x1b1c49381710d42)) (q (w 0x1ae44928b2900e6 0x2c4115864d024a 0xc00c892f016e 0x19c2010c0250d3a) (w 0x20ac18882510b66 0x1b7c48c8b8b0f32 0x18ec4f184bb05ee 0x249409281710042))) (q (q (w 0x2c43268003125e 0x24ba010c0250032 0xa4c50c4033968e 0x13f434e80c5125e) (w 0x6740d1855e811f 0x2b1453f8c0907de 0x2044407886712a2 0x117c19185a71716)) (q (w 0xbdc495891d1232 0x23c044892f1432 0x2dc010869d09fa 0x22600c80250066) (w 0xe2047c1871255 0x15743d180eb147e 0x29ec05a81710ac2 0x24bc029892b124a))))) (q (q (q (q (w 0x68c48c8ac505ee 0x2b45c5869704e2 0x1f3c43d859314c2 0x20ac416893f1292) (w 0xcc044808f1052 0x1a7435c8003016e 0x8400c842b004a 0x863be82188033)) (q (w 0xe640d8860d054d 0x1df465a87590c72 0x1b4491845307da 0x14e0a083e700d6) (w 0x12bc48881770059 0xbdc48c81330922 0xfb4229806d00a6 0x101c49186cd0282))) (q (q (w 0x9434e869b0d46 0x1df438680b70032 0x10dc5b38584805b 0x4b2029c86b12b2) (w 0x3c118402d805a 0x248c2208075012e 0xb438680191256 0x1a6c3518052801f)) (q (w 0x3e007812c805b 0x137c03081831239 0x1de465a875b0dbe 0x35bc4df405384d6) (w 0x247443380410b7a 0x24645c5831f1022 0xf9c05b805305ee 0x188c01640538282)))) (q (q (q (w 0x1a6c3ad875909be 0x14c494402d8d3a 0x1a7434d86b906ae 0x3c49780250066) (w 0x2472029c0191246 0x246436f831f1266 0x278c14882f709f2 0xcc34d80530c76)) (q (w 0x248c007892f004a 0x14141cc40538032 0x26641c4807107b2 0x24740c68297039a) (w 0x18e45aa8183018e 0x1d6c3ac84df0c7e 0x244407c819280c3 0x9bc0998cfb0922))) (q (q (w 0xfb4007892f016e 0x249400c892308a6 0x184494407580a6 0x246417b89e306ae) (w 0x14c492846d00ea 0x101c49789230ef2 0x1434e869b0d46 0x640078033016e)) (q (w 0xb445a74053804a 0x33e448c891700be 0xb440488a11716 0x14351853b0b42) (w 0x248c22983ed016e 0x1a6c34e87590eb6 0x59c0d58910805b 0x5445ab8b5302ba))))))) (q (q (q (q (q (q (w 0x2e402fc923018e 0xee40e789470732 0x137c280802d1252 0x1a6c3518cb50eb6) (w 0xfb405b80050d3a 0xb63bd892308a6 0x1e9c0b3803901d5 0x1d1a030cbbb02d6)) (q (w 0x251406580f11736 0xa7c29f853d08f6 0x219c1d1806111aa 0x2f440a886b14de) (w 0xc7c09988091022 0x24640398b8b04de 0x143c01682f715e2 0xcc05b80050d72))) (q (q (w 0x3c4978003004a 0x114c1f680531256 0x72016c0191246 0x31c0d087d3063a) (w 0x2ec4df84910062 0x1f3c07580e514c2 0x256449f8949114e 0x20a4415817105ee)) (q (w 0x23c49281c5104e 0x24ac4918453005a 0x1435c8009125e 0x640078033016e) (w 0x24c40298003004a 0x24bc16180038012 0x340d68a9c801f 0x660f783991312)))) (q (q (q (w 0x2eb41328d270019 0x6430e82f7111e 0x2454382b5044e 0x246415f891703de) (w 0xc1608911056e 0x35c0314019801e 0x6417b8a11175a 0xb0415b89111232)) (q (w 0x3c5438003056a 0x2c8469340038012 0xab400681ed01fa 0x3e0f78bad0556) (w 0x6609780850255 0x85a00ec4f91541 0x6340864025854a 0x191c04e81b2805b))) (q (q (w 0x1b743ad87590296 0xbf414b403185ee 0x3fa019c6dd037e 0xc49840538a0a) (w 0x28ac64940038012 0x18e4a9811a80c3 0x249c2fa81a112da 0x16cc2dc891d1252)) (q (w 0x10a44f040758b7a 0x71c31c826b010b 0x15aa044c759196a 0xaa417c408f863a) (w 0x8638280210112 0x77450f86430c41 0x132c01e8c931402 0x2762328bf4812f))))) (q (q (q (q (w 0x2b600687e71305 0x2c62fa81a10235 0x7e14480a7003d 0x1a4437480b59092) (w 0x90c49f84a5092a 0x2de414899514c6 0x298c49f869112d9 0x1afc56f82591052)) (q (w 0x129405a40bb8bea 0x31ec38987170d22 0x2f637580b58d7e 0x82062c6f91ab1) (w 0xe7c42540218b72 0x1c4c62b86610dd6 0x20a4416895d10f6 0x2322068c9950636))) (q (q (w 0x31c48e89290daa 0x6342dd85af0cba 0x22b42c140d78b3e 0x19740e888cd0d1a) (w 0x342c49485a50696 0x35c04b891d06a6 0x17bc12c80d102ba 0x188c010892b0882)) (q (w 0xbdc50b87591246 0x247c36e811104ee 0x2bcc00282c70006 0x864928917125e) (w 0x19b4227835512f5 0x1b741fc846509fa 0x25043aa895a812f 0x16e40a980e382ee)))) (q (q (q (w 0x1b7439a864d0282 0xb8c0598c7c81e3 0x24d44b38a4302de 0x20c440981350636) (w 0x1c4c47588f7102a 0x11042f7825901f3 0x1bb413780f11256 0xb1c010891905b2)) (q (w 0x249448b892f15e6 0x1e345cf82068043 0x2cc05381990752 0x1bac1448a5f1096) (w 0x25743898c570d22 0x20a411e87f9127e 0xc4ca831b01a2 0x1972078c5ef058e))) (q (q (w 0x24a42d2834b0b16 0x248c48e83531a16 0x274c0d480ac81f7 0x35c38d80fb03ba) (w 0x5bc52e823d0476 0x1408880f102c6 0x2494001891f0d96 0x9dc14c85ef1246)) (q (w 0x1fc411c81e8815b 0xea43c68661040e 0x2cc0538199073e 0x1bac1448a5f1096) (w 0x1c4c38b8c570d22 0x1fe449f895d10f6 0x2b46258829105a 0x44439a829905ee)))))) (q (q (q (q (q (w 0x25c57982c70dba 0x17bc001891f124a 0x9bc07c40ad925e 0x17bc05689190dda) (w 0x843b18d410406 0x24bc57982c70e6a 0x15c5e64021922e 0x2ca41cc8a510c1a)) (q (w 0x2cc05a40ad8a06 0x1bac49f895d0512 0x2b7c53188290d22 0x1dd416385ef04b2) (w 0x340568cf4816b 0x1adc47183550a96 0x1b741fc8301089e 0x16e438d8bf90d96))) (q (q (w 0x2cc05388ae815b 0x4d44b38a430f66 0x94c40a88311026 0x298c47588f704ae) (w 0x1bb43ba82c70e26 0x341430f40d784de 0xfe4496854b001a 0xd7c01c40f18d96)) (q (w 0x226c21d80e90a32 0x23dc47a886b0f3a 0x1c4a07cc45711d6 0x139c3d080f9017a) (w 0x6645fb8c5f15a6 0xa2452f80b3014e 0x123452e40bd800a 0x21ac4188315189a)))) (q (q (q (w 0x1a5c38988eb11ee 0x1dd40b880050d22 0x1a3c24640f988ae 0xc543898c4d14ba) (w 0x1e64435882b11e2 0x94c07c80bd1012 0x5c400282c704ae 0x31e205ec4570eea)) (q (w 0x5c416380bd016e 0x264205bc4570eea 0x318c3488849092a 0x1dd40b882c714be) (w 0x3a41af83d4817b 0x221c0a188550876 0x145418a849514ba 0x29bc44d882b0a32))) (q (q (w 0x2024408879910d6 0x94c0ff8c67017a 0x5c400282c704ae 0x179422b80b50eea) (w 0x236c00f40bd8bf2 0x21243758c68803f 0x20a449f895d003e 0x17e405e8c790486)) (q (w 0x248c22b80b70bca 0xb1c39a829901e2 0x16e438d877502e2 0x24bc57980b51256) (w 0x2942078c003123e 0x341467a8d330a06 0x238c1aa854b001a 0xfe4180844f0d6e))))) (q (q (q (q (w 0x1c6c5fc86cb0dba 0x4d44cf40f98b72 0x1e6424a88151056 0x319c52189911012) (w 0xb1c12b825303fe 0x179413786ed0eea 0x7c63440fb8bf2 0x90c414893f12ba)) (q (w 0x248c22b80fb18f2 0x35c2ec85e501f2 0x24ac07889190dda 0x143c0b88775016a) (w 0xb1c001891f0042 0x8648b892f15e6 0x276c0cb8c4911ed 0x24ac48c85b916c6))) (q (q (w 0xe643ba80b501e2 0x132c26a84c3124a 0x1b2c4978af30922 0x161a05ac003123e) (w 0x15e447885b90bb2 0x259c0d487990aee 0x294421380a51a0a 0x1c1438187011232)) (q (w 0x8435586ad0dca 0xc48f86cb016a 0x245c4978af3058e 0x190415e80708043) (w 0x574494852f0c0e 0x188c06a80d10aa2 0x42400e89bd0406 0x119427e8a17020e)))) (q (q (q (w 0x44439a842b07f2 0x245c2fa82c7123e 0x228200ec2f7124a 0x46c1a580c7186e) (w 0x113448e8ab10b46 0x2ffc6d980b5811a 0x24a40ba83e700ae 0x18ec31f81410276)) (q (w 0x9643ac892b0c46 0x1b7439a82510406 0xbdc13b8925122e 0x81411b898a81e3) (w 0x20c43ff831b1896 0xb1c4a68c6311ee 0x312a07ec1a10bea 0x20ac102831b037a))) (q (q (w 0x3f440787990ffa 0x1cd400e892301e2 0x17d41638003123e 0x7614c89170342) (w 0x2ffc6d980b51251 0x5dc1f3826b00ae 0x50409d86230c76 0x1d8c22081f10eb2)) (q (w 0x1b7413b82f7003a 0x17d45798003123e 0x249448b892f0342 0x50403a80e2803b) (w 0x1d8c3b9844102a6 0x290c3cc88f10e26 0x246416c86ed04de 0x1b7439a8925003a)))))))) (q (q (q (q (q (q (q (w 0x6842fa8af3058e 0x247200ec917125e 0x119c074851906d6 0x51c18e8421089a) (w 0xc542b585650286 0x1e74452889b18be 0x2cc12b82531062 0x23dc47888f5014a)) (q (w 0xa1407e869504e2 0xc48f896d129a 0x5c40d085f5058e 0xdac1ea40578eea) (w 0x2b0205ac0e90a32 0x108419680a5002a 0x20dc05a844d08c2 0x221c424831d10aa))) (q (q (w 0x1bac25281430ad6 0x29740a386910d1a 0x31ec38b825704a6 0x23c463c83150e26) (w 0x29bc44d89511056 0x2044407879911f6 0x35c05b892300ae 0x740b887750176)) (q (w 0xb1c001891f0e6a 0x249c0d085f515e6 0x7648b892f0042 0x22946318bdb0ad5) (w 0x23c43e085171026 0x1a5434b88eb11ee 0x297409f81470d22 0x2aa438b825704a6)))) (q (q (q (w 0x35c2df8c79062a 0x20a444a81710eea 0x130c45889250732 0x247c24884cb09aa) (w 0x6842fa82c70006 0x14043a88be4816b 0xf6c51581750a66 0x1c4c3b1844100ea)) (q (w 0x290c492879911e2 0x24641cc826f01ae 0x1b9438287030e02 0x17d40d080b5003a) (w 0xb1c5798021124e 0x7648b8735125e 0x32d468588ff0521 0x2d74302835309f2))) (q (q (w 0x1dec4a180970092 0x135c06286f90dba 0x9dc17b8a2c8043 0x1992024c6f905a6) (w 0x247449483cb0b4a 0x2d61fc8301089e 0x2bba05dc03d08e1 0xce42b9891d0b3e)) (q (w 0x264c21089ab16ba 0x2d9452180a5032e 0x24a2071c7770d92 0x342c3308bf70c56) (w 0x24741a983cb006e 0x1ac44e940379246 0x3ac01b85bb11be 0x65c0cc828301ca))))) (q (q (q (q (w 0x652078c92308ae 0xd0400681bb0352 0x10844d586b507fa 0xbec0ec80a50846) (w 0x38c12180f1028a 0x2d449184570176 0x5c412c84d70d92 0x1f3c414893f0eee)) (q (w 0x2b7c416887b1056 0x2494001891f057e 0x1e4444184b8816b 0x1184623897908ee) (w 0x38e3bb81710006 0x247401e85bb1351 0x17642ef85f101c6 0x226c0248919016a))) (q (q (w 0x844928adf105e 0x1c3408880c51256 0x247c15f84d70df2 0x13e405040218006) (w 0x50436f860100da 0x247201ec77b0df2 0x1cc6208537076a 0x1c41cd83b31b66)) (q (w 0x1914280839902ea 0x1d643ad8cb50772 0x44418882e105ca 0x3102024c003123e) (w 0x159c32f839d064e 0xbf41dc40a18b4e 0x36cc5fe8c930732 0x18d4050891d08d6)))) (q (q (q (w 0x58c0b78797118e 0x77c0ed804902ba 0x330c10582051252 0x20ac01e892b04b2) (w 0x29bc3fe895110f6 0x290c408880f0f32 0x250c09385d91232 0x1b7408887350ef6)) (q (w 0x247c26b86c90df2 0x68436182bf0006 0x76412c8144807b 0xb4c02188d11256) (w 0xc48f84d70d92 0x247418e80828087 0x1c429d811b0ad6 0x199c281892906ae))) (q (q (w 0x1d6c4f1863f0cd2 0x1b7c3bc86f90eb2 0x46c0ad891c8093 0x2094494811f0232) (w 0x12ec281863b0cd2 0x1de439486df02fe 0x20e37c84d70d92 0xe12050c4711679)) (q (w 0x24a41ab853b011e 0x16f4422804107ca 0x1b7c1fd89270142 0x1be436487790e52) (w 0x10404183108083 0x12417082fd15e2 0x1b7c1fd805304c6 0x2b7c49587790e52)))))) (q (q (q (q (q (w 0x203c3cc89511056 0x1b7402189191486 0xafc26b86c90df2 0x24940b881a10d86) (w 0x247c0108927007a 0x4944f2403d8006 0x249c01e85d90bd6 0x7436484d70042)) (q (w 0x76001891f122e 0x2f2010c0d7016d 0xf60b886bf01f6 0x248c10684651931) (w 0x2f5468a4041923e 0x10e36d84fd0492 0x12ec5ea82350731 0x12631d86d909fa))) (q (q (w 0x3692041c46115c9 0x24a2047c6c91a46 0x16ec2d7891d0d02 0x39422c891c816b) (w 0x2ae19c80aa816f 0xf2c23084491859 0x1241aa40bd8eee 0x10ac48f80410086)) (q (w 0x326c408801e8083 0x1f342308c07196e 0x2bda021cd3f112a 0x12624284dd0762) (w 0x249c2fa8d1700ad 0x24742de80490602 0xb8418d82510086 0x2bc69f80811052)))) (q (q (q (w 0x245c16286dd15e6 0x1dd448f83f902ce 0x24ac02089250952 0x10e488892f0006) (w 0x29741c688f713b5 0x33cc1298c9b0322 0x225409c831b01ca 0x34fc04088290f9a)) (q (w 0x119c48e8af3015e 0x1dd42548043089a 0x1cd44958041124a 0x245c1628003123e) (w 0x24bc215891102ce 0x35404581788087 0x13f429684450a62 0x1244254892508ca))) (q (q (w 0xc6c414895d0e2e 0x10c12c87730bde 0x59c48b82c50dba 0xc48f83f91222) (w 0x25a44b34043925e 0x23d469e404993b6 0x2ccc3ef879b0f32 0x94c0248a5d027e)) (q (w 0x204414831b04ae 0x12a457980af1a7e 0x245c16287351a82 0x1d8c497891102ce) (w 0x2bc64f40578086 0x20a449f895d15e6 0x15c12c85ef0636 0xb1449780430ec6))))) (q (q (q (q (w 0x10e4888167122e 0x278c3ac8dab0015 0x1b7439a808f1296 0x237a005c6c90df2) (w 0xfe4041891d0156 0x24742d280bc80af 0x113c494805708ce 0x65c3e7887b1136)) (q (w 0x20ac416882f124e 0x1ddc56f828b160a 0x9646ca80af124a 0xb1436e800b1256) (w 0xfe44888167122e 0x10c37c8003123e 0xd543a7400b803a 0x113423380e5123a))) (q (q (w 0x249c0cb844f00ae 0x226c057828b160a 0x964415882f0f9e 0x1de4492892b15be) (w 0x1be400587630ef6 0x247c36e83f90086 0x59c48b82c50006 0x1bba005c01d1222)) (q (w 0xd140d083b70152 0x1adc29c8211124e 0x107c01584f917f2 0x5041f386dd0a5a) (w 0x246414689268087 0x124468a8b110bfe 0xccc6d482948107 0x14b420f804309f2)))) (q (q (q (w 0x50413583e70106 0x14b452d89e08087 0xedc03a89e91456 0x9bc20f83db151e) (w 0x1c0448c8d150732 0x10e02187050e06 0x46c49485b3148d 0xd5a045c91d06a6)) (q (w 0x22c054c9990b5a 0x684142880f12a2 0x504493826b0bea 0x212045c69d0d96) (w 0xf9c13585b90bfe 0xd6c1b08566810b 0x1422c81c10866 0x203c4a8880910d6))) (q (q (w 0x2a448e40ab850a 0x21449381a10156 0x8b4041852d09be 0xfec0a0826b07ce) (w 0x22c02183eb0d5a 0x10e48880af1246 0x8469f803d131d 0xb1422b87750952)) (q (w 0x2aca010c0af02ce 0x2464376826f164e 0x123c17082f701da 0x16e4042808909f2) (w 0x86a01ec1410dba 0x18c14240898386 0xf4031c9270342 0x9ac1f3822d0106))))))) (q (q (q (q (q (q (w 0x29445f4403d8282 0x20c05889268107 0x2acc03a880f12a2 0x1c0448c839904de) (w 0x1aac34e87050e06 0x8b4042806280eb 0x50401e826b07f6 0xd4c044892900ea)) (q (w 0x247c021846b123a 0x2bc0b382c50006 0x7c45e403d9222 0x20a40cf893f12ba) (w 0x7e2f7831b160a 0xf4495844104b2 0x1cd45798021124a 0x24440b38917058a))) (q (q (w 0x24bc0058923003a 0x3504101801e807b 0xf43b18af30042 0x245c1628735125e) (w 0x248c00e891102ce 0x11ac1a2401f8016 0x238432280308043 0x81467c81d91252)) (q (w 0xa1440787fd12a2 0x24ac49382590342 0x1d6436f8b5d0b9a 0x17644a582d7196a) (w 0x1b7426489430e5a 0x1be44888917058a 0x2d44470403d8d92 0x1b7c1fd848b125a)))) (q (q (q (w 0x18e44a789e51836 0xb5c3ad875913c6 0x1b7439a808f1296 0x262021c6c90df2) (w 0xdc4a585bb166e 0x25142df85df1b4a 0x3ac49c893b0196 0x1f3c43d889b01ca)) (q (w 0x20b44178199124e 0x2c1414582431056 0x24ac12c877715be 0xf449284570086) (w 0xc48f86dd015e 0x24440b38917058a 0x163201ec6f91246 0x19429c8625036e))) (q (q (w 0xe44e98929085e 0xd642dd8a570132 0x177c3d187e9006e 0x66406589450f12) (w 0x3940758927032e 0x2bc1458243160a 0x226c49c893b000a 0x20bc4ac87cf10f6)) (q (w 0x2b7c413882b105a 0x2494495845704b2 0xf43b1877b0ef2 0x59c0058923003e) (w 0x247c48b8911058a 0x274a005c01d0006 0x15e200ec5bb03ba 0x1c0c3808d4b14a2))))) (q (q (q (q (w 0x345200fc6cb0d56 0xf84235804b15fa 0x11f421b403784ce 0x1bb414f80f708fe) (w 0x244426582bb1232 0x6bc19c8b0c807b 0x132c03040438b7a 0x12e2de83e108d6)) (q (w 0x18626581ef02c1 0x18201bc04b006d 0x34646d2404b82ea 0x185400740638d92) (w 0x1c1413b82cf171e 0x3240538b64801f 0x17400d40659a42 0xa5c1cc81c914e6))) (q (q (w 0x2ca435787030e02 0x31c0a1806500e6 0x193435f86dd03f2 0x1dd40b8842b04ce) (w 0xb8c0018041124a 0x2c170800f1232 0x317c63889268037 0x20a405980ad127e)) (q (w 0xe6463c8b6509aa 0x1cc31c85030192 0x7e459487590eb6 0x1afc16186dd123e) (w 0x24943ba81710c9a 0xb8c13780030082 0xb84007891905ca 0x2ec456040658016)))) (q (q (q (w 0x4da03ac26f16ca 0x18fc00684510302 0xebc153867501a6 0x2cc0538427067e) (w 0x352448e8075014a 0x1c041cc84d50c2a 0x194357869d0e06 0x2464171801b05ca)) (q (w 0x1b740fc82e1001e 0x99c32686bf0586 0x5c448f83f90016 0xc02089250eea) (w 0x3e17b800e8037 0x171404880b3049d 0x290c4ed8713030a 0x257414e829f12ce))) (q (q (w 0x209c4148815127e 0x5c43ba801b062a 0x7e40018041124a 0x9bc37686bf0586) (w 0x6e005800f1232 0x50455a84571249 0x2d94064807300f2 0x9bc326800b03f2)) (q (w 0x2ac2032c2e505c6 0x234538810f013e 0x32d428080550252 0x504265817507ce) (w 0x1d6431f875b04ce 0x17409440758dba 0x14140aa814f0732 0x3dc40a82a08107)))))) (q (q (q (q (q (w 0x298c3ec85c5104e 0x324157899f18f2 0x1294041807100e6 0x115c4c88491092a) (w 0x2940538075124a 0x18e431f84df00ca 0x247c0fc87590eb6 0x1afc16186dd0006)) (q (w 0x248c13786ed0c9a 0xb9417182e10036 0x2c488800f1232 0x107c199891c8107) (w 0x2ad2042c44d08b2 0xb8c1378b6500f6 0x874104407b85ca 0x109c19983af08e2))) (q (q (w 0x21403d80a5144a 0x1c041cc84d50c2a 0x20c34e86ad0e06 0xb0c001891f03f2) (w 0x3c48c864d0d7e 0x244400d89230016 0x9e4016408385c2 0x1404682839916ae)) (q (w 0x1d6c0a080750c72 0x1b7465a800f0eb2 0x1c040128398805b 0x1dd44928cb5005a) (w 0xc48f82e10106 0x244400d800b0dba 0x11ec05981a4804b 0x1c4c0c285c50122)))) (q (q (q (w 0xa7c4b38a4313b6 0x205449f895d053a 0xb0c18a88271052 0x1d613786ed0d7e) (w 0x1d5427c8b030731 0x5dc1f3895b15fa 0x132c133802d0282 0x19d43a98216805b)) (q (w 0xe6430a82a507b6 0x99c01687030e02 0x1dd40128074805b 0x6c016892502e2) (w 0x7e4488800f1232 0x6e0058003123e 0xf7c08681d50119 0x18e4281839900b2))) (q (q (w 0x1c143ac875b1652 0x124040891905c2 0x24940bd87750952 0x99c16186dd0082) (w 0x1a5c34040258222 0x116415380c700be 0x4ec48e83e70c2a 0xdc68a81410a02)) (q (w 0xb0c0028003123e 0x1d6c26f86391246 0x1d6431d83571252 0x5a2016c2770dba) (w 0x12a422b8d3f112a 0x137c48c802d124a 0xb0c36e875b00ca 0x2bc01289230d7e))))) (q (q (q (q (w 0xc005801b02ce 0x1244042403785c2 0x24641cc804900f6 0x1ab438287030e02) (w 0x247c0fc80370d3a 0x248c32686bf0586 0x6c0b380af004a 0x2dda01bc0030016)) (q (w 0x18fc16d83990c2a 0x1d640a0802d0c72 0x1b7465a8267125e 0x20445bd82a68083) (w 0x259c042861507b6 0x1c0448c8d150732 0x1abc34e86ad0e0a 0x1dd44928cb50082))) (q (q (w 0x1b7448f82e1006e 0x2bc01289230222 0x2c497801b02ce 0xb449240378006) (w 0x2464254870505ee 0xb0c0fc80750102 0x6c0b380af004a 0x402016c0030016)) (q (w 0xa7414f831101de 0x20243cc88151056 0x2464376826f12ce 0x504020807305ee) (w 0x44432682c303f2 0x6c0b380af004a 0x1dd449280030016 0x1064978037005a)))) (q (q (q (w 0x1d4c07280c7054d 0x214408867514de 0x34544b3861507b6 0x1c0c38089190732) (w 0x1abc34e86ad0e0a 0xb43ba89250082 0x2bc0128923006e 0x247c133801b02ce)) (q (w 0x2c49786dd0006 0x10f405c86468037 0x9dc05f8b1300da 0x125412e4025911e) (w 0x1245b28799094a 0xb635f82c312ce 0x29c4087809f0065 0xde038817d0252))) (q (q (w 0x15140f1885111d5 0x1063768c570bba 0x113c493837d1531 0x1b43d986470f12) (w 0x135402e803700e6 0x1bb449586bf0732 0x7ca01bc91904de 0x9941128197035e)) (q (w 0x190c494807100aa 0x17e1dc85d30b9a 0x29405980a7006e 0x1bb417182e5005a) (w 0x141c49280251232 0x1d643ad8a170a06 0x110449582c30dba 0xc48f83f905c2))))))))) (q (q (q (q (q (q (q (w 0x29a454c8926806f 0xb43cc892511e2 0x1a2a016c2c312ce 0x11e42d387b30cb6) (w 0x2944041c9271aa6 0x29405980a7084e 0x135453a891d005a 0xe6413782e305ca)) (q (w 0x1c1438187011232 0xb0c01b869d0dca 0xfe449784411256 0x2cca01bc003123e) (w 0x1dc409f88f70fc6 0x145c12a865714ba 0x20a444a81730636 0x24942548d3f0092))) (q (q (w 0x1cd43ad8a1709be 0xb2042c2e10586 0x246417280490922 0x1b9438287030e02) (w 0xdc48880af010a 0x24ac36e8003123e 0x142201bc92f0882 0x1b403588c10096)) (q (w 0x1ae4478277059e 0xa4150818b03cd 0x1fcc50183f308f6 0x23c40348c570e26) (w 0x20243cc825b102a 0x144b3804916ca 0x9bc37686bf0586 0x61440d82a080d3)))) (q (q (q (w 0xfcc23d89cf0d32 0x22143c484b30a86 0xb0c00287970f66 0x21613786ed0d7e) (w 0x17646a981af0449 0x23541f982228113 0x1ecc3c485430082 0x344389825b11d6)) (q (w 0x97c12389290112 0x11044958071039e 0x22e49786ed0c46 0x29c4087809f0171) (w 0x1b40bb86470252 0x1d641cc805d0116 0x132c28789190222 0x1d6c2808cb5123e))) (q (q (w 0x24ac280805f0dba 0x1b743ad87590882 0x22e49789190dda 0x1ecc4cf80410f11) (w 0x5cc1e88c42811b 0x26442528495011a 0x29c045892508ae 0xb9403480a50166)) (q (w 0x2464376826f05c6 0xc48f81f900d6 0x24ac35f82c3000a 0xdc491892f0882) (w 0x1d6c26f87590c46 0x2382045c6dd05c2 0x1cc0a8807103da 0x246439a8a5d0246))))) (q (q (q (q (w 0x85446e80b680e7 0x6cc47082ad018e 0xe64323803100b2 0x9dc48880af0eb2) (w 0x1d6c2808071196a 0x5c07a40318dba 0x1663c889450fb2 0x31ac13884b104e6)) (q (w 0x257469f828918ae 0x2c1441487dd127e 0xb0c03982330636 0xca039c0af0d7e) (w 0x23613b81ed198a 0x315c63580171745 0x25740898289050a 0xe6c3e687dd127e))) (q (q (w 0x24ac35f83990062 0x1b7465a8911015e 0x44c3f188b2811f 0x89449380451982) (w 0xff40da81c911c6 0x23840a8814b007e 0xee42e985cd1252 0x4fc0388265011e)) (q (w 0xc48f850100e6 0x110449582c3000a 0x1d64311875b1246 0x244405786dd05c2) (w 0xfe48c808d04ee 0x12a422b8d3f005d 0xb94034402f815e 0x249401f807385c6)))) (q (q (q (w 0x22c48880af005e 0x1b740fc875b09be 0x24bc220892b0586 0xfe01b892305c2) (w 0xccc52880831239 0x29c48884d5084e 0x1a405280af0166 0xe6413782e305ca)) (q (w 0x1c1438187011232 0xfc34e86ad0dca 0x247c0fc80371246 0x110449582c30006) (w 0x11945964037925e 0x342c0438432807f 0x24741a983f308b2 0x17b40d7801d0966))) (q (q (w 0x23c454c8713124e 0x124404879910d6 0x1afc002891f12ce 0x20e49186ed124a) (w 0x120405c80851251 0x29c4087809f10de 0xfcc094843701da 0xe64111839b00ba)) (q (w 0x246437684cb000a 0x247c488892500c2 0x6bc2d08926810f 0x994044822503a2) (w 0x190c494807100aa 0x21c1dc85d30b9a 0x36406f878d0082 0x20c05280b3014e)))))) (q (q (q (q (q (w 0x1d6c31184df0a02 0x24ac35f82c30eb2 0xc240b781630882 0x1bb436e82e1196a) (w 0x288c43f898b125e 0x248c030891905c6 0x59c48884cb007e 0xdc0ae8171124a)) (q (w 0x12ca020c003123e 0x20e024808308ee 0x28c03881cb19cd 0x14cc01982971562) (w 0xebc5388181001a 0x109c094878d067e 0x20c05280b3014e 0xe641cd805d151e))) (q (q (w 0x1abc34e86ad0e02 0x288c43f803f0082 0x32d448c82e31316 0x244449284cb00c2) (w 0xdc0ae816702e2 0x1b74001891f05c2 0x24bc220892b0586 0x2bc2548080806f)) (q (w 0x13f448889250083 0xb0c001891f004a 0x9617b87050882 0x5c47080ed0225) (w 0x12c401889450ba6 0x204492827104e6 0xbc4bf8c6b0512 0x2340358911015e)))) (q (q (q (w 0x315c26f80251246 0x25743e787590eb6 0x1c1417b87dd127e 0xc5448c88291056) (w 0xc48f81f900ea 0x24ac35f82c30dba 0x6c01b892f0882 0x35a438940258016)) (q (w 0x20ac478829f0626 0x1244048799102a 0x1bb435f82c312ce 0xcc323402f84de) (w 0x29c4087827b0172 0x17c1cc805d0252 0x32d43ac875b0a02 0x2464376892b0dba))) (q (q (w 0xfcc0c4885a8063 0x1c4c12a8a0318be 0x209c4758a430626 0x1440c88150f32) (w 0x9bc37686bf0586 0xc202fc02f0166 0x1745788cb50b2a 0xa7c076812900aa)) (q (w 0x9bc01780a500be 0xfc48c89230dda 0x244449284cb00c2 0x59c0b1816f02e2) (w 0x110401b802502ba 0x24bc161801b1256 0x1b74001891f0016 0x144c6808ab28037))))) (q (q (q (q (w 0x247449384610d86 0x19c426f85bd0b72 0x2bf431c8bd50786 0x250c248894f124a) (w 0x1b24309826713ca 0x20ec48880af02ce 0x18c16889190e6a 0x96001891f0df2)) (q (w 0x26c211802114b1 0x32d44128a37000e 0x18241cc83fb09f2 0x132402689430c32) (w 0xb4439a883b0d92 0xe62003c6f900c6 0x86364894f008e 0x9945fc81ad00a1))) (q (q (w 0x190c2e880710d6e 0x141c01086090ba6 0x1d6436483f90a06 0xc636e86f90eb6) (w 0x5428c86590acd 0x25c444d89510346 0x2ad4408880f04b6 0x1b0c1ac8ab316ca)) (q (w 0x176430c89270142 0x253c01089e507f6 0x2bc0b382b50d92 0x9bc39a883b1222) (w 0xb8c012892b0eee 0x18c168891905ca 0x115c37c875b09be 0x249417080311246)))) (q (q (q (w 0x247c36e801b000e 0x892010c00b0006 0x45c1288197008a 0x204c3f1831b050a) (w 0x124428a889f1062 0x8430485d313ca 0x137c018892308ae 0x1b2417087590eb6)) (q (w 0x59c37c8063056a 0x1cd441d8911015e 0x247c00389250eee 0x6c012892b0006) (w 0x2fe2010c00b0dba 0x10c447180318682 0x18644f2894f082e 0x24fc55986c3124e))) (q (q (w 0x3044bf8829032e 0x1c49287770042 0x2bc48c80251256 0x18c48882b505a2) (w 0x6c37c86c91076 0x247c00587350dba 0x25a454c40078006 0x249c48c86ed12ce)) (q (w 0x6e23280970292 0x2462010c08d0095 0x6c491802100e6 0x2a6200dc2c303f2) (w 0xb8c172825b18ea 0x246406886ed04de 0x5244938d530c46 0x10ac23280970212))))))) (q (q (q (q (q (q (w 0x24bc35f82c3123e 0x96488850f05c2 0x235415083f301ed 0x26e401bc189030a) (w 0xa1c12d87b318be 0x205441888130636 0x9bc00288eb11ee 0x96c4ce8432807f)) (q (w 0x342c49480850696 0x1448e835308b2 0x17b4425847707e6 0x276c0018c570e26) (w 0x1afc49186ed007e 0x6bc00e40458586 0xfc3898d53008a 0x246437682e305ca))) (q (q (w 0x29c01289230042 0x247c488801b0166 0x24bc35f82c30006 0x12c4027401b8a1e) (w 0x4fc3d481150226 0x9cc0098a5d15a6 0x38412a825b04e2 0x1f8c18d82850512)) (q (w 0xb0c41888130f3a 0x8a2012c0af0d7e 0x440274045803a 0x297409f8113008f) (w 0x1982025c25504b6 0x394231804b06d2 0x20443d78a6f0f36 0x21d45608289109e)))) (q (q (q (w 0x1c5c45e86910962 0xc4938d531532 0x31ac62b88d3015e 0xb0c35f802511ee) (w 0x6bc022404b925e 0x7e414c82770096 0x10ac2878003123e 0x12c424e825c8097)) (q (w 0xb940248b650f32 0x13635f82c312ce 0x26f431180c70095 0xfe423284fd0212) (w 0xc48f87350856 0x13448c850f05c2 0x24bc36e801b015e 0x95412d8a5c8097))) (q (q (w 0x9462a831a80a3 0x2bc02682c31062 0x12c41388058804b 0x1f7449f8d3f0512) (w 0x14418d8b051052 0x1afc16180cb019a 0x247202cc0af009a 0x2d4c6a98459003a)) (q (w 0x24bc34886970e26 0x213c3d3803880bb 0x45422c83a90022 0x29bc3cd80e50226) (w 0x2bc56082891022 0x1c4c0d78d528023 0x51c008869100ba 0x247c12d8051027e))))) (q (q (q (q (w 0x2bc02680050006 0x23dc62b8c6b00b2 0x1afc16181f9004a 0x9cc0b24011925e) (w 0xa2425880e104e2 0x20ac49f8d3f0f9e 0x4418d8b051052 0x23dc62b8c6b00b2)) (q (w 0x2bc0258923004a 0x143c3be8d410036 0x1afc16181f90e6a 0x24bc00580070ec6) (w 0xa404a83f68023 0x249c494853b19da 0x16f402180c70886 0x23c403c891d01c2))) (q (q (w 0x324226846114de 0x1ec4088799092a 0x7e44b3804916ca 0xb0c0028003123e) (w 0x249400587630d7e 0x1bb400387830c9a 0x10ac17282e3125e 0x11dc44484f48037)) (q (w 0x33c03e851b0f8a 0x2cfa012c07f01b6 0x1ee415088d50a7a 0xa63c788150f16) (w 0xe3c4fd8b3f0541 0x10c493819d0052 0x940748461123a 0x290c064807900fe)))) (q (q (q (w 0x204c3ce889b0636 0x23dc47a88151062 0xc48f81f911d6 0x2cc137864d000a) (w 0x6744e74025814e 0x33b45e9878d07ee 0x12542ec80f9124e 0x276c3898491094a)) (q (w 0x6c05980a7004a 0xc48f87350856 0x24943b186bf0586 0xb94171892f0dda) (w 0x1e0c488800f1232 0xa600580070022 0x235431d8aa71251 0x138421684a50ec2))) (q (q (w 0x1f4074851b09be 0xc6c064807900fe 0x23d4418879d1136 0x140fc88eb11ee) (w 0x1d8c36e86bf0586 0x1934497800b000e 0x26ac2b9404388ae 0x12e36585b90176)) (q (w 0x65c0258c97124d 0x1afc38985d9124a 0x3a421689ce8097 0x18ec4948079154e) (w 0x32403e84df0ec2 0x29bc44d882b0636 0x12c14388110f32 0x276c24884a5092a)))))) (q (q (q (q (w 0x29405980a70086 0xa4491845700ca 0x1bb413782e305ca 0x7e4488800f1232) (w 0x1afc1618003123e 0x24bc00587630dba 0x1e0c326892505c2 0x317a014c0070022)) (q (w 0x9c400b8077027e 0xa1414489c11666 0x1afc16188130fc6 0x2cca00bc233015e) (w 0x20443cd89c101ce 0x5c47b8a270512 0x124414831b0466 0xa405784a91a7e))) (q (q (w 0xb0c39a8011124a 0x24bc00387630d7e 0xb403489228023 0x2a64057803e802f) (w 0x11945288923124e 0x2cc05388b9084e 0x34546a08017014a 0x1d8c001891f0a1e)) (q (w 0x1ab434e86bf0586 0x248a00bc3990dca 0xb0c03d801b08ae 0x1e0c32689250d7e) (w 0x246417182e5002e 0x4438187010e0a 0x2c0fc892f0ec6 0x3200dc0070e6a)))) (q (q (w 0x940698ced176a 0x11c4339842b031a 0xccc19f83af124e 0x244426a842714a2) (w 0x2bc05980a71172 0x99c30a801b014a 0xb9400b89250f06 0x1d2c48c839905c6)) (q (w 0x1b9438287030e02 0x44357869d0d5a 0xc48f81f90e6a 0x1d8c36e86bf0586) (w 0xb84497800b000e 0x23 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,85),(2,119),(3,2097407),(4,127),(5,2089132),(7,1148550408681398429),(8,140204644491296),(12,8117414155484147122321),(14,1031448024021803172),(15,9408970007006718304420),(16,77077322999153209982165149),(19,125357748953229),(21,9003002018649834406021),(23,38690238422627407691497492),(24,125908377182387),(25,140199679352982),(27,2531917621966005672655170117547117948945953648446435196946),(30,9442647296335548303907078100669696123418325076332278094147440662261448722),(32,38690238350569813720694813),(34,609135718633583256970343104676),(35,9887797121270329483273),(41,77078245363381793302241437),(43,263423250186357081848116402824552114390671330803712020),(45,619038028730648479348733223060),(47,6389275975583434459858834800492560),(48,8301994202705876484253),(51,9335178535358053064861),(58,4722929466911886770208),(65,31790047027180049340409268726712383305523759644692),(66,93545514276530473479594630169461759368213766999244804),(73,1261056276323065875),(75,77078245403917488819445917),(78,9408947486809692741830),(90,576949272520163857916286386196),(96,1441214009675595836),(168,14362566807),(198,1108013614189920406),(210,2535571103424877847793002120101892),(217,127006345224342),(251,56826376503412194704334981),(264,619044377030187124733630783666),(320,32154463440493660401572159488797844210853353865225),(322,169328817504276),(384,1031445275377049801),(438,812122821726079750339444654148),(483,32156938825935116556159698609514964321845406597150),(520,1139538264443338925),(523,8707894648615906992292),(528,990910679573102740),(530,8560320691627646886052),(536,1139539913710534820),(552,118209178165392),(675,139103724937389),(678,1148548761561784510),(701,1062977070777794724),(844,130568490055422470280331314),(962,3689546993468761587716),(966,218255339962372),(971,224853215133712),(972,3449141),(973,3514653),(981,3219725),(984,213858098855952),(985,215507366297616),(990,15052948535398095282194),(993,3172993119559591542788),(999,3449113),(1008,1126003273486426285),(1033,3547445),(1034,3383611),(1041,1139536614571597997),(1042,1139532766214004890),(1056,3449161),(1070,1139536612960870563),(1077,3383639),(1087,3219805),(1101,3514721),(1114,986391133604241540),(1128,140200350539946),(1137,75566940582470409327886514),(1174,1148552060566388923),(1180,871548476862213607912668135453),(1181,871548477452536439868466921501),(1183,3416373),(1191,139103926198485),(1192,3481957),(1196,3383655),(1198,3416445),(1203,169333179768852),(1212,106389641527147773028802592),(1221,26575487009),(1225,1139531116745236628),(1231,3911115109377417396240),(1234,7859114700806403817619),(1244,3219739),(1258,2596457951153642076648368861839408),(1261,1711438235534327867),(1276,871570238670763887947879743520),(1287,9335025397028340605076),(1293,76473265985269511482540165),(1297,26307051553),(1298,1130524467246309524),(1310,631423777755086811763161129138),(1313,169332575789092),(1324,1139531116543770772),(1335,3514649),(1356,114852675792889672457035836),(1369,169332575789076),(1370,35062095666024686528135176),(1383,77078245471474781429055651),(1418,1058450378654703789),(1423,9224227824150619988131),(1437,9335151509363249078445),(1458,4722888932865234698260),(1468,73752592536779443454361757),(1472,2535581007852477025574502607257628),(1480,9335178527112722612397),(1507,68613477031630573636182156),(1521,1040450275608436883),(1532,1466500),(1565,9003002018649968648388),(1571,871548477452536443167740338208),(1579,114852675792886373922201660),(1589,114852675792886372445421597),(1620,9224371956933029175443),(1627,1261056279074570245),(1646,1039908322795348160554021232672),(1658,122060220711059),(1666,117108861280405),(1670,15369551974),(1678,139104127500461),(1696,141295700803680),(1703,68010268680586249578479773),(1705,138554573095021),(1730,121504357056540),(1735,9003002018649834406067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1445055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x6bc041801f012d 0x23c43898d530bda 0x1afc48f89670f32 0x24bc37689251222) (w 0xdc44ea891c802f 0x10846a789270786 0x27423284fd012e 0x290a00dc4cb0dba)) (q (w 0x23dc40a8813006e 0x7e137800511d6 0x7404283531a19 0x1c4c6a985ed035e) (w 0x247c491801f13b6 0x1bb449286bf0586 0x289400d401f925e 0x29c3c6801f08ca))) (q (q (w 0x21fc00b80a50166 0xb8c4c58a231372 0x1843be89190dda 0x24444928d410996) (w 0x58c0b781710612 0x1cd4008815d02ce 0x1d8c1618003123e 0x46497800b000e)) (q (w 0x32dc4888c6b0349 0x2474491802108b2 0x1c4c6a9801d008a 0x1a441388273032e) (w 0x1b740fc8289050a 0x5e13b892f0d7e 0x294057805b1221 0x25743e78c57002e)))) (q (q (q (w 0x1c1413b82f7127e 0xc5448c88291056 0xc48f81f900ea 0x2c3b186bf0586) (w 0x35043be8011125e 0x5e39a80070a1e 0x2474478884106dd 0xc741e183711532)) (q (w 0xd242108d4f124e 0x27423284fd012e 0x1e3200dc4cb0dba 0xf452187d7030a) (w 0x23ac47b886b1026 0x1bb414e86bf000a 0x18448c826f0586 0x11ec5c0401d9222))) (q (q (w 0x744ed8c570e26 0x1afc161805f053e 0x29413786ed0a1e 0x246401780a70166) (w 0xc48f891100c2 0x1194512801a803b 0x37406f801d1246 0x1bb401780a501b2)) (q (w 0x244426580611232 0x5740b3816302de 0x1cd42878d41002e 0x1d8c1618003123e) (w 0x44497800b000e 0x3c0208910802f 0x1e0c0b880751232 0xb0c0088017124a))))) (q (q (q (q (w 0x1d8c00581f9125e 0x140c412400f800e 0x1b413281f68023 0xec0eb401782fa) (w 0x153445a84510b1e 0x84c10781c30366 0x208c59d85531a3a 0xab458a8b1f129e)) (q (w 0xbdc3f088d1125a 0x1b2437c82d104ee 0x7ac323401b87f2 0x9e40d38acf0442) (w 0x27e200ecd05023a 0x74211844d08ce 0x1e5c44d889109ea 0x2acc128825b1022))) (q (q (w 0x11d4008854d16ca 0x249c3048d1d0d86 0x361416a8b910e62 0x1be438687351222) (w 0xfe4215892b0d92 0xb9417182e1123e 0x43de8698803b 0x267c02786f50a7a)) (q (w 0x1eac08a8113094e 0x204c3cb87b30f36 0x2acc076825b1022 0x1b0c23a801116ca) (w 0x2e4439889271a3a 0x247c36486f903f2 0x9bc15b842b000a 0x25e424b82808003)))) (q (q (q (w 0x2acc55a88111136 0x118413782b702e2 0xac5fc8210803f 0xfa2010c3f91876) (w 0x8c32383c100da 0x34c21e800d0ec2 0x15e41cc86b3031a 0x106c42e84310af6)) (q (w 0x1be42a383010042 0x1622010c6db0d92 0xa5c49481b50b42 0x1adc0698be30a72) (w 0xac1a68bf90186 0x1e5c4ac8467107a 0x7c12d8809123a 0x5c43618b651566))) (q (q (w 0x247c1fc842b000a 0x82011c1110006 0x1cd40118927035e 0x1b6c49586c90df2) (w 0x7417282e305c2 0x5c448f801b1232 0x842010c003124a 0x7c36189270062)) (q (w 0x108c2138467123a 0x1b2437c87350042 0xfe436d842b1256 0x246400e82e505c6) (w 0x24940b8891f0036 0x151c32340218006 0x8c085892700de 0xc48f86c91952)))))) (q (q (q (q (q (w 0xe5c08889191256 0x33d4037810a8047 0x249c2a383550c8e 0x119c48e801f0d86) (w 0x442a680230846 0x1c8401083970a06 0x1b2437c87350002 0xfe436d842b1256)) (q (w 0x44417282e305c2 0x247c00d8919003a 0x1de43bd892502e2 0x238a000c0030ec6) (w 0x460d78a1b17f2 0x224408a80f3078d 0x20443cb879b1136 0x1b0c5b28ab304b6))) (q (q (w 0x1c7c2df8011124e 0x4248894f0e46 0x1cd417182e5003a 0x1de449586f90ec6) (w 0x10ac3bd892502e2 0x246415b83f90db6 0x6001891f0036 0x247401a813d0f85)) (q (w 0x119c07580e50126 0x249c0c28057089a 0x1b0c0cb829f053a 0x226c55982850cfa) (w 0x20bc40a893f0f9e 0x30441388291056 0x1de449587630002 0x10ac3bd892502e2)))) (q (q (q (w 0x246413782b70db6 0x6001891f0036 0xd140988053002d 0x1cc423380271a3a) (w 0x19c50784271722 0x2bc4888d8505aa 0xfe400d8001014a 0x247c36486f90e1a)) (q (w 0x28f2000c77b0006 0x2cec0d98d1d0c8e 0x2c54156894f02a2 0x1be416882770fc2) (w 0xa5a00bc6dd0d92 0x269200dc2790376 0xcec5fc800d0206 0x2de46828471084e))) (q (q (w 0x29bc07280c70036 0x1b0c1fd8ab31022 0x2e4439889271a3a 0xc48f86c905aa) (w 0x2494491845702e2 0x196400a85628037 0x10b462385190072 0x1bd429e80158d32)) (q (w 0x1e84072893b133e 0x1ec4537889b12a2 0x96c408880f1026 0x11d45b28ab3156a) (w 0x249c2ec8d1d0d86 0x247c3648b910e62 0x115c00281710006 0x63200ec26f056e))))) (q (q (q (q (w 0xe6200fc0b5018e 0x6bc20884250a92 0x11c435a8d8e8043 0x7e49185bb003e) (w 0x32a442084df19b9 0x341a5899306da 0xce41a0891d08e2 0x15ec010854b063a)) (q (w 0x6bc494801f0822 0x248c22b86c90a8e 0x176c00a401f924a 0x24e44cf86f50a7a) (w 0x25443d080e51276 0x204c3d88a6f1136 0x2ad412d8811101e 0x249c3618b651566))) (q (q (w 0x244400e8721003e 0x5c4001891f0036 0x24944918457000a 0x1613782b70ec6) (w 0x253c0d784170021 0x45c49d80468023 0x1ecc3cd889b0f56 0x2acc55a825b1022)) (q (w 0x4449386c316ca 0x12446c287230e3e 0x9bc17182e5000a 0xb8400b8919056e) (w 0x1c34001891f03f2 0x248c36e845702e2 0x24943bc892b0002 0x1d8c00786f90ef6)))) (q (q (q (w 0x5a002c00b000e 0x6143c2401185ee 0x1b0c00980cb053a 0xa1407580e50cfa) (w 0x205449f87cf1566 0x30441388291056 0x4448c82b704de 0xc48f81f9000a)) (q (w 0x115c0b887791256 0x249400580011246 0x16003800f0ef6 0x1c409581510065) (w 0x69c5e3401182fa 0x99400c8103001a 0x2fe435b801100aa 0x2964238833b0dba))) (q (w 0x34741fd80531326 0x24446c282d50e62 0x400280a5015e 0x1c3437c86c90ef6) (w 0xc48f8007001e 0x489310016 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h60 h91 h92 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u90 := (R u92 (R u91 (R u84 Z1422 84) 91) 92)
  have u96 := (R u92 (R u91 (R u84 Z1425 84) 91) 92)
  have u76 := (R u92 (R u91 (R u84 Z1428 84) 91) 92)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have good : Claims4 f s1445055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1092,(R u121 Z2106 121),Z2781⟩,⟨⟨Z360,Z3745,Z360,Z360⟩,(R u26 Z1293 26),Z2299,(R u57 Z2917 57)⟩,⟨⟨Z631,Z3884,Z631,Z631⟩,(R Z1603 u96 96),Z2418,(R u121 Z3142 121)⟩,⟨Z811,Z1865,Z2611,(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1123,Z2165,Z2803⟩,⟨⟨(R u65 Z431 65),Z3775,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1472,Z2341,(R u121 Z2933 121)⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,Z1724,Z2467,Z3199⟩,⟨(R u26 Z882 26),(R u37 Z1909 37),Z2648,Z3351⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3654,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1165 71),Z2217,Z2843⟩,⟨⟨Z484,Z3820,Z484,Z484⟩,(R u32 (R u26 Z1512 26) 32),Z2361,(R u57 Z2954 57)⟩,⟨(R u7 Z720 7),Z1758,(R u57 Z2499 57),Z3233⟩,⟨(R u84 Z950 84),Z1957,(R u37 Z2703 37),Z3401⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3708,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1212,(R u12 Z2241 12),Z2883⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z3855,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1553,Z2383,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u32 Z761 32),Z1828,Z2560,Z3263⟩,⟨Z1038,Z2054,Z2758,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1101,Z2138,Z2788⟩,⟨⟨(R u71 Z368 71),Z3753,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u26 Z1311 26) u28 28),(R u101 Z2316 101),(R u57 Z2921 57)⟩,⟨⟨Z644,Z3968,Z644,Z644⟩,(R u32 Z1614 32),(R Z2430 u103 103),(R u121 Z3150 121)⟩,⟨(R u1 Z821 1),Z1869,Z2618,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1127,Z2169,Z2811⟩,⟨⟨(R u12 Z444 12),Z3784,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1494,Z2345,(R u121 Z2937 121)⟩,⟨⟨Z700,(R (R Z4159 u60 60) u124 124),Z700,Z700⟩,Z1729,Z2478,Z3205⟩,⟨(R u84 Z894 84),(R u37 Z1914 37),(R (R Z2672 u20 20) u60 60),Z3372⟩⟩,⟨⟨⟨Z264,Z3665,Z264,Z264⟩,(R u71 Z1172 71),Z2221,(R Z2856 u103 103)⟩,⟨⟨(R u12 Z494 12),Z3826,(R u12 Z494 12),(R u12 Z494 12)⟩,(R u32 Z1516 32),Z2367,(R u121 Z2978 121)⟩,⟨(R u71 Z733 71),Z1765,(R u121 Z2519 121),Z3237⟩,⟨(R u92 (R u84 Z998 84) 92),Z2027,(R u37 Z2719 37),Z3430⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3715,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1224,Z2254,Z2888⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z3868,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R u32 Z1562 32),Z2392,(R u57 Z3110 57)⟩,⟨(R u12 Z771 12),Z1836,Z2565,(R u32 Z3268 32)⟩,⟨(R Z1049 u5 5),(R Z2062 u103 103),Z2765,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1107,Z2142,Z2793⟩,⟨⟨(R u1 Z392 1),Z3757,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u91 Z1368 91) 92),Z2329,(R u57 Z2925 57)⟩,⟨⟨Z652,(R (R Z3977 u60 60) u124 124),Z652,Z652⟩,(R u32 (R Z1627 u28 28) 32),Z2437,Z3179⟩,⟨(R u65 Z849 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2632,Z3324⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,(R u7 Z1135 7),Z2189,Z2824⟩,⟨⟨(R u12 Z453 12),Z3791,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1498,Z2349,(R u121 Z2942 121)⟩,⟨⟨Z704,(R (R Z4166 u60 60) u124 124),Z704,Z704⟩,(R Z1737 u33 33),Z2484,Z3209⟩,⟨(R u84 Z906 84),(R u101 Z1933 101),Z2679,Z3382⟩⟩,⟨⟨⟨Z285,Z3674,Z285,Z285⟩,Z1182,Z2225,Z2863⟩,⟨⟨(R u91 Z531 91),Z3830,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1535,Z2371,(R u57 Z3010 57)⟩,⟨(R u71 Z742 71),Z1799,(R u121 Z2532 121),Z3251⟩,⟨(R u84 Z1008 84),Z2031,(R u101 Z2738 101),Z3437⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3722,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2274 u76 76) u124 124),Z2907⟩,⟨⟨Z605,Z3876,Z605,Z605⟩,(R Z1579 u27 27),(R Z2406 u39 39),(R u57 Z3117 57)⟩,⟨(R u32 (R u12 Z777 12) 32),Z1845,Z2588,Z3278⟩,⟨Z1058,(R u57 Z2074 57),Z2769,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3593,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1113,Z2154,Z2797⟩,⟨⟨(R u65 Z415 65),Z3761,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2335,(R u57 Z2929 57)⟩,⟨⟨Z681,(R (R Z4062 u60 60) u124 124),Z681,Z681⟩,(R u32 (R Z1631 u28 28) 32),Z2460,Z3183⟩,⟨(R u26 Z869 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2644,Z3333⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3645,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u7 Z1145 7),Z2194,Z2834⟩,⟨⟨(R u26 Z457 26),Z3803,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u32 Z1503 32),Z2354,Z2946⟩,⟨(R u7 Z713 7),Z1752,Z2488,Z3221⟩,⟨(R u84 Z944 84),(R u101 Z1938 101),(R u84 Z2686 84),Z3388⟩⟩,⟨⟨⟨Z289,Z3701,Z289,Z289⟩,(R u32 Z1197 32),(R u12 Z2232 12),Z2878⟩,⟨⟨(R u12 Z547 12),Z3837,(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R Z1548 u90 90) u96 96),Z2375,(R u121 Z3036 121)⟩,⟨(R u71 Z749 71),Z1818,Z2548,Z3259⟩,⟨Z1023,Z2049,Z2753,Z3446⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3737,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u91 Z1276 91) 121),(R u37 Z2281 37),Z2911⟩,⟨⟨(R Z625 u5 5),Z3880,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1594,Z2411,(R u121 Z3132 121)⟩,⟨(R (R Z805 u76 76) u96 96),Z1851,Z2592,Z3292⟩,⟨Z1076,(R u121 Z2093 121),Z2773,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1097,(R u121 Z2109 121),Z2783⟩,⟨⟨(R u71 Z361 71),Z3746,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u26 Z1308 26),(R u101 Z2304 101),(R u57 Z2918 57)⟩,⟨⟨Z632,Z3885,Z632,Z632⟩,(R u32 Z1608 32),Z2420,(R u121 Z3143 121)⟩,⟨(R u1 Z814 1),Z1866,Z2615,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3612,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1124,Z2166,Z2806⟩,⟨⟨Z436,Z3776,Z436,Z436⟩,Z1476,Z2342,(R u121 Z2934 121)⟩,⟨⟨Z690,(R (R Z4144 u60 60) u124 124),Z690,Z690⟩,Z1726,Z2468,Z3200⟩,⟨(R u26 Z884 26),(R u37 Z1910 37),Z2650,Z3352⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3656,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u71 Z1167 71),Z2218,Z2847⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z3823,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u32 (R u26 Z1513 26) 32),Z2362,(R u57 (R u26 Z2955 26) 57)⟩,⟨(R u7 Z722 7),(R Z1760 u97 97),(R u57 Z2503 57),Z3234⟩,⟨(R u91 (R u84 Z952 84) 91),Z2011,(R u37 Z2706 37),Z3424⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3710,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1215 84),(R Z2244 u60 60),Z2884⟩,⟨⟨(R u12 Z568 12),Z3857,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u32 Z1555 32),Z2385,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u32 (R u12 Z764 12) 32),Z1830,Z2562,Z3264⟩,⟨Z1041,Z2055,Z2760,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1102,Z2139,Z2790⟩,⟨⟨(R u71 Z369 71),Z3754,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u26 Z1312 26) u28 28),(R u101 Z2317 101),(R u57 Z2922 57)⟩,⟨⟨(R Z646 u69 69),Z3974,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u32 Z1615 32),(R Z2432 u103 103),Z3155⟩,⟨(R u1 Z830 1),Z1870,Z2619,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,Z2170,Z2813⟩,⟨⟨(R u26 Z446 26),Z3786,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1495,Z2346,(R u121 Z2939 121)⟩,⟨⟨Z701,(R (R Z4162 u60 60) u124 124),Z701,Z701⟩,Z1732,Z2480,Z3206⟩,⟨Z897,(R u37 Z1915 37),Z2674,Z3373⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3666,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u71 Z1174 71),Z2222,(R Z2858 u103 103)⟩,⟨⟨(R u12 Z497 12),Z3827,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u26 Z1518 26),Z2368,(R u121 Z2980 121)⟩,⟨(R u71 Z736 71),Z1773,(R u121 Z2523 121),Z3239⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2028,Z2722,Z3432⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3716,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1227 84),Z2260,Z2896⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z3873,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u32 Z1563 32),Z2394,(R u57 Z3111 57)⟩,⟨Z773,Z1837,Z2566,Z3272⟩,⟨Z1050,Z2064,Z2766,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1109,Z2143,Z2794⟩,⟨⟨(R u1 Z398 1),Z3758,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u91 Z1373 91) 92),Z2330,(R u57 Z2926 57)⟩,⟨⟨Z673,Z3978,Z673,Z673⟩,(R u32 (R Z1628 u28 28) 32),Z2457,Z3180⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),Z2641,Z3325⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3620,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u7 Z1137 7),Z2191,(R Z2829 u39 39)⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z3792,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,Z1499,Z2351,(R u121 Z2943 121)⟩,⟨⟨Z705,Z4167,Z705,Z705⟩,Z1749,Z2485,Z3210⟩,⟨Z909,(R u101 Z1934 101),(R u84 Z2680 84),Z3384⟩⟩,⟨⟨⟨Z286,Z3689,Z286,Z286⟩,(R u32 Z1184 32),(R u12 Z2227 12),Z2866⟩,⟨⟨(R u91 Z535 91),Z3832,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1536,Z2372,(R u57 Z3011 57)⟩,⟨(R u71 Z745 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2537 u97 97),Z3252⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z2033 u39 39),(R u101 Z2742 101),Z3439⟩⟩,⟨⟨⟨Z334,Z3724,Z334,Z334⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2275 u76 76) u124 124),Z2908⟩,⟨⟨Z609,Z3877,Z609,Z609⟩,(R u91 Z1590 91),(R Z2407 u39 39),(R u57 Z3118 57)⟩,⟨(R u32 Z778 32),Z1848,Z2589,(R u32 Z3279 32)⟩,⟨Z1067,(R u57 Z2076 57),Z2770,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1117,Z2158,Z2798⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1462,Z2336,(R u121 Z2930 121)⟩,⟨⟨Z682,Z4063,Z682,Z682⟩,(R u32 (R Z1632 u28 28) 32),Z2461,Z3184⟩,⟨Z871,Z1905,Z2645,Z3337⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3647,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1146 7),Z2195,Z2837⟩,⟨⟨(R u26 Z459 26),Z3808,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u32 Z1504 32),Z2356,(R u57 Z2951 57)⟩,⟨(R u7 Z714 7),Z1753,(R u57 Z2490 57),Z3230⟩,⟨(R u91 (R u84 Z945 84) 91),(R u101 Z1939 101),(R u84 Z2689 84),Z3390⟩⟩,⟨⟨⟨Z290,Z3703,Z290,Z290⟩,(R u32 Z1202 32),Z2234,Z2880⟩,⟨⟨(R u12 Z550 12),Z3841,(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R Z1549 u90 90) u96 96),Z2377,(R u121 Z3037 121)⟩,⟨(R u71 Z751 71),Z1822,Z2551,Z3260⟩,⟨Z1025,Z2051,Z2754,Z3449⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3739,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2285 37),(R u57 Z2914 57)⟩,⟨⟨Z626,Z3881,Z626,Z626⟩,Z1595,Z2412,(R u121 Z3136 121)⟩,⟨(R (R Z807 u76 76) u96 96),Z1852,Z2593,Z3293⟩,⟨Z1080,(R u121 Z2096 121),Z2776,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3550,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1098,(R Z2112 u97 97),Z2784⟩,⟨⟨(R u71 Z362 71),Z3749,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u26 Z1309 26) u28 28),(R u101 Z2310 101),(R u57 Z2919 57)⟩,⟨⟨Z635,Z3886,Z635,Z635⟩,(R u32 Z1609 32),Z2424,(R u121 Z3144 121)⟩,⟨(R u1 Z817 1),Z1867,Z2616,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1125,Z2167,Z2807⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,Z1487,Z2343,(R u121 Z2935 121)⟩,⟨⟨Z694,(R (R Z4150 u60 60) u124 124),Z694,Z694⟩,Z1727,Z2469,Z3201⟩,⟨(R Z887 u20 20),(R u37 Z1911 37),Z2653,Z3353⟩⟩,⟨⟨⟨Z247,Z3661,Z247,Z247⟩,(R u71 Z1169 71),Z2219,Z2850⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z3824,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u32 Z1514 32),Z2365,(R u57 (R u26 Z2956 26) 57)⟩,⟨(R u7 Z723 7),(R Z1761 u97 97),(R u57 Z2506 57),Z3235⟩,⟨(R u91 Z958 91),Z2022,(R u37 Z2710 37),Z3425⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3712,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1220 84),Z2250,Z2885⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z3861,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u32 Z1556 32),Z2388,Z3105⟩,⟨(R u32 Z768 32),Z1831,Z2563,Z3266⟩,⟨(R Z1044 u5 5),Z2056,Z2762,Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3566,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1103,Z2140,Z2791⟩,⟨⟨Z386,Z3755,Z386,Z386⟩,(R u26 Z1313 26),(R u101 Z2320 101),(R u57 Z2923 57)⟩,⟨⟨(R Z647 u69 69),Z3975,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u32 Z1616 32),(R Z2434 u103 103),Z3158⟩,⟨Z833,(R u37 Z1875 37),Z2620,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2183,Z2815⟩,⟨⟨(R u26 Z450 26),Z3787,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1496,Z2347,(R u121 Z2940 121)⟩,⟨⟨Z702,Z4163,Z702,Z702⟩,(R Z1734 u33 33),Z2482,Z3207⟩,⟨(R u84 Z902 84),Z1931,Z2676,Z3375⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3668,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2223,Z2859⟩,⟨⟨(R u12 Z500 12),Z3828,(R u12 Z500 12),(R u12 Z500 12)⟩,(R u26 Z1519 26),Z2369,(R (R Z2998 u90 90) u124 124)⟩,⟨(R u71 Z739 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2525 121),Z3245⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2029,(R u101 Z2729 101),Z3433⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3718,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,(R (R Z2272 u76 76) u124 124),Z2900⟩,⟨⟨Z599,Z3874,Z599,Z599⟩,Z1568,Z2401,(R u57 Z3112 57)⟩,⟨(R u32 Z774 32),Z1839,Z2567,(R u32 Z3273 32)⟩,⟨Z1051,(R u57 Z2067 57),Z2767,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1111,Z2145,Z2795⟩,⟨⟨(R u1 Z402 1),Z3759,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 (R u91 Z1375 91) 92),Z2332,(R u57 Z2927 57)⟩,⟨⟨Z675,Z4013,Z675,Z675⟩,(R u32 (R Z1629 u28 28) 32),Z2458,Z3181⟩,⟨Z859,(R u101 Z1892 101),Z2642,Z3327⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3632,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u7 Z1139 7),Z2192,(R Z2832 u39 39)⟩,⟨⟨(R u12 Z455 12),Z3795,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1500,Z2352,(R u121 Z2944 121)⟩,⟨(R u7 Z707 7),Z1750,Z2486,Z3211⟩,⟨Z917,(R u101 Z1936 101),(R u84 Z2683 84),Z3385⟩⟩,⟨⟨⟨Z287,Z3690,Z287,Z287⟩,(R u32 Z1191 32),Z2228,Z2869⟩,⟨⟨(R u91 Z538 91),Z3833,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1546,Z2373,(R u57 Z3013 57)⟩,⟨(R u71 Z746 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2541,Z3257⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z2034 u39 39),(R u101 Z2745 101),Z3443⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3727,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1253 57),Z2276,Z2909⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,(R u91 Z1591 91),(R Z2408 u39 39),(R u57 Z3123 57)⟩,⟨Z788,Z1849,Z2590,(R u32 Z3280 32)⟩,⟨(R Z1072 u69 69),(R u57 Z2080 57),Z2771,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1119,Z2161,Z2799⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1469,Z2339,(R u121 Z2931 121)⟩,⟨⟨Z683,(R (R Z4111 u60 60) u124 124),Z683,Z683⟩,Z1712,Z2462,Z3186⟩,⟨(R u26 Z873 26),(R u37 Z1906 37),Z2646,Z3339⟩⟩,⟨⟨⟨Z180,Z3651,Z180,Z180⟩,(R u7 Z1149 7),Z2203,Z2839⟩,⟨⟨(R u26 Z460 26),Z3809,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u26 Z1507 26),Z2358,(R u57 Z2952 57)⟩,⟨(R u7 Z716 7),Z1755,(R u57 Z2493 57),Z3231⟩,⟨(R u84 Z947 84),(R u101 Z1940 101),(R u84 Z2692 84),Z3395⟩⟩,⟨⟨⟨Z293,Z3706,Z293,Z293⟩,(R Z1205 u20 20),(R u12 Z2236 12),Z2881⟩,⟨⟨(R u12 Z557 12),Z3853,(R u12 Z557 12),(R u12 Z557 12)⟩,(R Z1550 u96 96),Z2379,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z758,Z1824,Z2557,Z3261⟩,⟨Z1028,Z2052,Z2755,Z3452⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3742,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1279 121),(R u37 Z2291 37),(R u57 Z2915 57)⟩,⟨⟨Z628,Z3882,Z628,Z628⟩,(R u91 Z1597 91),Z2414,(R u121 Z3137 121)⟩,⟨(R (R Z809 u76 76) u96 96),Z1853,Z2594,Z3298⟩,⟨Z1083,(R u121 Z2100 121),Z2777,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1100,Z2117,Z2786⟩,⟨⟨(R u71 Z365 71),Z3750,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u26 Z1310 26) u28 28),(R u101 Z2311 101),(R u57 Z2920 57)⟩,⟨⟨Z641,Z3961,Z641,Z641⟩,(R u32 Z1610 32),Z2427,(R u121 Z3149 121)⟩,⟨(R u1 Z819 1),Z1868,Z2617,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1126,Z2168,Z2808⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z3780,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,Z1493,Z2344,(R u121 Z2936 121)⟩,⟨⟨Z698,(R (R Z4155 u60 60) u124 124),Z698,Z698⟩,Z1728,Z2471,Z3204⟩,⟨(R u84 Z891 84),(R u37 Z1913 37),Z2659,Z3359⟩⟩,⟨⟨⟨Z261,Z3663,Z261,Z261⟩,(R u71 Z1171 71),Z2220,(R Z2855 u103 103)⟩,⟨⟨Z493,Z3825,Z493,Z493⟩,(R u32 Z1515 32),Z2366,(R u121 Z2977 121)⟩,⟨(R u7 Z725 7),(R Z1763 u97 97),(R u121 Z2516 121),Z3236⟩,⟨(R u91 Z961 91),Z2025,(R u37 Z2716 37),Z3427⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3713,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1221 84),Z2251,Z2886⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z3866,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R u32 Z1557 32),Z2389,(R u57 Z3106 57)⟩,⟨(R u32 (R u12 Z770 12) 32),Z1834,Z2564,Z3267⟩,⟨(R Z1046 u5 5),Z2057,Z2764,Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3568,Z35,Z35⟩,Z1106,Z2141,Z2792⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,(R (R u26 Z1314 26) u28 28),Z2325,(R u57 Z2924 57)⟩,⟨⟨(R Z651 u69 69),Z3976,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u32 Z1626 32),Z2435,Z3161⟩,⟨(R u65 Z843 65),(R u37 Z1885 37),Z2621,Z3323⟩⟩,⟨⟨⟨Z87,Z3618,Z87,Z87⟩,(R u7 Z1132 7),Z2188,Z2817⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z3789,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1497,Z2348,(R u121 Z2941 121)⟩,⟨⟨Z703,(R (R Z4165 u60 60) u124 124),Z703,Z703⟩,(R Z1735 u33 33),Z2483,Z3208⟩,⟨(R u84 Z903 84),(R u101 Z1932 101),(R u84 Z2677 84),Z3380⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3670,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1177,Z2224,Z2862⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z3829,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1534,Z2370,Z2999⟩,⟨(R u71 Z740 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z2529 121),Z3246⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2030,(R u101 Z2736 101),Z3434⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3719,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2273 u76 76) u124 124),Z2906⟩,⟨⟨Z602,Z3875,Z602,Z602⟩,Z1569,(R Z2404 u39 39),(R u57 Z3116 57)⟩,⟨(R u32 (R u12 Z775 12) 32),Z1840,Z2578,(R u32 Z3274 32)⟩,⟨Z1054,(R u57 Z2070 57),Z2768,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1112,Z2148,Z2796⟩,⟨⟨Z410,Z3760,Z410,Z410⟩,(R u91 Z1393 91),Z2333,(R u57 Z2928 57)⟩,⟨⟨Z678,(R (R Z4014 u60 60) u124 124),Z678,Z678⟩,(R u32 Z1630 32),Z2459,Z3182⟩,⟨Z864,(R u101 Z1901 101),Z2643,Z3328⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3635,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u7 Z1143 7),Z2193,Z2833⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z3801,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R u32 (R u26 Z1501 26) 32),Z2353,(R u121 Z2945 121)⟩,⟨(R u7 Z710 7),Z1751,Z2487,Z3219⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u101 Z1937 101),Z2685,Z3386⟩⟩,⟨⟨⟨Z288,Z3696,Z288,Z288⟩,(R u32 Z1196 32),(R u12 Z2230 12),Z2875⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3835,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,(R (R Z1547 u90 90) u96 96),Z2374,(R (R Z3024 u27 27) u60 60)⟩,⟨(R u71 Z748 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2547,Z3258⟩,⟨(R u84 Z1019 84),Z2048,Z2748,Z3445⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3733,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z2278 37),Z2910⟩,⟨⟨(R Z621 u5 5),Z3879,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u91 Z1592 91),Z2409,(R u57 Z3124 57)⟩,⟨Z799,Z1850,Z2591,(R u32 Z3284 32)⟩,⟨(R Z1075 u69 69),(R Z2086 u33 33),Z2772,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1120,Z2164,Z2802⟩,⟨⟨(R u65 Z430 65),Z3764,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1470,Z2340,(R u121 Z2932 121)⟩,⟨⟨Z686,(R (R Z4137 u60 60) u124 124),Z686,Z686⟩,Z1723,Z2466,Z3198⟩,⟨(R u26 Z881 26),(R u37 Z1907 37),Z2647,Z3341⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3653,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1163 71),Z2205,Z2841⟩,⟨⟨Z473,Z3816,Z473,Z473⟩,(R u32 (R u26 Z1511 26) 32),Z2359,(R u57 (R u26 Z2953 26) 57)⟩,⟨(R u7 Z719 7),Z1756,(R u57 Z2497 57),Z3232⟩,⟨(R u91 (R u84 Z948 84) 91),(R u101 Z1941 101),Z2700,Z3397⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3707,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1209 84),(R u12 Z2238 12),Z2882⟩,⟨⟨(R u12 Z559 12),Z3854,(R u12 Z559 12),(R u12 Z559 12)⟩,(R (R Z1552 u90 90) u96 96),Z2382,(R u121 Z3039 121)⟩,⟨(R u12 Z759 12),Z1825,Z2559,Z3262⟩,⟨Z1032,Z2053,Z2757,Z3454⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3743,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1280 121),(R u37 Z2294 37),(R u57 Z2916 57)⟩,⟨⟨Z629,Z3883,Z629,Z629⟩,(R u91 Z1598 91),Z2415,(R u121 Z3138 121)⟩,⟨(R (R Z810 u76 76) u96 96),Z1858,Z2604,Z3304⟩,⟨Z1089,(R u121 Z2102 121),Z2780,Z3534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
