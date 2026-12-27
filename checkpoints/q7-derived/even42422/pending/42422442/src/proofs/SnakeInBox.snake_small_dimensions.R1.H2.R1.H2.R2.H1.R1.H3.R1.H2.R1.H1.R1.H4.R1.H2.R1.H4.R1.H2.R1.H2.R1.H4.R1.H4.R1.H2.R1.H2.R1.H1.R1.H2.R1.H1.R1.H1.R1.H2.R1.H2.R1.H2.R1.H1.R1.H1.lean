import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s32359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 140747555340310) (lf 57349)) (node (lf 88255274414894044026257412) (lf 639043) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 7822338308443889827870) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130504671472320532) (lf 1876131) (lf 1876131))) (node (node (lf 17717329924) (lf 3342701) (lf 1062950674377408560) (lf 17717329924)) (node (lf 90673421238059478307651620) (lf 864785696119324716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 100067101294636) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1044926383417786406) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 138549405089916) (lf 8707836088069808390212) (lf 1204243)) (node (lf 134702591025317) (lf 1008893188150919198) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 864791188845625398) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130538759554515012) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 107213927071788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 94568469331996) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1008923970718318670) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 140753863868443) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3260743) (lf 1098968476816900132) (lf 1335431)) (node (lf 56628540203047) (lf 15033983072) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 783720904437121068) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 85222217875478) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 1108004263508508720) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 12080775220) (lf 61026184060967) (lf 61026184060967)) (node (lf 61029271347279) (lf 9298113870836938735660) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906676909) (lf 10402529328) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645083369476) (lf 85767142006812) (lf 140750776565830) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 963865987970154542) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 8265105215404137693238) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 140754334302278) (lf 7986815033) (lf 7986815033))) (node (node (lf 253979) (lf 864790088998453300) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 954848888547246108) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 738675560435449868) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 140746884251660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 1107975676206120996) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1245328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 12080971828) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 137999715532836) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 13087408200) (lf 1153030368606601272) (lf 112711552835717)) (node (lf 1369129474381430828) (lf 117657408553032) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 112161863598126) (lf 5839167571) (lf 5839167571)) (node (lf 17248936173) (lf 17181925424) (lf 17248936173) (lf 17248936173))) (node (node (lf 6641530511650192507012) (lf 918823944785068062) (lf 1071975465952673872) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 123155503644744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 9298077853035035983936) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 1130531064315183192) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 1135007169977540662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808193998979228) (lf 783718704742776862) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054863) (lf 1071941932861472780) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 1062927584633421838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 7969885243834116915238) (lf 4764852231)) (node (lf 11611234443) (lf 864777999537930270) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 13691584588) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1071946881670430756) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 11275624600) (lf 891820483728162884) (lf 87420906365063)) (node (lf 1482805) (lf 16912613500) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 9298023803242437673012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 140749837656120) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 13087522846) (lf 9076897081329353392216) (lf 10256777044238822162438)) (node (lf 106115288604825) (lf 711654508266242076) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 639048) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 140754334580840) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 158336117375006) (lf 112155286896675) (lf 158336117375006) (lf 158336117375006)) (node (lf 4362575921) (lf 7822203200455068467230) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564942040) (lf 85221681266702) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391797) (lf 9076861015148939018260) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3408193) (lf 9076843001849941131286) (lf 548869)) (node (lf 99517145063557) (lf 1135023662652096579) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943860034904130) (lf 112160789856286) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 137998642053140) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3252619) (lf 1098986069003108400) (lf 9597722763)) (node (lf 130303739076749) (lf 1008900884195442732) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8265006130714777223212) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 1071947981182058534) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013707411) (lf 1245251) (lf 9076843027138708570180) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 100066833662006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 105565330604086) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805995245751) (lf 972886381565771846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 1135001672419401772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 9297969746852769595420) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 117661971955796) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 6789140486433576091660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3391821) (lf 8707691955289546227748) (lf 1597579)) (node (lf 10847144912192639614982) (lf 85772108693532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 94569274867756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 116561319460899) (lf 140753326932016) (lf 112709673787531)) (node (lf 34637770711055) (lf 100065222443062) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 138550008840236) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 127553751547952) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 9002983994349209714758) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 98966247637044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 138550679928886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 138004279394384) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 7896125283639350624284) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 85221546786828) (lf 16980386013) (lf 16980386013)) (node (lf 3211553) (lf 9076861010750892507148) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 8707908128071660404772) (lf 13221601413)) (node (lf 128104447402149) (lf 864776900026302492) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 12215189558) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 1130511269615927332) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 116557896908835) (lf 1107986671322398776) (lf 7527046280383705464964)) (node (lf 167130062790700) (lf 1135019265948090444) (lf 167130062790700) (lf 167130062790700)) (node (lf 14295916691) (lf 116559910174766) (lf 14295916691) (lf 14295916691)) (node (lf 15973843176) (lf 138001057972280) (lf 15973843176) (lf 15973843176))) (node (node (lf 7822230220957683957892) (lf 107212987547678) (lf 1062977062656868432) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 13691453516) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 12885540928) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050138345532) (lf 1130537661385048152) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014031999119) (lf 105564055601216) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 92369580523550) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 698139315632504846) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 1153052356020912142) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 140748629082150) (lf 10134610055)) (node (lf 1417261) (lf 954849992085504030) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 16912810108) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 140748495478820) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 98966986489908) (lf 8781541999571487998020) (lf 96217938911367)) (node (lf 64325255864341) (lf 864776900563173404) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 1008905279020531764) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852433461) (lf 1130512371275055172) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 13087604808) (lf 9076897090125446414440) (lf 87421443301511)) (node (lf 833265998702641304) (lf 774711505353801756) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 680011) (lf 1135024762163740744) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 1130537662727225452) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 589891) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 7822230222052832739358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 9076536757075279380502) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1153056754604359702) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 14228676692) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 7896161313535881281566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1062958370958917680) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 1008901983707070510) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 954857684640268332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429720636300764741676) (lf 1130538757541249062) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 9003083072441500418116) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1376408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 12214403126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928128694) (lf 1062958374113345606) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119309428007061) (lf 819750800632234030) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 100066027552796) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 9298167937122211463254) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 9002749775282748817420) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3359055) (lf 891802891542118436) (lf 1089541)) (node (lf 127005338443943) (lf 95667713343534) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661100425350) (lf 11544100908) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720901) (lf 89620802043934) (lf 140753998102576) (lf 86321394720901)) (node (lf 131403384971431) (lf 918839886764146752) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 100067235512366) (lf 44535523156041) (lf 44535523156041)) (node (lf 61030076637231) (lf 130852286480432) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108525703317) (lf 13087506460) (lf 9003056051943247773766) (lf 117108525703317)) (node (lf 135802102669479) (lf 100065759264822) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 963875879145504832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872483031964266987576) (lf 138004682096720) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 6241361941) (lf 1135014320561684532) (lf 6241361941) (lf 6241361941)) (node (lf 12953559197) (lf 7896161312436369653788) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1130512367516958732) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 738668409583337486) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882795696851353733) (lf 3391835) (lf 828753594659766310) (lf 882795696851353733)) (node (lf 127554691580068) (lf 1008892088102420508) (lf 127554691580068) (lf 127554691580068)) (node (lf 5973286981) (lf 963875884648546368) (lf 5973286981) (lf 5973286981)) (node (lf 7449927719) (lf 90170356006948) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 123154966773827) (lf 9076770962947600744504) (lf 1171471)) (node (lf 7717953587) (lf 138548129792078) (lf 7717953587) (lf 7717953587)) (node (lf 46734814781461) (lf 123156980039726) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 1062950677531951160) (lf 1990771) (lf 1990771))) (node (node (lf 47830836371475) (lf 1008895937332641822) (lf 1108015258624950352) (lf 47830836371475)) (node (lf 101717107974313) (lf 963886878691082324) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493337) (lf 9298122889031309770816) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513900345131196) (lf 1130533264412213352) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581552459918) (lf 1008911880586788928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 6510338137) (lf 747682759824424974) (lf 6510338137) (lf 6510338137)) (node (lf 3178801) (lf 738671708118220820) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 9076861025044543668262) (lf 13355901063)) (node (lf 59926403964965) (lf 94569275457580) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 810742495758942252) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 1130504672680280102) (lf 15638257833) (lf 15638257833))) (node (node (lf 783713206245908614) (lf 10201137187) (lf 972885277557784644) (lf 783713206245908614)) (node (lf 93091568025196665124454420) (lf 10470227996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 12080234548) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 1130522266879852612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879239) (lf 810742495423397932) (lf 9076897092324469669996) (lf 118207768879239)) (node (lf 1007677) (lf 954855490448949276) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 16912449608) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 1130538762238869612) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 1008918473160097859) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 100066161770526) (lf 140750441906360) (lf 140750441906360)) (node (lf 876647) (lf 1107970730014720014) (lf 876647) (lf 876647)) (node (lf 3522871) (lf 1107967979624464406) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 891802890870849572) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1135030262339436640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954875284410613892) (lf 9298122870339612098590) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315726437) (lf 140754333892628) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217674757) (lf 3375485) (lf 129749620490288) (lf 42334217674757)) (node (lf 26941189349415) (lf 98965710766132) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 9298077842039919706156) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726061) (lf 107762541953072) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 85766739353628) (lf 1062958370958999622) (lf 46732801187861)) (node (lf 34638441930775) (lf 963864888458526764) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 963870381587415094) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913385) (lf 1098987171132375110) (lf 7986913385) (lf 7986913385))) (node (node (lf 118759605084310) (lf 1008901980485607470) (lf 118759605084310) (lf 118759605084310)) (node (lf 4362575925) (lf 7896071240443822080028) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 127553751703656) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1098955282677366796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 565253) (lf 3211601) (lf 1044925280483409956) (lf 565253)) (node (lf 100617059360903) (lf 112160387760204) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 963865989043896366) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 140754333909014) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479126669) (lf 98965710602275) (lf 891813886658396216) (lf 112710479126669)) (node (lf 1071952929991475342) (lf 1135012668878323776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513254010252525640) (lf 105564793733166) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040943791) (lf 135250333057072) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 810734798842003486) (lf 1153055658313941062) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 963875883574804544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 918839882334961728) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007731) (lf 135248185573456) (lf 1007731) (lf 1007731))) (node (node (lf 846763051944411276) (lf 107214598111286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 117658213859356) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1044920335097200652) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8707745986390446866446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3539291) (lf 882796791798988838) (lf 319495)) (node (lf 1400875) (lf 774706006990356510) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 117659019165768) (lf 7047094345) (lf 7047094345)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 1597584) (lf 1153051259327840312) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 14228258900) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 100067638165556) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 1098979472403497016) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 9003056061838852423768) (lf 47832447049751)) (node (lf 101717107875993) (lf 16912679036) (lf 101717107875993) (lf 101717107875993)) (node (lf 123159866687640) (lf 954875276826345544) (lf 123159866687640) (lf 123159866687640)) (node (lf 17249050849) (lf 1130537662458789992) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092319) (lf 12885426211) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 94568603549726) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490649) (lf 882790748645785614) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 1062930883168305172) (lf 3309873) (lf 3309873)))) (node (node (node (lf 145140366753796) (lf 3342697) (lf 882806686598234160) (lf 145140366753796)) (node (lf 33538393350157) (lf 112161461502028) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 9297969755648862617644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731948684) (lf 112160387203139) (lf 1098986069003206724) (lf 9731948684)) (node (lf 134702322573477) (lf 86871619731486) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 117659824472116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 1130533261996294212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488007) (lf 107213927022636) (lf 1153055660998295662) (lf 100615985488007)) (node (lf 1564861) (lf 774704902646890524) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 117661435084876) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 1108016360619688046) (lf 3211529) (lf 3211529))) (node (node (lf 10773132750418740527108) (lf 117653516173379) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 9298023791147809767454) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 3309881) (lf 891795194960723990) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 9076770944255903072278) (lf 90117)) (node (lf 99517413531813) (lf 1597518) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 7896125284738862252062) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3162479) (lf 1107986671322202160) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 94567664255020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 7527136367765052981292) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1130531060959739942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 138548666662979) (lf 9002983993249698086980) (lf 1543675923)) (node (lf 134702591025301) (lf 1134993977717522462) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 7527136373262611120182) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896983) (lf 140754334285892) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900690) (lf 954857684640227372) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 7084333436405832597532) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 14362001486) (lf 1728715) (lf 1728715)) (node (lf 3391755) (lf 140754334679156) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1597575) (lf 3293511) (lf 1107975676205858852) (lf 1597575)) (node (lf 10846928735012479320070) (lf 16912769148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 810742502201393196) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 137998776008726) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121271134789636) (lf 3506557) (lf 140751984590896) (lf 9887797121271134789636)) (node (lf 61027123601455) (lf 864791193677463606) (lf 61027123601455) (lf 61027123601455)) (node (lf 61028331806735) (lf 116559775957036) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484301) (lf 16844980272) (lf 16980484301) (lf 16980484301))) (node (node (lf 86321931657363) (lf 107212853329948) (lf 8560262136579375169606) (lf 86321931657363)) (node (lf 65424633258007) (lf 11678187566) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 9298122883533751631926) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986683961) (lf 118757658394704) (lf 7986683961) (lf 7986683961))) (node (node (lf 221195) (lf 918833285130903604) (lf 221195) (lf 221195)) (node (lf 4094074909) (lf 1008892084880998428) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1130493675819008012) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 8707836057283482812428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 140748494864420) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 711654512695427100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 864791195288076342) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 828752501791981604) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 112159850332227) (lf 972878680488017976) (lf 112711552966797)) (node (lf 1369129474381430828) (lf 123154966773832) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7718215763) (lf 963865983540903982) (lf 7718215763) (lf 7718215763)) (node (lf 17248936169) (lf 1130511270958104632) (lf 17248936169) (lf 17248936169))) (node (node (lf 7822122132367603810436) (lf 918821190502998046) (lf 1098997064119550032) (lf 7822122132367603810436)) (node (lf 1515577) (lf 1245256) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 112163071557696) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347548) (lf 1062968269717995608) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 810740302507048990) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1098955282677194764) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 1107963581578215438) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 8560181054193896308774) (lf 2617434119)) (node (lf 15772000427) (lf 86871082860574) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1376334) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1130534359360454692) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 94568939978796) (lf 7969885260326791331908) (lf 96216999387271)) (node (lf 29140480991253) (lf 711654513232298012) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 105565196386356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 140754334187576) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301523) (lf 98967321215011) (lf 1153055659521900632) (lf 87421443301523)) (node (lf 7084382990303170461848) (lf 7822131141761518780444) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761883) (lf 1008922871206674504) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 1071986464089030764) (lf 3162371) (lf 3162371))) (node (node (lf 158336117375004) (lf 112161125400648) (lf 158336117375004) (lf 158336117375004)) (node (lf 4362543153) (lf 8264925058224903012382) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668572) (lf 137998239399950) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424565) (lf 1153056754470141972) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 9076861016248450646038) (lf 90119)) (node (lf 125906229469349) (lf 1135023667417153620) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 954849988058923038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3375481) (lf 140750642249776) (lf 13624254603)) (node (lf 846771849111306380) (lf 11543904300) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 105564659515436) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930162339885) (lf 1130534359494672422) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161191059) (lf 1597592) (lf 1153049061109858372) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 105564391800896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 963870381587365942) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 1130522267014070342) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462613) (lf 11544059948) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 98966515908636) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 9298167936022699835476) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3440973) (lf 7305793448880598712356) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 86871620321310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 918828893258481708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 10939990160) (lf 140753461166128) (lf 95118293049483)) (node (lf 61026049777679) (lf 1008906381753581622) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 98967723868206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 138004279394352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670547) (lf 10469269532) (lf 9076770970644182138950) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 98966247686196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 918839882200711232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7047159865) (lf 129752774836304) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 8265060165114212745244) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 828747552983023628) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 1153055654421626892) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 9076843009546522525732) (lf 11074183301)) (node (lf 128105521160359) (lf 85771571232796) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 105564391145536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 891802896575283236) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582794) (lf 116557896908867) (lf 140749837041720) (lf 7527046286980976582794)) (node (lf 1466419) (lf 13691387980) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 17181819116) (lf 1130522266074546232) (lf 17181819116) (lf 17181819116))) (node (node (lf 7822230220957885309060) (lf 954852741804097566) (lf 1099005860212703312) (lf 7822230220957885309060)) (node (lf 4362543157) (lf 117657945423950) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 7896161332227578953792) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852565098911132447113276) (lf 1130538760896692312) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771350710796430) (lf 918839882200670272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 1134999475678314526) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 698140415144149006) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 9076897040647423164430) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 9002983976757023670310) (lf 11208351879)) (node (lf 26941055131685) (lf 1008893187614048286) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 7084333445201925619756) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 140754334023716) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 100066498117686) (lf 9002902928456405270596) (lf 711647915559436422)) (node (lf 64324987297813) (lf 85772108103708) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 1135006070465953844) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 107762542051396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 123156577935456) (lf 1153055660595642472) (lf 100615985504407)) (node (lf 864792845495894168) (lf 783718704608559132) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007699) (lf 14362001480) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 1108015258624950299) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 1597512) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 9297969747952281223198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1071941932995690510) (lf 942181) (lf 942181)) (node (lf 3408183) (lf 747680004737122326) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 747687701318516772) (lf 1106053)) (node (lf 6641602578041397330052) (lf 14362632278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 9298113863140357341214) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1130534358286712852) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3539321) (lf 1107994367903711280) (lf 1155085)) (node (lf 8707709974640019669132) (lf 11678122030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 963864884029227052) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788191944845393964) (lf 140754334040102) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1220629) (lf 783715955829489692) (lf 1153055658179723332) (lf 1220629)) (node (lf 9002857885867424645268) (lf 94568201125932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 918834384776822838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 1130533262130511942) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165338640532) (lf 864786796906020910) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056363) (lf 864776895194464284) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 123159664394326) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 891789696731316236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3408207) (lf 7969885242734605287460) (lf 106501)) (node (lf 100616656707719) (lf 100065759854646) (lf 100616656707719) (lf 100616656707719)) (node (lf 126457193447558) (lf 819750800967778350) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241445) (lf 1062934734277804054) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 94568939913260) (lf 7305793459875714990136) (lf 95117487743109)) (node (lf 131403384938639) (lf 105562780581952) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 7527136368864564609070) (lf 53331750412365) (lf 53331750412365)) (node (lf 61029808201775) (lf 138004682096688) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 99516071190661) (lf 774708756708950046) (lf 9076843028238220197958) (lf 99516071190661)) (node (lf 135802102669463) (lf 100065759313974) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1008911876090298432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338057388088) (lf 134150821412944) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 4093878285) (lf 12080930868) (lf 4093878285) (lf 4093878285)) (node (lf 16980123837) (lf 9298113862040845713436) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 85221547048972) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 1153012773601722382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1107976775717486630) (lf 1105927)) (node (lf 1044936279962468516) (lf 1134992877669023772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028805) (lf 1135012670488936512) (lf 7047028805) (lf 7047028805)) (node (lf 7986798663) (lf 90168208523300) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 138548129792067) (lf 9003056044246666379320) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 1179726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 138550143057966) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1130533261190987832) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832446984211) (lf 1008893184392585246) (lf 140753863868496) (lf 47832446984211)) (node (lf 101717107974297) (lf 14228324436) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687700) (lf 117660629778496) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445872513900345000124) (lf 1071984265065775208) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 1008911876090257472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 6510321745) (lf 85221681004558) (lf 6510321745) (lf 6510321745)) (node (lf 3211569) (lf 140747420860436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1153052357631524902) (lf 13356032135)) (node (lf 33538393350181) (lf 95668787085358) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 7527082324569524437036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 882796796832153638) (lf 15638241449) (lf 15638241449))) (node (node (lf 783713206178758790) (lf 10201137219) (lf 1044942872669454404) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 783713206781984798) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 8265096207105371308084) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1044942876092203076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 819749694678155308) (lf 1153055660864077932) (lf 118209782161559)) (node (lf 417835) (lf 1134999475544096796) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 13690847308) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 140754334613612) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7527136360068471586846) (lf 565315) (lf 565315)) (node (lf 843843) (lf 140747891392526) (lf 843843) (lf 843843)) (node (lf 3178809) (lf 8707745990788493377558) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 90165322580004) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1135030259721961539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 117658348077086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3391869) (lf 135247849717808) (lf 42334217805837)) (node (lf 61026184060971) (lf 98965710815284) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806795) (lf 112161729380396) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127639725) (lf 138001863180336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801122309) (lf 107212853280796) (lf 1071965570347958342) (lf 46732801122309)) (node (lf 31339772698647) (lf 11543969836) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 12214452278) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913369) (lf 1130537660177088582) (lf 7986913369) (lf 7986913369))) (node (node (lf 118759605084308) (lf 11678277678) (lf 118759605084308) (lf 118759605084308)) (node (lf 4362575917) (lf 9298023790048298139676) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 698136016963354636) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 8707691942095406694412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 1062939679261327396) (lf 2483134469)) (node (lf 127005875298439) (lf 10201727054) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259987013) (lf 1008901985317683246) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 747687708499165220) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 98965710725172) (lf 7969885253729721565240) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 12886081600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076940) (lf 954858784151896110) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040911023) (lf 135248185573424) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 878300893987373086) (lf 1153056757825585222) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1008911879848591424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 7822338327135587500096) (lf 5973401685) (lf 5973401685)) (node (lf 2072827) (lf 138005219033168) (lf 2072827) (lf 2072827))) (node (node (lf 990878240020267148) (lf 918834384642531382) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 123155772080156) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1130531059214909452) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 891790796914212878) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3318163) (lf 8707745999584586399782) (lf 581639)) (node (lf 3154485291) (lf 783713206245113886) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 123156577386568) (lf 7047159881) (lf 7047159881)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105863866925062) (lf 89620667891740) (lf 9076897063737167347768) (lf 9961593105863866925062)) (node (lf 12282388627) (lf 14362476630) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 7527136372163099492404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 1130537659237564472) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984199) (lf 1135014319085289502) (lf 9076843038133824847960) (lf 47832446984199)) (node (lf 106115288703145) (lf 6346391615862070296604) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866671256) (lf 963882476215304264) (lf 123159866671256) (lf 123159866671256)) (node (lf 17249050817) (lf 1108013062084804712) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092317) (lf 12886237248) (lf 6510092317) (lf 6510092317)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 882783600545136654) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162419) (lf 140747421122580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 145140366753796) (lf 3195245) (lf 891813885987192880) (lf 145140366753796)) (node (lf 59926672416781) (lf 11275468878) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 98967589650476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742795) (lf 91269867634726) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731948684) (lf 13087473742) (lf 1107993268392165444) (lf 9731948684)) (node (lf 103916265447589) (lf 918821195603345438) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 9298167918430513791028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 1071964473856475204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 918828892922937388) (lf 1153056760509939822) (lf 118208171532423)) (node (lf 1548467) (lf 7527046286976412385308) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 123158993305676) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 1130538762373087342) (lf 3227913) (lf 3227913))) (node (node (lf 10773348927599370608674) (lf 123151745400899) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 105563719991326) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 972859988790345750) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1153040261929697302) (lf 155653)) (node (lf 95119098552453) (lf 1008922871206674499) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 8265060166213724373022) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 891797948303196180) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3285391) (lf 891820483057057840) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 918828891647868972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 864785691690139692) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1062940781927301158) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 1245219) (lf 1153040265016705092) (lf 3422740499)) (node (lf 134702859460773) (lf 10604445726) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 864791189248278582) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 108862053679174) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 1008900885470511148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 15033172046) (lf 2056403) (lf 2056403)) (node (lf 3490059) (lf 140753998143606) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1204363) (lf 3342663) (lf 140748494602276) (lf 1204363)) (node (lf 10847144912193109418018) (lf 16912449603) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 43435608825863) (lf 819749701456150572) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693605) (lf 1130504671606538262) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3539325) (lf 1108013059601662000) (lf 86321394720907)) (node (lf 61026184060943) (lf 100065222393910) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556295) (lf 117659287601196) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484269) (lf 118757658394672) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190675) (lf 954848888547205148) (lf 8707836089169320017990) (lf 99516071190675)) (node (lf 34638307581975) (lf 819754098428919860) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 117659958689846) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597337) (lf 138003205521488) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286299) (lf 954862087988478004) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 10469572636) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 747682759690207244) (lf 15101305045) (lf 15101305045)) (node (lf 3440927) (lf 8707908114877520871436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 8707836070477622345764) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 92369446895644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 100066833006646) (lf 5973286983) (lf 5973286983)) (node (lf 7449944167) (lf 1130504672546062372) (lf 7449944167) (lf 7449944167))) (node (node (lf 6346382602072256233604) (lf 9664315459) (lf 1044936275599687736) (lf 6346382602072256233604)) (node (lf 167129056133164) (lf 1179720) (lf 167129056133164) (lf 167129056133164)) (node (lf 14430150867) (lf 11677581358) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 1130512370469748792) (lf 17248919785) (lf 17248919785))) (node (node (lf 7822230220957885309074) (lf 918841536971112478) (lf 1108004263508508752) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 954875281389813836) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 963875879145553984) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347516) (lf 1130533263338471512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2080563215) (lf 12214362166) (lf 2080563215) (lf 2080563215)) (node (lf 4362592311) (lf 819747501761806366) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1098963530625744908) (lf 6375989279) (lf 6375989279)) (node (lf 3375405) (lf 8781623034677966864398) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 972868784883367974) (lf 4764917767)) (node (lf 11745452171) (lf 918821195066474526) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 14362673238) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 1130537657895387172) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 95667712540707) (lf 8560181070686570725444) (lf 96217938927759)) (node (lf 31339638464533) (lf 810733705034629148) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 918833285130944564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 891820488761327684) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834835) (lf 105564391891008) (lf 1153056759033544792) (lf 100615582834835)) (node (lf 864792845495992488) (lf 7895918118056491204636) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778323) (lf 1135023662652096584) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 1130534364192292972) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 112163272884296) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 95668115193886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668568) (lf 1044920335231418382) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506485) (lf 738672805482364950) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 9076897045045469675542) (lf 155655)) (node (lf 99517413499013) (lf 14228414548) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 1134993975838097438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3408249) (lf 108857020432432) (lf 11476787339)) (node (lf 1062952877763674276) (lf 864786795630952494) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 918828887084433452) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 1130537658029604902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 734173611149213724) (lf 9003074065242245660740) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 11275534408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1008906378532159542) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 1044943975603830854) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280507029) (lf 11543273516) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466523) (lf 7527091322972686172188) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 123159530176596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 738667310071709708) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3457357) (lf 882795692287361060) (lf 1597587)) (node (lf 100617059377319) (lf 11275534480) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 94569274916908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 85222218137622) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 89620667826204) (lf 1108019656671526960) (lf 112710479093899)) (node (lf 91276186993368266130636814) (lf 1135007171320184886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100948774286038799349235726) (lf 7896026214343152943150) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 129752774836272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657349) (lf 10940022812) (lf 1153040265150922822) (lf 86321931657349)) (node (lf 101717107957911) (lf 12080840756) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 105558351347776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862825560) (lf 138004547862608) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 112160655638556) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 882790748511567884) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 1153003977508569102) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 128105521160357) (lf 85771571281948) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416069) (lf 918839888374759488) (lf 5436416069) (lf 5436416069)) (node (lf 7986864231) (lf 1130512369127571492) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 123154966773795) (lf 8560262128882793775160) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 116557896908878) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 9298122879135705120814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181819112) (lf 1044936279022436408) (lf 17181819112) (lf 17181819112))) (node (node (lf 1237015) (lf 954849988058832926) (lf 1108013059601662032) (lf 1237015)) (node (lf 1405158271937331252) (lf 138548666662990) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441764505) (lf 9298113881832055013440) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719085) (lf 140754334449752) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 954868685058244672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 11275583518) (lf 4228309023) (lf 4228309023)) (node (lf 123160269340830) (lf 738675560569667598) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506477) (lf 1153056754067488782) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 1153040263003439142) (lf 13355835527)) (node (lf 26941055131661) (lf 1134993977180651550) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 7527055302971760164908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 91269867372582) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 105564056256576) (lf 9076689904751377694788) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 918820096091717660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 12080185396) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576213) (lf 138001863278660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171548823) (lf 1376419) (lf 1153056760107286632) (lf 118208171548823)) (node (lf 864792845361676440) (lf 864783497901375516) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 679963) (lf 1135030259721961544) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 1108015261108060268) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 954875276826345539) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 98966650126366) (lf 140750441922748) (lf 140750441922748)) (node (lf 827459) (lf 1130534357884059662) (lf 827459) (lf 827459)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 747687703466000420) (lf 1138821)) (node (lf 8412526040113757855906) (lf 14362001475) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 116558836432926) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1098963531162615828) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 3187075) (lf 118753162035248) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 819754097892048948) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 11543314476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484331) (lf 101163324604464) (lf 16980484331) (lf 16980484331))) (node (node (lf 46731190509587) (lf 864780749122306076) (lf 972886377069412422) (lf 46731190509587)) (node (lf 1499191) (lf 918828892184739884) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 9298077847537477845046) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805122822326) (lf 1071965573368102982) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118757524684948) (lf 95668450951214) (lf 118757524684948) (lf 118757524684948)) (node (lf 2056347) (lf 7527136358968959959068) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 138552827412566) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 76971183046668) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3457359) (lf 8707755005684329529380) (lf 172037)) (node (lf 127005875314855) (lf 105563317993536) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 95668786495534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 1130533258909286422) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 94567664214060) (lf 882806687403638840) (lf 112709673787525)) (node (lf 855780147877691534) (lf 954868683783176256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412361) (lf 864786791201767470) (lf 53331750412361) (lf 53331750412361)) (node (lf 1648378493627121710) (lf 134150821412912) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 117108257235077) (lf 774706001822973982) (lf 9076861042636729712710) (lf 117108257235077)) (node (lf 135801968320663) (lf 12215058486) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1135012667535720512) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 138005084799056) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6241361933) (lf 12080144436) (lf 6241361933) (lf 6241361933)) (node (lf 12685058221) (lf 116558702215196) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 137998105182220) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 140747018207246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3473755) (lf 140748628820006) (lf 122887)) (node (lf 127555698237606) (lf 10470162460) (lf 127555698237606) (lf 127555698237606)) (node (lf 57730333810761) (lf 12886278208) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 137999715794980) (lf 7986798631) (lf 7986798631))) (node (node (lf 43432789794827) (lf 1335440) (lf 9076843020541638803512) (lf 43432789794827)) (node (lf 12282405043) (lf 1008922874427998292) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 819754093060210740) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 1071957876786708536) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 1134993975837745182) (lf 140753998102608) (lf 30238650327047)) (node (lf 106115288719529) (lf 14362542166) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905638552) (lf 123158187999296) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445872513899808129212) (lf 1130534363923857512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362330141) (lf 1135012670153392192) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 7895981169550786134046) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 137998239137806) (lf 6510288977) (lf 6510288977)) (node (lf 3244337) (lf 9002839851673342902292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 891803995751956615) (lf 3211625) (lf 9076897053841562697766) (lf 891803995751956615)) (node (lf 26941055082509) (lf 105564391735360) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 7822230229749414133804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542568) (lf 1130511269750145062) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731948684) (lf 13087473736) (lf 1062957271447371844) (lf 9731948684)) (node (lf 101716973740197) (lf 810734804546256926) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 116560312827956) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 1130531062973005892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488019) (lf 864785690951942188) (lf 1153056760375722092) (lf 100615985488019)) (node (lf 1007667) (lf 11275567132) (lf 1007667) (lf 1007667)) (node (lf 1810635) (lf 9298113888429124780108) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 1099009161364930670) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338053) (lf 13690830915) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 7822284265248361283614) (lf 581699) (lf 581699)) (node (lf 843811) (lf 140747018821646) (lf 843811) (lf 843811)) (node (lf 3227961) (lf 9002893895968383074326) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 972867685371478052) (lf 1138823)) (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 123155906297886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 1130493676490096662) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 17180524592) (lf 9887652997285959254020)) (node (lf 34637904994343) (lf 954862086713409588) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806791) (lf 11543363628) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484325) (lf 108862053597232) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836931262867980292) (lf 918820090991370268) (lf 1098987168514834502) (lf 10182836931262867980292)) (node (lf 65424767508519) (lf 95667712753710) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 7896161326730020814902) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 1130538759688732742) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269787) (lf 11677491246) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 105563585773596) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 698139315498287116) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 1071946878650286116) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 116558434271316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 864790095776448564) (lf 4899528773) (lf 4899528773)) (node (lf 16443547813) (lf 1130494776941264932) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 105564056191040) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 112159850332232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791060552) (lf 11677532206) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131407344877742) (lf 138005219033136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 864780749256523806) (lf 1044953867785797712) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 12886147136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 7896125303430559924288) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 17181925456) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 954863182198366262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 138548935098396) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1062934733606715404) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 7969885230639977381902) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 9002893904764476096550) (lf 1543626759)) (node (lf 3154468875) (lf 810734804009386014) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 138549740404808) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1062939682415673380) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 89620802109470) (lf 1153055657374416952) (lf 87420906365067)) (node (lf 16308953267) (lf 1135030261064368224) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 7822284277342989189172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 1107986671658254392) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256632915856606773254) (lf 10940039198) (lf 1153049062452035672) (lf 10256632915856606773254)) (node (lf 106115288703129) (lf 6420178592157042720796) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 13690830920) (lf 778333) (lf 778333)) (node (lf 141304224555201) (lf 1130538761970434152) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 158333969612828) (lf 12885450816) (lf 158333969612828) (lf 158333969612828)) (node (lf 1581121) (lf 7527055295275178770462) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1130511268139532302) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195187) (lf 8707908119275567382548) (lf 3195187) (lf 3195187)))) (node (node (node (lf 145140366753796) (lf 3244397) (lf 101160438923312) (lf 145140366753796)) (node (lf 59926403915789) (lf 123156577779808) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 819749695013699628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 137999850012710) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187982) (lf 116559172534356) (lf 140750642348100) (lf 1187982)) (node (lf 103916265447573) (lf 86871619780638) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 123157382692916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 1130534361507938372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 1153056760912593012) (lf 118209782210711)) (node (lf 1548459) (lf 8264916049926136627228) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 138552156323916) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 140754334629998) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923200854310916) (lf 138546787237955) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 10603790366) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 1062931982679932950) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 8707908120375079010326) (lf 286725)) (node (lf 125905692598437) (lf 1135023665269669972) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 9298077834343338311710) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 85222083919892) (lf 1892547) (lf 1892547))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 107757508788272) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 954857688666898476) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 7896071249239915102252) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 1130533259983028262) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 1335448) (lf 8707908145663846449220) (lf 10134659219)) (node (lf 134702322458773) (lf 98967322034228) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 8265006136212335362102) (lf 48934106488855) (lf 48934106488855)) (node (lf 65428660084791) (lf 138001997496390) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026205551489900678) (lf 1008900880973979692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 810733699665920028) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 16912449614) (lf 1728667) (lf 1728667)) (node (lf 3522827) (lf 140754334695542) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1335435) (lf 3375437) (lf 828752496758816804) (lf 1335435)) (node (lf 10847144907794593103878) (lf 16913031292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 864785697729937452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 882787998591647766) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3383707) (lf 1108015258624950320) (lf 95117487743115)) (node (lf 25841409253391) (lf 918834389206007862) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330887) (lf 123156845821996) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906480301) (lf 138003205521456) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 1008895937198424092) (lf 8781623065464292442182) (lf 117108257235091)) (node (lf 65424633159703) (lf 864790094702706740) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 123157516910646) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 127553751547984) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 954870335466537012) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 7822338307344378200092) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 9003074034455920082956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 1153040262869221412) (lf 11074117765)) (node (lf 101716168335525) (lf 774704907478728732) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 963870387090407478) (lf 7047028807) (lf 7047028807)) (node (lf 7986815079) (lf 882795697320525860) (lf 7986815079) (lf 7986815079))) (node (node (lf 7526974222789667537028) (lf 13087408206) (lf 1098979471933440056) (lf 7526974222789667537028)) (node (lf 167130062790702) (lf 954875280852942924) (lf 167130062790702) (lf 167130062790702)) (node (lf 16309199059) (lf 7896161322331974303790) (lf 16309199059) (lf 16309199059)) (node (lf 140753462198504) (lf 101165472284728) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7822230218758660702340) (lf 86866653634590) (lf 140751984590928) (lf 7822230218758660702340)) (node (lf 3825655861) (lf 1135019266484961356) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1135012667535769664) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675216444) (lf 1130534362850115672) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 86441664369572064459407374) (lf 13087719478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 864783498035593246) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1130537656284774412) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 9076861011850404134926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 1062940778772955174) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 86871082909726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 15033761888) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 1130538757407031332) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 95668451606574) (lf 8707755023276515573828) (lf 96217938911371)) (node (lf 64325255864357) (lf 819740904289386524) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 954862082686779444) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566517) (lf 891820486613844036) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879251) (lf 11275624520) (lf 9076861061328427384936) (lf 118207768879251)) (node (lf 864792845495992472) (lf 86871887822876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 14227767368) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 1099008061853302892) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 1335368) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 7527082316872943042590) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589652184) (lf 1130531059349127182) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522869) (lf 738672807629848598) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 1153055655092715542) (lf 155659)) (node (lf 125906229502117) (lf 14227767363) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 10603839518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1062934734143586324) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3424633) (lf 972886377069330480) (lf 13624270987)) (node (lf 1062944631225090188) (lf 95667175931950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 94563235069996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788191944845590572) (lf 1107976778201088038) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161207443) (lf 92369916755996) (lf 9076861041537218084932) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 123156577845344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1135007169977581622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259766) (lf 1130531063107223622) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007063) (lf 13087637548) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056371) (lf 819740899323330588) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 138552693194836) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 9002893903664964468772) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 94568201715756) (lf 96218610196615) (lf 96218610196615)) (node (lf 126458200121538) (lf 963864889532268588) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443580645) (lf 1044920335768289302) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 85771571191836) (lf 140753863868464) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 12214992950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 8264961095818015064110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 138004547862576) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 10469531676) (lf 8707908146763358076998) (lf 99516339658901)) (node (lf 101717107859607) (lf 864791194214334518) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 954868679756546112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862694456) (lf 130852286480464) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1946329101) (lf 1135006070465912884) (lf 1946329101) (lf 1946329101)) (node (lf 12953559213) (lf 10469621788) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 891797947766325260) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 738668407435853838) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 1153055656032239652) (lf 13221798021)) (node (lf 101166412513444) (lf 954848892573876252) (lf 101166412513444) (lf 101166412513444)) (node (lf 57730333745221) (lf 954868685393788992) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 90165322481691) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582788) (lf 123156242235488) (lf 9002983986652628320312) (lf 7527046286980976582788)) (node (lf 3557187603) (lf 123154966773838) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 117659421818926) (lf 1744981) (lf 1744981)) (node (lf 17181802728) (lf 1130531062167699512) (lf 17181802728) (lf 17181802728))) (node (node (lf 30238650327059) (lf 954870333990141982) (lf 1099008059235991632) (lf 30238650327059)) (node (lf 106115288719541) (lf 1245262) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 116561118134336) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513900345131228) (lf 1062977065811017832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459926) (lf 954868679756505152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 7084324430306089467934) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130493675953225742) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 738671705970737172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 24741897609229) (lf 10604380190) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 7084360466799689891884) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 137999849750566) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206245908618) (lf 105563317362752) (lf 1153030369411907652) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 1008892088639291420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 112162266251316) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576181) (lf 972885282054144068) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834823) (lf 783720904101576748) (lf 9076870070726705397868) (lf 100615582834823)) (node (lf 499739) (lf 918826693429919772) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 15033172040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 1108015258960576620) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 7822239229252087496734) (lf 140750441922744) (lf 140750441922744)) (node (lf 827427) (lf 1098963530759962638) (lf 827427) (lf 827427)) (node (lf 3506487) (lf 828744798566744086) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 882795691481890852) (lf 1204357)) (node (lf 8412490009117514285188) (lf 14362894422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276964839618) (lf 8265105202209998159902) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674763) (lf 3219847) (lf 127550328799280) (lf 42334217674763)) (node (lf 1433647) (lf 864790094165835828) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 7822338316140471222316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726093) (lf 138001057775664) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801122323) (lf 864776894858919964) (lf 1044943972181082182) (lf 46732801122323)) (node (lf 31339772796951) (lf 94568201175084) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 112162400469046) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 1130534361642156102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 1008901984982138926) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 7822284264148849655836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 138553498501216) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 972854491231944716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 303109) (lf 3539279) (lf 972867685371740196) (lf 303109)) (node (lf 127004935774343) (lf 10201727048) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 95668786544686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1130534358420930582) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293082253) (lf 95668451541038) (lf 8560172056890246201400) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 1008911879311720512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 7822284274044454305838) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648378493358686254) (lf 138005084799024) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 117110136316053) (lf 810737553727979550) (lf 9076897071433748742214) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 105563317403712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 12885491776) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 135250333057104) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 13087703092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 8265105201110486532124) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 972862741059141644) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 9002839848374808018958) (lf 3326245) (lf 3326245)))) (node (node (node (lf 188423) (lf 3490139) (lf 7305793449980110340134) (lf 188423)) (node (lf 127555698237604) (lf 92369581113374) (lf 127555698237604) (lf 127555698237604)) (node (lf 5973352521) (lf 112161460944968) (lf 5973352521) (lf 5973352521)) (node (lf 6912794663) (lf 1130522264732368932) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 1179715) (lf 9076861034940148318264) (lf 43433863667727)) (node (lf 12148170899) (lf 1135023663994601556) (lf 12148170899) (lf 12148170899)) (node (lf 51132995510293) (lf 8264961099116549947444) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 1130534360702631992) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 1134996726899245086) (lf 8707908156658962727000) (lf 47830836371463)) (node (lf 106115288719513) (lf 15033630816) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311374647448) (lf 138551351017536) (lf 119311374647448) (lf 119311374647448)) (node (lf 9335178535360133824700) (lf 1099005862830047336) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509813789) (lf 1135012667535679552) (lf 6509813789) (lf 6509813789)) (node (lf 12819292335) (lf 8264916051025648255006) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 828747553117241358) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 8707745989688981749780) (lf 3260721) (lf 3260721)))) (node (node (node (lf 17716789252) (lf 3309929) (lf 1153055656166457382) (lf 17716789252)) (node (lf 59926672416805) (lf 11275468872) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 8264952087519248678956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 891803996086911014) (lf 1925227) (lf 1925227))) (node (node (lf 9731948684) (lf 112161126023244) (lf 1071964470836330564) (lf 9731948684)) (node (lf 101716973740181) (lf 864778000074801182) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 8265105214304626065460) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 1062957274601717828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532435) (lf 94568939323436) (lf 9076897093423981297774) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 7084324429206577840156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 116561923440716) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 1130537662861443182) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 13691805772) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 7896071241543333707806) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 140754333843470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 9076680872263355498518) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1044925280483147812) (lf 1204359)) (node (lf 30239724199943) (lf 15033172035) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 138549069316126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1130494776001740822) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 1062968266563715120) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 1135006071808557108) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 7896161321232462676012) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 138001997414448) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981046450943836164) (lf 918841536836894748) (lf 1107994367903793222) (lf 10182981046450943836164)) (node (lf 65424767508503) (lf 95667712802862) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 116560447045686) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 140750777180230) (lf 7986815065) (lf 7986815065))) (node (node (lf 237595) (lf 13087653934) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 918820090991411228) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 698140415009931276) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 1062926485121794060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 1098968476817162276) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 138548666826876) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 98967321378868) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 90170355744804) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 10939924552) (lf 9076689898154307928120) (lf 112710479093893)) (node (lf 35737416622125) (lf 116557896908872) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 7896125293534955274286) (lf 1728595) (lf 1728595)) (node (lf 16040960233) (lf 17181138992) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283269) (lf 86866250981406) (lf 1062968266563715152) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 117657945423944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 8265060184905422045248) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 1044953871208480856) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 1008906383028650038) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 774711505488019486) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 1130533258238197772) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 972855590743834638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 891803991053746214) (lf 2617368583)) (node (lf 11745468587) (lf 819742003264143390) (lf 11745468587) (lf 11745468587)) (node (lf 5302214667) (lf 1376328) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 86871619690526) (lf 1153056756886061112) (lf 96216999387275)) (node (lf 16308920467) (lf 15033565280) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 8265006135112823734324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1130538758749208632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777031044682629126) (lf 10603749406) (lf 9076861052532334362712) (lf 10256777031044682629126)) (node (lf 101716973658265) (lf 7526983236581629083676) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 117653516173384) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 140753058881640) (lf 17248821441) (lf 17248821441))) (node (node (lf 158336117096476) (lf 13087801408) (lf 158336117096476) (lf 158336117096476)) (node (lf 4362592305) (lf 783713201815928862) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095064) (lf 891797947900542990) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375413) (lf 9076843000750429503508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 17717329926) (lf 3309933) (lf 972878680487821360) (lf 17717329926)) (node (lf 90671650296583557193433100) (lf 1376400) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871749) (lf 7527091331768779194412) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1130522264866586662) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187980) (lf 123156242301024) (lf 8560262135479863541828) (lf 1187980)) (node (lf 101716973625493) (lf 963857191877132318) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 138550545711156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 1130537660042870852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782145159) (lf 94568939372588) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 9297933718055750565916) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 14227767374) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 1130538762775740532) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927598900822020) (lf 138551552344142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 918821190637289502) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 85222083657748) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 1107967979624726550) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p32359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c004829f2592089c0e187c3100a209421585010a0a060c1999040a5db0a8411352eb87e6189c269840e8a630ba4090452f8a5e15ec298520980e64822974c4c50a594b9e36a863b0c294b9626a840ea5c701547d8486987f621a2970c32725954b7e01b80331f194b761fa842b02be4aec41052db8a0e2cfa96cc6530a1a10aa96bc87725ab01f419fc85b0efd0cf619e8383067d4b4e02e81c502bd4b463178674a59f01740428010a59b1bd416c86f8a597079c96052c983ce0a7c11380d9258f1ef4962c8890f1d4b0e0f3822724de01f2960c64b00c608a295fc3fd085d4af60b087bf257722143ca431380da10ca187c31306f60c3a95cc5a50b8e177a424c07310914ade0b685cb0a594ad609885b109f931be28e842e8dff061c67083a918dd061e1cf8399073631e20c1c187003e060a109c1eb008e084a37cc6ff0bfa1be28d0c025015a4682959c7590bc54ac645087cb910e1f2a957c6e70dd23532157c25b055d4ab631f821aa55713ac2c652a981120312953c6d50ded4a9636a863b0ded07461bf83790b920742951c31106cd4a861eb83368303041c0c0529f90522274419529d900a21e20fec1e5007609f40fe529b8daa474a94cc107028d4a5e04480c8a51f041c044802e8e2b1cec3b047118e22181438a524d86ee493444c51b5834e46d42c6412b82564a3a94ac6690489179e1e992008bcb179c2b885e490070ddc40888028fdb22443f652938e0a2cd2948c3fb0c76107c2d884f722fd4a3e2d8917ea51b1c3c38683350a554a2e199852a837f06940df52898b92177a36fc4c70dbd4a1e04480eaa50b07bc130802ea4c3016c9305283863a08a2940c3d307cd49fe0108614a4fb195c214c3f5085149ee93d87270e4a434293dd0db0e564582936c03724d949e61fa8067085549de16a8396a19b1c7438d90cca4eb07b43328614a0c7016402d9062a4e7079c193807724e308a4937c0f10eed2b5e221925a953b2b5c54f86e515392b5e37386e915ad49b60f2844300b207f4935c07b0f631ec4934c8970ef11f5644487d4a4cf19bc113926581e221ca931c8950fa1496e927925b00f549861fa842924bf01ec92ec81b24b722543bb52598e323cea92bc25f0569495676d82e51c2d494e26d9251913e210644888408db7185439e86db0b19493e1fa81e70f72206c11487050855493645387faa4970f1c1f252498e0a223e44f872f0edf1dbc44752478b2a1d0a206c3f30819491644a881aa4870c74622524183ca07f23a2c7370e8948fe51581d514691d0e39b8742a32f1cf48cb523d87e61874225840ca32f1b5c2c640cf88ba164c23a40cb8196005406746f187b2465a376c6f10dda18523aac3a90d1a1d2223ec86310ca20320e7c1a7039d11de23b856108f90fc62c885430bad052e2d98754828b051400b814a87df0fc41bc83eea477013420c476980221da43b3523980e20ff42938667086d48de3188416a46b07b4197824b048548ce30f81fca4630ff490b44f38a3a10d2274c4e909e61632917c3fd0cba10d2916c04d028d48ae08381848fef22143fb521b87fa486a914c3fb03d6013c017522785f20c141cb52258c6e121420b522384be0a2a6f6c8970f21220e44a88829bd737b46f5858ca44318fc027841a902f216c40b521f912e1ec290ec6d50e25486e28f8430a433197490752178a3e10d290ac109072d484e0258307028d1ede28e87128edb1db43db409183560242908c3fd0861483e1fe8432a41b198c33582b6a4130ff4904520b804a0622904c66b0865481e0f682448f3b16ac3ce5205877606f2901c13b025600ba09ac127026a00ba900c25f057506f62d881bca3ff0ff421b51fd87fa47ee3358436a3d306948f451f983da19ac12251f787620fb28fac8150f1722243c551f387660fb28f3c1a523cd20c6453883090fb222443e47e78daa1bd23bac7750fcd47c639d8754a3df225c40948498cd6090a41ac8a710911dc63b888348f8f22743e351ed9136217a8f5c849114e22628eec1a523b947a62da91e7876206fa8f2c81710b61ed2061c5b50185478e3f188910f3547762db91dca3c3204c44b8874a3bf069c0d580eaa3bb0efc0df51db8dce0e943a351d984be0ada8ebc5f90e1d47563b988a2a3a7198438751d184a2317a8e7c3af07cd46f61d191bca39b0ebc8e5c36107cd47261ae9186a38f02fc0df51c583de07c41cb51c384be0a428e0c173032946fe1a58ceca3371cdc8cd51bd8e6e168c3738746a3770f148cf4799913a1e628dcd1a507c946de10183b5051546d608781cea36720243f0c89d0fc146c61ff84010b1946be29d84c109bd46b60388432a3570b548d4c25f076a0e5a8d3c73706961b9c1f28745234b226c40451a3876e04bc8bf51a1837e06ec1db8146a33f0b34195519d86b206628cdc5a30e8d466609b819aa32f069c0b581ce90d318ec20e40f1912a1ee2077c0ef003a03c2407c775101d1d963b288690bed46561ac919382de06623e7c8a70f9d4646083802ea31f069c0e8518d898a13f244dc89d11351e8645387a08f4f21943d3518b81260a428c4c35b230f0eb41f35185876a0a328c1c5f710e6225443440c3834a030c3cec3bb037d1dce3b9879ca303182c2fd83bf0b6e45fc0de8757025e1bea0dec1a5026206f28bfc1a503791a0e34183910b19) (ReplayFast.packedGroup 6 0x1dec21388971112204c3d588f1028606b40ee83e3203523c698193168beb193c2548428884f0fd402987790f021ddc44b8805112a1d9c412879325b223c482040d58eee22543c98781100a20943bc88970ece0fd4215815f084e17d406a801091e33f44081806b1f62197c02988f11652004496886d5046608bc3898b1d0a02034c0af4a63a062014c531806f00d205c40b79015204e3ec49a69037265e410432b81e700021e043bf880510b620943e0927d2592089a9a6c6570e0e4b0c14f901aa6830fd49a04bc99fce3ec40e28e51203603f41f18a5714ea0f540e54a63a04e40c45318bc8a64301f4937934e97933f9c029934d202a197c5e490370cea18c4317902d264240fa5e4c0531fce4d3480a865f07ea1c1c03c8781100a209496c90410cea17f45e4534d8cae49c25e4cfe71ca201ac7d881c50e1a14640e68bc894c7298c0cc53418cae4d049a74a6380a6409c7f3870700fa1dfc42d87c1269e40540358fb107ea1e04402882525b24104728934d01fa14640e281cd14c54d3e18d867aa69b08cc388534b8daa1c3a9a4c1ed10914cbe033932e96533f44813903f061e0ba459453478cb6487240fc71120811e3e03083f50a0e071421592dd103e003c444878f01b14d1613d903a95d73f447c68e51035e2bac0dd85b10b56156a9a1c3fb08394d06979842aa58b036c962881ea67f16c40dd533d8e3a40fa99dc227058e498e93187b8a67319d42fe870ca66f0f4419b837b07cd4cd644a879294970fec525530389de13c4981902ca6670c0c27886faa6630bf417b8396a65f4bfc979807f83ce01fa996c6790d214cae0818160a6531974918432d865a0e5a993c3f5064e4b6433d92f3a5e6208a992c3fd0c5a292e0248a4a890f121c240858c8cef148c2c644f387fa196c27945eda07217b433b53238cbe19d2983c17303314c0e313903ea4bb4974000525b80b64bfa927c297062a091236cc6d9072d17b693485ec9497122420d45eda076188c81683fb0bda197421945ed8bd240c402d85ed0cbe196c80a904126061c1c92d45ed80b640ec311902d0c4240fc30b85ed0bd2292c81b80010f02201441292ff20821b542f685e90f021dfc402885b104a1f0421593070a02141c92790149497016c1fd8e510e0e13b4482807b083a48dc7e88781009220147c68825085614042a985a7037606bc07f8a4aa643015c41040818ca6020298fc89710d617da121c1ed04854c7632e92838c6219d2410c03925d6206e91a80788103016c1fa85070856206c4108895110a1ddc3ca8079000a058203fc6552505000603f800101014c6e1988242a6330fcc01c840ea62714042838fe72617062c9154677a07249a433b5309812603fa482c3fb120949a63629042a49f1c4c19a8fe68cef40e490c8676a46b49a440951d380724baa3fcc3fd0a0210d2371c1e70caa0c9c1144677a07640e481883f500b6474c383807b0f021dfc402885b104a1f0433b83150cf64054371902706620cbc82092d91fcd1b8e81c86e30e07193c98746e380b640e4383807b0f02201441283f50e063f9c96c877f10b61f0433b83150cf640543fc8779112e204c435842b0a02410481c865f062a0fd480d9043246a1b8c81f88a98daa1c32371c6e307c60d32371c6e905d21b8c2078fd10bee40b498b88a90c622416026841c8e07016c383807b0efe216c3e08677062a19ec80a87d90f0220144128779112e21ac1fa93152082194c930842b20861c0c9279235120a17da927d01b02d60f8c98c86c3207a12a41648fb104f603cc0448f8ca46b19e4984467b83ce195c114467780b61c1c03d8781100a20941fa86771fce4b6498590408cef1dfc42d87d90eee22549279027031e19ec33b90150cfb197c91a467b8efe216c3e08781100a20943bc88970ece21ac1fa8e4f0cb64c5429090150e2606140f3865724fa1b4401281010bee10ac113901b002219e433d867d0b820a5c14f8fb1095e03b441980ff113a024c3c1c783010d493e98990410ca6493c80a901b07c6197c0f6901b048a4c6614b82c6a62f133c277840f20594c2e821930b07ea4bec2155315866a4c4e29087108e0f00c401c8035262519de820865703ce0fd43bc87810efe225c402885b10d620943e0842b0452089c38382970bee19dc33c903d0cb21af2989cfd1205a13bc980c3fb0c621072938c1e7063649c403f51d3a062016c81b91d3204e4c4c80a81ed0cbe092c121833126014c4e818901b0cae079c02d807f26231dfc42d87c1044e0a84987d03d0d86410a986c29f044d474e02d83f50e461ca403f9043208240fc3c0877f0cb61b54402885b104a1f04983901523a60cd47f3850708564c2e32793098d8640f28e9c3f50e26474c280903d0c9e10aa983c3f503ce195c114842b062a14043895305852e03ca981d031206e016c980d04125fe206c44a877700fd4b2614b84a9259240f297fc3f50ca6141421552c187ea079c7f387b910364b04970842b062a4bf682092fb8a021c42951c3d925454be600980230c7613b420e52f7a3de207297ac4f10606051a979c85b0f814bc62be848ca5df079c32b844507ea3ec403f87810efe201442d88250f8210a421582270952141414b903d20824b2633087170a37182c35e40098a36145c2c6400780de405403890310cae01a47d880030002)) (q (ReplayFast.packedGroup 6 0x1f41af836106b21de43c087771a02335444b8805112a1e44412879325b210ac0ae90410a020754334921d023e1ba481f429b8322001c122d2092061001e02b800507ea111c59883312082497496c4005a072091432e83fd0f1e001414d80592072091432e83fd000e3954728832720821d9c81b8451205a18c480d8691002601b420e841b1f6216b414f886b257e149433b486b890211fc7c692df20761f4603b827b0f2b1dfc162885b0fb11c1e3e185f7100a21c2217c0712651001680d9039048a19741fe842f20821c1c81b80050f1f46b47f340058536079c02c865504521efc44287950f7222543bb850902c2001403b47078536079c02c842f2082195411490390e0e1ee444a87770536016403b442fa072091432e829b00b2079c3c78fe70d2201b47d8829f04461ee43df8895110a1ddc3ca842e8f1f0ff40388527086910be14d80592072091432e83fd00ee00140b08501085d1d9e3b39038853740e4122865d07fa0a6c80a4767848a19741fe8c6e8d23091490c903888671974213c3fd053701cc2194245848a014c81880072072111481b87070536190c32f8659202a40f40f38a5f20350a6e8188007087a40b42229037048a40e431885311fa21c1c02986750536092c80d90150cae109c82087dd1fce01a47d8890505ed109e1228053000e40c42229037087a40b481c86310cea0a6c80d824b202a195c0118013083a139c20d85ad25f240fc01083f5084e410a28cc89710f5109e0f384650c62395436186c5207a40ec15086790c42089c3dd889710f621ac34885f704f61b447c6870d0c2a120428c86828537409c0039031088a40dc1228053084e01bc0358fe70f1e0a6c8204245a062001c12287d10ecd1e3644a878c94c709ec311847126591f4680d903900b61c1c3e886430cbe196480a903d03ce297e1508227120b1ee444a877700ed1f7602d81030fb91f4680d9039000e10f481686310cea092c80a865703ce1c1c02d87d091e3498c16248c981e60a5c16248b9804a03ca3eec3270a1a4af433d47d1a62201da3b3c445206d1a4e0f3933a848b091481845eb89da155a298c631054509161228427a02a409c80d8067000e40e421e824f205a18c433a86590cb640f482082a100fe1ee444a87d107c60b1a122c427206e016c1224427888a001a14dcfb1203640e432f81ed204e0fd4003843d0e0e40b403b83fb0c621de444b87670f121e44213841d246e241402484651fa23e3407c8103010a4b3c050809f119209ec08c903b11721a5c973830e848b406c81c9027048a4c54820829b0c5e4cf214dc007087a0a6c81642a389de241214dc3fb2072197c38381ed204e14c420e9237009211947c680770ef21dfc44b885b10f61e243ee87d907c60b1c927871d1ca6393c82186c50d8640ec81e867904f61a4434982c50146028416485eb0bde0eac151829b2336003c1a5889905a61fee45387fb06ed14c629890268f1f0c7c2868007207210f4383902d0c6214c44828fd102061c0e0b080770bdb1e54442877c8a6313b499e4245a0363f9c81c865f03da409c003843d0e0e40b41fd863100ee1de43bf8777112e216c44a87910fb21e4c213841d120a01247c68531062a091414b9269268a0b12298cfe71fa2040c0b085010326155a213c4cf09de13b47e8903f020614c2003d0390bda001c0368fb100e64054029901b00021dfc42d87c105ee194498740d583ce0a7c000926f0445020632d86750bfa1c3a03ac4d500820482003d0390bda109c04090152062195c06a8075000e406a17ec3b50621001e0348fb100a60bdc3dc88950eee01ec3838007206d0bde0f3930c80eb02047f39031202a195c1fa805305ee1c1c029807d0f021dfc402885b104a1f040298fe720620fd404090150cae10ac03a80d50cf6056451b80e115f10356818842700a603540c7817102de062c81b8fd1006a01e43c08805104a4bfc40f40d5a062020480a842700a63f9c06a90310cae0fd417bd0370a0e497421542b1912a1ddc00040d58e0e01f47f3865707ea1e043bf880510b620943e092d908564104280865b01aa19ec18a87130bfa19d206acfe707ea1e04402882525b2410432b842b0a020d643884081884e014c010806f00d61c0c0378fe711e240dc0358fb1084e092c32f903100a600842838e551ca21e3c06a80031fa202041b4836b047e0bdc17e83d3052e0e5c158903d09524b142fa4081862a0cc4040904091e3109c383806b1f6201bc7f3824b0cbe40c402980210f1f0fd472a8e5100f21e04402882525b217d4820903d06620da41b5823f075a0f4c158839705ee0b647e887130a020352381d0311fce3ec447890370496197c07e8a5f062a08fc14b87030f1d297e7f38fb1038a39440409041066208fc52f83db0395035601a810301aa01e2478c70703223f44081807901aa1404286904110270cc43884427a04e40c40298a63084e40dc409901511e23f9c03490310cae40dc1fa805300021e043bf880510b620943e0842b0cf6140418a92ee91e3141c9a04813a062298c213903700de3f9c283806b1f62014c4098005038a1c0c96e4813a06201ac7d8805300f21e0440288250bea4c3a213c053084e01bc0349015269a3ec2213c707204e014c7f39321202a409c7f3870707ea014c009801f00d63ec40e280790ef2) (ReplayFast.packedGroup 6 0x1ff642b856e8fb721442b7437790020dda3c3c7ff06ed1e163fe837685a71f6c16940878f0e021a3b1c785010d00463b180108ed71dac00850278cae019c24f8428a037069499f50158cc64afa2fac0610be93f9e2d592889fa3152c95c467b80ce19ea7d8c44524b50c4e1fe83129f1b07ac95646df8e7a1b7a0fec62503f93956033927c82971cec0a54e5387f648ea728c3d3239d393e038921a99ab0fec9124c6f87f648da62cc07124611e760d2879c822306a4088426783de099a120c1ed048108fe0f6823e88c70ffc23141b9834a06e20ddc1a5037507060d281c0843707ac10d421983d6086210ac1eb0429085e0f58216847b07b411e441987f6106220fc3fb083d1d4e39d87528ea31cec3a8474f8e761d3a266c401099907360d381cc83a7069c0e941cb834e072a3abc73b0ead2f261d5919a88370fec20d441787f6105a33ec06f0cf92cc603991f8963b0fec9104b0d87160e1419c429582c600ba147c28f06fa0a52424c56f06ee212442b4525889e149257cc667241d2bae331920e94970e0c1bc92a292cf18dc525487987ae46aa424c865100120fe134809c8f870b840a347b9900a1f0a3c9c1af013d1e460f382a124cd1e3e932866e8eff16d48d0476783da1e42381c66718dd1a4642f8527913a20fa292c3f30c3a4b9221ac3f5086910c603991fc881f13d495542b189b20a6e1f9840e8453079c114400780de07b419a9294800b406c003829b086214943488fe7000a140415890310a4e1c0a348c0050a020ac4818878f202a2c3422d8001000a192c0f3877f10b61f04965822725c20c541509041207a1c9494d903e8a4b10c4003829b000a19b412880050e06140415890310a4a19ac0028725269640fa292c767000910de02b881f0bda4caa158c00508b60fd4324805b0d210a6e003829b08621494158441d83da2baa158cb0d000a116c3c79015083a0ac43dc441d800a192c1fe8af9083a10da3c7c00503da21243b3c3310e071c7c820452585360ff4002866d04a201cc8fd429b800a001c22d866d2062192402d84310536405412881e718b2141c2828fe720820ccc2928fd1006a01f43c0877f100a216c43c87c1044e0a8481e86610ecd1496002845b18b2141482085071fce0ccc14d901500b64c4c03492ee8537016c002864908b614947e8803500fa0a6c3c092ff100a410443c878e8a4b001422d852525b63f9c037832f2455149602d80050c920fd422d818b05363f9c21ac507085510c600280070e56409a20ec66b0cc6405481e818183ce4bb2003c525206e001c002818108a640b438184310a02147428f90411fce2c341fe841d1fa200d408180050c8e49cc03b90150eee07b44248895062a1e4c0b0441d800a13bc026841d0c762cc2218d03703020014229902d0e06259c7e88035000e149458683fd086a3f9c0388430886b0ff403b877f10b61f0457c84350c86199c335904124e6405257cc00500e601b480a88e11f61259e27781910aad1c0e0028525206e409c57c870290d7482419e4703800a0604229902d0a4a40dc81383fd000a21ac21a86670e0521ae00292f90e4e40fa0c0c525206e001c00281811fa200d45e49027161a21ac280851d0a3e41047f3810300fa1dfc3bb885b112a259c3e0879325c2058480a8315109121ae81b80070a4a06047e88bc910d6409a586c059163a07b480a486ba06e001c5868525206e001c002818f1fce015c000877f10b61f04435904125c229dc80a80fd0cd6297a435c66710d640540f6833110912f2681b800515f22f247f380011c9e41043338cd514be4b8a727c72100093356333886b202a07b419a884897930014381803500ae01f41fe866710d64054039843696631c6481f486b800a192c3bf885b0f82297c4354b1d80b2015c80a8fe715d70cbc4244181a06e06048138191000e2c32470c64b05ed06062929037000a2be4575852507fa40dc0038b1d00e2041c0c088e1145a03fc07e80dd008a00ba594c08b0b192c762929037000e001439090410cce297c5e44aeb8a4a40dc0038005031a3f9c5e48aeb14be2be628e870295d7015c321866b24e2405252fc06d23fd21ee30e86450cdd1496292903690d70bdc7d8481f806a01ea292d0310a4a001c002844716191e46334931a8d230a6c215452580b60014223864907ea0a6c21585010d221e043bf8777100a216c44a88790f82149480a867b062a1e44813818f25811e4603f881e8a4b001432483f5085614042929027031e3f9c28690410f1f19a41988767a43a19bc30d903e8a4b001432483f50856140429247038e424102348c005088e0002292c0050e4e1c8481f90410daa043e334870c800f00143368251000e3f9c037810f023f0ff43359216821f00143368257000e3f9c128903100b60014223864907ea0cbc0c7806f1caa394414d8b3111ea10ac2808705023e15642ab8185030641042d28017021e17243348713243a163427f85fd15d6120420d42458f024a743374007800a19b412b8251000e0c5429282448cef4a743c0452580ae00141fa8649088e0a6c96c92fd0855047e0c8811f0aad0a6e002844724b9047e002844707ea133c2779303205a00e440d840e800f015c14d8fd1006a040c003903107fa01cc33584350a021c0a003c29b1fa2040c01a8057000a0fd43248447000e))) (q (q (ReplayFast.packedGroup 6 0x41c401a8fc700aa24144385375867e01da9b9d17508654896319922508654dc69a0900aa6df18a417580770f6207fa9b6c04b0be11f0e31587c2a6d7172c8c75365849208624b1c04507f613dc017841f015a052204ed1ef00660ac43c48215043209a4027809d221e0fcc30e829b023204544b187688563185c31f863d0562443a9b0c04b0c7a0c1c10c535d9096143a955c0490831109e7e38055084e4d749b29361226a4d6c826824721ae4aac02a935b209a013c31f934309da4ae29b4c61f00754d9e31f804f083d4d968878453007201ec19f8877208219249b09134a6c70f448e4536180e610cc332920ea6bb4b6421944279f8e429c219842725b345d48b344278866199402a935d084e4b648264427884e011c0278fa9221e114c000877923de40ec8a84427886619942138240a6bf47fc28f92aaa6bb01540399135088e19240008777248a10a424f9150884f0a5c2198665084e111c32480010ef60cfc3ea8877058a19bc1348617042d4b6696c935b8c92111c01b861f26794d661338396884f109c89a5357807201f29aac33f10ee111c324866ea6a7182c2fd86faa6a3187c32292dd00754d3e019805500f51076123841ca69b00cc03d5345809e4d0a99ec24500f54ce622c9150a2df21dc412c33f000110ce21986c88beb1c948af44a589de394a24bc4f7092d10ce2fa9135262245bc2fa9135214e10cc838882522a110ce252910f22de17d489a864f08663dc47b6806b2582413401b933922a14b0602787f8894f01348d644a5a2de17d489a864f00b6429c7b58f6f0072498403d84a5094e12743bc877723de487c0789245030210ac83892c1209a18ac01d829b081a16642608479105a2002960c65f0c66220e124867490f3115c22692c122bd1fe612488788d6f1fe40b041818ca206022fad329086710cc7e345f1849a18cc17f82188867429c8b785f1007200d48878fe10a62457c21987770002115c8a8443381e2491435b85f520e210cc89a45f1a14e45bc152805500ee1ddc44193450be117d698885f48d6f194443746b585ce4cf22f8c6b50be21ada9a2d0a700aa45bc2549135243201cc03b90710eee1944078886ea68301c490c533f8c56103298dc65100664c6a99ec62903fd466e315919aa677193c0199339893a4982997c2d506754ca632e8312988b087486b900b067a0c6c62253278cba4b42990c65100b24c6e15592c2a62f49bc11353158cba19d2158c2b122e14c4e335824084030b84100531188864542987c4410cdd478620691e10cdd4c361f182c8807700ec13a9240a2eb1b0c8ba530380c60c6c11452ff9082213a97ec63d04314bd632f92d0a5df15c429652ed8bf2483a973c3b523854b960b38110a5c718cc10b4497892e457a96ed21f10ea19ba96dc57b0bbd291e0d78a46a5b3483c89a48798cbe18cc1218241043221e410b52cf8c7e0862965c2bf145d4b261d783e7258f0e1414852c58c7e085a960c531221d4af602181fea5731c9c8b852ad825e0edc2da917ea5571cac8af47c380860a6c0ff84cf0f85125e3929170892312442ba8496904b195c03382a1093a20920dac04103694a8e35386c8a53b0acc332920691c30acc470529b8206057221ac06508694a561ab83e6a51b0f441f4527d80c217d415292c4a4e70b5418452718cd20902934c4670ffd47d63118085007a09ec05091f5081906d626a840a836706cc0da8848a4cf16a43a7526586fa06fa818c05f206105460a88768a4b7169c246524f8cfe21b281dc03d207548f6313829aa4770de41a052378c62106a919c57d0bc548ae32d8674a44b196433a5221876245fa90ec3d50395486e16b8110a42f196c99c520b8cb622a28fdca9b06962aca8fcc2db0221476e2da81baa38f15f42ef51bb8b9207328d6c4f710d146ae2308090a343392c726858ca33711b42065181a3de0a6a59fc53f167d43363248428a087192c11350418c3a19ba81fc66323fd40f6979867aa07711b491e4825904a395281cc637083540de052802ea063409c32b829f104940b63af83ee967717248c74b01a4160312577c5ab03752b5e06d92c7044d209641287b9044d23863328240914f2cec58081d515dd034e0698768913b195456b48978cd24a3244ac05724e5224602c92c28f23192c3c848898c3219ba341c73f0d05221e39f9180910b064497a487180aa2382437c05905ed21b61fd92e690cb019c993486387ea4b6242dc719219921660f292328eab1cdc3aa40cf8966033a42bc5b5238d1d2e39b874a83f707940fd420183ca08020fcc1e503f107fe0f281fe836f067c0db440987e61022205c3f3081510461f9841090ab0d148dd41c78342071a115c1e70455088e0f3822288570fd4215422783ce089a112c1e70449204639b91da8e8f1cdc3a3442d87ea10b23a4c7370e91021e40880868fe320443f8479f90221e7a3fec8650ff91d8e4328762908b2194431482f90ca2112402c865105d1e0640287808ed7216c3b5482390b6208a416c88710591f8e44887e28fb722743ed4785913a1e123c1c89d0f0520a644e88288fff229c3ff47e9914e1fa23d6c8850f5920ee444883a8f5722243d54789912e1e22169c89505a5004644a80108bef21c42fb485390de17da428c86d0bed15be42c856e909f214c2b7480190aa15ba3ffc84f0add) (ReplayFast.packedGroup 6 0x41348b3844700f61ddc9228649023a10d48af877d0fee1dec3d59335001e027c219808720e201ac94e8247062a429c86b872707c645c41a682e10242070c07980ef011203fa090d29b02ba07747f08101035a012c2788148810f459c324844700f61ddc922842b023a142c07884290b820cfc43b877b0f561de43c483f5013e034421986af1ed63dbc0f3867b07960c840ac81530022117c12e90a7010e06cc0ef408788be021c3b188370ade0ddc25785d307c2078208ec09f22ce1924223829d209a01ec3bb92450856140480580f1056241c433d831520860a5c21381c300d21de43c48ded0ef61eac19f8877064a435c9858fe1214e12647d4811d01120614914818f221e0aa48af411d81e2410c14c900b0c92111c922842b0a0219ec18a809f00d2435c9858fe10796079c21483f501a23dac080801108be021c3b188470fde4544195930f059a410430d811d024206c429d84c109b512660d781de884f01a445c818883bf459c2238649053a41340ee81df057e19bc82080a30c36443c29f846522e2457c2769366864b003c1a182548563027c034829d209a459c223807b0efa1fdc3bd87ab0ef21e240078433253a0acc12390a721ae0ac47f08325004a05d40794325853a41348b384470e4e45c431e8315013e01a40f583e3069a0b841928fa9008e0224079802f02d623d2192c3e3035e07740e180f3002a020c41f821a85630a748269167001e091c86b872722e218f404f806903d6012c183810726aa086c30e910f07f6258c27b928505220eec0a4429d84e644d402d935b22cd09ce21986630626027a007c433013e0c1489a800f209a10cc19291670cb209cc31492d122e109ce219832522ce429c04f80d520e2195c02c82b1001e413401b915100f61ddc078822705320a74922842b0cf61de490f926109321b0c1fa81e701a23dac7b7926d03fe00ec13982bf059a1e1c1bb8c4b0fda1d8c1f780110686054c1954325813e003c826843301aa41c402c935a8563027c21982b1060b01b4575400f8866109c0078aeb05634c4489a400f884e10cc0078aeb22690aa601a881f246a1492143c0ff14f1072602380fe801f10cc00792d8811b136491e400f8866027c06a907100b202340078fe100964d8417f91710432186c31f910f007201f43bc872523de457c14d81910dd22c1a007c08d0866027c06a90710cae0fd402c803500fa1de43bb833f248a21dc72a842b001e0c048b8809d8c3619ba007c5c1006a47bc1588433013e0354838805901a21abc7b58f6f0432013c023910f1f52187414d903b013a13040078324811b10cc04f80d520e2195c21380591ee23db486b82a909ea3f8401a807d11221de43bb829723de37b40789245056219ec21583150a021c9c8b885f10c3a443c0278219042e0b8417c8305050e009404681c903110a1e01a809f1ee23db40799229039204041cb811d050e06bc7d445f18866027c06a90710cae435c02c84f51fc200d499e408d802a0234913821889eb4d8495c4427813e01a40369135244a459c22382a9086603548389151084e027c0369135244a459c22380130866035483880590432185c31f863d221e45c401c8c3f00fa1de43749180884f111c32b805905fe0c047f09171006a186c03e833f10ee4c3a192d1ef00b2079c01c861d0ed20a6c206845f0b3212bc3b88800855310cc04f80d5188a41c206ac06b11c1027e43c82a91f8e015404f910f007201ec3bb80f126ee109c83880d5209a012c2f884f481ab027c887803905523f1c02a807b0ef247bc43c93770f8606448af92eb0bea062c8058343243e044c21390711ed63dbc92081ff0742429c13580d506420c943fd87df05dd1f0e1548fc700aa027c887803900f61ddc078842720e24dec43c82a91f8e015404f910f007201ec3bc921f23de4ddc21390710bd2195c325913522ce4db482690a700763ea402287c3003e486243cd0d705523f1c02a809f221e00e403d877701e2109c83890a7053e21c49b891668f8b0ec41f345f585523f1c02a809f221e00e403d877701e2109c83885e926f50aa6219809f221e114c8b38659087a44d495f850108a2457c217900b084e41c47e3805505521ddc3c69335038a4b4c00780d9053e429a154c09f221e00e47e382a780aa01da04fd377084e41c47e380551ed63dbc04f85f522be14c48b38879209a00dc153933900f50a9e30f80370c9601543bc8777243e03c442c81ff10e2410c11482cd07420a9c15487fb0f8a0a0a43cd377009a17d48af84ef0c7e4d0a2fad377204e459c8a888790be9409e22d85f58002109c8388fc70eee03c49b984f5a2ce21c4853409fa6ee013427a9167235a45c42fa84f522ce4ddc02691ad22e2186c21390710c963f1c04284ef2686106431f8465209a027c3dd9026813f00cc3c4921f013e1ad40ff81ad21ae0b840c88144a04f21bc85344f5a6ee14c48af84f5226a11147e38033084e41c402a915124be409a27ac63126ee14c42198659009a4d0c27584f50afa486495f80710a5913d69bb8631009a4d0c27a841b0126124a9bec047042d034e3bb933501e21de40f393030636040c2f9822301a64a6a9bdc2f7214d4de617281f8a6e3109c8388fc700aa089c111865706364dc489a53779fc24dcc8b39377214d4bde97b8e54a68b18fc9a25377884e)) (q (ReplayFast.packedGroup 6 0x61c1ac8c5e830f082c5fe82f3030d31f605c81ba830f0d0c5c98ac50b5603f407f80d101724dcc69b8187272a31f46ad8ceb1ad24e146874d5b99da34441e481a1059a0cac9c98d5aa72b171c2a785dea7271b9c34692d3234e226444f87fb0fc609aa5c9cb931a1b075469b4b939a1a2e4a7dbc6e70dd23592649c0d71f6d31f663e8c7119264e16166832aa6ff16a49bf420b96860bcc1058bfca14f06240cc4b878cd208fa43cc093037117d62ca88108417317c64a836110f24e449aa820b07620eb45c3420b86c20f9c1c18ced270a06f409790a703720c240f5820904161bd43088ac5014a066c0c9855302ce17d243cc87927231d7c24c48799ade4e441b0887907860f9a43cd38f06c24d546b18d71197a344412d82cd10f14e461d89384a71f0f4c8e5538d87661d740d951f1876647c29c5c3ad06ba0faa8b3c06b047933a68b3889e970f2e1c0eb8ce8a71304bc0dc53878c72085a9c2cba503ae35ba9c1c3d323914e061d384f70dd61e7c45292d2a6ff1d748f8537b911e2f229bbc63904294dce39b8d7085c70b8c0db44978b4a125a9b8c4790ace175a1b9c37305d94d9e08981b8a6c308b415b535f859a0d1c17653558eb60fba99cc5910a8a175a988c63d0c721d5a3efc0b923d115b617787df0fca1fec417856d09bd4b662a284dea5a71a342cf874aa5730efc8f8529b8b3e1d5294ac3bf037909ae1b9826b05d949b608984dca47b117423c52138b8e178a8c9c7751125459e42084de847308e495046998d421a6430a42f385e62ff26b1c3d125292bce45287628fef0d541f342f38fee0bcc69b4ac1877a2bca55ec5a70bbd2a660598a9881ab035419e4aa584060c2254cc0a7005d29de2be8492946f119c26d48c18f42071a45fc53b0df2433a41bc63726851e763fe88a285e7343441b83bb01862cdc5d185ab146e22fc4608abd22fe481454c879d02262afc1cc85990dd20bcc55282cd068a358c177814d02e21f7c56087e90e631c1442a42f3906e2cdc5d18a3715320eec2d5917f240a2afc37480c3157a166445f88c10f3a0e64089816f22ce14d42a78ac109820d2c26f88470a4e1dd444682f303e629dc119833d04a61c043368730a2cf464c51b4d6da3721d1a6b1c199073214d42a78ac109821ba41a584df05de2d063ba8846966f07646b74ac384660cda41bc7f706862cdc8b381d503b2484c41b8ac316820eec90281bf23ba06e46b1858f1ada044c0978ce9244f0b34912c6eb0fd92a661dd8ba30b5645fc0978a98a427459c5628ba31a1946b62d48752a32310cc239518788ba11ca8c0c5ab0f39443e0a681948f3b1e748bf80450156048c01747ed874a443a195c3cd0b86056438281c706561fb43d251758a9e1792579c5a915e544ae31d841a966f2cdc51b8aa506b229da5d1c3bb17452cde3fb8b371a6e0eec6864b378fee2cdc895916689931324088517181c60ad28b3c7f71a6d45463cf8846a2572e8c686c1d517492bce3ac8af298b71d642f24ba38b560b0259bcc5b166e07645a04837906e2e4c0ec8ba298b744ac686835918b544ae0ec8d0106b2312a43cc1a10e6e16541d287fb113220423fbcac516860ebc8958d7122a235bc43c85a3205a0d0c1ab835d1a2233b4166875f07da0e143fb8d670aa217928afc5c501ae071a8a8d12b1ae20ebc0eb8595174a06f405b8d670372044c0978ced074a1bac3a3889f0fc645441f3838507a20a2c68881f3059a0bc28a8c34306ae0bbc1668d10a26b18e410c512ba25635bc0eb900b174944ae1d785a90eba2bca887c2ef0fc6227c3a350d786c20662853c12f061941c6101830aa09b0ebc2e95027898a14aa805c0b723b93fb6374872e9fc31b841864fc7816e06e2561cba3016e2b0a7d4c5c70a9e17827b8c0bb01fd3dbe22e84ae9ed7471c2494e55826e0c32699c06b005d311614c832895e71a948f849639146239642285d691c31a9c05d82909173166c4084879974a02dc12e483f8b921bc241bc1d703aa34ca140d2b1050113661ed84d8903f199c95f4801a32e1bea3fbc3a50dd6046417787e50fc61dcc44f81b70e96024c34282908f87226c4084787812606da3bec59b0dca1d1a3b1c6e5179104f609e917e8beb05c401745f19082136a2e9c3d307d915be2a0912a8a4b16ac910450b859a1fea24bc5c7092d13de1d08599013613d608c81b689b3039459d449986c20fba24bc54b0bc110d632f823e88672014451441d8c7a0852192c4630b190c86450882d08f10b0605b81be85630f441a79186853b13c437c4273845a0ad212ec5ab23cd077e2d581be83bb01c490841b387a20d5c1f541b180ae016402d8fec82bb18ac01d4151947628c406b8a2a8243010c35a91e525d5003e2199175001d04760349190813f195c1134087a4d600ea007c43322ce0a74826800f00a6015c02c805b201641c489a841d0cca4d7c86b400f801e09cc89a400f853a41348b3800f006200e401a910f1fc218fc9a184ef092d003e8b384470c920fd414e904d001e027c219807b0ef21ddc3bd80f1248a4cd43ea842b023a053421a915f010e410c838806b0566091c0a990a721ae0c5439391710c7a04840c9804b060e0f8c10d82690581048604f815103864a6c0ae8fe1020204820a8c8e501e62bcc041815082a701ac94e412189e2484a043c297053a) (q (ReplayFast.packedGroup 6 0x391c9e18683148e4f1c71d4a4790fe1a0c1bf8391052200f49e18e470062291c6cf92071b92092c7218e1b0ef61f549864e1b8062162c2c085790b0e0a9c03b8dcd00b64ca48d04dc98062367c12b8e59065e386c02b80770c8a18642c585810af2161c3bd833f0faa21dc9e2866f1b9a111c6dbc3132341367e321866b0cbe392c72c805b0c32111c99e4a478356069c61082a501e63732341c683007a21fc9e18e4703fa1ecc43e87d5278a298c0d581a7148e03cc6ec4a479c8e00f402681ab034e03cc1bf8391052206946e480f5148d1a0e1bf8391052200f443f93c31c8e15e42c0858b0b0e1a0c0188da10c4a49043d780f1276a367c6d28dab80b206026cfc6791b4218940189241243e21d43da833f0f5e4cd40f280190036367c6dc865f049636ac6d683f31b6e1d9436886730c2936de3278daf26524f026d5cdab1b420dfc1c6804d1b3a0c241728c7a9b3f19143378453088e116c6d68daf1b6e013408f91fd166236746cf8501062a4cae02b932aa76b0dfc1c882910356069c9da8c20a78b0a9416253c39cc2370401881fd0f6a0cfc2c585810af2161c0d581a7054e4ec60798dea90ff00f41bf83910522162c0d481a50af206ac914804b092a21fc77d8dc11c2211c413d81af16f531b632f824090ff15e42c581ab035248a424a803d00620dfc1c8829110fe31b46d686232786369412086430cbe4ec46dc4c6d84f631b42388c9a98db09ec6368e73048219ac32f8ee51de6111c6144c6d8542308243fc04b035606a4914803104124f1413d887f18da39cc9e3c2a10ca201641629263044d31b60d581a92452091c1248ef30c8a31b4777d16f111131b61c3838d088e116c7728eef166247f43358c590a3a0cea43fc27b034a11c43118a6318da2dec639887f0542205c2068411023237ec12484531c154f160d581a9245200c46d686232786369412493b31b714f0e0d581a70542194402c82270f820cfc07993c1854e366a9dac2a501e6366a723ce47276a36f2723c27504f639724bfc97f054a0a7c744497f8b1616042bc85871ba20a846f5497d8356069c079403d86fe0e44148858b035215e40d581a7007a3ab46d48e471c7e09f44be849507f600bc0f68609126639b490781fd1d3a1ebc32b806701e2089c14b80f312fe035c6e9497d9c7e09f40d481ab12fa11c474c83fb005e180420d4e479b523ab42c581a90af206ac0f59229005e125474c83fd08e23a7421e89e4807b00f42c581a90af206ac723827704f636840f59229005e12546d683fd1b5e4efc6d9843913c94b0e0d581a701e60a5c9614e4786fe0e44148803d1c8e15e42c58495277e25f60d481ab12f625f401753bfa77e11bc2358daca77f36cc2388eea9c8f06ac0d483fb005e18042c58579278100f61bf83910522391c2c581a90af206ac01e802f0c024efc77b93c18926106a9dfce8503d639746de860902ba1ebc07893bf241e3c429dfc1ab034e195c03393b8807b0dfc1c882911c8e36f474283fd1e22019c32b83fb1dee00f40d581a7087a01ec3bb80f127730bdc11393051bd1391e2c581a90af206ac0f6802f07f60ff42ff84951c8e36f477b8f11007a4ee472e821704923d3c229805b277b19249ddc61d26794ee61fd8ef704ea25f42368f2a9c8f15e42c583fb092a4ee472352dda5ba21629dcc5790b160fec24a827712fa4ee46d6846b1b654ee61fd847108de3baa723c5ff07fa0fec9dc827b12fa11c47238ee5042e0924779844712f14ee66d68daf1b42188c10b82491b7200e4229805b276f192499e53b584ee36829d9c645276306ac0d492291b5a114c8b7866ea75f08b41ac82548d2f1a5c34f8614a75b18dc31a84f8a75716c404780890b1a0e040df53a9a3ba0114675417b82ee05ec01753a7860e46fa9d2c3fb07fe123291ec5932479460e345868923054e8e1ec85cb02fa073a9d0c6050bf21bea948d1dd0b6e0efc8bf8045083e4a4434e8756a73f0f640b581ca909b172c0b681cc8ee312b43b8884ca73b172c0b681cea7370f640bc81caa73315349cc4a499492075c5305389a1e610f488b510ba1fa11648855373845a0ae20c3c1871685460e8c1866ea4df1a042314b37a4de08a2190c3bf0ea5082e2cf832125a5061e1058bfd030e2cdc69b52b98b6e4ae2675c5b719d535a61cd82bf1ad145c61be8379045e45c28dfc63d0435343e2db8d0ea18f0d64696c233049d0af62598d2c85730af41c282b89fdb04c480d4d0d876e4e223aac59312c61d520c3c20b17fa34340c34d6984b60a0a0c3c20b030e34da45fc4c10ffd119e116833c85e7465c2664187958a0bcc5fe8ba50b564e549c281a1237e32546768d6b0736170c0c383bf19d635a40de81131aba359c2cc86e9098214ec26f883d108e1dd417783750ffe11746b041878b564e546b5938519da061c8df8d710dce119c7f68131117e359a233c2f3030e2ff49c28ced1ae21b9c9b985ab272a35ac2e18c95073646fc0d085350aa2359c37c859b09821df48638899113e1ffc42080ff09b602e42338d5ca37f4e148df5399826213ea586c22d161a0ada9cbc63304353fb60c3819a97270d2c7f6418784162ff40c38b93270b16ac8d14d0f825e33aa0c3c20b17fa061c69b81d51a1d35a65628ba51ab702e48ee4d0f8b521d642f28191174a33ae1df917e830f) (ReplayFast.packedGroup 6 0x1ddc8f780f1081a17a44378227103637923dec059006606a40d582a103021ef43e087d5067e0b1403d8275089a39649148ef298e700cc01c8dac986332245bb81d7179d30ae3279260974318ac0434b7b806e00cc6d04a6380964e9a153c1ab035201d458a922914c600f422c84471b664b7c0028f0526d20c143da8de1067e0a9a531c075035206ac5319229162b114c22c8eea94c701d401e845b08b2111c7918db325be3cbc0028f0504ea4da43d987b50faa0cfc16282a11cf6047c4bec87f1c5925463bc807690370a5c4be4815860a03e23c9c60b0d591e2e01c93ba8d07016c9ad44d581fe477a238c085095249f217bc2f70cca198474742f79ef219a474442a980b610aa10ac3310e1d00f601e8ea900ea116475041fd80b601f209fc95103aa2742046c6030d5900f600686c51d7d00361bf8391052200f40068ead1b52023474c8215009e00c417b8ea91c7e07f43da833f027e0aa474e805b088e01ea154cc59055104fe7548e3f04fa04fc2238e9d0cd6094461842f7809e01346d48ead1c7e09f46ff837f07220a442c58579071a124c7508c6f08de13b475a831105d631ca154c87f1c41085675282a9088a116c10a42a9809e04fe71f8c7f03f902360068da91d5a00f43118471011a09f471f804b1bfe00c409f8453087a085610a8ea8827f103440a88190f161e0403c800b0f2502362bc858b080612540068da91d5a11c401e837f07220a44046804b162a04fc6398209185504fe6ff81a516f6100c2bc85870232323464b8453087a13ec2a68ea9245e3a72046c5790b16100c24a800d1b523ab4238803d00620dfc1c882911c7e0144154808d027e0c0c64b875719323ad2154ce3f08e2188c0fe8c2b0f6a095c40b840d087a085690c8e9c811b11c4311808d0322062c7528e2108a2015c40d840c811b11c431181a5028a133c20888190eda07f203ac1a7030d0036046837f07220a4401e82f71dee36f40188a631cba012c0068f4f08a601d410a8f1105523d8c43d831310e619ac0788dab1d090aa64be82b31b923a1210ac4530356069c02d864900f60cfc07992c310ee3a1443d82b31ec501d6046837f07220a4401e82f71dee00c46de8a631cba012c0068f4f08a618747078de900aa4d3c1548777067e3d0c078887710e23a1433786470c923db4788851d23f9003677b800d087a4864788400d9dee298c72e86331c1e1a0c3bc877723de37b4078800d00ea3c4410a8e8504924c8a10ac1ab034e195c9dc40758c66197403a84f30cea003c124824d1d0a01fc76840759c1e3bdc0d285790b0e3d0c27d81b509aa324404d8ba0801b18cc006805b00b2015c7888e851c66092421782151e860b8403a46838d0621fc03d8f431c66016c2178f1094c705743da833f14c63d3c90c8f1100b610f403d4a6382ba1ed419f8453269e01ec9a88de900b23d8c4be82b31d090bde018804f009a391c72e8e0f05ee1a0c7a1887f1c66298c7a7800100ee111c02c8f11023e3a12531c03110fe38cc2178d9f1e2121fe02b80768d070004153844508b637a478893291e9d0bde6de87790eee1dec90f80f1248a1f54920936926f217a430b86291e9e3b447b3887f1e861a0c788932704963a14162805905ee0a5c4be8de890ff162c2bc84ed0926105a341c05b088a3ec4614842b16263db41ac8501268d091604280a0811b1a0c122808d15d636ba046c2450d0600f40188a631b3621fc6dc8659011a110c6d9408d806221fc6dc805b00f61de43bb91ef243e03c46e2808d0492369432b82f69b8b36843128e42811b00c40d481ab2452012c6d68d9d011a4b446e24e439c8e49046d04e1b80b606ac0d380f30566369432b92c294c7016c018897d052e0acc6d28657120a089a122c683007a00c45318e1b00b6091443f8de512fa0a5c1598e810cae089c96187bb087a487c77981fd009e396243fc05b0c32111c9db424580b600c4122887f1de6013c72c81fd1c774dd43da487f887a21fa122c619088e1924122934e9c3700c4575827b1e1a386c3bc87d3058a0a5c4be82a71bbd386e30c858b035216042bc8587035647bc90f81fd234248a4772847108a610326e4c0590c964b0a6dbc459060a3c3263fc8250f69298e341803d0062298c312803b0f6a0cfc63f8d9f80b601da63fc62500761ed419f87b30f1609ec018807700160154050846f18fd32663728c989907320c78284571e11320e22184451e4531fe6f083051e09298e341827b007a0dfc1c882910b1606a42bc81ab18fe298c9148209049a12549df8c7306fe0e1c36183e919060d2c7704c7f8d06298c13d837f07220a442c581a90af206ac9148495277e30aa531c6c31cd121fe23891f48fa318cc98a468387220e1c34182b705760a5c01e80310fa2391c43f86252482291e3d987d505891f461c883870d060adc15d803d06fe0a442c581a90af206ac9148495009606ac0d49229052e00c45238a6318fe1f446d6843d1b3d31fe0d581a9245201ec3bc877b23de1f54162827b1b5a3674311808d1b8a4ecc6dc824925e9298e6e08efb04f611c46158209045a091c6398c7f068e3b52523c1ab035248a402d8d9f14c6291c78a4d9f948e36ba531c27b058a1f4c28c8a631dca291e335831290ff00c42c585810af2161c7238d9f058a1f6419f807700b636da341c03d10fe))))) (q (q (q (ReplayFast.packedGroup 6 0x16042bc85871b5e09d48d0403d9bca0a7c740403b893e3732005c03d07220e1c0d581a70146002c78280951e5e00ec15b8e7b01e60a8407c8de109522a3a01dc00b01463c1402d8103007a36cc1538079072206a41bf81ab03da00ec145800504ea047c1258ec7033a028401783fb1dd610f45d040a180b60284026843d1dd506767638e071c764de208fc00504ea3c1432f85810b0e047c33e87670a6638b479b850d185d047e002827506fe0e3476392d11e660c2c1738c22814309d403d80870ef218ac90f8eeb26f2325a01dc03d054e028c03c865f012a0e441c382490482135415d400b8206002c01e82a7014601e4006803b096202840ce846d1b5e07e408f419d9dca127435f8efa8143002c081803b096200f415380a300f200342c581a90b0215e42c381ab24521afc08f819d23423c5413a80a1104a1f620cec58b0b0215e42c381ab034e016c24e849f1cc237ac13a80f300f60a5c3ca411f848a36ba081c1a903562dec9148c728077028c01d8daf088600f400682a700f2498432781028077002c01e82a7014601e4006846d00763b94221811e807700f400582a7014601e4006839103520dfc0d592290516119435f81ab035248a4316858b0b0215e42c381b523423c5413a80a1191e1f4c641921f082e00ec276819c836b1b140d581a92452110c64782751cd1025601e800d054e028c35f80788017003401e82a7014601e42c581a90b0215e42c381ab012a110c2268daf1dca48a48d082750016028435f8f14814306ac0d393c5058a4c146ef400b80661f4c3ec8789067e02840058076812b00f415380a300f202540da8dae848b12746e041b580b606a40d581b51b4248a46398dad00f61de43bd91ef1076103408a85e91b8249840fcc49f1c36366a0dac05b001a00dc03d877b10760454081c6bf1b81025601e82a7014601e400680330206206c04a8ee5023f1afc99d8efa812b0254081837f072207cc1458c29191a0fec1bf839103e60a2c0d481ab023e00bc07f88b2833b18a478c411f86fe0e440f9828b007a00cc05181a5009a10545418b79192203e408f8e05023200043d881f8823f00cc0d581a700b64cec043807b0bd21de490f81f901e64b0c08c8dfb1c2208b494e4103807a0a9c0518079001a162c2c085790b0e047c8d0933b0205047e04a8033007a003415380a300f2162c0d48579035648a4247819d18ae092473b805900f61de43bb878901e209140c0811e833b016c0d581a924520254019803d054e028c03c800d00f64cec3bc877b0f121f54122819d023f092408f419d8b1615e4247803d0356069c53c88c901f1047e35f858b072216041c385790b0e06ac0d382b72761045624e84b8812b00043bb80f10ef200f413a8033001a0a9c0518079023e045499d810326760fd48f782690066162c0d481a50b0215e42c381ab2452123c35f8efb081a17a42f7862724c23dd424f8a631bd638449618e890492025208ad1ef04ea09a42c581a9034a15e40d58e4b2452123c77286bf07e6103478a85ef0c4e060478c8e7714c60924702809596de025408a411f807a0a9c05180790b1606a42bc81ab00b6016473b8e4b24520924247828682071afc73040798b1606a40d28579035636e47938f0d0066110c1fa805b020601e413a8e5903d648a42478ef3173e27844f28095005e012c70581150ef201ea08ad1ef0ed2045420540799b723c9c786810300b6110c019858b035206942bc81ab023e39640f59229091e3bcc5cf8c8d13ca00bc025820d1c16339408c8079246a102a08fc10300b6110c01981ab034e4cec03d80871ea61de42f48789048a379496180f305663a02081c05b088600cc0d481ab034e11b477992291cb209d403d80870ef617a43ea9261093e23246f240a3854e00f4006839103520dfc0d583fd0f7a07b40178031243236e479381030c6e48a4026828b1cb2382c13a80a308ca047c0ce8f3f00021de43bd921f0faa4de41628ecd052e2cc418a832f066238bc7ad8509086d06768fe84170a9a2c4a08fc465035606a41fe81ed005e013470592291cb20dfc1c68457096e47f420b8f3f09da152c7ab831105d631da051cdb9035606a49148e5904ea0ff40f6802f009a382c7938031033a115c79f811f1c5e028c43f419d9b7206ac0d492291cb209d41fe81ed005e013470580310002028e3bc8789035e028a081c03d054e48647938dab1ea636646dc81ab03520ff43de81ed005e00c4335819d1de61134236881b1cb2012c7058db704f209b40da8e2f00ae040c03c83150ef21dec9a491ef1076091c20584b91d9a135c26884a109360c6418b8848836b06ac0d483fd03da00bc0188db91e4e206c72c804b1c1611b4226866b00021de48f781b524623cfa081c057020601e43bb93350d6d36de01e82a70f7a48646dc8f271de6113423681ab03520ff40f6802f0062206c72c8db70b1615e42478c8c9b6f06ac0d483fd03da00bc134820526260a5c41287d90589206e226881b02b936ae00682a72432367e3608f5e9933092c98a4c97809a381a644ce7b089a39ca63fc059120a0602437cf2f089a3bea40dd1e523351ef690c8421054e00f41c881a906fe06ac6dc8f271d0200cc02c87bd1ea6206c779922905163964128827514e203e46db80870bd24b0a40dc059006611b4226807b0ef2) (ReplayFast.packedGroup 6 0xe7c8d34791a4f61c64390871f219d1e3e0d288568f130ec40de42278c72089a3c0c04f25891dee1d9937e864316dc1904771809e3e323b3c3d527390dce1b9827e8d6f17242a885e08c4f2c744b3828a8be706fc9d480c88bdf45fc0df80892405162e11692a08b0f0eec8c04579816e343226bc2310d76476226ac0b91fd912e61bc828c89530edc0de4485816e03fa23fc75b23e511c62e484298ebe178a139c3d704e50e360b583d9066d0e1e8c7818685ef0e2c1bd820305190a9e15b82bb011234ca13cc39f0ef909b62da81be844f011c144821a836b11fc242858c833b170426087710a21053e02c904281f30bac0ff40db85c21be2043c327196102163c7822680eb01a4079403b83aa34fa018c61d089e1e42008c361049d002e021862b2481000e006839103520dfc1c3838d0356004401d803100ea000c641800b03da1afc04286c5010e0fec4b38531005e01ac15d80f9033a036c124824b054a0c241f48dd7036a47ea005c00d00221afc03a80031906053c01880850542002a0a7ce77088639ea005c00d00ea000c0428391070e0adc0188011010e259c298800b00a6036c07c806904da1f0419f814f006600d46ce426d83020a9c2218e76829f25f4221887f1c55036e0d380ef151e09b40da84a91e09021678a84431e5d000e018803b002200341c8838707fa12e4001800b00da0ad435f80f912fe2a4a001c0110006014c90c400380224ca400680110d7e0ff401d84b9001a259c0428003007239cc7758dd9029e3bea042c3fd007612e40188075001a259c6448c7f10dd00f6011927e806300c474e807508863a82018c03104f201b46e983fd007612e473680590022003435f8eb1007a36a4042814f1d4100f699280db1d3100c613c806d1ba60ff401d84b91cda0164008800d0d7e3ac498d803d1b521f0401892d484f30044006800b264a3a6403a80db889a3a8201dc03b01b601d2122c49d185505760ed81d915c5047e0eb8ae881b7004c0058049010f021c21e844d1e09021e77284431dd501e640c8781000100ee009921900230034008807512ce2c5403a8011001a259c779844d1e4d00c60d281ab006200e401b8e991c7e122414480cc802300ec008800b07220e1c03582b700f10046006800b007600443608f1f010e038c3138ac4810f00ec03cc1a704f100ee008800b00a600ec7868e9d1bbe36bc04284d5269e1ddc3c6807901b60a940438f1480f301e4043c00d0d823c7a03ccddf048a3c1201dc03b0022002c0298079088e1924043811f006601ec9308777067e491443b82f7036a014c0378dcb10c637c4324800d0c72008c357867f02ba49d426b930e85ef002c037849f095238b40aec64900a610ac280802110c6057410e82f7001a3bac7978f370cfe21b4799872710263b1a0aec6492081047e32484471b3600043bb92450852127c6d94087888e021c0198da91b3636948188db2810f002c2238053001a162c2c085790b0e01ec3bb80f1010e374c6e881811bd61b046f94087888e1924005805300f61ddc0789261093e3a84324844724c2127c4388e7a80f300347548de51b7217cc2388d9f1ea500ee008800b00a62dec2f7807b0ef2487c01d8f0d1d3a01e442c8e4a8077047c5bd80110bde021c32492610d0600ec00240878016094411b806f00a62dec00680110bde01ec3bb92450ef2487c0108ea91cb236e46f28e2f02ba021c23888631de618a47a98f5b249e3d5a2f7c5ef0c4f111c2f9c4431e4d17be78684d588b23c1208fc00b001a03e408f819c807b19440c082270556374a008c00b00e601b4038805309aa01d40088de508b23782008c03d08b238b46d98e7b0066021414f8010807b36e47178e81007a00cc042801180221ddc43f44d78c361b546f744d5801601b40398071004200347368dd31d5236a47108ea10c9600cc22c9321269e3ac43bc8777067e19fc33191ef01e221dc81d92e11d323ae4436809d1d69085e02386390512085a111c94903aa248a069d23f145100360068f2a8197195444a400d8446034c0068dbd07220dfc14680fd019512e60d481ab03da01cc01744a18c56010c24dd26b2481088e75680d31cba00346de839103520dfc0d5828d044600dc24d806d094200bc0f68e85060a31fc7b144a1801a36f40d380491dee11340c3449b834e3c4422181868197162c0d285790356032c06280490919088e0d285790356006c9d280cc81a701d424d8e850942014c2218459089a115c1118f111e9e3bdc7a18e3300da14c46f48e0f006a1f44126887f01a63b42250c00d1b7a011c0f581a9035648a401783fd1dee10e4788449b80ea06a40d58443089a3c4477b80732451003603a80930b1615e42498459089a3d3c77b86310836004c00642238886116422b8f111e9e10bc7a1414f855619442518ad68023079c3c680f1044e088c06c85f3029e004221bc54f257d0cc60eb8bf2863301ac07942a79d423cbc0c08e7a850f168c1d5874884f303fc077426d836a0916251849f1e2907e60399312836b162c2c085790b0e37846f5849d1bbd047e0d281a714ae291408f86c10b0215e42f1419d834e295c2c583910b020e1c2bc8587057629ec53980d71ba637846f5897f093a01cc6ef411f83ae29f2081ca4726d1028e221933a81430a844788180812b1fec42e40798b16)) (q (ReplayFast.packedGroup 6 0x2e8257bc1ed049d0cc688a8447227905760ae8331172905760ec81db16bd047e0ae811f02ba2bda5bfc637082d107e31b841e94e729cc5e34051826601425a8c39d07360e7c5bf4b09956a1b9455c42fb8a7e15145a842f585f60bd2530cb0906922c2a149c3b5009201341494a5b94b6298217bc2f706be1e0a6a5c53f0a8a352a7edc2d71fb53f86372937a9fb704940884dd18c6648aa524c06900d63742521ca4903b607645214c078b2a164c6034fb1896e1d52538ca7114e92de61db81a5238a2de41cb4abf8a8a152455f4f978c0a17e437a4dc583d607c46e24f8d8a8a304a136c0b904d9371630986011b890a0e12d86e50d1a0a0a52dca59057e296a7bccf9704fa40727bac3c5065134be2a485451a5d35d62ca85930b2235d25e0c57302212efe51581d9146929ce5e082bf177d29c65388a729edb0d245194f678b76143a105c68d0752082a538c2bf14e13d8e2d882c09ebf007c00981489eb7170c0ac81c69eaf18442ff86fa9ea70a4402591349e9f1be467990ae9a0f06f437d4cfb8c7a1bda679ccf31a0e33ea679c6e719e521262d888489e8716c40df4f3f817a04b40dc4f3786be082412744f58746167427a47078b6a04b43834e8982ca3a22799c39f068a22e4797d1a524953cae2e592e899e71b94679441d883a4ddc3a84f2781264772791c2ab20a93c7e1cc82ee9e33053442a4f1580960a2a383c0bf037508960f3870704491b6e33386da9e2320d42884f0d8982101426d4c738afa31ca784c36126a93c161e68d269df718e412b451b8c0a146a103c207051d311662287fa9b8319cc6e04ef78a6a0652779c7050a761cba775c025003e03b2772c41500a1362e2d6858d090213fa683c6e91b15337e1e5850a99af341c66b8cde9a0f0d2c1a38d069dc30b341764ed5a73a1c423eecfdb20d2455489087dd20010b7e39e82df072d1fde1e887f69da3475445c4ecd840a095a730c1191cc13b1e10280c1051d3afe1ea91ca9d73192c1144eb587aa3ac61d783ec8e9f1a8c3a74ead86fa38b21f4c3d106aa0fa2754c1190dd20bba752c65d0c2939ee3708e7a9d43130426e4b938a762e4a66bc34919ad05f61ec817c9d3b1b549d0870e9d330f5423f4e8f856e0d641c5858a9d130b6c2c54e8586aa0fba740c16b266d36f69cf816b1b7a0e3210cc25f23860a340238633043139ee0f982ec9cef168c08c92249ce717e437b4e6d809e4b3a734c62f0ded39868f182ee9cbb011c97e4e59808e01141844e4b9a4e391e3828d929c870f4c23f4e3f8e0a4282719c61f03fd38be00981429c5b0aec15b806b250d38ae00e801301913886014801b0189367e1048d9e9c370ee437985af0ead2b0e1db812f1586343223bc47708664a6a708c3ad25011d1613280ad235509c61388744912718cc317830e8fe31fc44494e0f80de0ae2705c1ef03da0ada703d2b1050908c611882b882f305e40ba802e94f71cf453d4dd99bb20c82702c6d523ae1bd2191c3230e5d36961db81391b492dbe09e83b7034a16d4956878f0c522dbc4644ac395864df41844dff91321df2561c3090c7a0c323a5c07103090a0e1d4828325621d2a3d3c3d915850dde3d383769bf716cc35187569b4304cc6d0427f84b609fa6f9c65f240d37c602492a89bdf11ac3ec4ded87aa463a6dcc5ad0919074e6dc827e82fb172c0be81d29bd7199c3874de98796349a289c705098214ec0ac85129bcb19a43874de187aa47226decdbd0675377e1e78c1c9bb30c0c6754dd78b6e33ac18187569b7307cc6dc423982de08e217cc38b05f20a32363c75b0d4a1b1a6e9c57d015602426e8c2d5066d37360e78069231d372e1da8139017a06e26e4d2491791371637a830a9b8319c430a4dbd8cd201ac1204db982260c226dbc65b0e1d2bce3cf8af29b670f4c8c44ac382f22b0a107c6a1041d2e1e5c38b31047a01bc2974daf873e1d1a6d6c203051d36ae34282829b531a9c1474da584120c226d0c209061d367e099830882971a8c0a544fb809213ea6cec0690329366e0c781ce94ef15c453b4d9987060c2214ac169052934fe1c18fe09a67058c2644ce5888e4312657c54d098a4ad264bc1a905ae46a2615c0e9185532461068133061d323e0f9830893c3463c04489e0991304a409c802e99071bd41874c77878e0f245f14c7388c22782615c0e7005d2e86092802e973f073c8da818496f7167c2d18baa96f30b5c0174b6f825200ba58ac2b7162a0aea589d17f162606fa59fc04725c52a3e1e38a8e962b01ac1214b13808a0322574c1bf22fe011494b4ad784060942547c3c5195d29ee16c83968e2717f42fc871285270a4c18849e1839e463c03480ec883f012420f497f841a0a3a17ac2f5072d17be2d885ee92fb1f2c6b4413d876e04f22c1c58309190a4e1c5829291e320143e648c9876e45fa44ac20304ad083e1da820f10ff097c14646b98d721aec30a486f807e4dba436c64b1111218e0d293aa83fb11140fe48578b224b62135c3a104d51dfe324930e8c5300543bf40f98c5203e2424c4c52731209607180fc903712cc91e4813806a21fa3c1c3b520e10b4e2a48b3e83d307a416941a383461e0a3ecc043267d027e033809e8fa711448e947d187524b4a160c3bb058104f62d8813c8f7b18cc9b2470387fa1c0a032c06510c51ec61ea8b3a8f2b) (ReplayFast.packedGroup 6 0x26e6325866e813b192c02c8e9b05fe3adc04e886590ee0cfc9ab42ff8e7a1cec44e4001809e267c000916f0c961cf439d809d113a3ada000c059009e192c4cf81811372000418082ff1eee384c30d80350cef19bc33b92c2800301640c0863f07f6192c11483150e7e16241ca857f0aee07ac4328f7b0db63c5c0008777248a4bec93c486580b2060439e873b0e322192244c63f0e7e1cec18082031ed2371c24486ac9373013c4cf864b00b208a498d866113720004325873d0e761ddc19f924510ee49e433787050c3622747bf49b9a6361984331873d0e763c7438c8f1b113b0c0467d486599f63dda043c0392585013e043899f049a3a0c02c8eab009e3d540c087c101420cfc134807b007200d477a8e0d05fe1dc2027c99f049a3ca40438e8320620c141268f0f009e4c6c4dc93ab1eb9013e1268f0f1e5207ac30386611eba219471893ab009e22740348033006a36ec9478e0ca7573c3c7948ef500722272818ce831d561cfc1c98389056a379c35e90312727198c7874087933e09347418eab07260e249c98ef525ea11447a093a7056e3d541508e8307120e3c72787031c620d040438f5ca74f1cfc1c983890cc60c1415a86bca727267c1269393273340f47875393a636267c1268e831d56389433187711eaa0bfc70692f3806a31fa81ec4431e51389698d86631eaa09a402c80a11d5526e639e870d0e1e140418a903c933f095433881eb0c663a944cf8e250e7e1cf498d861525e63ba44dc937f889a3c1a4dcc73d13721c343878173121526e673c8389071e0ce478e831d13714bce979937d887a27aa81ed03d24f14bce39e8e750cae4df4780870d0e1e1404290831526b619ec97982a8a6fb39d41c4838f0e020c7419c89c69d4b1cfc39e83fd1d493d2639587271e914de631f873d0e764dba993c73b0e324c9c76d84ed1f2d267e4cf8ec326364de43388ece933f09549be8ec5087a39c41c9838903d618cc74b899f0cb20adc76b8cbd854232f24cfce971ce21cfc1c9873d071218549bf82b71dae0a844cf537f8d863b8a9bec73f0e7a07ac1fe93791d9e18cc75253798cda09529bac71d0e463d647a0936f89da1bd29abc45326ad389612a86711c494d9621e8f029c4b07ac1c78389066e09543198db70e7e1cf498d861507fa0e3c1c4833713d64d947128f1d087a3c02712c9c7063a0c9c71253659cf210f473a535ba6b63c2c21e8ef0a6b711442228ee89b6f1cf46db444f889e3bc42258f24a69f4d3c762535189e21bd2982d3051dbe1c9c7bf53058e424c129a7c7271e35113e22784551dd94d1e3908ec894a31c8476148a7948629ac55b81d514a1047e08f88a6a61b3b8c3908f86a5fb4c3497e443b887611042258ee888773c1c21d8eeca5fb4bf4765533f8cce0c4a99ec57f07124b5299dc7211e394cd633186bca64f1c8438f8ecaa64b17e438653238cc21af298dc73f0e7a07ac1fd863f0c290896150867904494c563908f0091132224989c7271ed14c3e324864b1cf14c36395871f1dbd4c1638c8edaa5fb1c847a552f59e1e10f477a52e58c3a186c77f52a987664aa2042c2772481017e02f829f01093e3e13b8f8ea5bf18ec8c652d9876206e2042c64b01094b560e78186a5a717241ea81cea59f00e4311829a9cbb0c0472e526380724ef2161c0670542060493182c2a58b00dc03d52c380b201ea93cc65724f14ad61d88f428823205c2084e2f803e38ba958c3b30ea14aa63ae8752a31b16942a5918ca543168c2eb91ed179139561d9875d07d91d0e16a83531ca911a64478dae86df1514372859f0e6e13042dd933910ba217c293889b09b61d1c3a1836f08d21ffa94ec3af1ac54a5e2cb8a54a4ff0ecc3ad814aa4fb0d141f24f5b8cba4afa674c8b90dd633a2636c06b18d93a061ab8e808a27170c28941fd806e07f2314c1a50c513a261e68f5a9b430d647444d3386be36825bdc1271a651ade2ca8b7a81f3169435b403f807e03e293dc39100061a141bf8290a4d700dc002526187524e4a153ce0b054d0dce1d08372913b019c44e42df83520b7a927c3c7078a32c234bc3fd03da1a5a924d143089a440a91fc30b094e0c2291ec3a90e8d24561bc833a921b243448a5231803a004c06642d7824a0b5a914c5bf0b76306a912d29b150147f645b8674a3f7007400980c4a3eb19ac30a441f8912107a85bd0b7087a42f2149c293083147ce28f8558a3cb04bc0cd40c9804a005c06451a983d646a28efc5b70ead475622c9350a3a7114c8784c918d4a386a644cc8922fd1a4e150869285f30ed41068c9105f20c228e5c4010c22181c3878532a34f469c87f843d224546a60f7828ca34f111c22990e2a34b164c2c88d3aa3374d142485181959612dc56251358d0a000a867c63b25990b5e26582d682bf17b40af46978cd61a5a850c27704ea3e7a838c5b723ba02242f950698c5e18cc18546938ca21a4a801c70520052036417880ca0872a2c54982bf157540ee2cb85930b222e9a149c04f0525304629f854518210be61da82f893df164c2c889eea00314fc2a28d889cb316cc24647938bfa1e4a57bc5b5091922de0f58af6916722dc15f88b29a6339640664bc78a9234c25d0c0b5005d0b5e16b92e4811b17e4046493d8306044248ac93d03ae2452486c1d903b624325cac5950b2e16445d94b5f808a))) (q (q (ReplayFast.packedGroup 6 0xf4c92b4ed5a10a0f8c85940858c4a02122eec5a90b8e1772005c27700153b4e2e4858c9c630f6c9ce4e298ae245fa712c2751f45383630385ff0ce933ee8d3844508b611448724a0b99f638324d8ca0b0dd226c2709c4231aa538361fe83fb1c1a110c22690e29c1b0ff41fd90f1087a4452704c3db231d380e2d393a499f7114467d4deb85aa0ed45524de38dca4a826eec5db0bb246c26e3c3ad07d933ee1fe83fb08ae11148704865893a2192347c0572589126e02d80370935146630f866e83f7189428c921f0d1e07ec3a082e10ded315e1d885d2988720fc76a499f963a02ec3c048899f7e07147fd48718b4a177a432c43925ee37ba14dc04305351ee62d492a88f6f3b8c3958f608f173d143958ed28e433a7c75e85051d4d18fe0349286881b18fc20646778c9619da36dd2091d0d19a67628389071e196c32f8f1d0bee39e2329d2091d0518fe91a92c28c731c643928f3b13723c92030c061093e4332319c46b18ad085639e86690429186e38c8eb68bef0ce4921440b8e323e0a032cf691e8a1c6c007400180ca000462f4079854230d2032c079163a01941cac443087a3bb2032c079163a01949bf8ee880f301e40328001072a1e0498d934504d2197c32c82ff09de11b42058e7888db110c7048e7d1e624bcc751440b9e2e4f1c74f4395800216242bb848f042e123217fc2a91e0e115c78542a988861114792407980f201949cc410f88b2111c7834079888e019403c408786360f8c621406580ca043c0438ef5021e07ac31f85e91d0600047128780810f019422c845b010e4c6c15487210e324c9c17f8f34855315fc1fe81eb0aee1cfc2c483950c7e1b6c79d40878e7a3bc415480871e010aa639087191d860bfc77f406588a60192115c1e70da60c9c2fb87b904550196032810f83d618cc752406588a200041c983891e8226e47ae8e4f1c6201949a48e83064e4e9c7aa8eab056e0a84619406593720e241c792090681013e39e86670f6d0006000920900ca013c00082491e1e01e622c8f0680cb013c03c80651e0d01e60008249048e07ac2f4863d021e19ac99e8c59051200e47ac8f4100f24baa144cf491db61c94765410f821e013c0008247049207ac7748ec31dea17a431e82a8821f013c0008247049207ac31f931b0bd219a4762933b1e1d01960278001048e09240f5810f0c7a17a47628f0f00ca3ba498d8669267501960f58001021e18f42f4804f08163c4c1248f0f0e7e1cec032846508da1ab41448db080cb187401c806488170004124804f03d6043c31e85e90e7e162439e85770d0a102c2468ee908d6279493a86c88817000402781eb021e18f42f482491e1e4c6c3218eee821f0004904840b0d0a043c0278001048e092476286531e1d102e205810f0002091c30d86391da6194e8b788888c37102c0278001048e07ac9a785e98e7e1cf41fe91f48817013c00082490e7e1cf40f58f0f1ea20ff433585e8821f013c000824704921cfc39e81eb0c864c6c087840b1e1e3d441fe85e98c721852205c0010492091c0278643263607ac087873f0e7a191420586390c2a0ff478b86c11e41102e9898ed2821f043c7618ef505531c9c77f410f8bd200e4235806580f21032027c0010492019481e80010492019439f873d009e190c329864f1eba3d54387822d0d79013e0008249048e0194767805b021e18f431f8f591dea1c7401c804e821f0004124824700ca3b3c02d810f1dea00e42058f590e3a013e7ae804f0a02497c154440b80720004124873f0e7a1cec67d86f50406133c03e877923de4b3c2058f5108ca1ab2087c0010492091c767873d0e764c6c33493751eb901960008065263619a408787270e561c847a593791efd043e0008065263619a412393271dbd0196223864900b6000412380650f163b0a032c61b088e192492e82a90a02000422380651c524c5439e8669066a1c5a032c5010e7a01940878f008c37111c02d9262809f1cf40874001933e013c000861b1cea114c438930f20820004027861b1cea267c4388e7900b62192438c8711cfe0bfc74689b90e323a424dcc73d010d21c61fe873f0b120e542bf857703d61c7c74886db0c7a21c230dc001133e013c30d8e790afe0fec0f5863f0aee1cfc2c483950db63a4417f87191d19186e000899f0c36013a438c7251d19186e73e82ff1d1a186c223886da2de1dfa244c73d1bd5021e333851d0e1900064cf82ff009e00040788873010e111c706899f009e00043e0833f01e221cc043844705fe208c93c850100b24d34436804f10e2013c4cf835109121c4430d87190efe3cea438c8710efe186c6e382271ed121c679682271b69060630e84532631021e00080f110e61f0419f804f0c96267c0f582ff03020fec31f808710e1227638c800e810f016430c861b010e3da422c934d12ce371a438c87108b219ba438c73f0b120e542bf85771e0e3cd436d92588303267c17f800101e221cc02792e5137211640a7c4531dd9000602c804f00021164223809d9d4621c40c08f311e0e0c146f140878c363cd2000c99f0e7a1cec44e804f0002383443b833f010e01644cf804f0002027443b833f10e649140c088710c9608a418a814f052e3bf46ee8e1325c238a40348f771dd249e4280930b00f600d47014f778e7e4cd2709cefd0e7e4c8c7804e0da5ca) (ReplayFast.packedGroup 6 0x3c0c0c08f6080a73b8c0008e6b006e3a4c029890500fd2366000873d07021cec1c7862f262639a2463d2a709e20c22172c0011cd61cec17082e705ca3e0c14e8e188bef0e241c787010bed215e08591b506f245fa3eec4c50a9613e2081c275020510062008c3116fa07545eb4611801202a45d04607801202c481b455b96160d2c583403b82ba301401d8baa880310040eb81d916ed10065ad81db179d0fee0978aa48013242c30386110fba06942ad80091de2153c2d593851eae1c341fd883f0b923b4c93c91b113623dfa1fdc009030e1f742ad890b270a3d5c1fd88d9142226dc8f886e913ee247c98d4009801228840ec89611216472c50b87dd0ab6100429b8a1088031f742ad88d923e227bc97b92fb0bae217c44d85270fba156c004890b142210042608d0f19d626dc08986e910ad1f763ee8a211de214d448585510a9e00244988a1103aa258441f8ed3138e49e451383491fc11f7697980088d9749b4675460d81ca4e7a2ffc8411055156e09e890b0bfe18440de90911f4510065088279144d0ffe2e5894e801300244ef43fd875606da161c3d107fd088e7da8f23215500a61e991d88013002446c4023875e4e3a004c90b00120ebc11186071ac6008c1e9825f271e2c52011c6070c2200241d7890b1ac61c3c2ad802307f61004903802907aa1d9c75f83e7239249e48dc860d0ae20b0c4d892a909f10b0e004826907ba088c1fe913722ee41d416190ac8c1b366c50589688053002401180290c1a03cc8fa460d9262269c9618a208ab7242c004875b0ea23d2c8dc448b816e0a2a1ffc34f265d0fa6408853f12c5006e8f787d88013006c30689eb1416269c510800924fe008c1ff83fb00520fa49d28db9092215c404985530ab61d9c07e80f31262075c49d43e9803627ac4d38a21001249fc36584b501fe27fc3068685134e28842ca83e911461dcc4f586cb096a000c00488f50126122c8d889a71442165430689eb1416002493f85ff0c22260449183a9036e075c089894911f60f542e591c9128a154a365c685000618344f58a0b0a6a269c510800924fe23d4365848b236216e4513859512c60fa2365c60d13d6282c29a89a71442002493f83ff07f6123c2c792f70bae217c44d8a2707d31d2414383a91221006e30689eb0012006c1fd8029018a0fa4248460d801227ac1ff83fb15ee47c41f4c9a714420fa425a88c687d30ff41fd925d0d8a4c2a016c3b11ac500264d38a2125f60fec365800921ea0ff49be9118801318342ff86ad26aa269c30685ff0c0e184435683b31e0e1b144c783e90e1e48d448d8a0b0d96000c47a83fd005a006c1ff836104960d6c92c8559028216bc00487dc931f3834783491b803600a4066891b1f411b2e4c789f70d0a088c365868d0eb6289a84cc27d04ea4262783c2230c1a17fc36686c90eb61ab247ac8f51de1280e0008e571c92134c73248f587fa280c78383fb072a23d2501c9a71442280c25a88f587020e241f381870afe0e246cd88f4a217000400282771d45269e3af89a69bbb0e4c93a49a7804600a446c89a7209a3ad499349a79bba16a42ff82230b4e18344d34ddd9406178c2e386070c22242c3868e2124f23772710c3572059377611183fd22aa45ec24e913a934f1ab4365422392164b9451082231de215449c28f5713d637741908a2713d6269c6eec22325ca28840d28ef107fa0fec36192631bb9269e9728a211de2154411193851eae0ff41fd89a71c07444c8a984392271088e11192e51442380c35386c107f60ffc2d3848f1c424b8435f910b030d251637b924284474b9451082230ebe1834303801b00521af482680cd01fe2362111c9df11b2088c970930f030d088e46c92e10445247e4fb89eb0962280a111c187044612c448f81d512894c9e07980fca637101487c531586ae3942989d35106114b9697289f713d612dc987c3fd07f64974361930ba1fa10f489052fb93ee12cc50152f78b7a280a818c3ad20614bd620291129f470fec20081311f454bce0ed89309da30ebc75f495b8c3a010c8f0494f81ca382249dc3d327064bcc4ad894f12763b4427a52f381ca463a972d2e511b247c449852e591b24b0c970c60d0c0e1af4967c0e501f94b0e0eb89609363269c4d852a9832213fa947c3610f894a3619084f119d549e64e38705142d49d6000828ca2174974226910aa4c710ec97a525f80020e4c1c0828ca4bb0ff41fd925d088e4e2292ec3fd07f6438422991168957108c25552598ab6282a3e1c5d70f86217a92bc6a32571490e1fd84010b5a13fa1f5c34f07d548d63ad83210bfe184467583ef26663bc26e4c3491b91472e1fe85cb02da4e8c8e551f5816e03ea85bc59d0be71ba48d7414b8b6e0efc95c814b0be51d461de86a50ea117ce35285f29f273e4c85b4c45859a311214cc2990ff547c61ff83fb0b6a02e424751b98bfe184437b86fb234f16bc866c75b0d4a47c2848c3bf0ded40f61ad83ee83830efc0e05031869e4a327d1c5b109fd31f62da8c7c9f27111c22990b29eef1b946b64f4b86ba0fba6b6c39f1ad93d261d291b91171269e37289a693cb0b541a783d1066d25e625987549237246c4f2809b12f1269e37389a69da716a439d83ff0802069c7694e77859a39da78ec5c70a553bc650589ea9ddf0f549b54edfa122406413e8f929db7)) (q (ReplayFast.packedGroup 6 0xfcc33c864d0eca1ebc005407d84f6368a039c0011d4639047598eaf1d363adc75e81e50cf20fcc32686d310a6205c2268dee80cf014c03386c30cba16242bb858502fe01cc98e86c525a213e4246807d1d4e3a8c7578e9b1d6e11ac22484d31ab101f698e807987260e2415b800107020a340fe807d00f211442268f2480f330a40f3827700f23a1a0f3c5850aee13e40008e3d14060a8465d407d80020e4c1c0828d1e8e3cc41558457185101ce0bf800107260e041c486c5056e0a3403e80731e8e3cc4155845712ee079a039c001045607ec72b8e7f00e63d12115c001000a39f479682a104ee25bc0f341fb8002115c0fd8e871cbe0a843288059262e4b120fdc1e7000225dc4ca8277054238f203ec0011d4e39bc7518e411d66194422b803726423754036922f00fa48e475e871b1d6e279c3178ea480fb0004720803700b215fc2c2852d1b6e0c5459b807c82ff00041c98389137210bc0bf82b703f639bc7208ebd0822388a0fdc389085e1cf42bf822b085a39f47458e1f25aa015c01b844d00ee39d43bc86310546487c3628dfd1d0e00fc33c827703f63a32216c46d082210b47bd446d885e38dc216c03718fd104601b80ca84570e3c1c483410002398c71e8e671c3a0a84193899103cf19cc752417f93720e3c1c4842f06821974000839307024c7436292d10cea2c54146861703ce05fc7318e3d1cbe399c70e8e491cca0a84328867900c60fcc115417f8aee1624246838f07120d040bf8e7d1d0e39d4154c27708d6326a0bfc2a902fe018c193800f1ef6102e13b80a082ff38dc0bf8e34855330cc61282a10555079e2bb8589091a0e3c1c4834100021cec7378ea31d5e39047598ebd1d36388c75b81e70ca219e4235804307e60c9c3698d1510a61b9420841fd800239d477c8e491dfa01ce13b93c680cf014c039806705521b0c0fe43339cde3a8c7578eb310ca3a6a0fec1fd18bd0aa600480730e7e1cf436186710ce618544f381fd872a14c4236406780a6019c039823b00121cfc39e86710ce60aa40fe423b8b0a15fc294800107260e041c486c30d8a0adc14682e5047639f473f8e911d1610fc24e85051abd0b962c2857f0a523a9c3908ea31d6610fc24e8d5e847708ec15582a1186a30dc2118c388557000473182771ec908ee6168c29084630ba0bfc2a104ee3082033c57f0b0a36dc0bf83330a56019c039ce790002393474f80370d8631fc78b4067801205fc2808db706660c5432d873f0e7a4cf4155865700ce19ec3dd87c1243e208c216807306aa0e5438a86310a96185400c934280e71b1494186c300e608ec172843900163cb2172ceed093a3bf2155c4431cf908ee000800508723922039ce9b08723a8a029c0731e42014c2218f3c82ff1cf404fc65b0e19014e04f8f6100a605fc749824b18bd05fe004809f1ec21cfc39e817f1efa196462f867303fb279c30a417f8d5e08741c983891d820adc65e409f80e63c8422380011cd6192428c8447000239ac02d803725ad01ce00480731f0e014c39f873d07120e3c04f8f4d02fe07f47b0865d085e18c471c8c99007a18547498341245e006419393430a9a23aa0fec1fd08b23cf20fec57f07124b5404f8f4d03fa05fc0398f870a3e17ac20541fd80a615fc1c4818f25a905fe04f8f4d02fe07f47278e3883fb15fc1c4814d25a905fe781844d1e79027e0398f870afe0e241c785850a6a027c781817f1c7214b428484311d260d0419384511a1505fe0398f870e3e4d047b0409f80e6027c32e817f1f0d027e0398f87013e05fe38f8f60813f1cfc39e8631007a483a039c57f071248e496a80731ec226e47a6866715f21cfc39e803d0c6211447814073a47238e402989b91e9a0004735803700ae116c03e877701e208542448e93062a3ae2029c0531dc601cc6db8f870e3a1c8c7c188d91e9901ce77180010e7a0e0439d838f1ec21edc393930d1e9a3e0c3878e050bf2231a029c073013e3c8421880531ec21edc986851d1e99014e03981ed013e3c842f4866b00a63b8c0008e6b006e0e241c7862f0c623e0c78186b50f6a205c3e98f4d09e6316419d409f801201cc0f68ee3000239ac39f83930e7a0e041c7809f1ec2197c30a862f0c6218b48348f8326ca3dcc760828d05ce09dc638409f884201cc77180011cd600dc39e857f07120e3c2c284470c3e027c71c833b0d1e1de490f889705ca07fa04fc073066a4c32039c3151dc60004735803707120e3c7498339066e48e4790867b0f761f0490f833f0d6a07f47c18f4d05ca14840ff920b0c3e3d82029cee3000239ac01b8389071e014c18a809f00e63a4c19b817f00e23c8433d87bb0f82487c19f86b503fa3e0c7a6920b05ca38cc7b0407380a61cfc39e823300e608ec790803d05563d842238c5e85573b8c0008e6b07020e3c317863120d23e0c9b282e7187d027e1c4838f067201bc19d40539dc61cfc39e857f0b0a014c039806f1e4238e404f8f870a660c7c2868c471a1608dc9b28447007a18c47b0409f8e7a3792029c0531f0e027c2448f20813f014c7c38e931dc61cfc32b87170f82027c98182971c7201a46fb82ab26463df238bce930cae014c7c38ee3000239ac01b873d067e205c0fe8f4d11ea3e0c35a87af01e2027c9818e3900d214846fb8717055619847be48f58e76381497c8db7099e) (q (ReplayFast.packedGroup 6 0x1940818e571cca392402d8820820709dc6144041800201e40208e4080ff002439f873d00fd03c600480010e7e1cf41c0838f061641a446c807f80fe3a9430a865f0cb60bfc338823b0cd101fe30491fc80cf000474b8e4105ce3ada030c2e51d3d017e000805f1c8a39941748df880bf495417382eb1c0101061998e9e8037002c0008e5b1d9e0e041c78257006e01841858f5905ce1ad461f87af01e2017c00d920924c5006e75580011cb60104611827704ea006a02fcecf1d06016403f8f5d00be019a030c00104ae3b3c0818f2900c24824741805f0bee3d72081c00104ae3b3c75583810712040c1f383e31895040e7879263088a028c7a0406188ae11347a080a31de9017e39e8389071e48e433383370e1d006e6dd89671ea1002e030800b03ce002c00d8eab0036002c02f8ea308aa3a9a02fcea300be112c4dc8e9b1d7a186c051c73d0e7618ec9b7407d88b2116c79240618036002c030857f07123aac751807d08b20e1a03ec57f07120c140a9805f065e4b52030c00b003601847518eb300fa3a7c24e8d6080fb3acc75586451d4601840f685e900fa3a6c31b86c880fb0004720851910ea487c8f7861f0e76010c8f0846b1d5e06040ff8635099e3edc75b4067821e4e62030d20900bf3aac75184411d3d006e00d80410016014c000805f00fa028c08180051cb6397c72684590c321dfc61486c910e60944922806100ce373a081c1031e523d4478786250886126a051c07d0082259c36081031e5236ec78780a31ea9040e0878c9480fb000403e89670d82040c0028e4d1b46028c731410384ea36ec3418db080fb000404e807d1cbe3d443418f1280fb000413b8e5b1c9a116430c886c80cf1cfc33282b30d79017e00d800b00a60004033807d00be396c13b8f5080bf014c005801b00ce01f404e800108b2017c72f861f006e19dc36d405f813a1164000861904ee482471e805f0d920c146e7409da2163cb203ec421000201f40818005006e027442c410380fa0104033845915061b2418280fc80fb01f403380010e7e396c7948f510c4a00dc92087b30f6a21f43ea833f05920b141ee82970206119499693351ea9040e004804900820e0420d84190c02040c6f3806d011217bc06641038002396c01b8055053e01ec741845708623d042a5871480fb019c02085890aee124c03e81031e523d446dd846f150a2054364410380ce01f4020810308b2045203ec001029e01f472f414f84ee09d46df41158d9220545414103884200040028db526d202763d780f1013a39f40f685e90c7607ea04ec0590139019e02080010e7e1cf439d863712ce1ab4360869700ce04540028db51e6239f41508102822b04540008e3d1d1647546d341158002192c08a8e631b46116415080331121045630f817e80cf000472d8dbb1eaa3a0c13a93c6808300041c983810516259c6ee401b801600040338e5b1e523bd4315801b04d21134250849b00b2194c787401b8016019c77a8f29089a002c0338ef50002396c31580431e520104029873f0e7a15dc39d858500363d0408a86ad08ca1f6440c876d03fe0b8437b8f5909f2134c170873d0e761bf46b286e71eb104560058f410002396c31580430aee1cec2c28635275a3d6497588190eda3edc0ff401b8afe0e240c38d9b071215fc96a80011cb6010c3608f55029e0454232801b107104560a78465097a04542e791f31e1d053e39d808d18b2091478740678082014c000873f0e76019c0028eed008618ac3608f310c8a07f40a7887b12b621d423291ef243e1ab414d81ff0c6a133c7db8f3483fb00040028eed008609a442c921f10ea114c43d41fb9e6a1c640fd406780a6002c020806703fa07b4225861d000216242bf85770b0a00e410a86c11cc621ec122887510ee46848f7833f0cd617a498c807b0c6a280c02b8c591c390856029800b03fa1a0c22586c1042a45bc43d4215a4123c5a0fec44b03cf00048e8417f88b2036e01b867680cf0004724861f08b200dc33b868302fe39d2020c00b00020e4c1c0828d0082392477c8277192a3bd422c8eec808315dc2c4848d0016000403380410c82036c0f381fd000a3cd40398639087507f600481e700021cfc39e846b089601cc4f186c91cca185433087191ccd079e004800107260e04146873f0e7a396c794827708d632344bd84390d924e4c30a40db801215dc2c4848d00020e4c1c0828d0e7e1cf4321861501b6396c794827708d625ea06dc1ed0c8e192c0f38e7d08d6278a020c00b00ce15dc2c4848d00020e4c1c0828d01b60104323864b03ce07ec2358c8d04ee399c10a8e3c83f73cec10a8e7c83cf112c21d844f13723cea06dc00107260e04146800b1cb60aa4794404188a6188c0008073000a11ac000873b0cde478443a804123de37e42048303099e1be2039c623008609dc96e406780021cec7968e5f1ea2010c315844b00ce01cc820887523de487c14d81ff099e036a039c6470c96003c10a8e8680cf00247a880010e7e1cf43208f6900ce190c325861503da3a1a033c0011cbe18ac021904110ea47bc90f829b0dd207fa005c00900a61cfc39e857f0712019c0f6865f049619f410a86150d8a4b4430b86310d8601cc96a800b072a05fe9048ee88017002439e873f03da185430b8215089a3cb479a8f3b0da63cc4000800503ca) (ReplayFast.packedGroup 6 0xa660f581ef131623542458587002218040f68613078211ac18585e9125a0f7c1f0819f03b60a9450c88b70e6e0d7c1ac89b30dee12744df91bd20ee0b3414c889886170ef418545eb817636a21e0c1eb03de262c46a848b0b0e00443048601003200843098ac1028627542f285eb0782153c2a886f523fe27344e493430dca380a2f5c98b11aa07ac0f7848b1582050c2e781c305921f5c3d681e08b0f161c46a45e98022276a2c3c1eb03de122c00885e9077a161a2f4c1eb03de122c008830b0b0f1d842b7c14313b50a964b2890f03b625aa14fc2a51f920a7c839452186be1482245c3bb091514662db87570c02184c6eb8d0706cd127e315803888df076c50e446b8a3223b21e0c9db0bee24b21cec345059a3c7a185c6a523510bf61e9849e852b0c0c1b341f1878e266a0a1c1f10b0e24b417e829508d6180400c802b0c2607ac0a18c82852b0c2c17e81f10b0e24b41ee8601003200ac30986f702820f041ce918d052a10ec2378e151c2e47141ec85f6861707c42c3892d07ba0c2c2b78295274617da2b7c2fd03e2161c49683b51b8a11ae2b785f68617288c17e81f10b0e24b4185839d8c02006401586130dee05048c6843b0bdd0bf61a181f10b0e24b41ee8601003200ac30985f72746240447588ab0b460f141ff88e70ade0d9c0a186f511fa17ac37288e3057e35b20f8c5870a9e182430981f1107e05b4387846a83e324b40ea8587073a183c300861312ae17a42d193951fa2169c4a586f50ec61b9445187730c2a1ab498481f103d613d40db893702260bf230ac9410032009c30a8933019a1a3404d8fa68c2b07bc0f59185051e24dc04984f48bef075446e45ef88de3f522f5c1f103d60bf22f4c1d511610c2e2d1839d03de07c40f583b506160c2437081130e8e228c3b987870515161e49685e90b0d14860f881eb0a4117a60ea8907107e25722c3c5870692270a2c3c92d03aa288c4838a1312ba270c3828469141a16162d28551251115be2d2854b251111a62cd86e50a7611a2290c309026e371228cc8db03b623fa279c5951b5d134e4c282bf132d126e3628250856b07b40f783db056911be24d88fc807f00fc7e941c18b6e070214ac46f11d50a26269829505123fba14ac327052a4142269d083052a3fc2008c011120d0a963578223054a0a847d944bd84b6493225cc6e71365128e251827d04f64082251cf9104ee3e62224d0af04ee413a21dc4490dce10ea008c01112d90ad607282b4894340a484082751f3500460f681eb0021127e0f781f1075e46a489a8396893b26a43738a18827f243409f8926893723a408c88da891b169c7b5448987922572237c8e9068a23b2236c1a50e760efc8e2446b8c120084907852e88ab23a43738900889f16fc2e28d84889326b43748a0688830de419b443b8dca2692216c65d14bd10862a28de285770aec7058120872700041c98ddd0516043e360810e8823007400980c6881b0f5472a440982b20d1c38283cd233d0bae00e801305d50e56211856e871f11d42b484dc870f17240f3433387b62cea197c3db01ca072a18fc3db05510c762a384050b32139217fc2bf24950bae2e4814f01c20732174c8b923da4ce2173c62f0fcd0b9651b87fe85570ec42d581df055645fa162d18f1b9a0452155d2d3048a1ec2154c5c9167600240e742a78dce0d2c234429b90821e9214ac31f0636414a144cff1063a3faa01cc039089a1032122c089008a002211ed18f04770de40df422b8b5217241df917f03be4ea459d81cf0112002210ac25f097247620fec06d242107ee26085bb0a21079e2d385e2823b05940b7861081171a0404584628013002408e4181801232220bfc00916f105ee0048b5e82f300240bc414f80120a5209ac00916dd04860048c2a822b00242f7410f80120a9a081c0090b0d03c6004869881b7002435c40a3801205ea04ec009026901fe004920280fb002454c407980124a12039c0090dd901960048614805f00240174061849a3742027d20f0c06118a018c0311f8a127c8934031893a128c7de401b8eb24a3462d400b8016006c018806500c2043c727810f07120e3c19b804f00e6028c03c8f3b08963c0203cc07908964d1a03cc0a314a101ce0878389071e0cdc027930480cf13bc9164065803648240878061803619b4005800104ae317a02fc4c100a7166c6744041a4e20cec11e40318062006c00580410e7a15fc2c2889725f901069048031803601f400d800b00021cec0298381071e4bf41448031094e0c249524031800200c43958e571cfe187c06d403180023b2c7228e971ce23b0c3258059006201cc76b86c10f15006e00d800b00a6000439f83930b121cf41c085770e7603c473480410d8a0a34032806100ce017c298848d00f2001476482e71e6901e603c807f089a3b0c1738efe80ff1cec62e8c290dce09dc7b440798002392472f844d0c65019e000839307020a3461f8c23013a1134221806704ee392498e8e4c80cf3be498e8f1280c3019c0308ea280cb002445b8dc080c330fc22684431d364c7474f404180a6002c03f86730b0a1cec39e80f11cd215dc03f863109f218b436180411d4e3adc75180671d36134c22b8ce6808301049048078808300041c98381051a1cf42bf858526b6010444b806100ca3b147858e4d1dd2048478d40658002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1924507859912124e144da84e10dd2289426d875925724774421868501261802322c6450c93154448446458a6a283c2708a250cae07544af445588aa4d72309c4e11449184697f84dc8c1f11cc2ff84da8bef17dc20c460988aa212c2884607a5361a344508601905a11ea2f8c5a307e60fe43b186e524a516ce3af8eb08adf17242d585e2893b166c29d849c8abf1a142f4452191de273c94a89168a331ffc6ff44e187e60fe4372859b24a609e2269c92f13ea135446b44b98b36127224fc6e50b36136a24ec3f307f20fdc39b86e5093717c442744898dc21ee2237c5cb204d11b6270855f09c90d4616a83511b4a1e9c017445587ee0fe43ed4449877602dc8e1443b86920d1c593441f83624994048440ba14215ba18fc12303610bae2e4814f039d0b161eb835516190ad60b5939f03260374070809c8557069442b858c85530efc8384245a0da0c9c8024141805e05040a380ab1e8500460088244852b0044175411d802204720f8c011063d07be00882a883db004416241eb80220aaa0d8c0110c0d0606008861080130044004417f80223a920bdc011030105e6008817a829f00440bc41438022053a09ac011026904860088120822b004408a40f1802203c206dc01101b5028e00880a2813b004404e407f802201fa03ec01100f9040e008810280e70044039406580220192017c011005d018e03186e2827f1b643a940c78a8204fc2ef85b902fe031c6b98d7d1812108c1cf81d515962eb48d18cef0696468c67786e70a8214040a187351116223441a889b10221df42af8d770a2204c4887414381fa07f422c9114818f150428080c7181e108c2589115257e48442fc865d002644f420d91d2818f150409f817f0792050c0638d8715a62e8c8d1859f193a33c494d868d0dce0d2c153889f0f2a1c143b782bf1a361cd46628c630cda4eba0a1c501028505fe2808bfb1a8635240a1c4b1084644540ee81fd111104fe2a0858f0b56169409f8b9d1aae350c0a18d4e827f15040bf8bbd175a2ed41cf86e5027e1df20bfc54103aa307c6048c1502871d8c372813f880a130492940c7981e2ebc0ea8d48807f06e40dd8379005715c40e740278b661d3a010c1c5145500460d888d50042004200cc5950a9216f425a87c2802300642e781f100221d8430081f10c2625b409f801911aa009c29086f703da07ac8129055215e00dc02c807708761de4098921f007d009e0f781eb0916183c300802700560edc13686ad0c9242a2015c6010c261bdc22a90ae804f173c0088760803306c409f80110816006446781ef03d6122c15a8294803306c400c802180220ad406389db057e266a00cc96d027e06c42d58fe70032107c1bc917f032222da00cc96d027e00440d880c704d207b400c81ef004207ac013802b2746002c127836702fe0f6c224402b92da04fc00885ab036217242f180c704d23f9c0f6801903de00ac0f581430d86155c127813d06ce0f6415d84499166276a0a1c14312d9102e0f8896d027e102c4b6813f0362241c2d5841f06f245fc45b81911fcd107e2e481ed03d64a246cd824e88170044300861311fe14843b086f7093a42ba0f8c1b112da04fc00881ed03d611b41df83d903e2146412741f192da04fc0d8846d07b207b40f581f104a10a5626989d083e311bc675801103da07ac3628321052a093a0d8c60112da04fc0d8890708de184c29086f7002207b40f581f104a2102c25c864513a9102e0f681eb20ee413c85780c7006e31fc22491790d7e45ca0f8c96d027e06c4483860108de184c29086f70c1e07b40f58489087641dc82790af018e09a4224827522e63eac356841f08ca444c24f9152836325b445b896d027e0044304860103da0064010861303d6241c237835f0ec21bdc2d58489087607c48bf81910316094436186c5030e4d0c9ca924923fe11440d89111221a40bc82e840b211112262d5855102624b6c27e41f18022241c1af846f07760de41a181ed03d607c412886c313b6382c4cd89b3141a262c51182bf1e9111be30081ed0c2607ac94a8d0f0df617a424d832088d716ac9ca42a58aa221c20a1c1ed03d6094209fc01113b612244b683dd11aa11bc496814303b604fc2358a19056a22dc1af85a3054a12741a18d6d057e031a237c92d03aa257432b846e891300440f8c9db091207c415a88d48cb30d0c1c646578b92194e2d492b28c9733ec0c346499202238c34688f68c8f0edc1364645943207644ab428187524a6c34682808c8716544b188b88a430edc2904641869635b231cc6cd0cfe1b3a319d06b0e9a41b2311ce29039d187690482548c3714049954619810a09dc52346158b3a046426f45f78026484223bc68d08ed17be2ca86e7111e20422f4c3bf23bd08ee0e681cb0ae208ea00bc017002606122c3c28f1cda12422b7d0991f2907ee29b81fa8907046485b43e180024b021efc0010ff108ae236822a878316943ee408b8906022a1c9cdcd173d0c2e39b926085f304cc17c429396fe0a4a0c0c3b703010bf63168efa85eb000417a429986be367a063c98b06160a644c580c7075e0eec1528393117a22b40a181db119d031e06381ef03d60a2c05b88d4818f46a435381ef03d60a2c00c8027018e0bf41528393856a15bc09f42fd803200ac4cd85d307a60e4c17e42a59226264c0ed8143132d) (ReplayFast.packedGroup 6 0x242406381fb0f124a5490281bd1fda0dec1bc80b1014a0a6c178849b13e6164c50d449b818e16542cf89f085e3024c06383f307f20fdc1788a1b13e2254c4c387370342170c34687ff104e11ea178c09307f20fdc2dd82f103421ab439b81d90ffe209c34b437182ca05bc0d842f185e2256214dcb7b0d7e050c0e541fb921219ec14d81fb06e206745078ceb02260fcc1fc84dd108620b48ee809307e6280406789f486e3031c3248a050b3227c20fdc0c703f6163c2ae85631aea468c24d8a1a83f728941b8811307e60fe450784dd107a20d4178812f018e07ec33e89aa83f704bc091812d02260fd40fd814d0d7208ee35f823a86e3031c1fc83f506e22814504894d13da16ec17881b9007e0eec0a689830a2247ac94d4371818e0dc450d89f112a6148405880a5093e0b0c4e94521818e0fcc1fc8d0d037226ac1dd86eb130e136c92887d0893f031c1f983f7012602c405280b70286261c197868d133211ec4788d6886e328942dd83f907ea0bc468681b907760dc44258511029a00fc33e893886e30fcc1fc85271136136c37589a3253625c2178c093016e27d44c683f307ee181a161c14300550a6e484867b07e60fe41fa81a10b860b0c24f86490a420a6c34786b513e60bc496c809306e214444258829019e27f21b8c159005a2702178c3f307f20fdc089812f09ba18444d78843108e0dc41ba882d0eea1824374848908e609f417846b5893e19241f983f923ba33ac9488113063e137435a883c8d1f148433d8909093e192416183f307ee282434791dd19d64a44049831f0d6a209c23d86850eb64ae235ac5c303420fe41fa83f7106a1ffc0e2851085370b0c14d8a092016260a14dc49f0c920b0c2e181a107e60fe41fa829b23ba33ac9488113063e137430881c51e2220f214dc3f307f2262405b802d01ea4b644e080d102263a2414d84dc8a4319ec484849f0a4219262c8859313d91486484867b093e0b0c324883d0d5a0fcc1fc8ceb022613740ec85208c93127c16185c303420fe41fa83f7106a1ffc28886b50c9207644e546b5a3ba1ab2324c64919d61ab2324c09302260c7c0e292910c1212245044609896627f20e2c3f307ea071224fc2c30b86068406383f307f20fd41fb8a1b140a27c48ee8ceb2522166418f811309ba20f441a87ff0a22071677381c500da376a161c5c30342031c1f983f907ee1cdc24f91a31a1a15e42c780930ffe1154304882711321c040a6815905861a5c0ec89870c9227c234bc3f307ee25d432489ca85870b0c4dd929b12e5127e3a087370b8606841fc83f7093635d434b87ff0c1220f40ac849f005a26f224dc0c7140a126c4d5467b9212031c2da88d709aa1f7c05c91a323ba31f438381230c1e1ad44a98a1b0cf628144d581a109351ad608986b50d722892307c1bf06f21afc0e5823d02d2183c0a146bf81c21afa36cd39f0cde1afe06e802e8d730fe44a6805312711ad62dd86970d5b07644eb4697834207644e7849b13411a0e1ed8121039519f62cd86688cf7031c2e089fa89371cdc1f983f907ee166c375849a8c230fcc1fc83f70b22184233bc66f07b216c40e5918f02ea15f40d8841f0c8919be070939a8c931a3423d464580fe406a307c57d083d14e6070866e83db0ec41ea81ec80570f5401592208853149c936425d8966251a0ceca1f018f10a40ce86490cee031c49785ab04ba48841d88093022612244fa826d11ad12261f983f907ee1afa214c645018d067621489090cee067429c85c3091205644e283d1029a031c2ce819f0d060d5c0d9938d06f62894307833a8913031c2ce819f0cee0fcc1fc83f50a22182442587370a4e289424484da8a7314ec063419d818e14e449f853b033914e6063853912be06763248677018e0fd41fb87b125a603440a6819d1401192633b875f13d2179429a8677018e19242f185b90b9228044af84b1034227d493f84b9144919262d38a01096227d2307c7370e021152063c0c713ba283c324867a88ab0fe41fa84548be3283c3c489088853285433e854b141e10a433e854f0a6a183c2f889028c1f183c2e385a90bc5183e214867d0cee1d7429a85f1144910a633b85c70d5a19dc2e384290c1e246425889208c1f19f42a5853507e60fdc35c86b5124a22bc30785990d2e210c416930908e91afe2cc85ff88ea17fc26e46b98cee171c356c6ad085316ac21446b58cee16ac2e384288d5b19dc2e3891d0d331d7c0f34697893e24a2307c5990cee19f429a83f307f20fdc3bd87b90d0a1b84307449f87e60fe424f468f93da1e2447c46838ebe19da340c3f307ee167c8c8929a8cfb19dc33dc75f0bc919de4ee80c78cf6169c06389e9125e07544af89090cae4a242a88a250cee283a304c3f907ea1822063c90913d219f433b81ad018e134c507467d8cfa19ea33fc6e908d919f633e8759144919f692b8a248cf7031c4fa46778a8e1382337c0dd00fe31f2330c04910d1184e95f92110bf2004c20d460188360f02063c60118b6242433086130c0211941ee89e91fa2031c50a466ba67e14aa330c5c90c26180443846138c26283a2f0c5a90bc1184e330866b0eb21984309466b8c0211941f983f5220a44b420c841700264bb2334c3f307f222e4332c6eb24a519863228a0e8bc31d642f046458a8e27a2300c3f307f20fdc29a8645125e)) (q (ReplayFast.packedGroup 6 0x10ec395473f84064612395c34b16491c9e9578ce10dca3372390cac709662b32358c6b110911c262b992ee8dfb2aec570827915b11ac68958cae8c831904017403d8e161c2401e46a98dca137a33ed38908a6111c8704669966a0d14596464180f246aa265c57501210c9601284cb06490bf60b882fc83ef02ac0fb45338a8a2d4a090c5cb07b6463c0e78177024112be2c8859318010ba63758c0080c301840eb82e914a910ae0b890d680c301845374407896e0fc217ec167005d0ba652082fd0cd2101c17e849d05fa1e2456c806114de16fc061918115c20ba45504407825e0d7416b8d0d015600bc0b8819287f716f42599338819f16fc0d080d70966117499c885d10be20c43ff8829095e12b426180cf0d661ac420384050c82207421543118b7a12cc32142fd80c22aec10bc1d914dd05062598ab280c3172c37e83bb00c20f6c12f918f039e039c05180bd1e2a06e2030c6fd00c2172c1ea81cf02ee3bbc3b38141042e19f20a0c3d51b9a0eec07689e1002a050496c42178b960f540e781771b9a069c6e5807913c2479c96c8577266101860308a40810f0b341a287ec80c34e741c186fd0d2e21340b683f307764e8c2e585cf05fa021c1b2849b1a1e468c0978d0d0ec215cc055802f00da14cc7028311042e0184367408782da1bf41fd884d27460bf48b386fd0b9e4e741c2816d07e6172c04387210ec1021e35486f9010d0fee0978192810f2a7486e900f20ee021c85742fd8dfa173c1f980c3273a0e141c186972746172c5658ad905fa0d7c55087210dd21d8437c8ac508324bd217ec3fb0e421d8437c82fd155a2a8c54a86e706964372390c0c30776069c35285b723ba17a4443828d015618f423188008d53069c2db91dd25720c8404586a910010fee1dd83fa85fb0bf437c8a9d215e43741f18347152d0bf60d385b723ba4ae4190808b05fa200237ec6fd0e2f2aec387c1db14a91bf63b38a40828f007c00981468213009408493588ddb46fc11385e8829702b43ac814a8dc706348dd422b87b608aa347c545193d07de05e802e83eb07d40fb868e8d371aa434d80648db70f6c12f83bb0d2e188c34181210286374c8c7462382c6048c31146cb86f2278235cc40508e91ad6341857b024647e2356ccf90dd63622307c3c70c1d1a5e1dd8f3e844b089499642c381560b0a347c6110c911a062da91e90e0e4884056812302861a0a33ec3d50f8919a609680bd25b1089643e8668818f031c112467b818e460a334c0c710a1192606388528c83031c98f4611818e1daa196c0c70ed10aee1e983af04be0cb4728420f87b6069c35383b504be083c9738a7b24be030406d8c970575183e1e28cac8c1304843a246078b7a2d2a2f8c35b112917462de8d828b1f1b9c320452185aa36f2199c3db0666073c0b18120808b16ac0ef917f008a0bae1ec82eb01122cea219c4331035138e1e883550f8912762db90cc88ab169c23843f799d6048c8ee93a90d0602b40a143f59b3247220e2c75f18ad067631d8416818f031c0ce81db13ba0fd4063819d0b2e067c1ea83f712124e7450a81c50a7e127438889c50e0a11543ad8f84893b24241fb83f987661d6c0d943f787ea0f5424e83ad07ea031c0ce8597033e0fe41fb8a25121226d439b939d237a07143ce449d87ea0f54063819d0b2e067c1fc83f7144a242439b939d142a071429f849d0ffa115450788a30e0a46f45e489c5136a1b843a143f5818e06740eb895e838b0fd40ce40c7818e071450f425da3660e720e2c92f04ba163c0e244d3815a02fc01743f3837a0de49ce425d84ba07141f99295144909760e2825d07e71524479425d838a0974269858e84bb17542e885950e6e0fcc1fc83f704ba14843ff882709c514862ea825d034214842c744e388ea024c7f68d0d141e26d44c683bb26ce0fcc1fc86eb11724944271458f8a8a283a1fac5bb07e9148690281bd1fda22d429089348abb06f47f6852186f60de405880a50535144663e80b90b6a1c1c091860e89c304bc16b8d0d036212e60b88194807f00fc426812d02461afa244c5cb098a16c40d281cd231e08f4051838916510976346868083f70eec7e3403f82da4e74426803f07060de4070917f178206c20f6c5cb0d7e0734270823c838b031c50f81fb125e07b451284b9125e09744848ceb022647741f987670f12257c50781a10b7e184446b87df038a0c7a12ec4b9125e27740ec88d7077e356c28888df128606f44a6825d091114468ee80a5275233ac2e580a312120734070831e838b4a440b881c51c4d138605280a2897307ec50a41ed83da2852214c5bd12f107b60ce842912be165446b93a3138a172c4a7899d079607b44ee84e10692283c7b1813d131a26d415f86e71ad907b63ef81ed13e910a60d085bf03b212e42f889dc87eb16f44fc41ed818e287c1f983f90b960f5477781ed039e373450080d1141e05dc0d884b307ea4b642148832893f4a6c15f8f2e8937132c0bb8129243512262c983f307ee1224793847489130fcc1fc882b10821b2a1fac3f507ee0bc62de84ac83f724bc0ce89090cf607ec17888c3093e33ac089813111963c9c24442f191a6126c17885110b76230c24f83f307ee175c3aa885f116a20a41dd887908e9144606388d0893f12cc46242f191a604c4097849b119619a445d41fb8cf6) (ReplayFast.packedGroup 6 0x4a658f8b170ef22d3415f859f073e163c1a48b2b076e200200dc84b00362d3c5918b1b10062d6494d868d0b3e2284416812916aa3f440c387d10962461a094c8991062167c39b8b050342171422e885116a604f45968827166a2c440c3845d0962108c255863d0959006e2d58b1b04b60afc00d8b59050221641cf81f3165a0d0c1a48b11025234b459a401b8eb2194c00d91dd19d64ae419085c716a6024c08986850dc22d542cc8d69235e20bc3e6486592fa228242cc59f078e163a42bc5270905214e2d086e50a8e09e4202889f1142210441684e5035e1ae2428c5c1117d1f160d085c30a7613043e2484f9746212e57881d51609210e40781ec8d73166422e84b10d7120e61a581ec906746241c2873e8957170422e84b1095520ae049847a904f0f240d082cd06150bfe2e582fe83a7074c0db48238ebe3ad2410c3552059207658d8b59165a2bc49c08b5289fb169427e481995822d6240bc37d04ca2c4a331c663257d20565bf8c6f0d9d20163ac929b16b104a61db88c9025206c40df48038eb2006c32985e50b8e155a400cafd008a2cca3fed0f308a244f233bc31301f9198e0fe866324120ae2322c1eb160917be38285ee80e71d6c03941098e76402c08443eb875a0faa08acd050846340203fc66f0cee037408a864500fe0dec05881b1029e13223a6c28d1cf61d5a27fc5af0d0a1d3427f91868abf1b842af881a8f8b28dc3fe44ff880613fa3a8c4b306dd1cae132838a8d8f0e6c1cc8c7a8d2b1c1462445e781ca090a15dc73b021347749d48109014a053c197424387b2072c3378175036203d20bdcd4725363212084d1dd014a33ac1df85b7034a0f6433781b100fe05ec08486950e5501be197894f0afe03941ed81a71d6a394476d92010576179c03786bb048517462dd85d08d832d2409cc1391481082610482568a6716f46a441398a66172c4a781388a672c1452081d9027214cc7218b3c8a67076459e871502721b042df87d902562c6c5ac85330ea91b060ec8139167a00a43ec46af8c6e18ec95842318d7608c231ec0d10d5e4dca224d22515710e2e1eb927683ef037c071802e8053097c31e838b07a61f148fb83b1089207dc36080288c7b02dc145412b87624ad409588250361146e12586cc8a17026c22e84b30dce082a09cc139169110ce2c98845100a4dc209cc13916450c0657281d715e9088e2a18642827304e42198e99148204e4219875b08fe0fbc1e882230fb1091e3ad83b30ea21a948d38291051a397431e83010a361b1a111d2b9064233ac8ee8dd90d2a029403993a1048e051c35e80f3044510ce09c84330a1605dc520450b8866142c09c880116362d645828b3504b64a6c1d4873703420f3c45188a5100621141668b2d027a2d4c1fd8b4e9003138c588417787aa172c0e781771b9a1fe60d880fe8fdb10a460744338a162d3c58d8b5915e24a6c346809b08651f760eb8b048a17142c24280608a17018409c850b0fb32c140eb8af08d3715242eb450b87aa172c6e681cf02ee122e03e80fe84c7098c367438b876202dc2458f5325b108de12d850a80e74ae434e849d03820c8434a8073076247dc1e883ef23ba04ac1b481b10ce208dc12842ab870a11fa131c08d0f150846570929b151501e619d833d07160b6c16e8235046603c4155406580fa1a6c148828f04c601e410880648fa32d0c2028b52894f0134253478780f21e1a3bfc4b30fa11bb602386ec8ca30e643bf435b86b61be2145ce5104be0f4c93d83af05150c2e1a5830a818f194406347d7877a1a943ab47d3878e0f245f241398fa635cc3e98139096a35723e9c139096e12cc6b0451b8a361bea38ac4b3169d0af615e8d39096a34aa15ec4b705791bfe2de8c0e8b63164c2c88b4485ff028c0e741ed87360bfa09ccb3d03b22c1459e84cb0b9e4e8c0f685b1027210ec1b38761219516c60308a31146628bc51c8a3f064b0d241cf41ed8b9e290419281ec89972cf424fc1db15e10e7e1cf849e893709e48f683fa891316c42e58489016208f209cc5cb093604e405880a50d7e028c0e641398b96126c09c823b01461afc26542ab80fa0a4209cc3b7027206e20f6c5cb0e764ae42db91dd2752022c15581ec864b172c0d287610e2a16dc1df91dd19d64ea40f6812902560aac192808b0e5505060a08ab08997463c1c284cb0479070610d804b008e0702313cb510efe1bfa1fac35d075e080c1fa44d7952629bc06b8ad285bf1e448ac429f80ae21ba123d20700e6051a117cb1d0c4e0a320fbc4d704be091c117922310fe07dc16f80f084470a7c11146c7875e1a94363824d05191f462de8f6e8f870d8412a45e784be0ebc2f38edb0d82091c14642f58dd2304a145c2f505151ede2b892f08f6b0e2c08880788f5f17f48eb46678cce4d2a253d039094e1d5a3d6c6c304a91e9e2cb859117691e969a08528835306a490a479d8b2a164c5a3478b8d9a18e435e4787805e07dc048477f874a0e8c5cd45838ae6160a3bdc65b26950a4e20b863b05251de61e38cc48eeb16f422e84b309591dae56984b515891da61c2939c8cd71b9c67a458782da172c33592b68183030476385868ecb33b45d281191acd190632080af005d1d4e56884b315911d3e7b68a348e8b0eec8bf472ba6a617a2047c08f08c510ee395843b165d1d0e2a28cb68e57))) (q (q (ReplayFast.packedGroup 6 0x91a032c1d31ee2074c118806507ba006c3528d7b1a4e1d3403c834919fa08d423780a7016605e435586ed909a0b5c35f46ab9a4e1aac6c94179828615cc2b881cf039a0e0c07086bf02f20442355c1d3012635ec3eb86e11de62234414880288df074c6d68c6680cb08c40e9806501761aac53b86f116ad01960e9823103860f7400d860d00ca35ea118c20b0461019603c8064846308c40e9cca70dda070c23783b903a637ec37086a31c3649fc6c68d5516ae149469383491002202c3b78ef31b264e7416b884d07061bec35f480183a649fc2378d551a4e0d240f68c67103a3342376c46f0772074c136927f0dd91bee14c8c668ba71d6c7a541d388de074c3ad8f4b003514969cf816b0cde0d4c400446f96ae174c5ab86fb0a4a11bc0e947d18a9a131412c446f8d4603f407f80dd01c202d404e846f02862dec0ca819306f60e0c6cd8dfb09da1eda237c5af08dd13ee91880cd013a13ea220c37b0881049e16d81270991171685f8443219114965ab85d319fa35542e287d11776349c6c693090a491f465ab86fb02d64e8c63387698aa6467237dc5c50ddb3554333c20b177517165ab85c50ba73c2463345c59ab6074e6aa81d31af511be351846e8b430afc6684521857e30ea237c18108dd12c60b48163030203d224ac77126ee1252256c48316821f32237c49109261054230802e871b170c2e28d8083830efc2db93110381019667e806518390a86863826104c508d667e8c911b19019633782d506a60f642908065046a0e3212cc587109901e6170807919ae006c0e9900b0ba62eec5478c1d19a21a941de8d27095a36342d787d71b0a03fc04980b3014e050c12c854d08de199c79542598b5e1f5c3708d27059a16840cf83990d4a364c723825905421e5c44581b70e5e044c77b42a190621fa419482a1095635ba12cc2cd0732492c3e8880710121fec3f08259096112b629284ad0126364c3b4829080f3006c0e9823103aa01e2120c241068101e617083bd183a1bc42b887d718ce0f649d1816b06b21e0c03c93a1115108c68058bba83a7006c0e986ed04621bec67e8d270692319c40ecd2706be208a37dc01b03aa1bea401c8031b0908c6633881d05c2335c41381d51a4e3074718832f01ca36146c98e470e2205a40c7823123fe0e546b7482783aa349c411cc1d1c620cbc0728d851b26391c3888169046247fc85f84231add20765dd85b7077e45fc8ee8825063d082e0ea8c1c83a7334400d86ed0416074a40cc35f2105074e67e81d318cd200e35c8d6e83a7343c5dd83c7194e0afc6938349013616841dc825b07360d7c74a81ed033e201c40487fb0f321f1c16581d28417329c376801b0416349c1a2801b078e096c15f81d5183a026c2d083990a4a363440181ec900b02740ca48039a4e0b340cf880710121fec3cc81b702261f440b686ee8fa3391c3888eba84172eec69385b7252a0efc8bf83451b1a044c10587878fc21f42376c01b0dda1e1c67e835303aa3074337816b273e200606e826303251e1e3c38ca68fa320240f6478783aa30749d18d9301361de46c68c670f070d6415a46ed80361bb400d86fb9776343c67e46ed97760b842db83bf22fe4774376831f218e319a34ec69d0df518f61a9863c8ddf15340ca423b816e1afc11d81690f0d0c261dd8697016e06e407a812303ed06ee09681ba824b0dc40c9406586b20ef410182d50f060c24377812500c91f361d18ea88f530e8c27a86e91cc10cde18c83368ef313d48a884828e9b0cbc07286a982c605a403e80f48c8b0d14770463d85aa2b0a2e9c1d5177514961ad91e309e912c61de874c895b1c145c9919306b5065e2a9819686b70464105432d8f463a22195c32d12a1098e0928133005d082e374839c83c70494017412995c60564573401b80362d5c094875f0b8e178c2d58653092e078c41184ad1691078e3af8497102a061c5a485c70ca61d7c24b83ef03c641345a98b590fa22d3c37284b121f20d6c7cb92d10f15078e3af85c70bc616ac3298497095904a65ab801b025211c42d2875f0aae1792094cb570036078c0948b4883c71d7c1f783430b66413431e412996ae006c354875f025207142e98b59169e2c6c57883ad08ba026c59686e7041504a65ab801b03c62c143548b590ebe098c2cf85a50bc6061c5aa8b4f16362c8c57885b90962108c22e868d0136035c094847884c71d7c25641e396ae006c354875f07de0d0c2f283dd035a149432291f703c62d545a78b2304c60f443d480d726da14c40c18711166a487c19581590e0a0b347fb8fe90c564af2256c4ad10391aa63af83ef0686390c72a863d96462d545828b4f07a2035c59a832b059a146659684ada07a2c42105c20b0962061a245c4c10d5105d6260851882534a7c256401b967a29045a48b570036213c560812916b2172443885351fa22e8c5aa8b4f168612c421181750e222cd431e83490e0a1b9c88f90c9165a10c495f836b0ce22b5a0bac5c907b219bc0e78175091518f65aa8b351b922bc2094cb5700362d4c40c8ba315e22d3c4298b4280372d5c00d84d91646006c094865716b22c6c346929b11421f2c6b4809b15e10a063468865253504a626c8b230386136432b856f02520a0458d8b5316b220145a18599080a1a3445084b1105a461a140c13d00fe10ec58d839f16b1) (ReplayFast.packedGroup 6 0x29521f8c1d714a90a6e097829b1a190c8e16b81411482075c36087df15e10b5e0a080ab050630241ae92ad0ba6061c1658285183d0b2e2a69198850b1bfc5b38c0f182a12d4210401180220662141c0ab1609057644c88a10ff61f2c1658c8f050905060a084ff01560a0c16b832303b22b6c0ed8b650af2343c6868bd502ba3062191c1d915fd0b5e055814105062ce45fb8adb05ae35440eb8b990af212a46438d4b0852351216bcd0f03ae2e62141c1410dda02ac60181d91a7905760498280828305740ec814082f70d0c0c9414182ba050409e8322828305742df86ed0156075c5ce86c1076e04bc0dc817b0506213c1db86c1025e06e468782d7028213840d8853502e2061c0c984b706be1d54613414181262a0455a84490d1a1514451814108650a0e1db86c1025e06e416b8ab1036205c40c9835f189905ee1db86c1025e06e40498d0f157235046a68579030e12dc1f8885f1052226c35c817a82bb14e437684ff0156057409e872e82bb076c4138823180e0a0c421815c85071b041db812f0372212c141884f816e0182141c3b7025e06e404983c705ae0a0c0d8817103260d0c1af839f14e63ddc5e9428394b629a41418a5890970edc09781b905ae300453282790af206c44528bd102e2203c0c9834303d9210e5b1849b16c1209e60f88238e5e343c36046ed8dda02ac411432383ae2e7218bc3a904b61cdc1e781a10a8a1df43728899113e1e843fd876f0df60c5c19148238d3620760eb881983b22e72401c54519451d0e2a48d348ddb02ac3768bfa8e5f076c5b346ed83b62d9c34dc647177e4ab4521467983b22d9a29cc0ab17f513fe1368caa824b04bc0928d0c84db2c8c055826d17ca075c27f8789170913fe5498be503ae2e1417ec35d0b9e0bf42a991e485fb0d7409792d90537064c05280b105f909b614d8b23015609b40ec81db16ba12a49568be117ba126c5ef426d97b6075c5c18a8d076e04f413685790e8632cc635842919690a6e59180ab19a62f940eb8d0f1709074e131819a832f191c08f404186ae05ac6b18e810f060dec02040bd8c0a39ca055c539017a02ac0cb8ce31da231020cbc539017a13fc3b38e99032e31ec67c8cf119fe074c67741978cf213fc74c8539017a173c3ef8c7b19fe2e2c1d3859518821f7c5c58e9919fe0f5407e80ff1d7e037405a837b0536065c5798cf4832f1d9c1ea836101fa03fc06e8093016a0a6c0a181968a7302f459640f78a7203da33cc0bd154113fe05e80ab19c50146187805109da433a0bcc4b3084102f605581790d36378429286ed1aa61c446a485330cf22e7405e84bf896a34da05ecd090e0a14fc2cb819f0b9e175c42e885f10521cbc6a78137017a350c22e8f3922aa1f6c3b084bf09fe386a397c8350a7e13047b384231a6d1bb6376939d07060de414c8c548de714fc5e340bd817a1d848aa469b82f202ac6f08aba8cdb1c1455745eb8dca2dc20bcc0ab02f22cf211dc5bd096a1a6a0bcc3d523122c42055c0ab02f232aa0fdc3490cd902ae0bc80ab0de6076c67885bd0e5e08ec2f58b8b19de33e40fd82bb0b2612cc29f8c7b19b2175c1a4884310cd1cbe0ed851117151bce0bc8b2c8bd708ec2de8b8b19de33e467f81fb096631ec3aa853d19d908ee01f8b8a83f707ec1608697024615d411d449f81761a9c2f54179815605e40ed8b230cf22e12118c1db170905e60bc80aa83a714fc2144179893e149433c83dd0b9e1bcc0ed8bad1722164c1a4881917721c442dd853f0e0a200c5c083b5175e12cc2eb88610ede1cbc370881d0ec21a943eb81d3046205e240ed0df06be2dd2401c49f0a4a19e40ed8803103319e4376939d07060de414c8b74900314fc2a28bb08de7127c29281db0cf21bcc5c0880110072ee415f8b910e220d24382881916e9200637680b501fd127e40188012016127a2f5d19b0bd5200640185cf10021b040ed8b1b15e22d5415f82bb027a14fc3888b350aaa38fa405c4b30bad200e40081db15e204f45a48b4f16b2126c5a948018c8e127a39ac5bd175d181e2dd860682f3029c0bc427f87360afc13f46f381760ed435381d28cf3468c68680b1014a05e2055c0ab152519b6382846881572a840558a411a1e1c3a314c53f15b50c962a485451acd02f61dc86f31bf502ae38780bd064a02ac1af8a7e864b28fc09e80c3147628f424d8a38817b0c9495691a30ae21bc405e8ae086a30afc5434325878e28fc2ca813d14764b2c51e86e5093635b451c8a2d069204d43148a33003e0d4205eca8b155e0c9456540ab825e343405e80ab0286064a112c67904490bb617682ef03e6044c12b819b0cda14d439a47f1845a12649c7837d06c20f4c3d682b68913037c07e42e38b461cdc1d0809b09124a6c44c88a30ff61dcc17147b5817203ea36cc193024604b436c46fb879e457a138c2cd0742202413887e11dc11aae20487f11de5192e05c80fe892b0474093818089131a3404d8e07253509c639b880710121fec44d82708427084c24a446f8a7212220bac59b02e90c0e1bd923a85570dec088429188ae116c3fe4261809a106a123d2bf0c9508d667990dc846302cc4bf4197836e044c0cb420d83320c0c0ca41d3851e0a44106838504c2050c0e781cb0af6038413187b480fb05bc0b2807c80cb01940e98d551c8601e63ad83ef0556)) (q (ReplayFast.packedGroup 6 0x12f234dc7170ece2b6c055869b0b7612f4259842715511a6e2138aa68cb30c5c34787170ece2b6c26084dd02ba2a8408c80530cb22b82347c31714a9196618b8e430e2d19460ae8b8a8c4314fc28644f781360b341a387a8862f0c5c27b81db0c42353c3b38d888c4313dc0ed831705fa140430acd771a9e328c8008d7f08523a646c744f7976a0c5e17e903b062e076c30a86210ca21d9c2e88ca51af2360c27b84b30f32217c80085d68ca31d9c0ae8cf8897b14dc25e46218c420464260853700a61d9c2e8885710be175c32884b31d32361a328ce991af9188696780aa8c2b05746a18c8b19c613dc2998d490f3212cc42f8d2f0bad0c5e17e83170ece2ee429b85ef975a2e045d784291d322ef22e9c70517210c5e17e903b259e0c5c9d18bb90de216e40ae8b8b0a6e15e65d68b81173a2ebc5c2856d8966175c433880f10710c5e17e903b259e1cd40ae8b8b0a8a0c5a258c5bb062f2eb45c08b91173a2ebc5c2834509660c5c0f6445f975a2ebc35c8ba485fb1e9c22f81db05fa12c426e8ab50ece18a226ec53715b61d9c38b44b185fa2b6422f82fd02ba12c438b876715b61304550811900a62b82258d27f0e2d117e52a82fd85fa12c40e980ab0ece173c93f845f09ba36246c790011a3e14361a385ee89bb046480084dd1a4a3654270c347244d137608c84c100a6109c69444bd8bae215c42f44b185fa074c05587670b9e49fc400845f176a08e45c0445f83a61d9c1ea835702d6358c1bd87691b7908e65dc8bbd17221bac1a3870504710bf60e982fd0156117c0ed8cb90962353c9d181db0232355c6a9805f8a6e017a258c0ab0ca2076c6a7819f1aae34246458737117211f61e582cd0979117e5ce82fd03a602ac5c283c7177a2e04224c2bf0b1d0cae29b864285fb074c17e81db0655109e166834709590cae05583a30d460cac37893a30cde05ac2bd8a770f6e024c0c0840305b604440898d4b036e1e6c4208d4f1d42354a195c0ab19720e8c6a78d09191604641e582cd04b60cac6a9939d06f237ec3708d2f068e1f342b687e50ad620bc30a432b81fe024c3bc431788fa175a17ec1d302ba0bf4378866f02d615ec2be86a314ee39640c084030ee20b6c088832b16da4e8c089939f01a20c5a195c359233a14c412b4317976a2e045c28bb904b60afc1e385370982137441e88470f9e203c15681ed043a196217ecb9d03a6087a13fc2bf16d1087e0558399249e2ebc5c0892b17222e1412d8345057e0f9440388090f9e1f1c07e80ff01a203840498181055a09fc080821f006e0cac22f81a284db0d7494041d3865e0394258415d82ba074c520415d83a6057458282e103a64b3c0aa41d385c209b405592cf03a509b60ae81d305fa04f4136853509c23042136c26d05fa4ab4687831687d712dc25a8bfe862f057460f8c0902ba1fb217ec15d02720a163978bfa83a70a148d18571255a343c09c82e107d602ac1ed939d03a6366c31485cf0ec246048a341d3850a04f417083eb0156468c2b883db231e4e742e7855303a50a1638b813982720b840aa82fd259e0a1217ec2e1027205546d98a7e850b04e40ae8b0482730eb4170835d062e0fac09c83ad06ba0fac6b19383084e0bf40ae8285030d0fae0ae8a6e862f4a0405542fd9bc205742e98c1e84db05745ec4239911e48f20aec26d0472057409e81c30d3607646ab8c8b1a8634bc2148d488537060407f426d903a057611c8317027a070c17085cf02ba05541368a410fbe1b0417d855505362d52136c3d3069e11241f5415d827a0bf417085cf0a1a09b4956835d075a075c0ae8aca862f075c57883ad0472075c0e185cf06ba143452a8d63062e14e4213c2e1019e140409b8193084e03f218bc1d704720b8418b826c8a73075c5da450d86ba11241f74239847207642868d0f1679143640e823985c2174c721815481bf0d7c16a822d1b4208e479b802f01be099413941ab876e0d7c0d5800124e513fe42f889b183e4a6c60441ab86be0edc16a8da1035608e46d2802e824b0d4c09244a98a7e1a3a230c6e5172d1126708876080d301a470744218b7e1bfa0d5c1ab0e55074e07380e903a5024613280df08c202a404840e381fa03fc0718180818f188406343f58b2e164c57643cfa41a297a191c44322450b5e28087112526173c2aa82fb22c90b2e7fd850d2229055606780ab0fb2055409e8b050a020bec2e7855505620a6e0c18711166a05648014155960a05060ec8b3c819f02ac0a080cf16aa2b6c09c8c1b03ae2ee209cc78905f9033e0a084ff05ae0c8c2328139079e4d8c1d6835d0ba60f9c16583850536075c4958bbd17222ebc0678bb5026e0fd45ba40cf8e6e164c37283fb10ba217c3d0889b0df6491c0aa86852316033a165c46502720a6c0eb82ca879f0eb4232813906ba075c030842102bb0f3c0d08a55151604bc686825b01260572210c1d708ca04e46878a548647119409c835d075a02ac19185d307ce0e0c37f8421089204dc18681870dc212dc60f85492541112623281390ba610840bcc6ff183e30540bc8c0e8843119409c835d05362d9a191c0ab14dd057657082110e6e0ea4346815c85af050427f82d70646075c2108bad06ba0a6c5654421a4fe4ab40eb835d075a10849b191c9070a2384165c2cb176a0c5e5d78b81177a0c5c5c84421a55a) (q (ReplayFast.packedGroup 6 0x25e22e86e9080a1ae418e842508e6136c04c8097022e1844344868b09861922093c165024d084601f8bd8821f00fc08741d38b7a202a087c15d17d9021e01f8087173a075c5fd408783b20a1201fc03f010e043c0e98ada82fb161c0be41d38ece0fcc38b410f821e074c01f8fed01264a540438a8b1596084457088a10d1a20b41ce410f807e074c94a8087021e02ac2dd8ae115a62b142ca84b507d1074e0e98087055646020e9c08705c6165c0e983d50b76057455083e908fe2b82171c08714a90ad60ae8c7a8557021c94b815d03a649fc2dd8aa115c21dac1f441d3810e1c5a0ddcfff228a141c88f4087807e1f440e9808706520aac043c1d30376021c01f815d074e02ac17e85bb0b2a0f2c18882b505c635221e5cd17056a350a17ec1db007e06ec1d380ab0b2a157417e8b8517020fe422443a783a606ec043815d0c1a0c462dd859519b2346c68b82e389660fa20e9c2e30376021c01f87d10aba05745dc81d3194a35e42858d8285c706ec96786210155088612d819f05c506ee01f87d104420c440dd83299a4a0ad46a941bb807e15743e881bb0623088401f8311056a3a6469442b586ae0ad2188c03f04420c44684878318a90c460ed85bb0442021c01f855d02ba2eb45c58b9105fa164c306853f07ba15e2110c221007e1f441888d951d32354a188c221055700fc0ed82318aba1f445dc4221855608846548e991915088615582fd259e0c4404d80ab059a0e9c2cb819f062a140438885bb04423a646698d870796096c25983470a7e1c142eb823110b9088616685bb13b2352465c83470a7e1c14259845d0796096c2eb885d10be21843f488350ff620a43b783290ad61ce423c873304423d9c211867a86230aac0438d7d1d32350a17ec087007e15745ce853f0bdd0aae0ed83dd0b760c54043803f0aba05745d68b8b0b2614fc38284b10b260cbc0a68baf10aa12cc10fc8e50fdd074e05583ff19f1021e01f815d0a22074c0558213010e1f4410f8ccf074a1cdc5dc8d25194a17d40cf847c843f00fc0ae81d30156084c04387d10ba216543108d1b07d212d468842138b5a1bc49cf866f02d61e0c2be80dd092a049c109802f013a3b92043c03f010e087c3e88d94843f074c0438cd3015614442808711177a32a46c38d29033e165c1d1825b059a0f2c1a3870503b6355c10f82318ff63b741b08c68843f217411d8d70810f00fc28880871d321f4410f81bb1aa5087e01f87d10e223a640e980ab0a22087c5ce8d49191634240cf83a304b60b341e5870504621fec25f8f388463165c42e823b1a6d087e0ed81d30a22087a0ddc1db1771021e0e98e991972074c2888230807f00fc0438ad8821f1c1c08781630c12050a087c3db0d06073c09186230af60aaa043c03f03760c44043803f05fa2b6c2dd8537021e02ac20f91810689107e17e803f010e2b6c6758113021e02ac29b83f78b7616448c084bd0bad0e76569881b1595043e26085370b7616448c085d710be149c08782bb068b190c57042bb82ba31ec6788cef085233fa087c3db19d616dc9d491dd077e044c0918b1309be09943708321021e17a20ddc087007e0bf415d8adb109a38c49d182a901560f740dd8ae085770f740438591007e0bf42dd8537057646042eb885f11361bf429b85910b7646042eb885f0a4e33ac08985f283772a4c8218f33155d021e01f808703760c463b38aba8377021c17e803f0b6a2b6c80084c1062202ac0dd8ae1073a2aea0ddd27f1575021e17e803f0b6a16440dd939d1c624e8c1bc80ab22fe06fc0898093068a2b8455786eb010d0d165458a93068a2aba0ddc3dd05fa00fc2c88adb037602ac1fb811319d62a4c1e38ae12086163a1fbc3f7078e2a4a1fbc15d0d8e0f742c89043069617cc40683e483770bf401f900115b61c1c1fb81bb05762b842868aae873b4884089805286231a0455d42bb82ba2a820ddc6f102d61ad201fc1bb05760bf4288803f0c2906ee1ce82bb05fa144401f9001037632946ca8d83085235e20ddc1bb0156144420f83111a92361c286802d1a350c460dd80ab0622355c1d88ebf18d1107e6a18c9b1afa35cc286802d083d0e7615d82fd037602ac01f851119d64ea48ee81130246029435f8143243a16446a98d4309ba352215dc2fd007e14441ce82bb1b1e328c6bf8d77200210a215dc2fd03760e7466480ab19d6477408980930576328c1a28d1e873b0bf40dd80ab007e144424d84a9073a119c64e439d85fa00fc24d84a90b2206ec05585d10a2233ac8ee811301260aec6408c9d073a326a24dc49b05fa06ec055803f0a22157c2e89001057e0f1c2c886590ada163c6c3456d8b2215b232cc58f1af9157e24d82fd037602ac01f851119d64774089809305760d1469285911a36345c26ec3fb097b1a442f9449b85fa06ec01f8511097a13746618cbf0936333226eccc519821d4466944bd85fa06ec055803f0ba2144467591dd0226024c15d8ccf0b2214dc6628cc1073a32c2233cca90622326a1cec4b30bae217c3f088290abe0e7220fcd17085234a21a2c25b057e0e641a2878703da0e7440486e10f8e36ac2f441bb929e0cbc07285710afa05a40b181b1083e06ec01743f9878e2e1218bc35908cd0bf618b8ad9062e0bf481d868f09ba1c5c3b38adb0b76130432c80ab0232014c34d83f90ea6) (ReplayFast.packedGroup 6 0x4114712909e81970d8404ac0ff01fa0046008819a810f0f3411b4043864a010c03b803f010e1f7c0168d75019616fc08783a1012a1b9c2fa889f11461f8c3b788450bae061c25a84b718c20d840e98d12812b01dc04387df021e032c2df81a1008600b41d8815d0df2045c1b0928f271e0f0c1d08d7d1a52363c6b88cd3068e0b34374840704b63b6404a4117808631a2087c08700ee010c3ef82ba819701dc04387df008600fc60f87ed1811021e03b8043022e2e540878361038216fc065817307a21fdc0c9837b02260cec380808703ae2ef437385f5113e228c3b788450e5a175c5da811b1749032e0e081d7008601dc0e0808701960e840878361172a1b9c3a3889f0fc61dbc5c881d3868e0b341764087810e0706087807706c2010c5ca8117007e05745f683a1038205cc0c98113183e2d9c2fa88a30ee64c240db41c1972a00fc5b38c1f182a2fc408c84e08237112c171410f807e07045e640cb83ae2ef2021c11700ee00fc0ae83b324fe390c3ad8d6307de126420e810f19d64a4495c83210322062c3708e9d200a2e1c3199105208e459402180ca821f043c08d81c183ae2dd208dc11b1811021e0ae808682372d9c60a84f717e1045e03b815d0472164c08b81d30b7e0bbc01682e505fa10a43aa827d0d5a36240d0811b0382346213ed29b11321fa40d082e904f90bf66ca82f19b1e057c69442e58b7e164c67f929b0eaa227c451884119f20b9467a42ef822e08e40e981d70b7e164c5de8755176a4a6c44f884111460b945dc42e98982046a0e9c1170472164c232803f09fe074c60742e58e6e1b943e2411ba536226439b9269071d045e11c846500ee00fc0ae83b31c861d6c6b183ef09321074388811719d64a4495c83210322062c37093a1220a411c8b29005047e010c0658632822f0574172811703ae2ee408d8538822f305460d811716cd0b960438bc2847301dc11c87df007e0b941748d790fbe35dc3ef815f1a2e138c63042e98fbe3022172c15d00ee1f7c6774239807e0574172810f04720ba40eb8c1485d3075c1748c190bea228c3b9930909e90ba60eb811900be307a11ccbb51772057401f807705ca043c11c8357177a2eb402f811305d203fa11ccb9504710ba608e819285cb01dc01f815d076649fc3ad8d63093233bc5e681d7171a2e9c0af8ba884fb102468f411b82be2e4208bc4271789043e5f6808783ae2e2a03bc077191601dc17e8087021e2ac408b8ab90236175413e81312036024c23b8403109218a213ec545156909be31a86f6823701dc087811715720bf455884291565045e17e8077021e021c8ee803f252a33ac5588ab50226024c1798186821f01dc17e8087007e045c08d810f030e09bc1728d2e84df4a6c450882d114621143468329096e1d5421985bf01263fb45fa410f8236045c03b803f021d07062b481a125362284416889f0fc6226434683a90e6e0f341a382cd244e4d7c3fd84d104de11ea087c10f030e1bcc7d8411b822e01dc17e803f02ba061c66d80191a71045e01f807702362fe42df81c10b26045c17e808702ba173c0c38743096e175c42f88290a4e09f46a682e58262406c05886b084fb338426784050dd21be426d856908ea11cc13e876122261dc4827411b838201dc043803f252a33ac8ee81130126046c0c341c180ee0bf4043803f02ba2fcc66d8d410b7e0e840e0929519d647748d28d3b1a5e044c18f86e9189a431c6818347059a0bbc3f28845057a175a0afc6e9068e1aaa08bc15d007e021c17e8077022e061c0af8d5682cf1ba4786415fa52a33ac8ee81130126046e1798d4e822f2fcc66d8d411a7a070494a8ceb23ba469469d8113063e17cc41e87e90812340c8638c4c812f12dc04b410f8b7616fc5fb40978a7a1d5203bc1d90422076401f807714dd022e0b9919c80ef0764043808b007e043c03b8097073a045c0c380191815045e01f82e9022e01da04bc15d007e021c04582e9063a043c03b929b114a203c4518845114220b444f87e30d1a0e6c0b3817302e206c47f686f9012e2fbc37383c5059a0b94322830b04ea370a08bd29b11462114450882d0d1a025e194818680ef043c18e808705d2022c28082fd007e0574178839d0df23e3460986e9030e101404b809325560bcc7fa81170236015c0af8076812f12dc4aa8593012e03d21cec1310ddd0bc6043808b02ce05c43fc409781a2303422e83fb10ba217c41888290a4e0bc43bf864f012d0e3e332929a865312dc2c98405080e159c239431d83b2021c67591dd0126044c94a82e9007e30545fe82f38b2612dc202854305e6217c2eb85670aca17fa179c8290a4e0e3a174c1d905fa00fc604425d84ba0b961e2927c8117022c01f8216848f154c0cc408b810e0bf401f81d9011604c494a901b0126307c604929b0d1a2284416881b181d022e0ec803f24520bf40ae85cf095e022c3b086f918220ba42eb8c09183e091c44c889f1082305439b86e51f020b942608c1a85d3217c44d8c1f048f4a6c27982e917cd022e17e803f010e173c8ee80a519d6048c1df92910b6e1cec0d285cd01161d5c443846305e61632045cceb23ba048c2db873b034a022c2c684cd0c0a1b5c19086c50aa6091a188c3791d590bf617e8abb007e076453782fd8c96021a171c6eb1172494427242ab8a9a470204ccda101c5))))) (q (q (q (ReplayFast.packedGroup 6 0x56c01f802300c20dbc56d417b80462aea0bcc379039d057636d803e82b705740ad8029012e49fc5ce415d95c2295455d849d007e29020adcd57027e2ef2000c1a5025e0d4c9398001071505062dd832a8087010c56d413f8fbe00a209cc36907dd04ae32f833c82533f0c7df85051f75045e9d092d08213075460a40fb86f6245207bc7051a11033e90881dd00da072a059c1430399025e6ad802880e749fc5ac406f8052008c03980970fbe01bc0548301027202ec14540a9822e0a0c0eb8ae480df008c0398097015601bc10f40978052008c2e78097032e2bd40ec8b26812f00a401180ab01ca1ed407d817901760572039c073004600665a78019168501ce039802924fe008c5ac4073816601cc2e78761005202e4280802316b2025c0a080f71609025e17085cf0df20bec2aa86e722c501ce01180291ab6132a014c0230d822d54067802301520424014815d165a008c04b8073019e02a4084802902ba1b0409f812b025104fe06780a907621fdc0118b108213008c0848b4882534a4c38885cf0df20bec2aa82f10dce4582084c023022e2cb40118073027d02a604b81d7015101ce01186c116aa025c0e180230d82033c23f83d10306390c08b81d70eb64a4c38882d7202201cc09440cf8046050404bc15b012e05ec01192cf1d320a0c1088b490d82181c067409782f6056c01186c10212253c072832f0ae202cc12182c1002e057494c8ceb012d04260ad80b30046045c14181090d82173c17d85550ec21be48b186e716b1042680580230d8204240f9421f82ba2cb20bdc023160904fe3608607027e033e5a784b3019d056e0118b05259e056a04bc02316b22d2401186c116362d5404b8b4282f32b940ed8b2682b705ec0bc80230506045c360815b043e2bec57f92290b2601cc1f48b02843f008c3608e990c0e04fc067415b82f2008c582802307ea0a0c3608e9902b505e60bc80b300462c1401186c100fe07ce08b843b0e220d9c2e7855905a641fc868929316422ce415f8b1882f305e40bdc0230e2a2d220bccf630166469c01183f505061b040adc607019f1b045aa83e916b102ce01180a903b62cf2054c02315e1028644d879907560a1c0db868501264b2203cc0fd01fe037407080b302862012021c5bb07d1008e01f80a100461d340c340238142061c01f802300f24a7405080430ece35c468886211ad5008e050802303b634da050c0a1007e02a40ad8f710046075c2a483eb019e302401f83af084205e45f68c1f23920d7409b8d3f2541056e05480a10046075c01f8f7107d6056c00c8c1e82b7108410f40a98142008c0ed803f00860b847b8815b0ece1f4429982bd0151056e01f80431ee2028401181db02b607cc068817b1ae600646be417b8ba2165c25b817b043f165c2a485d710be226c8de8d8683e71aa490e417b803208ec42e88310eea108c6ca415b8ba2165c15e86f30bae217c44d91bd1aad028601f8f710046075c0ed80a10e9a390c5fd40a1807e01e401180cf0142010a067c1d7035a0a12050c02303b6165c74c8533057a033c69785d710be149c6a18d4f02320282067c02303b63a6415e8533074600fc35283bd0b2e1f442d786f30fae175c370885d10be20c43cc87e11a86352406780d1273e03d404980b3014e06dc0a1811303960e1414681f302f63b8468440cf9c261dd2054cd571a9e088c67140a1880a19fa011c03f090a2e9401f8f71175a02845ba803f0152008c40c8b668153164c0508b75007e2e145d78b670cf208ec06b8b9d10ba4a741b087a117224d547448bbd019e00645c540a1974a00fc7b88bad0a92173c5ba827d007e010c7b8874d1da21cd40548593096e175c5ce8baf1722217442f886707f20e641a5801910621fa4414880f07ca2ef41de86a501422ee4118939d176a0e148c5845e81430b3425b8593043e1c14255815b01423dd213ed3a302d61e0c3b4421f8e0a14fc10f8854812f16ec04b42458b36122a11cc59b244d06ae09781aa846f14d414842118b62006a0aac5bf071904fe3ce801a815309a4054411785c20552067c2e1019d01de39e813e80871d34055403f815200fc02181d717b1010e054807700861e245c040a9822e075c05441d388160012054c0770152010c3c48a548153045c0eb807700861e245d2807704220d8408b85bf00861e2401f8237074208e42ca85490dce00642fa889f11461f8c3b7884503a6175c25b8245171e0f443fb837b01522eb2122c7f1171d08e603b821109321d6c11c40a981fa03fc054811d066d08e60218789177908de03b80430f121942108c07700861e245ba4117807e2ff408b803f02ba2fb460f8019181d045e03b803f0eb612645e640438086328c0218a8b0a8a084403b8043022e08dc11c87df0b7e00fc6548c9b0c8608fe25b81868473075c5c042378086200c03b83b302ba1d6c24c83ef0366390c08b804303ae2e0467583210322062c9d08e9d047e45941228c248423010c15a41178422010e021811715b1021e0d08a93010e2aba0e0c3570331045e0218ac50086151401f815d022e070411b85bf068a12d456942378b222a7c54e923d1146211411d8a9a822f01dc08b804319d64774089809305e63c2493f8a7883832974536801914cd046e93f875b0d5e105a08bc043007e0fc4537410f821e3de413d8f8e821f) (ReplayFast.packedGroup 6 0x646c68019194e319c3c1807900de14d415341d78032082a03ec053237a227c4208483114a203c44c819f0e6e01f426c85c9107e0a943f4834b0732332468f924f24961c14622407d80a646f40ea889f1082120c44c85a3033e30543f487370aa20a942dc8bd9181e3dc4604845d0ffe01f45f8870510aa140c153407d80fa2f32029c0191776014c41f858502cf2ed40fd8b9080a7075c5c08bb5093e166c29d805304f22eb444f884102ce1d920ebc55117022d9c7b88bad0b3e204444c87e908122e4403e8b74839b068467f8cf9003233f45c581bd107e1724152813080fb03fc03e919c8397331c6668e77195906f60ea8bec83672ee40ea8c1a8357067c60a8c0f1812120c2ce84ad08ba20f41ba8850834732c42138cc8834300640328ac10cae0682013c6a3004e1edc3308a7683432f640ea8b80822b000456d884d022a4e720cbc19717d21b945f541978dce0bd20c4c18905be1e44869872322d10626370885b0f22456c39490d482f748ac2974175846e05d43fe844d21fd05d622c91d28167006437c823480c300646b7402d80022b6c235803e804700647a74001805a0edc011826d005a4e140ba80b30002008c03081ab0c7900060ba802d270a0edc011825f0002018405941759a1e00b60168aa0812f1724199402d805a008c0e2803e805b00b4011803f1576025c0ba834b0a021c443368a6f08d20f6c56c8ad30aa2033c1ca8ac482eb00fc0118ae1045629ba04bcabb005a025c57086e70e6e0f240d0834b07322abc0ba82cd081248143f58a8b0fc21e141358140812f05ec016cabb004600fc41f802d240a06f47f6837d0312154404b41899c564a1c1398a7e805b00fc016834b00460f5c2d58ad900a611a4089870122fe0dec53f822d06b20ce2016c023007e0f5c0168ae080ef1b7435d870c805b16ac0d283bf252a2b040168759102e01dc190869d257105ee94a8175955e057c56c415d8b86068439b817482b700646cb41578032319a0a5c019183905061d283e51ada158c138413f8032329a09ec22d1d1d04c667a81fb19b1008e01f938500462a82081c53b24a20912059c01915b9018609e8019156e018456a40a9803233f2030c01903f62aaa011c061015200fc011810302623322054c061027e02cc01180a9007e20fc081811302620d440a0413f804600fc0f58061020604c46a74061804600fc0548061020504561bc8ae8820716ac2e48aef0d9645fa059c023015200fc2d581eb107e17243a082e10776040c902869722fe00740b480b300d601b408a813f15b105061d286e704ba347a09fc66d069611a208ac5010e221be439380f720ea403489b850722c2064408a831b21b5032600c8d2681571c4403790b08153008c01f85c90b562b841df8ceb005a2b042f08ae90dc5021e0d083a50e6e0b341bb8e88804729bc055802301521f4c2d580c9240a0f7482180ab0b56008c05487d301921544902834b074a1cdc2c783e51516167c4038acb012e021a064c34b07ba2b640298f4902261d1482140ab803229ac00c8023015231dc05581a1074a1cdc54888cd0dce0d2c56780d7240a3fb4544809304b60afc0f6858f0f2a201c40485610d0e1e843e787fb0f8e1f840d186fb055e0b44167837302ae1acc0fa40ab80320b843a086f919e62a4456a834b02be2aac53e80ef159e0d6464940a980462aec3c4803f07621d7c0d985010e220b843a086f90cda2b6407786eb09ae3f2a04bcfed0262049c269816f032901be00c8e4a80c3044c029c4c10a76014a014c01919a1008e5498ae1007e008c016875915824a548ee8ceb2572024c089868515962a2c56c8d690b3200a201fc01915bd00b63ac9256804700fc0308ae10b6a4884091870700461d743dc85e5110a0fba011c0190f123634016802280c3355c00c803f077e35540a581de80bf00646c2403f803200fc2e080ef15760ec43c4805f1b2e307c6be8d8f09ae1d7c0d0845d0b3213046fa81b30fb60cb4694405f876203bc28091dd19d6048c3ad8f09093a06cc715818909ae3eb462481591799010e00c8d54807f00fc6a48d87076214048ee875b0552032471581b30312135c6078d1b02b23eb201fc03f093a361a01fcd4700322b046aa40298f9221042f940238032349c0af8c1c8033010c01f8029004600640ec81db15e22c145aa80970c8e31f423793a316b22cb40898b53166a19a411c404380de00fe5208023807e0064011870e807f010c00c8023007e076436d8a6e8087017c02180ab0032008c01f806115b6076c52a920501862b648c0814080bf010c0558019004600fc0308adb03b62b8452a8ceb240a030c0898abf07ee2b62021c0190046085a00cc05f02b600640ae805f0fba010a00cc05f008606b40548019027d056e520805f80be00fc0bd9383262a008c0308adb027e056c550405f80be02ac0bd803f075e358c011806115b604fc0adc621155d017e02f8042827f04fc520802900e6056a0aec3ff00de2d520adcb3d027f010c011803f02f6017c75a875b15c1017e01181d714dd010e0218af100be010c09f8a4080bf2cf4021c04300462952021c17b0046056c01f806115b6481434b80c3032e057405581cb0226017c3908595004600fc030804283970b0c96c4197807e030c0118acb047e00fc0618023159600fc902802315b2)) (q (ReplayFast.packedGroup 6 0x7aa02ac415268a06d402a8a2e8417113422190b2840f1e0491f4205a0fa110c83d407180e201820fdc1cb268507de4cf8b3f037f06fc03041e7880a01820c3c459088642f207cc4e70b0501860308b43030e03e42a7884d03c6161a0c1c1e722d6060c8be41e783ce1c64392916483cf45b438d915c83071c7c8b140f99686060c0c38061001210341ea8ba51ae216cc3af8455192a03e49c58d5d1ace4e0467641839ad634dc03081870b9220fc68886531ae216140fd8d6682b30a2483e907b20f210e4688413d8152059c08c807881674d1491f40a7974600b2050c41b25be106203dc0fd114d01d61eb813c803f00fc00f80750be2055a03ac01f03061b144198156803f4a740f38183075e07dc8e7928107860f541038f71025e1adc03c814b089e055c102807b0d8a02cc07e80a701a203cc03a801f0326044c05087a3038e03240ac815e80f70ebc94e81f72502473c1c28f7102ae1f0c598822f00f63e4c030420783ee473c1c283af051a060c362825702ad07de1b0815683cf121401641838932055a0c0c7590bb904be06d815a8223172c70440db80ca00fa06cc353025d02461e983ed06f613640e280db01b245c4048801b0b4e079c90981a90af6060c247811103010516906920e81230f4c1f681c501b245c406d837b09b202dc0a280910b4e079c01792130af624f20a2c0b7038a0f4c06d83ed06f6136420c8497030613240fb80fc81b7036c1e991f71b8e051427885e481b70f4c8fb8dc7028a125c1f6837d06f6071438886df01b20fbc10380db0ce61b3c34f801a840f146c15b42038dd22eca0f9c5fd26490716101902d04060d541a181c5040e07cc380820b0dce1d7c2f2853526f62dd2105c20306aa0f4c72a8c68838b0714101420784160d5c103420ba05a080a103c2b11659080e0ab8e8506aa08b41e983e706fa1eb49b041f383e60d5c1aa8b1083eb02f496841f383e60fbc162875f02ad07ce94083d706f60ce415980fc83db18041e0804d231907ae85a843d217101c60f5845908ae0c8a01ec071068200f440f41eb8662116c222911683c715cc96d41e19fa24d0a0edc44319c906fe0df84590cf9076634a8c64837f19f4226844321c906a62ba923282ef00d4393414f8aea471a09cc709272904b6024923681ef03dc6a9410d852a17242d5831f025a1afc11e40d99b8e04e205bc04901fd00ae2e38698802f1b9c3728c74801307ac01f8177021a02dc00480d9243a00ac070831f002d036600480a50162050c00bc7df003500261ea83b1037206fc2b88ded039e0374004812d002d02de07f866f0bce0ec43fb83d5016206c405b80a5029e036416d82670c16180c3868240821b07ac01f40d987aa0ec40d280d91bda073c0868009072e15dc91040d987aa0ec42b8857f0352488203ec0d9040601f46f580a7218e078a0ebc149007e075c06f815683af0d2c054412f800204bc56d81730325072e31886370d9d070e40985ed265506f67cb92d08033006463b4065803201920d9c01919e506ae00c8f04834700646ef4171803237a20b4c01917c5059e00c8d8c82bf00646c9415d803207820a4c01916ad050600c8b0e8263006425d40f5803235ea078c6a1040d006e00c801a81cb172459d886303dd036610183b5236e0a8493940b386f24b1a041c6a71d8d01f61da835f1d9a0be414c867105b203c203dc0191a4e0d1c67e401f86c2007c0b8842b032615340a44055894209dc13d8f8880a7010c01ac01900a600d402a806519ee2edc6c8834b237a226445287e9101e07540f68c17199618341978d2100de3c6202ac03500a601545dc865709b220fc67c85850696067c307839b03960afc12d81ed100e01ec66f87371b2901ee6918f491a3901560d98035803201f4032805304d21d840d081c301520d2c05982970c1a0cbc072894f00de1c440b181691f9a03d42bd857121be060402a818f031645947f185410a7600d403d87770f1a036404184fb1b1902ce00c834b034201940a081310166008c1ac85208283006403787110b4242c2098c0190696019413482131b2e33441cf8d7a80fb0504029813109b220fc927858502ba057c32b807d0b46163a0afc4d9057e068a0aec1670cae2ef2098c141107e161432b813119fd050602981bd028205741a581d5183e194c3ac8c5b0aa2009c0d5415d96ce2ef43ac8c5b0a6a15445da84c1175e2e94211834b02be2e440ae8b850cc643041ac8b7482bb108c2e183c906960afc12d81ed01ae201c3d087cf106a1bec156850f029a08743808b7506b20cf20a0c053037a0d2c1348141237a226444f88a50fd22104407848303aa07b460a8be50aa216942ef80ff01fa20942bd8089013a13ec0ca8495029a1cc45f8414180a606f45b3839b079205045c28baf03ae2ed40b3815d08ba2eb404c8b7483af2ebc2a885a5054a15ec0eb80e3024e1c442e98ba50cc60e520ebc26901fe122427d41418dce0d2c15f839f02821e547a48bad17221a145da8551091a04748ce8b74839b01b481f41bd837a2e2a0d0c0190ccd01e600c8bba80a707340d080531b2a00646c98bb9237a075444f87e3183620fc2e48d25054a0d6c6c44053803206840298d9700a607340d08bbd00f201f62e4883f054a34a42138d8e80f3075460f4053839a014c2d191bd113e2104241807d03ae) (q (ReplayFast.packedGroup 6 0x3ea203fc13f044202a202ed29b01e901060b381e701e900e601f93a3008200e403f805d02910106967803907b219bc02080728147168c1fe879f114a09ec5e4403982920f640b5939d014a028c01c800106b21b62052c525007d028e051835702d6091a051c053007d0176292805280ab11b426d81130ad220ac0dc40458dca29b201cc157014a192c01680a50c96030c2da8465001201543c781df008a45fc05681ef03e20e0c05381350ade0dac1038a7103f2028c8dd806d037e4b8c530805d0d8a420431280388147028c53087110575029e05280550f1e077c05682a90b6a45fc2e481a52512029c243810b00cd029e05285b525120154022800906c6030c325917f0f1e077c05681f114e207e405391bb01da051c036854b14c21c440ac40a7820e028c3a5817480ab029432585c906f207446e680a7017e134c17580551dd500e683e9051007241e2053c3b7014a476c1bc85c9039e041c0728dcd077e07441be864b0b6a4a242b782c1053a4e8c0c240a58036055c05385c90b5604540868aef22fe02c4052814302f10aa62d58389070207bc8bf426784ce0aa2072d22d09d60392160c491091e1b1463983cf037d06160c2854b0a3e0af654e82828577025c84142af855e43e2156c2ad210d024604890fc8447088c118806121d5088e881822322510ade01b8e3b01090ad615a90f10462438215ac06104464452154c2a921e90ace82c822320bd0a9e15390f6855f01848a142ad84464232154c2232231099e117823b21cd073636681cd037d098605c811e803b098420785f904ce007490742a7844608ec88d42a1845e449208ccc4f18a22db43bc8c3c8207314408c8103189d0a56117823b21dd0a0e141911d044643e2148c18d06e22bba145c23b2291080e1018b88851308ec11c9100850f224c1878f970ce90a16312862b21e90a0e11d822f21d5099e2fd841308c5081610291050476451a102c061047243f208fd2ab01fd036606c854f02e60d4c0cc40d9807e047c06c807926c614940a581d5008503e62b8857301f1069e16a87610cea0eb41a79068823f047c07382b10ec1047e81880d92746047a06cc5ab01b2052207cd28b0a51035e2a682048123088c8904073948200ae07f814900e62c1400d83870eb22d649678b2300562cf40438b1b057e0e6c1e385a7251217240d38093017202d41758af1166a168c1a48267249635b47bb868510121b845a9879901f206dc00581131b15021e7b8801a80e7006c0398af10c962902039c02b03aa2cf2015c01b00e605240158b3510422c42015c1490ebe02445918b4f05062c1406b82851636096c00d802b16aa021c28c409182920244520428580363dc452042838292115400d41bb83760b2c28485051ff109f662786e518a509ee05486e702b500060008ada84cb43ec111911e842f095412b8431042d097e80a81be80ef099412f80c480eb01d418b80770b1509e61f180f684eb08e4118908c84e708e484e405d80ba407411c80048417082c533427181b61f9a02ec05d203e04e4002405d800a0174117901880bb001411d805d263a405a114c013268501762178fe50452092c80987032046018c3df92bb064e195411d805d202e3ebc298842d0c363f3a114d209049d01762178fe500ba08a43e0833f0476204c80b85311f9d09b60fe80fc84d7452c117913082d3092c038409b83aa026c140816884cf21943a4410382061df20fcc1f9086a06fa12ec3ab07522e02108c21114d1091652b8a4503aa29d2121c2b914e1090612081d51611090610886e514a508ae0e9810f045601ba030c45100c108fe2298060847b151c030423b889a018211cc45700c108de2a08060846b111c0304231888a0182117c44300c108ae21f8060844710f4030413b88b6018209cc45900c1048e2a7813880fb0d6403e4087879a021a072c13b01c9036609280d8821b048c086403587ba00d210fc65300c9087662d806480a304cc02842199eb603a210bd345037d084e97484c50f49084652781d51569083e52a81d51575082e55981d51499081609b835d033507ae06d876083b7006c2a88c6e830f06fc18286cc82eb01842ad836d03d504666278b6d023230f20a2c42d01f905065608064824307ac03041118326006a074c17500c1039e2d480da819f108c03040c18dca19aa048c75f0121025e3368ada80ab0154030406f9dbe01bc7c582771f3901be13a827b206901561ed818700aa169c03792cf148101be2e48d9b25110156967803f0b4e025c1ed92cf00aa4e742388adb188601bc33680c107c62aea060d09b0886424a04bc055259e061c2d384710e9d01be02a806f01d20f6c331939d012e298422a8140812f486430e4055830e17242d385e3259e00fc03780e9019e48640f586c50d86002c07383db034e17242d3928902220df415b83e100aa169c2e483db041e030414782ff012e12041c9411180de033c07492190b4e4a242e486c50d86002c1ed8055041e476410c824910fd01560f58205259e015456d87110cda171202ac3db039e4b3c0d38e310242145c0248054819f03a41ed8111060a033c0a286c90b960df435181cf07ce393c55e8760830f4b3c01f411183b6061c85c406f87b62cec967811104162b6c331812f0e8201bc38887612276108c02f420ba59e1ec401f41eb8416) (ReplayFast.packedGroup 6 0x9b40df40d38e22025c00c40bf807e039c03c84a5163a2dfc4b380bf0146017427680d30222292c0e7412389ce00540a641098dd2079c87c40e78d8a01c4074809b16fd02fe05b9038812b0ad411c80948137026c3098218812b0ad4117823b21c50116022865d00aa02fc33a835f012902fe02a862f0c6201b433980f9013603ec06f8259021102569a08198808b021c02a80df0a52048c3d7808700aa037c294865b008a19d41af819a808b026c07d8055010e04cc06f80bf0a5614a4073816d03160b9c0728223012a0112072c63101c9048e02a817301be048a0a6d26f0b19052e37c872700db0abc036823b2205052602a80e88287083c537413f827e026c66a80be827f015401d86c501d101161208045042104d611e8210821309f409a85eb0dca042209eca7303aa09fc5b54135979607545b940099c420022097d267001104ae1488008824b4e4400441239e3a002208ac1db0011043692d8008821713f40044107a35a0022050c0a1001103ee235800881f3060400440f583da0022076c123001103960f0800881c306a400440df83c6002206ec14f0011036e55e800881b3161400440d7891a0022065c7b90011032621b800881874e1400440bfa72a002205ec497001102ae41f8008815346ec00440a5a05a0022051caef0011026e7e8800881174a2400440878b8e002203cc5d90011017e2a5800880bb154400440558a9e0022029c5a50011010e3ac800880831724004403f8ebe002201dc5e5001100e62f180088057177c00440298bb60022011c5ab0011007e2d380088033006411f823b22990066884813921f50026004801900ba008c00f80d70291007e01f802b0032022c0d5805d001204bc00f85a3007e0d7407e80d1089e059c3b1889911461e843b981c7029a064c08980288047006404581ab003e0174004812f007e05540398023007222643b18166807320d406481670a26057a011d1c907060d741d68137061a064c370814d179203f444c80d111810026004814b007e00ac00f8019025e06b401c80a9237a22643f48022807304bc05485a3007e46f4451877300534c241fe40238192006402e803f015204f4204815f02ae1534065401f80f2006402e803f0fbe04bc015801f0072227c4508841105a00fc3ef80f50b3e0ec400f8789027e059c020868d0dca08f402a401980320ac400c803f038a00a4011803b00f202a402180090346036c0ad813f044203d2021c03b00f202a400480db003200fc0e2802907a2052c0ad91bd0056226444f83570f4221041f3805f0df600f40a6815f0882120c0ab823302ce125407f403b8032138c0ab40198032010a011c023010e00fa011c019253a010a00cc03f0012006424281a08033008c00c8149025e0f7406d803f00ba1d8409f80f502ae075c34680df06b2436413d879304de4372011c01902920f7401f805d0132055a00cc149025e0f7400480db00ba1d840a5813f00520afc00c8053007e036c0928022803304fc01482bf0012006407a859f0502163c049803b1a1a02a201dc07907ba0024200809b0075027636780fd01fe259c0e6405d81160174097804302920274064803f03aa01e418480a301a2057c01f8e890f46226c3258038814703f401f409d807e0524045804303aa03f407f8079016202e4358811f03d601ea045c00902950176004805d029501fe13a822f211d019684a813b04ea3d6c84b405d80ba00fc021814901b61d8484e80ab00ca153411d81d501fe422c130807880cb017406d876100c90176021803f00520afc09f848500a7075403c402389aa008a01cc05d027d0026039803f00721f4400480fd03d601ec05b81fa807300fc01c815700fe002407e80e101fe014c2ae81b1063e058c2a9819480ff03f407080dd259e0d7c131819302863cdc6f982088013055c01f80ff012603f40708039025e4b3c06d800907aa46248e6836100f200a40b880a30226064c0b1829b00fe03d2025c24f04aa012c9cb406d84720aba01ec03d22ea00f401f80fd01fe01b403d804903f501ee0489329030d01b607f80fd011205cc2a682ab013a022c102806d039605ec038406584e6428a01ec0650a9e00f41ab81ea807b01942a781eb00ca153c00f803d0a9a05cc03d80a513ca094c19e87710a3a06fa052d209037e4d1412b407b80ca153c0ab403d80ca15342a7803d02e602940f583570eb601ec05985f9034e06cc141870310d502ce33a922b02550296032854d0a9e00f40b9835900f607ac052933724120a0a052c3d10eb647240d9407b8a62064a032c17300ca06641ab80f9272a07aa032c1732412019419e835706061c249d18123032a0294074865d00f5029601e87611bf6129a032c52302fa1c2c907817300ca01ee18981990cee0d5c016807a80cb05cc23593951fa2065406c8f5e807b01942e382a500ca029437c875900790296032854f02e60832032c03d007e019405286f926c61d82052c06502e615340e08760807b029401f80b306b20d4c05280650df207d405e854d0d9a030c3c5863900e22bac2fe82dd07ae482401e40b3817e029401f80650df20b540b980e5067a03ec90480b301230a5404840e584e20b9c31a86ce818739a413786ce817f05cc2a68198814b125c05f8353014a1be205fc54f260d02b605b9300814f0a3c54540a58b52)))) (q (q (ReplayFast.packedGroup 6 0x1b4c44082830eda18bc10086f6802b005405280550046051402e80ad003a003c00d83e301ee1c44032402380aa017400a801d042e03f43888023268a02dc41b86c9001a0c140a981d900fe412c83182b72149008e38881d90031007600a805d003a008c12b934500b5008e00e805d0046016c05b93428047007400a805d00aa03fc07e81f30222047c31b811d01aa1b2200ec055028a01740568015014a02ac07f80fd001e006c04483e3003a064c089802300ea03cc11990c7067a110401781410086298c083402f8ce20514056800f00360f8c07f809301fa029418a8d5705ce1cdc141872705c2030c03e8a490e1a0d34918846104ba0f0c36887f30fea11940cf85a30f561f5441d81b702ba0b2416381310f2e096c3d087fb0df604140f44023816618b4317828304fa010c097401d80ba02b402a8145001e005400d83e301fe03f40448093014a06340b7812b02ca00bc023801d023249cc1dc8286803b03fc0b780fd0112059401780470156093c1168318802b0174011811f00aa000c0a2801d06be005200ec05d0046047c02a8003028a00741a9871103b20192001c0fd037e027418280030d91007602e8023023e01540a28015803a005414a402381fe017405a8023006a013601f81fa806b008c07e8033807e01ea011c0ff016a02ec02e8023268a00cc9c3835f044d008e01a80ff12ce015402d8145004500d607f80b50176064463e80fd00ba01540199301006e00d40268359013a010c31381031aad01361b2825102a61b2201bc0ff016a01749a18661260206440c7805506be0d4c38980dd03b201fc8048fdf22d20a7c825403381fe02d405d819118fa03f40c7805d00aa04342c180e104da06fc007801506be0d4c7ed80e30d7e04f490b80f700c9008e3628294803b000c14a401b847608bc859401581fa4ca411780ad001e03f4361800d047643a400a902b03921ef49cb905704d24f1a00ac03704ee021430c93c70f660a5c82b87d518da0b241258ed4801f08ec1179084801b00540078267003a31bc00f9301009229dc00d800d0071006e007801b223208c489f401b801e08e4150400d802a003c133801d18de007c9808049092616240269345001a006c011822f0041008e05191191f3e3f640d78a4d1452033c02a8ada803b008c00e822f046244fc02f8adb019e017451d4023801e446411c808d05410086147806f151500760078267002a003401580211e260072010c0150056003c133800d045e3cb400ec0bf003701e405680ff016e139c2439236802b003c00a8139045e44ba00ad149046a4462007c00f002a08fc145400f802a197490493410626003c00d801d01921b0c05482b901fa054200ec01d00c244fa00ec4030511006e11d8fc0801f3d6c05e80870a024d0490c92090cba005401d80390e060324011800f1c5e08ec8338ffd1fb20c9c0e14015802a015c033801b003a4824837800d0042037c7278703200e003c19380630f761efc90f92bb009e1404043851500be4cac24393451fba3e9482482a30066185c2fc81ff241e0b840a3404f80421c0c007920920de393c80380630f820cfc06e84ef10263f72010d1570472452200ec01b1eb6486400980e48037015c883801b1fae4d047f98f5b0a02482482d90f505121c0c0e18327001d006e02b91070cba0c4c7dc93411fe648647ad801521ea0a24064805f028e38bc32380a90041005602b8067001a00548838f5b21ea006c14440158c26021c00e80a1002a004c907804f0bf2105c27480f480cf3d4477c863102fd006e02a801a80af015c060401d803a394a02bc139027644fc09c80df01f2140402f851d0a3e4d140078ffd000a49ac90480570c3e419c19380630f761efc90f92bb03fe4cac0b082e11fb2040403340f981ba13b48a787031139037690880dd257d037e02a805d0192484406ec5f90451030609c90f480ff08d409c911e80db0994032c23b045e43b202dc0550221016601f803a805700ac07e404580fe0192015c045007602dc07f808912ce01b40458123005601c42c086c30182016c8479125224e0164830806b07be0c648198297006e186202cc04512ce449484793c700b21a4c13b83e32066037c85d405b808a01b401585810116259c04480b7045e016c84a913f2282037483293c70d2609dc1f180052186037e126899e81bb01ac1ef8319000a49ac14b8618818300ec01f80ff008a02dc036812300e248dc05d80b90056021c045896704ea08e406e80050462446413b80c081bb08e402280ff00da048c13a803b00e21b0c4cf8249049a08c488d905f217201641f1869281832e0411b8c8703aa2f52036c053003e4aaa022c0e901ba00ec362810d0036037401d86c5021a00fc10e80df012a03f40a2809b01f203ec022858700da052c0cb81d50182080a091c02b010e09b207cc0f901360b9c31780870dea1b5c9a0852c81cf015438640bf8076023602e80728007039c36280bf0006017c5bf81be80071b1405f81bf01ce02342ab8685000601e4014800b024640e205fc0bf1c9e039a046c0430d8a00fc05f80e7005204fc02e818d031e2dfc0df8c59086248e4046825500321d140fe81d901fa0532069c001029a025a05fc01b026602fc069414f88224842069c13f0d8a000401f80d3029b02ac0a14133803604fc05f86c50223) (ReplayFast.packedGroup 5 0x4842004c0050056000400490151eb64a8a004c02b029d0016043805501b60154015802d000a002420b92ab033a31bc01e80550f5e060c0c4803f00160a4c0788364801700f40028009082e1ebc0028009033a31bc02a8b7f2556394c58e819502da060c01f802b026a043c5454009817a015401f87d10056050a002c00500aa052404a9219268203ec01e805501da12e40cc8f5f06be0202002c05500a6131427c803d010e05243bd82128007000c002804700110016001805d00aa0014005800d037e105c06981f30039003602a80d30031002e0028055007e002c12f86cc800b0154001805d022a3d6c0028125014a0d7408b80cb0579001602a800301a63d6c08a800500d9002e001805d0236002440a400580020534388400380ba000c0028043004e087a002c05504da03fc00180b500ba015400280ad268607cc00d801c800b001400180fd01fe022400a80550506003c0df801b00da196c388921701ce0c5405580990c161b4435e831901221b1415382b3018e0032002c00b0007015402e811f0006051400280210505001601186e100ba047c02a8003028a003c07f80150122010c01f86c502ee003424280b1272e001413b80171942326c0848c788047015402e811f0006051404880c30dc2015402e811f000603f407f80890d8a008c69982f70199008e02a8145242e01b438e812106a60762010c05500ba047c00180fd01fe09b4010804301210086317808900ba1be40de86f5259a030c1af860b0122023c01480790d8a465c1bf83910e7e34c200dc05504da005402e800b00360a0c88e80ad046a09aa00dc05d00aa09b407e80ff016a008405c849f08ca005438e817700364d1405680370045006e0df807b02421b0c362835f03ee006a010c04d0065002602a8adb0042034c3828009155d0086010801980aa037c00c4021805a00840a1812514fd008602a8adb0016017400f8041015600e4388806d003a4d1498086c50092003414780211516033c2518acd0dca2b42005c05d00aa011c37c8f97257e22a4005835f06a606f400e81bf0cc203fc04b400b80aa01740238f9711524afc37c8465014a002c00a80ff0cc2003c0df8121012201b436186c500360c1c0c9811d04f1002e023800b014a015402e8f9711524afc37c80c301a601b400e93450cc221a431d81bd00a21bd404182990dae0dfc0a18041036a2a2c010822f03a5011e02e801f0086009c01c4035898e1b54085402f80d603aa011c023217204e485e4023846a08bc862401d80fe4534117913280333d6c40f8018801f003c156401b801a06fc00282ad24d60a9c0f2828504ee1934112932d0da2)) (q (ReplayFast.packedGroup 3 0x2544b38adb00924c0406c86310002034400787110cb600540938675026e0d648ca937303321904003804a801f034401581bb002e01dc7168069001e0f5c58040178056135a00ac035013d00360158009012a259c005804900e24c0406c803b0d860034057801501de4a1c01782151b3a4db4008401580120014038803b0d8600fc015809515b6012498080d9000200ac10582370061003e15c831100ee197c441828c801b0014004807100761b0c022803f00560254024930101b218c400091fb1be20314012800d0cea410c15c937302d2429a006c65f0ce2090a005c095025a01c2004c00500560004004802b23f6) (q (ReplayFast.packedGroup 2 0x2c00f80d7011648440ee86370d4e004c0ca8837026e086c12882448017026c2fb4009805608ac0534007800600240158005012a01c400580490c624c0406c8adb001a001c00781bb0c7e04a2007c7110cb600540938675026e0d648ca80110332190419a804a800f0024038803b0d86002c006802b000a) (ReplayFast.packedGroup 1 0x730006001c01d8001012a01c436280d7163a0022000c0051eb60014218800300560164000800701d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32359 : (runProg 6 (evenMask 217) (s32359,get4 s32359 0) p32359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h12 h16 h20 h60 h63 h64 h68 h80 h88 h100 h103 h104 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7376 u64 64) u104 104),(R u1 Z3 1)⟩,⟨Z908,(R (R (R Z4647 u63 63) u103 103) u127 127),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5278,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6192,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R (R u4 Z167 4) u8 8) u12 12) u20 20),Z3817,(R Z7638 u88 88),(R (R (R (R u4 Z167 4) u8 8) u12 12) u20 20)⟩,⟨Z1117,(R Z4802 u8 8),Z1117,Z1117⟩,⟨Z1957,(R (R Z5453 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6426,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,(R Z4114 u12 12),Z7749,Z406⟩,⟨Z1348,(R Z4932 u12 12),Z1348,Z1348⟩,⟨Z2189,(R Z5653 u100 100),Z2189,Z2189⟩,⟨Z2999,Z6564,Z2999,Z2999⟩⟩,⟨⟨Z560,(R Z4340 u103 103),Z560,Z560⟩,⟨(R u93 Z1488 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R Z5823 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z6705 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7509 u88 88),(R u65 Z26 65)⟩,⟨Z954,(R (R Z4708 u63 63) u127 127),Z954,Z954⟩,⟨Z1765,(R Z5313 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6246 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z7671 u88 88),(R Z270 u8 8)⟩,⟨Z1155,(R (R (R Z4837 u8 8) u63 63) u127 127),Z1155,Z1155⟩,⟨Z1985,Z5492,Z1985,Z1985⟩,⟨(R u120 Z2773 120),(R (R Z6462 u88 88) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4159 u103 103),(R (R Z7775 u64 64) u104 104),(R Z483 u12 12)⟩,⟨Z1374,(R Z4973 u12 12),Z1374,Z1374⟩,⟨Z2225,Z5693,Z2225,Z2225⟩,⟨(R u60 Z3061 60),(R Z6600 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4427,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5150 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6046,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,(R (R Z7015 u64 64) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7544 u104 104),(R u1 Z44 1)⟩,⟨Z985,(R (R (R (R Z4750 u8 8) u12 12) u63 63) u127 127),Z985,Z985⟩,⟨Z1824,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1824,Z1824⟩,⟨Z2574,(R Z6356 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z292,(R (R Z4012 u8 8) u100 100),(R Z7704 u64 64),Z292⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4862 u8 8) u100 100),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2084 45),(R (R Z5558 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2868 120),(R (R Z6492 u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z506,Z4218,(R Z7799 u104 104),Z506⟩,⟨Z1412,(R (R Z5016 u12 12) u100 100),Z1412,Z1412⟩,⟨(R u60 Z2250 60),Z5723,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,Z6632,Z3158,Z3158⟩⟩,⟨⟨Z722,Z4507,Z722,Z722⟩,⟨Z1552,(R Z5194 u20 20),Z1552,Z1552⟩,⟨(R u45 Z2393 45),Z6086,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,(R Z7147 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,Z7598,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z4773 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z5389 u20 20) u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6386,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,(R (R Z4058 u12 12) u20 20),(R Z7733 u104 104),Z331⟩,⟨Z1307,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1307,Z1307⟩,⟨Z2160,Z5606,Z2160,Z2160⟩,⟨Z2946,(R Z6530 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4252 u63 63) u127 127),Z7830,(R Z536 u12 12)⟩,⟨Z1456,(R Z5065 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z4553 u100 100),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u16 Z1620 16),Z5228,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2484 u80 80),(R Z6138 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7386,(R u1 Z7 1)⟩,⟨Z923,Z4667,Z923,Z923⟩,⟨Z1733,(R (R Z5284 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z6204 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7649 u88 88),(R u65 Z221 65)⟩,⟨Z1140,(R Z4808 u8 8),Z1140,Z1140⟩,⟨Z1969,Z5459,Z1969,Z1969⟩,⟨Z2744,Z6434,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4119 u12 12) u63 63) u127 127),Z7757,(R u65 Z440 65)⟩,⟨Z1354,(R (R Z4940 u12 12) u20 20),Z1354,Z1354⟩,⟨Z2199,(R (R Z5662 u63 63) u127 127),Z2199,Z2199⟩,⟨Z3041,Z6574,Z3041,Z3041⟩⟩,⟨⟨Z564,Z4363,Z564,Z564⟩,⟨(R u93 Z1492 93),Z5125,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,Z6948,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7517,(R u65 Z30 65)⟩,⟨(R Z960 u20 20),(R (R Z4733 u8 8) u12 12),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1788,(R (R Z5317 u20 20) u100 100),Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3946,(R (R Z7681 u64 64) u88 88),Z277⟩,⟨Z1165,(R (R Z4841 u8 8) u103 103),Z1165,Z1165⟩,⟨Z1996,(R (R Z5508 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2778,(R Z6470 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z491,Z4183,Z7779,Z491⟩,⟨Z1382,(R (R Z4981 u12 12) u100 100),Z1382,Z1382⟩,⟨Z2236,(R (R Z5707 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u60 Z3068 60),(R Z6608 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5159,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),(R Z6054 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3470,Z7029,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7552,(R u65 Z68 65)⟩,⟨Z1019,(R Z4757 u8 8),Z1019,Z1019⟩,⟨Z1829,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6364,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,(R Z4021 u8 8),(R Z7710 u104 104),Z296⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4874 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R (R Z5571 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6504 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z510,(R Z4224 u103 103),(R Z7803 u104 104),Z510⟩,⟨(R u60 Z1420 60),(R (R (R Z5028 u12 12) u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3182 u64 64),Z6644,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z767,(R Z4514 u100 100),Z767,Z767⟩,⟨(R u29 Z1556 29),(R (R Z5198 u20 20) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6102,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3530,(R Z7169 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R (R Z7611 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z1095,(R Z4777 u8 8),Z1095,Z1095⟩,⟨Z1930,(R (R (R Z5417 u20 20) u63 63) u127 127),Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z6398 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,(R Z4070 u12 12),Z7737,Z343⟩,⟨Z1323,(R Z4910 u12 12),Z1323,Z1323⟩,⟨Z2170,(R Z5612 u100 100),Z2170,Z2170⟩,⟨(R u60 Z2962 60),Z6536,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z543,(R (R Z4276 u20 20) u100 100),Z7840,Z543⟩,⟨(R Z1463 u124 124),(R Z5073 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5777 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,Z6680,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5240,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3572,Z7318,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7397 u64 64),(R u1 Z18 1)⟩,⟨Z928,(R (R Z4672 u63 63) u127 127),Z928,Z928⟩,⟨Z1737,Z5292,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3861,(R Z7655 u88 88),Z244⟩,⟨(R Z1145 u88 88),(R Z4821 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5466 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2757 u56 56),Z6444,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,Z4132,Z7763,Z455⟩,⟨Z1358,(R (R (R (R Z4951 u12 12) u20 20) u63 63) u127 127),Z1358,Z1358⟩,⟨Z2211,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2211,Z2211⟩,⟨(R (R Z3048 u124 124) u127 127),Z6582,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4374,Z607,Z607⟩,⟨(R u93 Z1496 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z5855,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3413,Z6956,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7531 u104 104),Z35⟩,⟨Z969,(R (R Z4737 u8 8) u12 12),Z969,Z969⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5326 u20 20) u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z284,(R Z3982 u8 8),(R (R Z7687 u64 64) u88 88),Z284⟩,⟨Z1187,(R Z4850 u8 8),Z1187,Z1187⟩,⟨Z2031,(R (R Z5531 u63 63) u127 127),Z2031,Z2031⟩,⟨Z2803,(R Z6478 u88 88),Z2803,Z2803⟩⟩,⟨⟨Z498,(R (R Z4188 u63 63) u127 127),Z7784,Z498⟩,⟨Z1395,(R (R Z4992 u12 12) u100 100),Z1395,Z1395⟩,⟨Z2240,(R Z5711 u100 100),Z2240,Z2240⟩,⟨(R u60 Z3076 60),(R Z6616 u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u16 Z684 16),Z4464,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1529 93),Z5172,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6068,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3489,(R Z7087 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3735,(R Z7567 u88 88),(R Z87 u68 68)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4763 u8 8),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u4 Z1833 4),(R Z5367 u20 20),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u49 Z2588 49),(R Z6370 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,(R Z4031 u8 8),Z7716,Z300⟩,⟨(R u29 Z1261 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2145,(R (R Z5580 u63 63) u127 127),Z2145,Z2145⟩,⟨Z2893,Z6514,Z2893,Z2893⟩⟩,⟨⟨Z525,Z4234,(R Z7810 u104 104),Z525⟩,⟨Z1441,(R Z5036 u12 12),Z1441,Z1441⟩,⟨Z2281,Z5741,Z2281,Z2281⟩,⟨Z3206,Z6656,Z3206,Z3206⟩⟩,⟨⟨(R Z774 u80 80),Z4534,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2442 16),Z6118,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3545,(R Z7207 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,Z7625,(R u65 Z129 65)⟩,⟨Z1102,(R (R Z4784 u8 8) u20 20),Z1102,Z1102⟩,⟨Z1943,(R Z5433 u100 100),Z1943,Z1943⟩,⟨(R u120 Z2661 120),Z6408,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4081 u12 12) u100 100),(R Z7741 u104 104),(R Z351 u103 103)⟩,⟨Z1332,(R (R (R Z4920 u12 12) u63 63) u127 127),Z1332,Z1332⟩,⟨Z2178,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2178,Z2178⟩,⟨Z2989,Z6544,Z2989,Z2989⟩⟩,⟨⟨Z547,Z4319,Z7846,Z547⟩,⟨(R u29 Z1472 29),(R Z5081 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z6684,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5257 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6162,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3579,(R Z7341 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7503 u88 88),(R u65 Z22 65)⟩,⟨Z933,Z4702,Z933,Z933⟩,⟨(R Z1760 u100 100),Z5301,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2523 49),(R Z6232 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z266,Z3873,(R (R Z7662 u88 88) u104 104),Z266⟩,⟨Z1149,(R (R Z4828 u8 8) u100 100),Z1149,Z1149⟩,⟨Z1978,Z5479,Z1978,Z1978⟩,⟨(R u120 Z2764 120),(R Z6454 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z478,(R Z4151 u100 100),(R Z7771 u104 104),Z478⟩,⟨Z1366,(R Z4960 u12 12),Z1366,Z1366⟩,⟨Z2221,(R Z5681 u103 103),Z2221,Z2221⟩,⟨(R u60 Z3054 60),Z6590,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4403,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1501 29),Z5142,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5931,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z6979 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3690,(R Z7540 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z979,(R (R Z4742 u8 8) u12 12),Z979,Z979⟩,⟨Z1819,(R Z5334 u20 20),Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z6292 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z288,(R Z3997 u8 8),(R Z7697 u104 104),Z288⟩,⟨(R Z1197 u88 88),(R Z4857 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5541 u63 63) u127 127),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2817 120),(R Z6486 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z502,Z4203,(R Z7795 u64 64),Z502⟩,⟨Z1408,(R Z5006 u12 12),Z1408,Z1408⟩,⟨Z2244,(R Z5717 u103 103),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6623 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4476 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6078,Z2382,Z2382⟩,⟨Z3498,Z7132,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R Z7589 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1042,(R Z4769 u8 8),Z1042,Z1042⟩,⟨(R u4 Z1837 4),(R (R Z5376 u20 20) u100 100),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7726 u64 64),(R Z321 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z5597 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z6523,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4247,Z7820,Z531⟩,⟨Z1447,(R (R (R Z5056 u12 12) u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5754 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u120 Z3304 120),Z6664,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4549 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2467,Z6130,Z2467,Z2467⟩,⟨Z3550,(R Z7267 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u12 12),Z3800,(R Z7633 u88 88),(R (R (R u4 Z163 4) u8 8) u12 12)⟩,⟨Z1109,(R (R Z4790 u8 8) u20 20),Z1109,Z1109⟩,⟨Z1948,Z5441,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4087 u12 12),(R Z7745 u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1342,(R (R Z4927 u12 12) u100 100),Z1342,Z1342⟩,⟨Z2183,(R (R Z5642 u63 63) u127 127),Z2183,Z2183⟩,⟨(R Z2995 u124 124),Z6552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z555,(R Z4332 u100 100),(R Z7850 u64 64),Z555⟩,⟨(R u93 Z1484 93),(R Z5092 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z6694,Z3352,Z3352⟩⟩,⟨⟨(R Z904 u20 20),(R Z4627 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5266,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3586,(R Z7362 u104 104),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7381,(R u1 Z4 1)⟩,⟨Z920,(R (R (R Z4648 u63 63) u103 103) u127 127),Z920,Z920⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3818,(R Z7641 u88 88),Z194⟩,⟨Z1119,(R (R Z4803 u8 8) u100 100),Z1119,Z1119⟩,⟨Z1960,Z5455,Z1960,Z1960⟩,⟨Z2731,Z6428,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R Z4115 u12 12),Z7751,(R u1 Z408 1)⟩,⟨Z1349,(R Z4935 u12 12),Z1349,Z1349⟩,⟨Z2193,Z5654,Z2193,Z2193⟩,⟨(R u60 Z3002 60),(R Z6568 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z561,Z4343,Z561,Z561⟩,⟨(R u93 Z1489 93),Z5104,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3363,(R Z6708 u64 64),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7510 u88 88),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R (R Z4730 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1770,(R Z5314 u20 20),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z6248 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3878,(R (R Z7672 u64 64) u88 88),(R Z273 u8 8)⟩,⟨Z1157,(R Z4838 u8 8),Z1157,Z1157⟩,⟨Z1987,(R (R Z5493 u63 63) u127 127),Z1987,Z1987⟩,⟨(R u120 Z2774 120),(R (R Z6464 u88 88) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z486,(R Z4160 u103 103),Z7776,Z486⟩,⟨Z1376,(R (R (R Z4978 u12 12) u63 63) u127 127),Z1376,Z1376⟩,⟨Z2229,Z5696,Z2229,Z2229⟩,⟨(R u60 Z3062 60),(R Z6602 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4435,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5152 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6048,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3462,Z7017,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R (R Z7545 u64 64) u104 104),(R u1 Z45 1)⟩,⟨Z986,(R Z4751 u8 8),Z986,Z986⟩,⟨(R u4 Z1825 4),(R Z5352 u20 20),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2575,Z6358,Z2575,Z2575⟩⟩,⟨⟨Z293,(R Z4015 u8 8),(R Z7705 u104 104),Z293⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4863 u8 8) u100 100),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u45 Z2089 45),(R Z5560 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2871 120),Z6496,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z507,Z4219,(R Z7800 u104 104),Z507⟩,⟨Z1413,(R (R (R (R Z5020 u12 12) u63 63) u100 100) u127 127),Z1413,Z1413⟩,⟨Z2253,(R (R Z5724 u63 63) u127 127),Z2253,Z2253⟩,⟨(R Z3179 u64 64),Z6634,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4510 u63 63) u127 127),Z724,Z724⟩,⟨Z1553,(R Z5195 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6089,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,(R Z7150 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,Z7599,(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4774 u8 8) u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6388,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,(R Z4062 u12 12),Z7734,Z332⟩,⟨Z1315,(R Z4904 u12 12),Z1315,Z1315⟩,⟨Z2161,(R (R Z5607 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u60 Z2950 60),(R Z6532 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z539,(R Z4261 u20 20),(R Z7831 u64 64),Z539⟩,⟨Z1460,Z5066,Z1460,Z1460⟩,⟨(R u45 Z2301 45),(R Z5769 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,Z6674,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4554 u100 100),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u16 Z1623 16),Z5230,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6140 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3566,(R Z7292 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z7390,(R u1 Z8 1)⟩,⟨Z924,Z4668,Z924,Z924⟩,⟨Z1734,(R Z5285 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R (R Z7651 u64 64) u88 88),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,(R (R Z5463 u63 63) u127 127),Z1970,Z1970⟩,⟨Z2753,Z6436,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4120 u12 12) u63 63) u127 127),(R Z7758 u64 64),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4941 u12 12) u20 20),Z1355,Z1355⟩,⟨Z2204,(R Z5666 u100 100),Z2204,Z2204⟩,⟨Z3045,Z6576,Z3045,Z3045⟩⟩,⟨⟨Z594,(R (R Z4366 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1493 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z5845,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,Z7522,(R u65 Z31 65)⟩,⟨Z962,(R (R Z4734 u8 8) u12 12),Z962,Z962⟩,⟨Z1789,(R Z5318 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,(R (R Z3974 u8 8) u12 12),(R (R Z7684 u64 64) u88 88),Z281⟩,⟨Z1167,(R Z4844 u8 8),Z1167,Z1167⟩,⟨Z1998,(R (R Z5520 u63 63) u127 127),Z1998,Z1998⟩,⟨Z2780,(R Z6472 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z492,(R (R Z4185 u63 63) u127 127),Z7780,Z492⟩,⟨Z1383,(R (R Z4983 u12 12) u103 103),Z1383,Z1383⟩,⟨Z2237,(R Z5708 u100 100),Z2237,Z2237⟩,⟨(R u60 Z3072 60),(R Z6610 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5160,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6058,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3471,(R Z7035 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7555,(R u65 Z69 65)⟩,⟨Z1024,(R (R Z4758 u8 8) u100 100),Z1024,Z1024⟩,⟨Z1830,(R (R Z5363 u20 20) u100 100),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6366,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z297,(R Z4023 u8 8),(R (R Z7711 u64 64) u104 104),Z297⟩,⟨Z1254,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6508,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z511,Z4226,(R Z7805 u104 104),Z511⟩,⟨(R u60 Z1426 60),(R (R Z5030 u12 12) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2269,Z5732,Z2269,Z2269⟩,⟨Z3183,Z6648,Z3183,Z3183⟩⟩,⟨⟨(R Z771 u80 80),Z4519,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5206 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6106,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,Z7170,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7615,(R u65 Z126 65)⟩,⟨Z1096,(R Z4779 u8 8),Z1096,Z1096⟩,⟨Z1936,Z5420,Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z6400 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4074 u12 12),Z7738,(R Z348 u103 103)⟩,⟨Z1327,(R (R Z4911 u12 12) u100 100),Z1327,Z1327⟩,⟨Z2171,(R Z5615 u100 100),Z2171,Z2171⟩,⟨Z2965,(R Z6538 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z544,(R Z4294 u20 20),(R Z7841 u64 64),Z544⟩,⟨(R Z1464 u124 124),(R Z5074 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2307 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,Z6681,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5245,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6154,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3574,(R Z7320 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7489 u88 88),(R u65 Z19 65)⟩,⟨Z930,(R (R Z4690 u63 63) u127 127),Z930,Z930⟩,⟨Z1755,Z5296,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6220,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3864,(R Z7658 u88 88),Z247⟩,⟨Z1146,(R (R (R Z4825 u8 8) u63 63) u127 127),Z1146,Z1146⟩,⟨(R Z1974 u104 104),(R Z5467 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2758 u56 56),(R Z6448 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z459,Z4134,(R Z7767 u64 64),Z459⟩,⟨Z1359,(R (R Z4956 u12 12) u100 100),Z1359,Z1359⟩,⟨Z2212,(R Z5672 u103 103),Z2212,Z2212⟩,⟨(R Z3049 u124 124),Z6584,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4378,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5138 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,(R Z6973 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,Z7532,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z4739 u8 8) u12 12),Z970,Z970⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5328 u20 20),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,(R Z3990 u8 8),Z7688,Z285⟩,⟨Z1193,(R (R Z4851 u8 8) u103 103),Z1193,Z1193⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨Z2806,(R Z6480 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z499,Z4194,Z7785,Z499⟩,⟨Z1396,(R (R Z4994 u12 12) u103 103),Z1396,Z1396⟩,⟨Z2241,(R Z5712 u100 100),Z2241,Z2241⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6618 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4466 u63 63) u127 127),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1530 93),Z5176,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R Z6070 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3491,(R Z7106 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7576 u88 88),Z88⟩,⟨(R Z1039 u68 68),(R Z4766 u8 8),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u4 Z1834 4),(R Z5371 u20 20),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2589 49),(R Z6371 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,(R Z4043 u8 8),Z7720,Z314⟩,⟨Z1278,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z1278,Z1278⟩,⟨Z2150,(R (R Z5586 u63 63) u127 127),Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z6516,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z528,Z4235,(R (R Z7816 u64 64) u104 104),Z528⟩,⟨Z1442,(R (R (R Z5041 u12 12) u63 63) u127 127),Z1442,Z1442⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5742 u63 63) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3207,Z6658,Z3207,Z3207⟩⟩,⟨⟨Z776,Z4535,Z776,Z776⟩,⟨(R u93 Z1581 93),Z5215,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2450 16),(R Z6122 u88 88),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3546,(R (R Z7237 u64 64) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7629 u64 64),(R u65 Z130 65)⟩,⟨Z1106,(R (R Z4785 u8 8) u20 20),Z1106,Z1106⟩,⟨Z1945,Z5434,Z1945,Z1945⟩,⟨(R u120 Z2667 120),Z6410,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4083 u12 12) u100 100),(R Z7742 u104 104),(R Z352 u103 103)⟩,⟨Z1333,(R Z4923 u12 12),Z1333,Z1333⟩,⟨Z2179,Z5633,Z2179,Z2179⟩,⟨Z2991,Z6546,Z2991,Z2991⟩⟩,⟨⟨Z548,Z4323,(R Z7847 u64 64),Z548⟩,⟨(R u29 Z1477 29),(R Z5086 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z6688 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5259,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6166 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3581,Z7357,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7504 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z934,Z4703,Z934,Z934⟩,⟨(R Z1761 u100 100),(R (R Z5302 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3874,(R (R Z7665 u88 88) u104 104),Z267⟩,⟨Z1152,(R (R Z4830 u8 8) u103 103),Z1152,Z1152⟩,⟨Z1980,(R (R Z5480 u63 63) u127 127),Z1980,Z1980⟩,⟨Z2769,(R Z6456 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z479,(R Z4152 u100 100),(R Z7772 u104 104),Z479⟩,⟨Z1368,(R (R (R Z4965 u12 12) u63 63) u127 127),Z1368,Z1368⟩,⟨Z2222,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2222,Z2222⟩,⟨(R u60 Z3055 60),Z6592,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4418 u63 63) u127 127),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1502 29),Z5146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6030,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,Z6987,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z7541 u104 104),(R u1 Z41 1)⟩,⟨Z982,(R (R (R Z4743 u8 8) u12 12) u103 103),Z982,Z982⟩,⟨Z1821,(R Z5335 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,(R Z3999 u8 8),Z7698,Z289⟩,⟨(R Z1198 u88 88),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5544 u100 100),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2820 120),(R Z6487 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z503,Z4204,(R Z7796 u64 64),Z503⟩,⟨Z1409,(R Z5007 u12 12),Z1409,Z1409⟩,⟨(R u60 Z2245 60),Z5718,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6624 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4479,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6080,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R Z7137 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,Z7592,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u29 Z1044 29),(R Z4770 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u4 Z1838 4),(R (R Z5377 u20 20) u100 100),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4050 u12 12),Z7730,(R Z323 u8 8)⟩,⟨(R u93 Z1292 93),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z5599,Z2157,Z2157⟩,⟨(R u113 Z2933 113),Z6524,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z532,Z4248,Z7821,Z532⟩,⟨Z1450,Z5058,Z1450,Z1450⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5755 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u120 Z3305 120),Z6666,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4550 u63 63) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,Z6131,Z2473,Z2473⟩,⟨Z3553,(R (R Z7271 u64 64) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z3811,(R Z7634 u88 88),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨Z1111,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1111,Z1111⟩,⟨Z1949,(R (R Z5442 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u49 Z2687 49),(R Z6418 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4092 u12 12) u103 103),(R Z7746 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R Z4928 u12 12),Z1344,Z1344⟩,⟨Z2184,Z5645,Z2184,Z2184⟩,⟨(R Z2996 u124 124),Z6554,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,Z4334,(R Z7851 u64 64),Z556⟩,⟨(R u93 Z1485 93),Z5093,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z6696,Z3353,Z3353⟩⟩,⟨⟨(R Z905 u20 20),(R Z4631 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5267 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7370 u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7382 u64 64),(R u1 Z5 1)⟩,⟨Z921,Z4655,Z921,Z921⟩,⟨Z1723,Z5280,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6198,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R Z7643 u88 88),(R u1 Z195 1)⟩,⟨Z1120,(R Z4804 u8 8),Z1120,Z1120⟩,⟨Z1967,(R Z5456 u103 103),Z1967,Z1967⟩,⟨Z2734,Z6430,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4117 u12 12) u63 63) u127 127),(R Z7753 u64 64),(R u1 Z420 1)⟩,⟨Z1351,(R (R (R Z4936 u12 12) u63 63) u127 127),Z1351,Z1351⟩,⟨Z2197,(R Z5655 u103 103),Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R Z6570 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z562,Z4350,Z562,Z562⟩,⟨(R u93 Z1490 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3368,(R Z6711 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7511 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R Z958 u20 20),(R (R Z4731 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1772,(R Z5315 u20 20),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z6252,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z275,Z3879,(R Z7676 u88 88),Z275⟩,⟨Z1158,(R (R Z4839 u8 8) u100 100),Z1158,Z1158⟩,⟨Z1989,(R (R Z5498 u63 63) u127 127),Z1989,Z1989⟩,⟨(R u120 Z2775 120),(R Z6466 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z488,Z4163,Z7777,Z488⟩,⟨Z1377,(R Z4979 u12 12),Z1377,Z1377⟩,⟨Z2232,(R (R Z5697 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u60 Z3066 60),(R Z6604 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4442,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6050,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3463,Z7022,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7547,(R u65 Z66 65)⟩,⟨Z988,(R (R Z4752 u8 8) u20 20),Z988,Z988⟩,⟨(R u4 Z1827 4),(R (R Z5353 u20 20) u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2576 49),Z6360,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z294,(R (R Z4019 u8 8) u103 103),(R Z7706 u104 104),Z294⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2110 109),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),Z6500,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z508,Z4220,(R Z7801 u104 104),Z508⟩,⟨Z1414,(R Z5022 u12 12),Z1414,Z1414⟩,⟨(R u60 Z2254 60),(R Z5726 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3180 u64 64),Z6636,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4511 u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1554 29),(R Z5196 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6090,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3527,Z7154,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7605 u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R Z4775 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6392,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,(R Z4065 u12 12),Z7735,Z334⟩,⟨Z1321,(R Z4908 u12 12),Z1321,Z1321⟩,⟨Z2162,(R Z5608 u100 100),Z2162,Z2162⟩,⟨(R u60 Z2958 60),Z6534,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z541,(R Z4270 u20 20),(R Z7832 u64 64),Z541⟩,⟨(R Z1461 u124 124),Z5067,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2302 45),(R Z5772 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,Z6676,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4556 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),(R (R Z5234 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6146,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3569,(R Z7308 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,Z7395,(R u1 Z9 1)⟩,⟨Z926,(R (R Z4670 u63 63) u127 127),Z926,Z926⟩,⟨Z1735,(R Z5290 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R (R Z7652 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R Z4815 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1971 u104 104),(R Z5464 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,Z6440,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z4122,Z7760,(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z4942 u12 12) u20 20) u100 100),Z1356,Z1356⟩,⟨Z2209,(R Z5667 u100 100),Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),Z6578,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z595,(R (R Z4367 u63 63) u127 127),Z595,Z595⟩,⟨(R u93 Z1494 93),Z5129,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R Z6951 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R Z7523 u104 104),(R u65 Z32 65)⟩,⟨Z967,(R (R (R Z4735 u8 8) u12 12) u20 20),Z967,Z967⟩,⟨Z1791,(R (R Z5319 u20 20) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2549 113),(R Z6262 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,(R Z3978 u8 8),(R Z7685 u88 88),Z282⟩,⟨Z1169,(R Z4847 u8 8),Z1169,Z1169⟩,⟨Z1999,Z5526,Z1999,Z1999⟩,⟨Z2785,(R Z6474 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z496,(R (R Z4186 u63 63) u127 127),(R Z7781 u64 64),Z496⟩,⟨Z1389,(R (R (R Z4990 u12 12) u63 63) u127 127),Z1389,Z1389⟩,⟨Z2238,(R (R Z5709 u100 100) u103 103),Z2238,Z2238⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6612 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6062,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3472,(R Z7067 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,Z7559,(R u65 Z70 65)⟩,⟨Z1030,(R (R Z4760 u8 8) u103 103),Z1030,Z1030⟩,⟨(R u4 Z1831 4),(R Z5364 u20 20),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,(R Z4029 u8 8),Z7712,Z298⟩,⟨(R u29 Z1255 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5575,Z2133,Z2133⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6510,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z512,Z4227,(R Z7806 u104 104),Z512⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5034 u12 12) u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2272,Z5736,Z2272,Z2272⟩,⟨Z3195,(R Z6652 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),Z4526,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6114,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3533,(R Z7172 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R Z7617 u64 64),(R u65 Z127 65)⟩,⟨Z1098,(R Z4782 u8 8),Z1098,Z1098⟩,⟨Z1937,Z5422,Z1937,Z1937⟩,⟨Z2628,(R Z6402 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z349 u103 103),(R Z4078 u12 12),Z7739,(R Z349 u103 103)⟩,⟨Z1329,(R Z4912 u12 12),Z1329,Z1329⟩,⟨Z2176,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2176,Z2176⟩,⟨Z2978,(R Z6540 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z545,(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z7842 u64 64),Z545⟩,⟨(R Z1465 u124 124),(R Z5077 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2308 45),(R Z5781 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,Z6682,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4595,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5246 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z6156,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3575,Z7323,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7493 u104 104),(R u65 Z20 65)⟩,⟨Z931,(R (R Z4691 u63 63) u127 127),Z931,Z931⟩,⟨Z1756,(R (R Z5297 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6222,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z3866,(R (R Z7660 u88 88) u104 104),Z255⟩,⟨(R Z1147 u88 88),(R Z4826 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1975,Z1975⟩,⟨(R u120 Z2762 120),(R Z6451 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z466,Z4146,(R Z7769 u104 104),Z466⟩,⟨Z1360,(R Z4957 u12 12),Z1360,Z1360⟩,⟨Z2217,Z5678,Z2217,Z2217⟩,⟨(R (R Z3050 u124 124) u127 127),Z6586,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4382 u100 100),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1498 93),Z5139,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,(R (R Z6974 u88 88) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7534,(R u4 (R u1 Z37 1) 4)⟩,⟨Z971,(R (R Z4740 u8 8) u12 12),Z971,Z971⟩,⟨(R Z1815 u100 100),(R (R Z5330 u20 20) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2553 113),Z6276,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,(R Z3991 u8 8),(R Z7689 u104 104),Z286⟩,⟨(R Z1195 u88 88),(R Z4852 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,(R Z5534 u103 103),Z2035,Z2035⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z6482 u88 88),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z500,Z4195,Z7789,Z500⟩,⟨Z1406,(R (R (R Z5001 u12 12) u63 63) u127 127),Z1406,Z1406⟩,⟨Z2242,(R Z5715 u100 100),Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6620 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4467 u63 63) u127 127),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1531 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z6072 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,(R (R Z7117 u64 64) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R (R Z7577 u64 64) u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R (R Z4767 u8 8) u63 63) u127 127),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1835,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R Z6372 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z315,(R (R (R Z4046 u8 8) u63 63) u127 127),Z7721,Z315⟩,⟨(R u93 Z1281 93),(R Z4884 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R Z5588 u100 100),Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z6518,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,Z4245,(R (R Z7817 u64 64) u104 104),Z529⟩,⟨Z1444,(R (R (R Z5046 u12 12) u63 63) u127 127),Z1444,Z1444⟩,⟨(R Z2291 u124 124),(R (R Z5746 u63 63) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3208,Z6660,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z780 16),Z4546,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),Z5216,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2453 16),(R Z6124 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3547,Z7245,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3794,Z7630,(R Z139 u68 68)⟩,⟨Z1107,(R (R Z4788 u8 8) u20 20),Z1107,Z1107⟩,⟨Z1946,Z5436,Z1946,Z1946⟩,⟨(R (R Z2678 u100 100) u124 124),Z6412,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4084 u12 12) u100 100),(R Z7743 u104 104),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1335,(R Z4924 u12 12),Z1335,Z1335⟩,⟨Z2180,(R (R Z5637 u63 63) u127 127),Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z6548,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z550,Z4327,(R Z7848 u64 64),Z550⟩,⟨(R u29 Z1479 29),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2315 109),Z5800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z6690,Z3339,Z3339⟩⟩,⟨⟨Z900,(R (R Z4619 u63 63) u127 127),Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5261,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),(R Z6167 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3583,Z7359,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7505 u88 88),(R u65 Z24 65)⟩,⟨Z936,(R (R Z4706 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1762 u100 100),(R (R Z5306 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2525 49),Z6240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z268 u8 8)⟩,⟨Z1153,(R Z4831 u8 8),Z1153,Z1153⟩,⟨Z1983,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1983,Z1983⟩,⟨(R u120 Z2771 120),(R Z6458 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4155,(R Z7773 u104 104),(R Z480 u12 12)⟩,⟨Z1369,(R (R Z4969 u12 12) u100 100),Z1369,Z1369⟩,⟨Z2223,Z5687,Z2223,Z2223⟩,⟨(R u60 Z3056 60),Z6596,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z618,(R (R Z4419 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1503 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6034,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7542 u104 104),(R u1 Z42 1)⟩,⟨Z983,(R (R Z4744 u8 8) u12 12),Z983,Z983⟩,⟨(R u4 Z1822 4),(R Z5341 u20 20),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,(R Z4006 u8 8),Z7699,Z290⟩,⟨(R Z1199 u88 88),(R (R Z4859 u8 8) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z5550 u63 63) u100 100) u127 127),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6488 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z504,Z4210,(R Z7797 u104 104),Z504⟩,⟨Z1410,(R (R (R Z5011 u12 12) u63 63) u127 127),Z1410,Z1410⟩,⟨Z2247,Z5719,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z4487,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6082,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,Z7594,(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),(R Z4771 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),(R (R Z5380 u20 20) u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,(R Z4054 u12 12),(R Z7731 u64 64),Z328⟩,⟨(R u93 Z1293 93),(R Z4896 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z5601,Z2158,Z2158⟩,⟨(R u113 Z2934 113),Z6527,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4250 u63 63) u127 127),(R Z7822 u64 64),(R Z533 u12 12)⟩,⟨Z1451,Z5059,Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3306,Z6668,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4551 u63 63) u127 127),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1606,Z5226,Z1606,Z1606⟩,⟨(R Z2482 u104 104),Z6132,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3555,Z7278,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u20 20),Z3813,(R (R Z7635 u88 88) u104 104),(R (R (R u4 Z165 4) u12 12) u20 20)⟩,⟨Z1114,(R (R Z4794 u8 8) u20 20),Z1114,Z1114⟩,⟨Z1950,(R Z5444 u100 100),Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z6420 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4094 u12 12),(R (R Z7747 u64 64) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1345,(R (R Z4929 u12 12) u103 103),Z1345,Z1345⟩,⟨Z2185,(R (R Z5646 u63 63) u127 127),Z2185,Z2185⟩,⟨Z2997,Z6556,Z2997,Z2997⟩⟩,⟨⟨Z557,Z4336,(R Z7852 u64 64),Z557⟩,⟨(R u93 Z1486 93),Z5097,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,(R Z6700 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z906 u20 20),(R Z4643 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R Z7372 u104 104),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7383,(R u1 Z6 1)⟩,⟨Z922,Z4666,Z922,Z922⟩,⟨Z1729,Z5283,Z1729,Z1729⟩,⟨(R u113 Z2513 113),(R Z6202 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z218,Z3830,(R (R Z7644 u88 88) u104 104),Z218⟩,⟨Z1127,(R Z4806 u8 8),Z1127,Z1127⟩,⟨Z1968,Z5458,Z1968,Z1968⟩,⟨Z2743,Z6432,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4118 u12 12) u63 63) u127 127),Z7754,(R u65 Z434 65)⟩,⟨Z1353,(R (R Z4939 u12 12) u20 20),Z1353,Z1353⟩,⟨Z2198,Z5658,Z2198,Z2198⟩,⟨Z3015,(R Z6572 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z563,Z4351,Z563,Z563⟩,⟨(R u93 Z1491 93),(R Z5117 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3370,(R Z6712 u64 64),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7514 u104 104),(R u65 Z29 65)⟩,⟨(R Z959 u20 20),(R (R Z4732 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1787,(R Z5316 u20 20),Z1787,Z1787⟩,⟨(R u49 Z2530 49),Z6255,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3881,(R Z7680 u88 88),Z276⟩,⟨Z1160,(R Z4840 u8 8),Z1160,Z1160⟩,⟨Z1994,(R (R Z5502 u63 63) u127 127),Z1994,Z1994⟩,⟨(R u120 Z2776 120),(R Z6468 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z489,Z4170,Z7778,Z489⟩,⟨Z1380,(R Z4980 u12 12),Z1380,Z1380⟩,⟨Z2235,(R (R Z5701 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u60 Z3067 60),(R Z6606 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4444,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5158,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6052,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7028,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z7551 u64 64),(R u65 Z67 65)⟩,⟨Z1017,(R Z4753 u8 8),Z1017,Z1017⟩,⟨(R u4 Z1828 4),(R Z5357 u20 20),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2577 49),Z6362,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z295,(R (R Z4020 u8 8) u103 103),(R Z7709 u104 104),Z295⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4869 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2115 109),Z5566,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6502 u104 104),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z509,(R Z4223 u103 103),(R (R Z7802 u64 64) u104 104),Z509⟩,⟨(R u60 Z1417 60),(R Z5027 u12 12),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2256 60),(R Z5730 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3181 u64 64),Z6640,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4512 u63 63) u127 127),Z750,Z750⟩,⟨(R u29 Z1555 29),(R Z5197 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6092,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7607 u104 104),(R u1 Z104 1)⟩,⟨Z1091,(R (R Z4776 u8 8) u103 103),Z1091,Z1091⟩,⟨Z1925,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1925,Z1925⟩,⟨(R u113 Z2615 113),Z6396,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,(R Z4066 u12 12),Z7736,Z340⟩,⟨Z1322,(R Z4909 u12 12),Z1322,Z1322⟩,⟨Z2164,(R Z5610 u100 100),Z2164,Z2164⟩,⟨(R u60 Z2959 60),Z6535,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z542,(R (R Z4274 u20 20) u100 100),Z7835,Z542⟩,⟨(R Z1462 u124 124),(R (R Z5072 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2303 45),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,Z6678,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5238,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6148,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3570,(R Z7312 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7396 u64 64),(R u1 Z12 1)⟩,⟨Z927,(R (R Z4671 u63 63) u127 127),Z927,Z927⟩,⟨Z1736,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6214,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7653 u88 88),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R (R Z4818 u8 8) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z5465 u100 100) u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2756 u56 56),Z6442,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4126 u20 20),Z7761,(R u65 Z447 65)⟩,⟨Z1357,(R (R Z4947 u12 12) u20 20),Z1357,Z1357⟩,⟨Z2210,(R Z5670 u100 100),Z2210,Z2210⟩,⟨(R (R Z3047 u124 124) u127 127),Z6580,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z601,(R (R Z4368 u63 63) u127 127),Z601,Z601⟩,⟨(R u93 Z1495 93),(R Z5130 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R (R Z5852 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7528,(R u65 Z34 65)⟩,⟨Z968,(R (R Z4736 u8 8) u12 12),Z968,Z968⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5321 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2550 113),Z6270,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,(R Z3979 u8 8),(R (R Z7686 u64 64) u88 88),Z283⟩,⟨Z1172,(R (R (R Z4848 u8 8) u63 63) u127 127),Z1172,Z1172⟩,⟨Z2001,Z5527,Z2001,Z2001⟩,⟨Z2787,(R Z6476 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z497,(R (R Z4187 u63 63) u127 127),Z7782,Z497⟩,⟨Z1394,(R Z4991 u12 12),Z1394,Z1394⟩,⟨Z2239,(R Z5710 u100 100),Z2239,Z2239⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6614 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4463,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6066,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,(R Z7083 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7565 u64 64),(R u65 Z71 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4761 u8 8),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1832,(R Z5366 u20 20),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R Z6369 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z299,(R Z4030 u8 8),Z7715,Z299⟩,⟨(R u29 Z1260 29),(R (R Z4878 u8 8) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,(R (R Z5576 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6512,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z524,Z4228,(R Z7809 u104 104),Z524⟩,⟨Z1440,(R (R (R (R Z5035 u12 12) u63 63) u103 103) u127 127),Z1440,Z1440⟩,⟨Z2275,(R (R Z5737 u63 63) u127 127),Z2275,Z2275⟩,⟨Z3205,Z6654,Z3205,Z3205⟩⟩,⟨⟨(R Z773 u80 80),Z4527,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),Z5211,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6116,Z2435,Z2435⟩,⟨Z3536,(R Z7203 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,Z7618,(R u65 Z128 65)⟩,⟨Z1101,(R (R (R Z4783 u8 8) u63 63) u127 127),Z1101,Z1101⟩,⟨Z1940,Z5432,Z1940,Z1940⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6404 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4079 u12 12),(R Z7740 u64 64),(R Z350 u103 103)⟩,⟨Z1330,(R Z4916 u12 12),Z1330,Z1330⟩,⟨Z2177,(R (R Z5624 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2979,Z6542,Z2979,Z2979⟩⟩,⟨⟨Z546,Z4314,Z7844,Z546⟩,⟨(R u29 Z1471 29),(R Z5079 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,Z6683,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4596,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5251,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),Z6158,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3578,(R Z7332 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7502 u88 88),(R u65 Z21 65)⟩,⟨Z932,(R (R Z4692 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1759 u100 100),Z5298,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩⟩,⟨⟨Z257,Z3868,(R (R Z7661 u88 88) u104 104),Z257⟩,⟨Z1148,(R Z4827 u8 8),Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z5474,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2763 120),(R Z6452 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z469,Z4147,(R Z7770 u104 104),Z469⟩,⟨Z1363,(R (R Z4958 u12 12) u103 103),Z1363,Z1363⟩,⟨Z2219,(R (R Z5679 u63 63) u127 127),Z2219,Z2219⟩,⟨(R Z3051 u127 127),Z6588,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4402,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),Z5141,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R Z6975 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3688,(R Z7539 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z972,(R (R (R Z4741 u8 8) u12 12) u100 100),Z972,Z972⟩,⟨(R Z1817 u103 103),(R (R Z5332 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z6280,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z287,(R Z3994 u8 8),Z7691,Z287⟩,⟨(R Z1196 u88 88),(R Z4854 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z5535,Z2041,Z2041⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z6484 u88 88),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z501,Z4202,Z7794,Z501⟩,⟨Z1407,(R (R Z5002 u12 12) u100 100),Z1407,Z1407⟩,⟨Z2243,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6622 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,(R (R Z4468 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6074,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3496,Z7125,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,Z7588,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z4768 u8 8) u20 20),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u4 Z1836 4),(R (R Z5373 u20 20) u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u49 Z2591 49),Z6376,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7725,Z320⟩,⟨(R u93 Z1286 93),(R Z4887 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2154,Z5593,Z2154,Z2154⟩,⟨(R u113 Z2927 113),Z6520,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,Z4246,Z7818,Z530⟩,⟨Z1445,(R (R (R Z5050 u12 12) u63 63) u127 127),Z1445,Z1445⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5752 u63 63) u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3209,Z6662,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z781 16),Z4547,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),Z5217,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),Z6126,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3548,Z7252,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z162 4) u8 8) u12 12) u20 20),Z3799,(R Z7631 u64 64),(R (R (R (R u4 Z162 4) u8 8) u12 12) u20 20)⟩,⟨Z1108,(R (R (R Z4789 u8 8) u20 20) u100 100),Z1108,Z1108⟩,⟨Z1947,Z5438,Z1947,Z1947⟩,⟨Z2681,Z6414,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4086 u12 12),(R Z7744 u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1336,(R Z4926 u12 12),Z1336,Z1336⟩,⟨Z2182,Z5638,Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z6550,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z551,(R Z4330 u100 100),Z7849,Z551⟩,⟨(R u29 Z1483 29),Z5091,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z6692,Z3351,Z3351⟩⟩,⟨⟨Z901,(R (R Z4620 u63 63) u127 127),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6168 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,Z7360,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7506 u88 88),(R u65 Z25 65)⟩,⟨Z953,(R (R Z4707 u63 63) u127 127),Z953,Z953⟩,⟨Z1763,(R (R Z5312 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6244,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z7668 u88 88),(R Z269 u8 8)⟩,⟨Z1154,(R Z4836 u8 8),Z1154,Z1154⟩,⟨Z1984,Z5488,Z1984,Z1984⟩,⟨(R u120 Z2772 120),(R Z6460 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4156,(R Z7774 u104 104),(R Z481 u12 12)⟩,⟨Z1370,(R (R Z4971 u12 12) u103 103),Z1370,Z1370⟩,⟨Z2224,(R (R Z5692 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u60 Z3060 60),(R Z6598 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4420 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5148 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6038,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,(R Z7011 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7543 u104 104),(R u1 Z43 1)⟩,⟨Z984,(R (R Z4749 u8 8) u12 12),Z984,Z984⟩,⟨Z1823,(R (R Z5342 u20 20) u100 100),Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R Z6354 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,(R (R Z4010 u8 8) u100 100),Z7703,Z291⟩,⟨Z1203,(R (R Z4861 u8 8) u100 100),Z1203,Z1203⟩,⟨Z2083,Z5553,Z2083,Z2083⟩,⟨(R u120 Z2867 120),(R (R Z6490 u64 64) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z505,(R Z4215 u100 100),(R Z7798 u104 104),Z505⟩,⟨Z1411,(R (R Z5015 u12 12) u100 100),Z1411,Z1411⟩,⟨(R u60 Z2248 60),Z5720,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6630,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z4494,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5193 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z6084,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3503,(R Z7145 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7597 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z4772 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1886 45),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,(R Z4055 u12 12),(R Z7732 u64 64),Z329⟩,⟨(R u93 Z1299 93),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,Z5603,Z2159,Z2159⟩,⟨Z2942,Z6528,Z2942,Z2942⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4251 u63 63) u127 127),Z7825,(R Z534 u12 12)⟩,⟨Z1453,Z5064,Z1453,Z1453⟩,⟨(R u45 Z2298 45),(R (R Z5762 u100 100) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u120 Z3310 120),(R Z6670 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z4552 u63 63) u127 127),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u16 Z1614 16),(R Z5227 u103 103),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6134,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3563,Z7281,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z166 4) u8 8) u12 12) u20 20),Z3816,(R Z7636 u88 88),(R (R (R (R u4 Z166 4) u8 8) u12 12) u20 20)⟩,⟨Z1116,(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),Z1116,Z1116⟩,⟨Z1956,Z5445,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6424,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4102 u12 12),Z7748,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1347,(R Z4931 u12 12),Z1347,Z1347⟩,⟨Z2187,(R (R Z5652 u63 63) u127 127),Z2187,Z2187⟩,⟨(R Z2998 u124 124),Z6560,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z558,(R Z4338 u103 103),Z558,Z558⟩,⟨(R u93 Z1487 93),Z5100,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,Z6704,Z3357,Z3357⟩⟩,⟨⟨(R Z907 u20 20),(R Z4644 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6186 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3593,(R Z7375 u104 104),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32359 ok32359)
