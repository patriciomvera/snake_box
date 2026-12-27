import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s31552 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897673) (lf 9298023798844391161900) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527527676485877768) (lf 127553751547952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906480301) (lf 101166076067876) (lf 15906480301) (lf 15906480301))) (node (node (lf 900799099506311300) (lf 1008913530592428078) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288702993) (lf 9298059838636526469184) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 1130533263338471512) (lf 7718215763) (lf 7718215763)) (node (lf 7047159865) (lf 135255500439656) (lf 7047159865) (lf 7047159865))) (node (node (lf 44533509398537) (lf 963886874261880899) (lf 44533509398537) (lf 44533509398537)) (node (lf 516147) (lf 137998104920076) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 1098953083654111240) (lf 15101272279) (lf 15101272279)) (node (lf 3359007) (lf 1044936275599491120) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 6420241643651337650206) (lf 1269899) (lf 1269899)) (node (lf 140750441906360) (lf 16845930564) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 828739302619283468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375445) (lf 8707836088069808390212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 7822239238048180518958) (lf 59926672416811) (lf 59926672416811)) (node (lf 630859) (lf 1130522266074546232) (lf 630859) (lf 630859)) (node (lf 17248936169) (lf 655408) (lf 17248936169) (lf 17248936169))) (node (node (lf 3020005381) (lf 1135007172595253302) (lf 3020005381) (lf 3020005381)) (node (lf 12685090981) (lf 8265105225299742343240) (lf 12685090981) (lf 12685090981)) (node (lf 12544308436063486623812) (lf 140754334629998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445872513900345131196) (lf 891802890870849572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5704425477) (lf 7822131135164449013776) (lf 5704425477) (lf 5704425477)) (node (lf 1400987) (lf 738675560569667598) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 891787498379329544) (lf 2056415) (lf 2056415)) (node (lf 3359023) (lf 135247849717808) (lf 3359023) (lf 3359023))) (node (node (lf 999903581552459918) (lf 9297942726354516951070) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 2097307) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 129751902421006) (lf 16443547813) (lf 16443547813)) (node (lf 3490145) (lf 9002983994349209714758) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 1008913529518686238) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 9298077843139431333934) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 1062957274601717828) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 135252279214136) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 963875879145463872) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 1130493675550572552) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1153040262869221412) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 7527055287578597376016) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 1130531059349127182) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1153040260990173192) (lf 15101321375) (lf 15101321375)) (node (lf 3506491) (lf 8781532985775163473976) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 7896107270340352737310) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 140754334023716) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8560262105793049591822) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 1099005860212703312) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 1008913530458210348) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 8265042165009354391606) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262754050588742) (lf 1098987171132375110) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 135805995245751) (lf 135253218738246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938911367) (lf 963880284506996808) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 1130531058946473992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 747672308155727880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 14563860629) (lf 8265006115321614434320) (lf 14563860629) (lf 14563860629)) (node (lf 12819292319) (lf 1130531059751780372) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 118756651761676) (lf 827427) (lf 827427)) (node (lf 3162439) (lf 9076843020541638803512) (lf 3162439) (lf 3162439))) (node (node (lf 7046750245) (lf 7527055302971760164908) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 1130533259983028262) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 17181098006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 954870333050617872) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848186376) (lf 7822338316140471222316) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 119310502125705) (lf 130852286480432) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298226494919463764140) (lf 135250937036836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 864791188308672547) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298077853035035983936) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1062977065811017832) (lf 16309199059) (lf 16309199059)) (node (lf 1693418338057388088) (lf 135255903092846) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 79724123619464) (lf 1135023667417153620) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564861) (lf 85221547048972) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 828737103596027912) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 107757508788272) (lf 3490079) (lf 3490079))) (node (node (lf 19059408916) (lf 7527046288075924013086) (lf 19059408916) (lf 19059408916)) (node (lf 614467) (lf 2056272) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1107962482066587660) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 9003056050843736145988) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 864777994370547742) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 7379562416274619760686) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 1130534360702631992) (lf 15772246155) (lf 15772246155)) (node (lf 17181819116) (lf 15972810800) (lf 17181819116) (lf 17181819116))) (node (node (lf 95117487743115) (lf 900825483422752832) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443187349) (lf 8265096220299510841420) (lf 16443187349) (lf 16443187349)) (node (lf 134704738771141) (lf 630578717843881992) (lf 134704738771141) (lf 134704738771141)) (node (lf 25636552814) (lf 140748494602276) (lf 25636552814) (lf 25636552814))) (node (node (lf 14295408787) (lf 6420241635954756255760) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 137998239137806) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 9076689871766028861448) (lf 1728667) (lf 1728667)) (node (lf 3244337) (lf 1071975465952673840) (lf 3244337) (lf 3244337))) (node (node (lf 352291) (lf 7822239229252087496734) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 137999715532836) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 8781388847497343172622) (lf 7047274535) (lf 7047274535)) (node (lf 3195235) (lf 9076843028238220197958) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 783720904101576748) (lf 1543577607) (lf 1543577607)) (node (lf 26941189316623) (lf 8265105211006091182126) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1130537660042870852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662549) (lf 118760409858116) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080514063) (lf 1008911876090257472) (lf 2080514063) (lf 2080514063)) (node (lf 65424633258007) (lf 137997836484616) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 127552476479496) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 882796790993518630) (lf 3293443) (lf 3293443))) (node (node (lf 12282224791) (lf 9297942718657935556624) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 1130537656418992142) (lf 4362592287) (lf 4362592287)) (node (lf 23623114840) (lf 1153049057083326472) (lf 23623114840) (lf 23623114840)) (node (lf 3408193) (lf 9076689898154307928120) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 7896125284738862252062) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 1130504672680280102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 9932505108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375485) (lf 140753998102608) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 864786790262095907) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 8265060179407863906358) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 127553751547984) (lf 5436448841) (lf 5436448841)) (node (lf 135805928128694) (lf 15838576720) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 783713206245908614) (lf 954875276826345539) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653868811560468630) (lf 1130537656016338952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 747672310303211528) (lf 1777753) (lf 1777753)) (node (lf 3457297) (lf 972868784883367974) (lf 3457297) (lf 3457297))) (node (node (lf 12416360585) (lf 7896107262643771342864) (lf 12416360585) (lf 12416360585)) (node (lf 11806208975238779568176) (lf 891797948437413910) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 738667307924226060) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 7969885260326791331908) (lf 3457353) (lf 3457353))) (node (node (lf 3825524745) (lf 7084369473998944649260) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852101) (lf 1130537658029604902) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792233005) (lf 1107967979624464406) (lf 68726792233005) (lf 68726792233005)) (lf 734173610343907344)))) (node (node (node (node (lf 1335431) (lf 1008913528579162128) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 7896161321232462676012) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 17181138992) (lf 128106595131529) (lf 128106595131529)) (node (lf 909415) (lf 11140726822) (lf 909415) (lf 909415))) (node (node (lf 13624270987) (lf 900827140072210486) (lf 13624270987) (lf 13624270987)) (node (lf 1466515) (lf 8265105220901695832128) (lf 1466515) (lf 1466515)) (node (lf 16309182611) (lf 1130537662458789992) (lf 16309182611) (lf 16309182611)) (node (lf 2056427) (lf 747687701318516772) (lf 2056427) (lf 2056427))) (node (node (lf 9731932296) (lf 1135030262339436640) (lf 9731932296) (lf 9731932296)) (node (lf 2056381) (lf 1130531059214909452) (lf 2056381) (lf 2056381)) (node (lf 23220338762) (lf 7305793433487435923464) (lf 23220338762) (lf 23220338762)) (node (lf 3162407) (lf 140750642249776) (lf 3162407) (lf 3162407))) (node (node (lf 1288063580368977934) (lf 9297933719155262193694) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1663171) (lf 16846225512) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 675618014800035854) (lf 15906709733) (lf 15906709733)) (node (lf 3391835) (lf 1044943972181082182) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 918821190502998046) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 8265006131814288850990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 140754334187576) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 107764488110136) (lf 7986913395) (lf 7986913395))) (node (node (lf 112709673787525) (lf 918839882200670272) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098981675520901284) (lf 9298122900026426048596) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9003002018649834406084) (lf 6124994647185017716744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640652350) (lf 7305793448880598712356) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408773) (lf 7527046280379342618640) (lf 14295408773) (lf 14295408773)) (node (lf 499757) (lf 1130511268139532302) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 1062924286098538504) (lf 15101305045) (lf 15101305045)) (node (lf 3277107) (lf 1108013059601662000) (lf 3277107) (lf 3277107))) (node (node (lf 1400995) (lf 7379562407478526738462) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 891802896575283236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 140747018207246) (lf 7986798631) (lf 7986798631)) (node (lf 3178861) (lf 1153056757825585222) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4764852231) (lf 878307491996762156) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 7527136373262611120182) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436432455) (lf 138001997496390) (lf 5436432455) (lf 5436432455)) (node (lf 2023543) (lf 135253084520516) (lf 2023543) (lf 2023543))) (node (node (lf 2080497671) (lf 1135012667535679552) (lf 2080497671) (lf 2080497671)) (node (lf 93696104703966975552176150) (lf 1130511267736879112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713690646) (lf 17180983304) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3482023) (lf 1098969576328527910) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 7822239221555506102288) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 10403086356) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 639588118269378572) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522881) (lf 1071957873766563896) (lf 3522881) (lf 3522881))) (node (node (lf 819750800901554310) (lf 8265096195010743402526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 1130512369261789222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257865) (lf 134150351650836) (lf 15638257865) (lf 15638257865)) (node (lf 3506557) (lf 9076843038133824847960) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899086345) (lf 900815593925050414) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 9298113876334496874550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 130852286480464) (lf 5436416017) (lf 5436416017)) (node (lf 7986913369) (lf 2097232) (lf 7986913369) (lf 7986913369))) (node (node (lf 26939175854093) (lf 1008918473160097827) (lf 26939175854093) (lf 26939175854093)) (node (lf 466999) (lf 698136016963354636) (lf 466999) (lf 466999)) (node (lf 5973401673) (lf 9076545756577952743432) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 1153040263003439142) (lf 3162391) (lf 3162391))) (node (node (lf 101165137297544) (lf 7896125277042280857616) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047669808) (lf 11007123492) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 747674509326467084) (lf 1990887) (lf 1990887)) (node (lf 3490125) (lf 972885277557784644) (lf 3490125) (lf 3490125))) (node (node (lf 3288637449) (lf 7896026213243641315372) (lf 3288637449) (lf 3288637449)) (node (lf 48933166948361) (lf 101165472088112) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 891795194960723990) (lf 15906726061) (lf 15906726061)) (lf 774708755769425936)))) (node (node (node (node (lf 1597579) (lf 774708756708950046) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 9298122878036193493036) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 891813891691561016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 17181229094) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167489035) (lf 1008906378532012067) (lf 5167489035) (lf 5167489035)) (node (lf 12416606373) (lf 7896125307828606435400) (lf 12416606373) (lf 12416606373)) (node (lf 64327403610181) (lf 1130537662727225452) (lf 64327403610181) (lf 64327403610181)) (node (lf 208915598770236) (lf 8707610890496253411364) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10134659219) (lf 6715326490739862650896) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 698140415144149006) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 8707745983091911983112) (lf 2056413) (lf 2056413)) (node (lf 3244331) (lf 1062958370958917680) (lf 3244331) (lf 3244331))) (node (node (lf 105014031999119) (lf 7527055295275178770462) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 16846274670) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 101164599672846) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 140750776565830) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 963857187447791646) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 7896107279136445759534) (lf 130303739076749) (lf 130303739076749)) (node (lf 12248998395249496195084) (lf 138001863278660) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 954868679756505152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675520786580) (lf 698139315229851656) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9003002017000365523092) (lf 90169080578056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 8707755005684329529380) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 9297933711458680799248) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 137998239399950) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 140746615816200) (lf 16980353237) (lf 16980353237)) (node (lf 3424567) (lf 7305793459875714990136) (lf 3424567) (lf 3424567))) (node (node (lf 10773348923200854310916) (lf 8265006123018195828766) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1071946881670430756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 7969885230639977381902) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 1108004263508508752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 9298023804341949300790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698375) (lf 1130531063107223622) (lf 7449698375) (lf 7449698375)) (node (lf 7986667575) (lf 127556637229126) (lf 7986667575) (lf 7986667575))) (node (node (lf 87420906365063) (lf 918844288233209928) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802102669479) (lf 137997836746760) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 7969732104954111623176) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 7305739406784581795878) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 7379562399781945344016) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 891797948303196180) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 9395634188) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227973) (lf 8560262128882793775160) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 9298167906335885885470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130522264866586662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 10066722838) (lf 7449960491) (lf 7449960491)) (node (lf 3408255) (lf 9076897090125446414440) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9731907717) (lf 963865983540813870) (lf 9731907717) (lf 9731907717)) (node (lf 4362477615) (lf 7527172407557188288576) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395921) (lf 138005219033168) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986683961) (lf 135254426697816) (lf 7986683961) (lf 7986683961))) (node (node (lf 44533509398543) (lf 1135019264605519907) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953526455) (lf 738675560435449868) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 891787497708060680) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391773) (lf 1153056755678101542) (lf 3391773) (lf 3391773))) (node (node (lf 118759605059720) (lf 9298113855443775946768) (lf 118759605059720) (lf 118759605059720)) (node (lf 1153027620231151800) (lf 1269808) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 76971183046668) (lf 1925315) (lf 1925315)) (node (lf 3539279) (lf 1098986069003206724) (lf 3539279) (lf 3539279))) (node (node (lf 7046733833) (lf 7527136367765052981292) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 138001997414448) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 9076843001849941131286) (lf 15906676941) (lf 15906676941)) (lf 878301992559493136))))) (node (node (node (node (node (lf 1106053) (lf 918813493921341456) (lf 1106053) (lf 1106053)) (node (lf 10920724719606016802824) (lf 7527172396562072010796) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 128106595147973) (lf 138004279394352) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 11006509092) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 1135002774548742190) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 7822338327135587500096) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151123) (lf 1130534362850115672) (lf 5839151123) (lf 5839151123)) (node (lf 1693418338862825560) (lf 17181769832) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10035389073414974177288) (lf 963886881576763476) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516139) (lf 828747552983023628) (lf 516139) (lf 516139)) (node (lf 14564384969) (lf 140746615554056) (lf 14564384969) (lf 14564384969)) (node (lf 3408159) (lf 1107986671322202160) (lf 3408159) (lf 3408159))) (node (node (lf 4093812749) (lf 6715389548831227346974) (lf 4093812749) (lf 4093812749)) (node (lf 1597507) (lf 13288824902) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7969885229540465754124) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 9002983993249698086980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 819741998096760862) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 7896026214343152943150) (lf 59926403964941) (lf 59926403964941)) (node (lf 876619) (lf 1130531062167699512) (lf 876619) (lf 876619)) (node (lf 17248919785) (lf 14496235568) (lf 17248919785) (lf 17248919785))) (node (node (lf 5167489029) (lf 1135007169977540662) (lf 5167489029) (lf 5167489029)) (node (lf 16443220153) (lf 9298122893429356281928) (lf 16443220153) (lf 16443220153)) (node (lf 12544182333624451366932) (lf 1130538762775740532) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445872513900345000124) (lf 972867685371478052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1243039678052057092) (lf 7895918111459421437968) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056363) (lf 747682759824424974) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 7969885227341442498568) (lf 1826971) (lf 1826971)) (node (lf 3457327) (lf 17180524592) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140077751713934) (lf 7084369466302363254814) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 2097403) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 130851414065166) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 1134996726899245086) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 7896161322331974303790) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1130533261996294212) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566579) (lf 17181376568) (lf 8389566579) (lf 8389566579))) (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 747682759421771784) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 108860778528776) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 7822203192758487072784) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1062934733740933134) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 8707908112678497615880) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 891813886658396216) (lf 3522875) (lf 3522875))) (node (node (lf 3691372583) (lf 8265042151815214858270) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497927) (lf 91269867372582) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 9076870019049658892302) (lf 16577781959) (lf 16577781959)) (node (lf 3539321) (lf 1108013059601662032) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11208351879) (lf 1135014320024813612) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 9298059833138968330294) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504246260973486094) (lf 1107994370387132486) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 135805189939383) (lf 17181491270) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 711647915559436422) (lf 1008916280780783688) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 1130533257969762312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 882796791798988838) (lf 3293453) (lf 3293453))) (node (node (lf 12416376969) (lf 9298023783451228373008) (lf 12416376969) (lf 12416376969)) (node (lf 12819226783) (lf 1071941933398343700) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 1153049060304551992) (lf 3211591) (lf 3211591))) (node (node (lf 3825606695) (lf 7822203208151649861676) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745223) (lf 1071947981182058534) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 747680004737122326) (lf 1941613) (lf 1941613)) (lf 107214061027363)))) (node (node (node (node (lf 1597573) (lf 963849490866135056) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7896125292435443646508) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 138004682096688) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 17181212708) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 864791194952532022) (lf 11476770955) (lf 11476770955)) (node (lf 7717969971) (lf 7896161332227578953792) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (node (lf 1693417238545760312) (lf 17181818990) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 79724123619464) (lf 1008923977362178134) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548467) (lf 137998105182220) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 8560117987306438590472) (lf 15101272265) (lf 15101272265)) (node (lf 3522847) (lf 972885277557686320) (lf 3522847) (lf 3522847))) (node (node (lf 19059408908) (lf 7822194193255813709854) (lf 19059408908) (lf 19059408908)) (node (lf 680003) (lf 14496784472) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 140746884251660) (lf 7315693605) (lf 7315693605)) (node (lf 3424599) (lf 1153055658179723332) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 878307491057238046) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 7527136368864564609070) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1130537659237564472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17181819112) (lf 16375513136) (lf 17181819112) (lf 17181819112))) (node (node (lf 112709673787531) (lf 900827140743299136) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443220117) (lf 9298122895628379537484) (lf 16443220117) (lf 16443220117)) (node (lf 119311307415701) (lf 78074452492296) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 8560118002699601379364) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1220741) (lf 6715389541134645952528) (lf 1220741) (lf 1220741)) (node (lf 4362575917) (lf 828747553117241358) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1153030365385375752) (lf 2056395) (lf 2056395)) (node (lf 3326257) (lf 1098997064119550000) (lf 3326257) (lf 3326257))) (node (node (lf 417827) (lf 7896026205547059920926) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 828752501791981604) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 1153012773601722382) (lf 7986864231) (lf 7986864231)) (node (lf 3260771) (lf 1153049061244076102) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 9298122879135705120814) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 1130538759554515012) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549861) (lf 127556503011396) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154255887) (lf 1008913531800387648) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 828747552714588168) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713788998) (lf 129751499767816) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3350935) (lf 91264834207782) (lf 3350935) (lf 3350935))) (node (node (lf 14429708439) (lf 7084369458605781860368) (lf 14429708439) (lf 14429708439)) (node (lf 532543) (lf 1107970730014720014) (lf 532543) (lf 532543)) (node (lf 23623114832) (lf 8781713103371979554824) (lf 23623114832) (lf 23623114832)) (node (lf 3440961) (lf 972878680488017976) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 8265060166213724373022) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 882796796832153638) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 107762072190996) (lf 1908841) (lf 1908841)) (node (lf 3391869) (lf 8707908156658962727000) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 9298077847537477845046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 138004279394384) (lf 6510223437) (lf 6510223437)) (node (lf 1112522164304265398) (lf 15972810832) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 783713206178758790) (lf 954875284275494988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 1130538755527983112) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 7969741112153366380552) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178773) (lf 1098969576328790054) (lf 3178773) (lf 3178773))) (node (node (lf 14563844233) (lf 8265042144118633463824) (lf 14563844233) (lf 14563844233)) (node (lf 11806208975238779568176) (lf 85222218137622) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 9002902928456405270596) (lf 3375437) (lf 3375437))) (node (node (lf 7046897703) (lf 7379517379178834346028) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874309) (lf 1130538757541249062) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 140747555078166) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 711647910458277904)))) (node (node (node (node (lf 1597575) (lf 1134996725959720976) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 8265096202707324796972) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 17181925424) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927727) (lf 127554489745446) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 954870335600754742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1990835) (lf 9298122889031309770816) (lf 1990835) (lf 1990835)) (node (lf 1744981) (lf 1130538761970434152) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 6789149506826970382372) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 1135030264486920288) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 1062934733606715404) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 882780299124572168) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 108857020432432) (lf 3326247) (lf 3326247))) (node (node (lf 157234323775510) (lf 6715398556030482104350) (lf 157234323775510) (lf 157234323775510)) (node (lf 1728707) (lf 15838961772) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645)) (node (lf 3440987) (lf 1071965570347958342) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 918841536971112478) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 9298023799943902789678) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 891820488761327684) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 108863999754296) (lf 7852679219) (lf 7852679219))) (node (node (lf 112711552868493) (lf 918841539252813888) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520901268) (lf 9298167937122211463254) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8117540287063797563540) (lf 7231799291609604079624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249050849) (lf 8560172045895129923620) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237015) (lf 7822194185559232315408) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 891797947900542990) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1071931485487497224) (lf 15101305037) (lf 15101305037)) (node (lf 3326259) (lf 140753058463792) (lf 3326259) (lf 3326259))) (node (node (lf 1466531) (lf 7527136360068471586846) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1130512369127571492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 9076626824669780443150) (lf 6912794663) (lf 6912794663)) (node (lf 3309933) (lf 1044953867785797712) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617434119) (lf 900827139401121836) (lf 2617434119) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 7822284278442500816950) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747527) (lf 972886381565771846) (lf 7449747527) (lf 7449747527)) (node (lf 974963) (lf 17181474884) (lf 974963) (lf 974963))) (node (node (lf 3154370575) (lf 1135014321366990912) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407757334) (lf 891797947497889800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419007622332438) (lf 738665108900970504) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 1107976775717486630) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 7896026197850478526480) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 747682760227078164) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 675616913140924428) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 1098979471933440056) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652258) (lf 9298113863140357341214) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 91269867634726) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 135249863294996) (lf 15638241481) (lf 15638241481)) (node (lf 3539325) (lf 8781713147352444665944) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205138888510980100) (lf 918829992434565166) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719405) (lf 8265105215404137693238) (lf 3288719405) (lf 3288719405)) (node (lf 6510223377) (lf 138004682096720) (lf 6510223377) (lf 6510223377)) (node (lf 7986913337) (lf 127557845188696) (lf 7986913337) (lf 7986913337))) (node (node (lf 44531361898509) (lf 1008918477656555596) (lf 44531361898509) (lf 44531361898509)) (node (lf 532537) (lf 698139315498287116) (lf 532537) (lf 532537)) (node (lf 6510288981) (lf 1153012773199069192) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 8707908129171172032550) (lf 3211543) (lf 3211543))) (node (node (lf 118757323341960) (lf 8265060158517142978576) (lf 118757323341960) (lf 118757323341960)) (node (lf 1441187618913452080) (lf 16845668388) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 828739301008605196) (lf 1892547) (lf 1892547)) (node (lf 3359055) (lf 1044942872669454404) (lf 3359055) (lf 3359055))) (node (node (lf 7046832165) (lf 8264961094718503436332) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 138001057775664) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 8560181045397803286550) (lf 139104127639757) (lf 139104127639757)) (lf 878296495001272336)))) (node (node (node (node (lf 1597587) (lf 774706001822973982) (lf 1597587) (lf 1597587)) (node (lf 15771984011) (lf 9298167914032467279916) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258696) (lf 1130512370469748792) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407344877742) (lf 12348489776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020038157) (lf 1008906378532118582) (lf 3020038157) (lf 3020038157)) (node (lf 16443187379) (lf 8265060189303468556360) (lf 16443187379) (lf 16443187379)) (node (lf 48933972254741) (lf 1099009161364930670) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436585663037500) (lf 9002758795676143108132) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7748434236364146507923) (lf 7084261372214724771856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 1130485979371716622) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 9002893888271801679880) (lf 1810587) (lf 1810587)) (node (lf 3375405) (lf 140750776483888) (lf 3375405) (lf 3375405))) (node (node (lf 855771350710796430) (lf 7822203200455068467230) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412128261) (lf 16846323828) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 108861181181966) (lf 15906676933) (lf 15906676933)) (node (lf 3375457) (lf 8560262136579375169606) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 963877533244899358) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 9298059828740921819182) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531386380) (lf 1130522266879852612) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880275) (lf 129754720993336) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046280383705464964) (lf 954870336271843392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 1130485978969063432) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 91268592222216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304157438144) (lf 8560262117887677497380) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10256632915856606773254) (lf 6715398548333900709904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980123837) (lf 972862741193359374) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 8560262102494514708488) (lf 16980353229) (lf 16980353229)) (node (lf 3506487) (lf 882806687403638840) (lf 3506487) (lf 3506487))) (node (node (lf 11611185285) (lf 9298023791147809767454) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1130534359360454692) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8560181040999756775438) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 140751984590928) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 954857684640227372) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 7527172402059630149686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5033746447) (lf 1062958374113345606) (lf 5033746447) (lf 5033746447)) (node (lf 7986896951) (lf 129755660517446) (lf 7986896951) (lf 7986896951))) (node (node (lf 96216999387271) (lf 954873077803057219) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669463) (lf 972862740790706184) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 8707601867903835865096) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551422750854) (lf 7527136352371890192400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 85222083919892) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 101164465455116) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260741) (lf 9002983986652628320312) (lf 3260741) (lf 3260741))) (node (node (lf 3288653861) (lf 6715398563727063498796) (lf 3288653861) (lf 3288653861)) (node (lf 40136939708425) (lf 1044926383417786406) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 108861718052886) (lf 16040960235) (lf 16040960235)) (node (lf 3441023) (lf 1153056760509939822) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110510650499205) (lf 963877534318641198) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719377) (lf 7822320312737077985344) (lf 3288719377) (lf 3288719377)) (node (lf 12396644407632368042000) (lf 17181139024) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852597337) (lf 17181638744) (lf 7852597337) (lf 7852597337))) (node (node (lf 26939175837705) (lf 1135019267223158860) (lf 26939175837705) (lf 26939175837705)) (node (lf 1581241) (lf 747682759690207244) (lf 1581241) (lf 1581241)) (node (lf 119311441764553) (lf 74772159791112) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473693) (lf 882806686598234160) (lf 3473693) (lf 3473693))) (node (node (lf 118759605043336) (lf 8265105194513416765456) (lf 118759605043336) (lf 118759605043336)) (node (lf 1153027620231151800) (lf 2056240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 972854491231944716) (lf 1925283) (lf 1925283)) (node (lf 3244369) (lf 1107993268392165444) (lf 3244369) (lf 3244369))) (node (node (lf 3825606665) (lf 7822284272944942678060) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745161) (lf 10402529328) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 9076870023447705403414) (lf 15906676909) (lf 15906676909)) (lf 864770297587589136))))) (node (node (node (node (node (lf 1138821) (lf 918841536031588368) (lf 1138821) (lf 1138821)) (node (lf 10920940896786177097736) (lf 7822320301741961707564) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 110514274869385) (lf 129752774836272) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 127554355527716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885787659) (lf 1135002771931029550) (lf 2885787659) (lf 2885787659)) (node (lf 4362477585) (lf 7896125303430559924288) (lf 4362477585) (lf 4362477585)) (node (lf 102158438002440724053245970) (lf 1130537661385048152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1693418338862825528) (lf 135255768875116) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10035389090457605750796) (lf 1008922877850550356) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 417835) (lf 882790748511567884) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 7231952413996934955016) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440927) (lf 140749836845104) (lf 3440927) (lf 3440927))) (node (node (lf 156134677839884) (lf 7084324430306089467934) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 16845946950) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8707754992490189996044) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 1153040265016705092) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 878301993499017246) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8264961095818015064110) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 1130533261190987832) (lf 15772262603) (lf 15772262603)) (node (lf 140753462198504) (lf 15570108464) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5167751181) (lf 1135014320695902262) (lf 5167751181) (lf 5167751181)) (node (lf 12416491669) (lf 9298167929425630068808) (lf 12416491669) (lf 12416491669)) (node (lf 12544308436063486623764) (lf 140754334679156) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445872513899808129212) (lf 1044925280483147812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220755) (lf 8264852992934283558928) (lf 1220755) (lf 1220755)) (node (lf 2056347) (lf 1130494775464869902) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 8560181037701221892104) (lf 1728715) (lf 1728715)) (node (lf 3506479) (lf 1044953867785797680) (lf 3506479) (lf 3506479))) (node (node (lf 303139) (lf 7379517371482252951582) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 747687708499165220) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 135249460641806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539297) (lf 8781695123058330501190) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 1134993975838007326) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 8265096203806836424750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 1071964473856475204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389566549) (lf 108864805060676) (lf 8389566549) (lf 8389566549))) (node (node (lf 25839664226311) (lf 1008911876090232867) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424767508503) (lf 1130494775062216712) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 9127460872) (lf 65426781003847) (lf 65426781003847)) (node (lf 3227907) (lf 1153049058962374692) (lf 3227907) (lf 3227907))) (node (node (lf 14429642899) (lf 7895990169053459496976) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 1071941932995690510) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 9003056017858387312648) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7969885253729721565240) (lf 3350935) (lf 3350935))) (node (node (lf 6912598055) (lf 9298059819944828796958) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 137999849750566) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 1153052356020912142) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 140753058463824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 819750800632234030) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 7822338321638029361206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262754050588686) (lf 140754334302278) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 135805928259798) (lf 14496235600) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 783705509597364358) (lf 1135017065582231619) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 1071941932593037320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 7231871349203642138632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375377) (lf 891803991053746214) (lf 3375377) (lf 3375377))) (node (node (lf 14563860617) (lf 7527172381168909221904) (lf 14563860617) (lf 14563860617)) (node (lf 864796144030826654) (lf 16845553686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 9076897063737167347768) (lf 3342663) (lf 3342663))) (node (node (lf 3288653833) (lf 7895990184446622285868) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478765) (lf 7305658333195195957270) (lf 68726792478765) (lf 68726792478765)) (lf 109964249595939)))) (node (node (node (node (lf 1138823) (lf 963849490866397200) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 8265060173910305767468) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 138005084799024) (lf 128107668906181) (lf 128107668906181)) (node (lf 909419) (lf 11140464678) (lf 909419) (lf 909419))) (node (node (lf 13624254603) (lf 878307492667850806) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 8265096213702441074752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (node (lf 2072827) (lf 135256305746036) (lf 2072827) (lf 2072827))) (node (node (lf 9731948684) (lf 1135024762163740739) (lf 9731948684) (lf 9731948684)) (node (lf 1548459) (lf 972862741059141644) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 8707691939896383438856) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3309861) (lf 1044942872669356080) (lf 3309861) (lf 3309861))) (node (node (lf 156134677839884) (lf 7895981169550786134046) (lf 156134677839884) (lf 156134677839884)) (node (lf 1614019) (lf 16846094424) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549)) (node (lf 3490135) (lf 1153056757691367492) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 900806791725080606) (lf 4630618117) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 7822284274044454305838) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1130538758749208632) (lf 1679437) (lf 1679437)) (node (lf 17181802728) (lf 16509747248) (lf 17181802728) (lf 17181802728))) (node (node (lf 112711552835723) (lf 918839882200645667) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443023509) (lf 9298167931624653324364) (lf 16443023509) (lf 16443023509)) (node (lf 134704738771093) (lf 639585917098639368) (lf 134704738771093) (lf 134704738771093)) (node (lf 25636552766) (lf 8707691955289546227748) (lf 25636552766) (lf 25636552766))) (node (node (lf 14295408773) (lf 7084324422609508073488) (lf 14295408773) (lf 14295408773)) (node (lf 532541) (lf 1130504671069667342) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 972852292208951304) (lf 1663131) (lf 1663131)) (node (lf 3162419) (lf 1108004263508508720) (lf 3162419) (lf 3162419))) (node (node (lf 1351843) (lf 8264961087021922041886) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1130504672546062372) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 828740400520232974) (lf 7449927751) (lf 7449927751)) (node (lf 3309923) (lf 9076870049835984470086) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 864785690750451747) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 9298167915131978907694) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 140754334285892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549845) (lf 129755526299716) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080497675) (lf 1135012667535654947) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407855654) (lf 1130504670667014152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617969311018801217558) (lf 130851011411976) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3416479) (lf 972868784883105830) (lf 3416479) (lf 3416479))) (node (node (lf 12282159239) (lf 7379517363785671557136) (lf 12282159239) (lf 12282159239)) (node (lf 4228309039) (lf 1130538755930636302) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769360) (lf 9003074032256896827400) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473729) (lf 1044936275599687736) (lf 3473729) (lf 3473729))) (node (node (lf 127005338427527) (lf 9298077834343338311710) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035937878814244998) (lf 1130511269750145062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860261) (lf 108861583835156) (lf 860261) (lf 860261)) (node (lf 3416479) (lf 8781695132953935151192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 864786790463569966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 7896161326730020814902) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448785) (lf 129752774836304) (lf 5436448785) (lf 5436448785)) (node (lf 135805122822326) (lf 16375513168) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1187857) (lf 963882476215304259) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 140747891343368) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 8707610875103090622472) (lf 5973401685) (lf 5973401685)) (node (lf 3277077) (lf 140748629082150) (lf 3277077) (lf 3277077))) (node (node (lf 14564139157) (lf 9298059812248247402512) (lf 14564139157) (lf 14564139157)) (node (lf 1441187619047702584) (lf 1071941933532561430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 7969732107153134878732) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 9076689904751377694788) (lf 3391821) (lf 3391821))) (node (node (lf 7046750217) (lf 7527091331768779194412) (lf 7046750217) (lf 7046750217)) (node (lf 44535120437257) (lf 140748629696550) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484331) (lf 7305793441184017317910) (lf 16980484331) (lf 16980484331)) (lf 878288798419763216)))) (node (node (node (node (lf 1204363) (lf 1134986279256612880) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 9298113870836938735660) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 882806692436803640) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909359) (lf 130853024677926) (lf 909359) (lf 909359))) (node (node (lf 1155085) (lf 963870381587324982) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 9298167925027583557696) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 140754334580840) (lf 46734814781461) (lf 46734814781461)) (node (lf 208915598835820) (lf 7969741127546529169444) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5570207763) (lf 6346391609265000529936) (lf 5570207763) (lf 5570207763)) (node (lf 1564843) (lf 1071941932861472780) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 7969876220142187741192) (lf 1810643) (lf 1810643)) (node (lf 3375401) (lf 972886377069330480) (lf 3375401) (lf 3375401))) (node (node (lf 157234323775502) (lf 7084333437505344225310) (lf 157234323775502) (lf 157234323775502)) (node (lf 1613893) (lf 16846258284) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 91268994875406) (lf 15638241477) (lf 15638241477)) (node (lf 3490139) (lf 1098987168514834502) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 954849988058832926) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 7527172397661583638574) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1130512371275055172) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 12348686392) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 954868679756480547) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098979476094877844) (lf 698134917183275016) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9003002018649834406036) (lf 7305586267904576503816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249050817) (lf 7969885242734605287460) (lf 17249050817) (lf 17249050817))) (node (node (lf 30238650327059) (lf 7895981161854204739600) (lf 30238650327059) (lf 30238650327059)) (node (lf 1024061) (lf 1130512367651176462) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 1098953083654373384) (lf 16980386013) (lf 16980386013)) (node (lf 3359031) (lf 140753461166128) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 7822284265248361283614) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1044925283906158628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 882783597659455502) (lf 16040927463) (lf 16040927463)) (node (lf 3342701) (lf 1071975465952673872) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4764917767) (lf 918828887084204067) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 7896071254737473241142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436399631) (lf 1130522267014070342) (lf 5436399631) (lf 5436399631)) (node (lf 974935) (lf 13288210502) (lf 974935) (lf 974935))) (node (node (lf 87420906365067) (lf 918844280247222307) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957927) (lf 1130512367248523272) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 140748628820006) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 8264961079325340647440) (lf 118208171532435) (lf 118208171532435)) (node (lf 516143) (lf 1130494775867523092) (lf 516143) (lf 516143)) (node (lf 123709958095064) (lf 90169349013516) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178821) (lf 1107986671322398776) (lf 3178821) (lf 3178821))) (node (node (lf 1035923583015338118) (lf 8265105202209998159902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 137999850012710) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 17181081620) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359103) (lf 9076897081329353392216) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9731907719) (lf 918841538044854318) (lf 9731907719) (lf 9731907719)) (node (lf 35737416622125) (lf 9298122883533751631926) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 138005084799056) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986815065) (lf 130856380121176) (lf 7986815065) (lf 7986815065))) (node (node (lf 26939175854089) (lf 1008918473160097859) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526455) (lf 10403020812) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 828737101985349640) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 1153049059096592422) (lf 3277079) (lf 3277079))) (node (node (lf 118759605059732) (lf 9298077826646756917264) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197744825) (lf 11141341222) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 882782497342357516) (lf 1892515) (lf 1892515)) (node (lf 3408207) (lf 1062957271447371844) (lf 3408207) (lf 3408207))) (node (node (lf 3825508361) (lf 9297978762848117375020) (lf 3825508361) (lf 3825508361)) (node (lf 57730333810761) (lf 138001863180336) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307900154029) (lf 140747555340310) (lf 130307900154029) (lf 130307900154029)) (lf 819734300642795536)))) (node (node (node (node (lf 7158066364012550996100) (lf 783713201077731358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7084369475098456277038) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 101165472284728) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960233) (lf 13153894448) (lf 16040960233) (lf 16040960233))) (node (node (lf 5167521805) (lf 1008913531129298998) (lf 5167521805) (lf 5167521805)) (node (lf 12013838485) (lf 7896161336625625464904) (lf 12013838485) (lf 12013838485)) (node (lf 64327403610133) (lf 1130537662861443182) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304224719085) (lf 1153012775078117412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 7379409277394614468624) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 10403037198) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 9076680864566774104072) (lf 1827027) (lf 1827027)) (node (lf 3391789) (lf 118753162035248) (lf 3391789) (lf 3391789))) (node (node (lf 999886538786652302) (lf 7895990176750040891422) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926090784102505085681668) (lf 16510050422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 9530114062) (lf 15906676901) (lf 15906676901)) (node (lf 3408225) (lf 8707836089169320017990) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 1008893184392323102) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 7822338317239982850094) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124496039062568972) (lf 1044942876092203076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880243) (lf 130854232637496) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891648401546) (lf 963875879145439267) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772796967) (lf 10402988040) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 9127198728) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8707836070477622345764) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044682629126) (lf 7084333429808762830864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548461) (lf 1130522263255973902) (lf 1548461) (lf 1548461)) (node (lf 1135030266232471756) (lf 8707836055084459556872) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3359035) (lf 7969876246530466807864) (lf 3359035) (lf 3359035))) (node (node (lf 15369347237) (lf 7527172388865490616350) (lf 15369347237) (lf 15369347237)) (node (lf 5839069255) (lf 1107975678689460260) (lf 5839069255) (lf 5839069255)) (node (lf 16577847527) (lf 972855590743834638) (lf 16577847527) (lf 16577847527)) (node (lf 3408249) (lf 1062977062656868432) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11208302727) (lf 963864884029186092) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 7822320307239519846454) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449698319) (lf 1071965573368102982) (lf 7449698319) (lf 7449698319)) (node (lf 7986798647) (lf 130855172161606) (lf 7986798647) (lf 7986798647))) (node (node (lf 96217938927759) (lf 954873085252239432) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 1130522262853320712) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 9002749773083725561864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 8707691956389057855526) (lf 3326217) (lf 3326217))) (node (node (lf 10134659209) (lf 7822284257551779889168) (lf 10134659209) (lf 10134659209)) (node (lf 12953575583) (lf 972862741596012564) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 107761535320076) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 9076770962947600744504) (lf 3293509) (lf 3293509))) (node (node (lf 3825524773) (lf 7084333445201925619756) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852103) (lf 1130531060959739942) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 118757322850326) (lf 15906726091) (lf 15906726091)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 1008901980485435427) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622097) (lf 7896107289032050409536) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 1044953871208480856) (lf 1728595) (lf 1728595)) (node (lf 7852597305) (lf 129757942218856) (lf 7852597305) (lf 7852597305))) (node (node (lf 44531361882121) (lf 1135019264605519939) (lf 44531361882121) (lf 44531361882121)) (node (lf 516157) (lf 1130494775330652172) (lf 516157) (lf 516157)) (node (lf 14564384981) (lf 972852292208689160) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 101160438923312) (lf 3490077) (lf 3490077))) (node (node (lf 1302683) (lf 9298122862643030704144) (lf 1302683) (lf 1302683)) (node (lf 140750441922748) (lf 12349300792) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1062926485121531916) (lf 1990851) (lf 1990851)) (node (lf 3293523) (lf 140750642348100) (lf 3293523) (lf 3293523))) (node (node (lf 7046897713) (lf 7896071249239915102252) (lf 7046897713) (lf 7046897713)) (node (lf 99135754527527676485877828) (lf 16844980272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980484301) (lf 91270471270436) (lf 16980484301) (lf 16980484301)) (lf 864780748316999696))))) (node (node (node (node (node (lf 1204357) (lf 954842291477438480) (lf 1204357) (lf 1204357)) (node (lf 10920940896786848202760) (lf 8265042159511796252716) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 128107668906183) (lf 138004547862576) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127393965) (lf 129753378816036) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5033271307) (lf 1135014320159031342) (lf 5033271307) (lf 5033271307)) (node (lf 11215908654132681342992) (lf 8265060184905422045248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 1130538760896692312) (lf 14430150867) (lf 14430150867)) (node (lf 1693418338862694456) (lf 17181802604) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 79724190736521) (lf 1135023662652096579) (lf 79724190736521) (lf 79724190736521)) (node (lf 1414164371881738282) (lf 891797947766325260) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101272277) (lf 7305739390291907379208) (lf 15101272277) (lf 15101272277)) (node (lf 3473695) (lf 891820483057057840) (lf 3473695) (lf 3473695))) (node (node (lf 19059081228) (lf 7379472335485979164702) (lf 19059081228) (lf 19059081228)) (node (lf 581699) (lf 1269840) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1062926485121794060) (lf 7852630117) (lf 7852630117)) (node (lf 3359063) (lf 8707908145663846449220) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 9297978763947629002798) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1071957876786708536) (lf 13758980235) (lf 13758980235)) (node (lf 15973843176) (lf 15838576688) (lf 15973843176) (lf 15973843176))) (node (node (lf 81000834017446539126980612) (lf 900825483422728227) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443187365) (lf 7896161338824648720460) (lf 16443187365) (lf 16443187365)) (node (lf 12544308434414017740820) (lf 76974940848136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9335178535360133824700) (lf 1098968476816900132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14295408787) (lf 9297870661063897497616) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 85221681004558) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 9002902895471056437256) (lf 2056403) (lf 2056403)) (node (lf 3522863) (lf 1062968266563715120) (lf 3522863) (lf 3522863))) (node (node (lf 319523) (lf 7527091324072197799966) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 90170355744804) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 17181032462) (lf 1892455) (lf 1892455)) (node (lf 3162467) (lf 9003056051943247773766) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 1135014319085289502) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9298113871936450363438) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 1130534361507938372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549875) (lf 13153992772) (lf 16980549875) (lf 16980549875))) (node (node (lf 25840603766799) (lf 1008911880586788928) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 85221278351368) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 118756383326216) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 828753594659766310) (lf 3260675) (lf 3260675))) (node (node (lf 10671546503) (lf 8264925050528321617936) (lf 10671546503) (lf 10671546503)) (node (lf 4362592303) (lf 1130534357884059662) (lf 4362592303) (lf 4362592303)) (node (lf 193520556769360) (lf 9076842994153359736840) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375425) (lf 8560181064089500958776) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 7822338308443889827870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 828753601303609382) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1153056754067488782) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 140753863868496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 819750794189783086) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 7896125297933001785398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262753647902734) (lf 138003205521488) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 135805928259766) (lf 15570108496) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 783713206245908618) (lf 1135017070347386952) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 1130534357481406472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408145) (lf 9076689888258703278118) (lf 3408145) (lf 3408145))) (node (node (lf 14564139159) (lf 7822320286348798918672) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 738675561106538518) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 17181016076) (lf 1925349) (lf 1925349)) (node (lf 3375433) (lf 891820483728162884) (lf 3375433) (lf 3375433))) (node (node (lf 7046832167) (lf 8264925065921484406828) (lf 7046832167) (lf 7046832167)) (node (lf 57729259986953) (lf 1098969578946330662) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 828744798566744086) (lf 68726792429613) (lf 68726792429613)) (lf 123158389325859)))) (node (node (node (node (lf 1204359) (lf 1008885487810928656) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9298077842039919706156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 138005219033136) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960495) (lf 101166210285606) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 900819985864613942) (lf 11476787339) (lf 11476787339)) (node (lf 1499315) (lf 9298113881832055013440) (lf 1499315) (lf 1499315)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 17181884534) (lf 2056435) (lf 2056435))) (node (node (lf 9731948680) (lf 1135024766928781398) (lf 9731948680) (lf 9731948680)) (node (lf 1548443) (lf 1044920335097200652) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 1153022668803866632) (lf 680011) (lf 680011)) (node (lf 3326245) (lf 1098986069003108400) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 8264916051025648255006) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 15570526312) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9076770938758344933388) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 972886377069412422) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 7896071250339426730030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 140749837656120) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 2097200) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 918839888039215168) (lf 95117487743109) (lf 95117487743109)) (node (lf 846777896962130068) (lf 8265105231896812109908) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134704470204565) (lf 8707502788712033533960) (lf 134704470204565) (lf 134704470204565)) (node (lf 25636487230) (lf 1153022670682914852) (lf 25636487230) (lf 25636487230))) (node (node (lf 1745045) (lf 7379472327789397770256) (lf 1745045) (lf 1745045)) (node (lf 8389140541) (lf 882790748645785614) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1044909887320621064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195187) (lf 140751984590896) (lf 3195187) (lf 3195187))) (node (node (lf 1368227) (lf 9297978755151535980574) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 882795697320525860) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 1044913185855242254) (lf 7986798663) (lf 7986798663)) (node (lf 3342691) (lf 1153055658313941062) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1543626759) (lf 864785697394393132) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 7379562420672666271798) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 108862053679174) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135041812513980628) (lf 134153572876356) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 25840603750407) (lf 1135012670153392192) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 882790748243132424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788950) (lf 135249057988616) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3449251) (lf 1044926379994775590) (lf 3449251) (lf 3449251))) (node (node (lf 14429642887) (lf 7527091316375616405520) (lf 14429642887) (lf 14429642887)) (node (lf 4228309023) (lf 140754333843470) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490649) (lf 78074720927756) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 1062950674377605176) (lf 3506497) (lf 3506497))) (node (node (lf 127005875298439) (lf 7896161313535881281566) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 891803996086911014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860233) (lf 118757188632596) (lf 860233) (lf 860233)) (node (lf 3441021) (lf 9003056061838852423768) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 878307492130979886) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 8265096208204882935862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 138004547862608) (lf 6510223433) (lf 6510223433)) (node (lf 7986913385) (lf 16509747280) (lf 7986913385) (lf 7986913385))) (node (node (lf 9346855575561) (lf 963882483530252364) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 140754333794312) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 9002758780282980319240) (lf 6510288983) (lf 6510288983)) (node (lf 3326229) (lf 8560262118987189125158) (lf 3326229) (lf 3326229))) (node (node (lf 14564139145) (lf 7822338300747308433424) (lf 14564139145) (lf 14564139145)) (node (lf 1441187619047702576) (lf 1130534358420930582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 747674507178983436) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 1153030369411907652) (lf 3457357) (lf 3457357))) (node (node (lf 3825606693) (lf 7822239236948668891180) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745221) (lf 140754334040102) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726093) (lf 882787995705966614) (lf 15906726093) (lf 15906726093)) (lf 774698303698001936)))) (node (node (node (node (lf 1335435) (lf 1135014318145765392) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 8265105209906579554348) (lf 11745452171) (lf 11745452171)) (node (lf 972888033719779464) (lf 1130511270958104632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 135251071254566) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020005387) (lf 963877534855512118) (lf 3020005387) (lf 3020005387)) (node (lf 16308953267) (lf 7822338331533634011208) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 1130534364192292972) (lf 64327135158293) (lf 64327135158293)) (node (lf 208915598835772) (lf 8560036937906308562980) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 3422740499) (lf 6420178585559972954128) (lf 3422740499) (lf 3422740499)) (node (lf 1564827) (lf 1130534357749841932) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 8560172030501967134728) (lf 1810635) (lf 1810635)) (node (lf 3457321) (lf 1044943972181000240) (lf 3457321) (lf 3457321))) (node (node (lf 1288063580368977934) (lf 7379481342685233922078) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 46734412161093) (lf 15973179502) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 9529851918) (lf 15638241445) (lf 15638241445)) (node (lf 3539291) (lf 1107994367903793222) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 954870333990141982) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 7822320302841473335342) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 107762542051396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 118759604551736) (lf 16443662547) (lf 16443662547))) (node (node (lf 774698310208405636) (lf 954868685058244672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675118133396) (lf 1130481580922486792) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9002984002601856041108) (lf 675614716265152520) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224555201) (lf 8560181053094384680996) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 30238650327047) (lf 8264916043329066860560) (lf 30238650327047) (lf 30238650327047)) (node (lf 1581245) (lf 85221681266702) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 1107960283043332104) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 140753998102576) (lf 3408183) (lf 3408183))) (node (node (lf 6778363941) (lf 7896071241543333707806) (lf 6778363941) (lf 6778363941)) (node (lf 8412670170696942895236) (lf 1062939682415673380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 891790796914212878) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1098997064119550032) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 918828892922937388) (lf 4765048839) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 8265006136212335362102) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7449747471) (lf 1044943975603830854) (lf 7449747471) (lf 7449747471)) (node (lf 974903) (lf 118760544075846) (lf 974903) (lf 974903))) (node (node (lf 96216999387275) (lf 918844280247222339) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107859607) (lf 85221278613512) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 7231862342004387381256) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 7231952430489609371686) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488007) (lf 9297978747454954586128) (lf 100615985488007) (lf 100615985488007)) (node (lf 516127) (lf 137998641790996) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 91268860657676) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 140749837041720) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981061849222) (lf 9298122870339612098590) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 972868789379727398) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 140747420860436) (lf 7449976939) (lf 7449976939)) (node (lf 3383707) (lf 1153056759033544792) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490004103) (lf 954858784151855150) (lf 13490004103) (lf 13490004103)) (node (lf 26941189365777) (lf 9298167919530025418806) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 135250333057104) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986815033) (lf 134154915053656) (lf 7986815033) (lf 7986815033))) (node (node (lf 44531361898505) (lf 1008918479804039244) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515703) (lf 16845471756) (lf 1515703) (lf 1515703)) (node (lf 6510288969) (lf 882780298319101960) (lf 6510288969) (lf 6510288969)) (node (lf 3375389) (lf 1153052357631524902) (lf 3375389) (lf 3375389))) (node (node (lf 972878684649324680) (lf 7896161305839299887120) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115624304824) (lf 16845684774) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 891789696731316236) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 1071964470836330564) (lf 3457359) (lf 3457359))) (node (node (lf 7046897701) (lf 7379562415175108132908) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852041) (lf 108862053597232) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484325) (lf 8560262110191096102934) (lf 16980484325) (lf 16980484325)) (lf 819734301515366416)))) (node (node (node (node (lf 1089541) (lf 878297595452440606) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 7379517380278345973806) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 138001057972280) (lf 1663051) (lf 1663051)) (node (lf 17248936173) (lf 13288128560) (lf 17248936173) (lf 17248936173))) (node (node (lf 42334217707533) (lf 1135007169977434147) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443138213) (lf 8265096218100487585864) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 1130538762373087342) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345131228) (lf 828752495148138532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5704425491) (lf 7526983229984559317008) (lf 5704425491) (lf 5704425491)) (node (lf 2056371) (lf 16845488142) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1153029265873731592) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 129749620490288) (lf 3457325) (lf 3457325))) (node (node (lf 999903581552459926) (lf 8264925058224903012382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 16846340214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 118756785979406) (lf 16443547845) (lf 16443547845)) (node (lf 3473761) (lf 8781623065464292442182) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221601413) (lf 1008893184392585246) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 8265060175009817395246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1130531062973005892) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 963875884313002048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796951) (lf 738675560167014408) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 8781623046772594769956) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044238822162438) (lf 7379481334988652527632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2072765) (lf 1044920335231418382) (lf 2072765) (lf 2072765)) (node (lf 15101321431) (lf 8781623031379431981064) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 8560172056890246201400) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284114751620) (lf 7822320294045380313118) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 140748495478820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1044913185855504398) (lf 16040911047) (lf 16040911047)) (node (lf 3424633) (lf 1071984262045827152) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355786375) (lf 1008900885470511148) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 7896107283534492270646) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449665551) (lf 1130534361642156102) (lf 7449665551) (lf 7449665551)) (node (lf 7986667575) (lf 134153707094086) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 963880277192015939) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 1044920334828765192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1153011673687425032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 1153022670817132582) (lf 3195149) (lf 3195149))) (node (node (lf 12416376981) (lf 7896071233846752313360) (lf 12416376981) (lf 12416376981)) (node (lf 12819292335) (lf 1044920335634071572) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 9395896332) (lf 942181) (lf 942181)) (node (lf 3342661) (lf 9003056044246666379320) (lf 3342661) (lf 3342661))) (node (node (lf 2617548809) (lf 7379481350381815316524) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 1062940781927301158) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 135249997512726) (lf 16040943819) (lf 16040943819)) (lf 3506559))) (node (node (node (lf 13490069641) (lf 1008901984982138926) (lf 13490069641) (lf 13490069641)) (node (lf 4362477613) (lf 8265042170506912530496) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1130531064315183192) (lf 5839167571) (lf 5839167571)) (node (lf 7852466233) (lf 134155988795496) (lf 7852466233) (lf 7852466233))) (node (node (lf 44533509398541) (lf 1135019269370642508) (lf 44533509398541) (lf 44533509398541)) (node (lf 499763) (lf 85221546786828) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 1044909887320358920) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522845) (lf 972878680487821360) (lf 3522845) (lf 3522845))) (node (node (lf 1269907) (lf 9298167898639304491024) (lf 1269907) (lf 1269907)) (node (lf 140750441922744) (lf 13154607172) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 1107962482066325516) (lf 1990819) (lf 1990819)) (node (lf 3342675) (lf 8560262135479863541828) (lf 3342675) (lf 3342675))) (node (node (lf 7046832137) (lf 8265006130714777223212) (lf 7046832137) (lf 7046832137)) (node (lf 99135164195684672269221896) (lf 138003205521456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980484269) (lf 11006246948) (lf 16980484269) (lf 16980484269)) (lf 864770297789153296))))))
set_option maxRecDepth 524288 in
private def p31552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a893c6350ccd44961c785b908160f32847c1af20b112ee0d7908e896f12dc28a84ba876f0e341db51238a4a147c26e51218b02086430b826ca23f17542b48664a23b0d6416f830b06ed446e2dd910b8822442a88cc02f0936044c1d0813f0eaa1bc63e286f0a2270e3401f9112a22f175c2f551158ae615d400e511388860ed2888c15102f11ea63e387a90ac5443e0d781d6a21b16e4201910b8b2a1752884c2d903ad44061c691008d3b18d434e864ea20f1be438151058c6a1992880c0432201440e2dd9090a20310341db50ff8a3e1112272c5770c35138e271851d09c941d60359074a1fb13f424384e0a1f7167c254840e8e230e3438845af8b5e13241df42e78b86017c1e742e585ca0c4c17340bb8066041c05d50f98b26175287bc2930c9d0f261c783c88deb1edc37a42b980ca0f3215ac2b906160ad287ac35721e71ab47f98192a1e314c4877c53f0aa941660359058a1db052c2a184e0a1d713541e450e9a1d243ac70281f51c7143ae0fc82011c0143a66648cbf03ee32e2873c349213d439629885050aa9438e29a86b30ab14386299844e8e3f1ee438f50df841a096286ec089016d436e1af82de9ea73d4c7e08fb30cfe3d327a9cf531f6e19f47a54f538d0219ec7a940bb811202ea336c68d0d7519a633485710cd907662e281d88abb0e3429885330771156e2ae85130ab51d0e18387530e85436616787db0e731f0439c50d78cce199416e84de85b70b6c26f50d58a821552869c089017143460c080b88913122431f4f318112038a796cf2d1e613f560d8821300393d961ad83769ebb3d9433e867b1eb93d967b286811fa9433e1c38057077d433614783269eb319cc3388f58a19706bc2e08580a193170402e81d48e531eec39447618ec21f1436b47d58faa1f5c3c04cf183ce07fc67850c7981a43163378c0ea18731d43378c78a1830fe41ef8ad4a17f084413350bd89421f3c3c2c7c10f09103e1c6840f00720eda31dc5810d1e18ec297470d834a1c340dc47cb868e0daa366c7cb0d9a42ee3ce85488f7f1f3c34386cf8d9e1efa1cfc385073d42e63e28760a16f42dc85c8e1303b6381285cc1f303ce37f285bcdff1c4a078470650b58a3614b422346378d1e18da859cb9d171619d45c750b1870a16141f5839e8c6f18dc29750afa15e03fc0788d9ca15f353c07c8d5ea15b193435150ab884210e2060c14b0a86068a05ec0bd000a03023d3c3610f4d427e84f8548a15314dc1d28446a14f0d4c0698194a1130d1c84450a58caa1aa2851c3330bd21a62850c54b213f0dbc84ec7a10f461d3a0cfc17d033d426e2678705a09e1c12352c549093a06221c0c53b0d490dfe1c0830906fd1b0e02183b28d83000436186c0a133152c84bc6af212b3fc43cd4f319e4a3c0433c8f309e5b425477f86771e59425634086751e05424e2ca83b0a12306bc16b81d6a11f16ec0eb508d852e0c9a845c53708954226197836e9eab42247a58f4d0cea3d52844d0891f6619e47e150898d0219dc7dc5087871a06b4022801ca10b100c38744418b3611041dc5083842208ea5a2cb47168a14ba828c5a3008a0ed23aec7990eb91c3e2dc90808d971b2c38746ef8d961bba049c18101251c06828870087970e3c1e55081871e0f3283fc5bf0b8e09a283ac38f20e941f6186826ca0df41bc380507b8c1609b283cc25f064d41de23190058da21c1a3bbd0050eed41d62e383cca0e717140eb5071835e0762837c7d70f3504b6093812d003941b6108826ca0d714dc25943d1871e0f42834c38f0b8e0f42833c1af0b8e0762832c7590dc31eec370506386760df23b9c7d70ee51d6e3ad86ed8f6e1bb2830c6350c9d417e2998446a0bb14d419f905b8d1a1a923abc7c70ead41662e381d68f0f1f5c3c350578df21e72368c6d10eed1c763e6871ca0ab3ff43ce50538f0e41463eb87c88f1b1e8c3c6504f8d9e1e2a39dc78d0f461cea386c75d0f321c32826c53b0899412e0a58178a09305f40c080e2a08f0d2c1aa8a28a08b084413450438aca199a820d0410cf619f471b50419c7219fc739503f8cf23a0281ec6751c8138fe71f8e770d0239fa81dc6d30fa140e60c58699206f02542f19026a06b16f4333503386ae2692818c131075a12ea817c6ad205b3fc43e4502b86720dda7f6c2fb1fd940a60d881b3064d408e811836ca04f0844120502582a205ca811cfe70d5d408634683410c0e1a9a80fc6710cde39ca80ec0590102001407146e9a01a0db2082c6d10dd2041280dc7490df31f3437c5019a01a0daa80bc391072614ba80ac0b50376090a809c1890d2e047432084b4a0230a3c807c211067a0c9a806cffd0e91402e069891ca0130cf41205007825e05ea3d3c17d0292067a388c59f076d03a63e2871081cf039c00680e88ea31f841b586d58daa1d42393c6d50e4d1afe35f87a70ac540163dc87dca0071abc12c90018fba1c8e3dc87228e431f5c3904119823200720d0c17d03413ffe24384b49ffb1f343e54ffb832a3fe63a38ff78fae1c027fac1951fe71f7c384c7a30e113fc63eb87d49fdf02541204fed866e0dda7f5c33d04793fa61b78fe78faa1f5c3a34fe5868e0cb413a86fd86de026c3a7818b0da71b4c37e4373820a1be43e686e686e30dcc17e83709fc70cb40c44fe18692064a7efc42508893f762f083210a5d) (ReplayFast.packedGroup 6 0x121c26f52298c820aca913c1c30599489632a865714bd488e29f85010aad488603a80eaa43f04bc18982b2a43b4554225521b866a1a6290cc12f0565485e031801ca42b17fc82d52138c0248460598240a00b4014232520f8a821e9a906c35506ae265a8f4c36323d1482e1ab8ff50d5948262e183c8a40f10843bb5205812a178c1204dfb8c2a1aba6e1c61501a637ec8968dc28eef1abc3bb8464a4070e548288439012a08fa900c6ad205a45228ffc6450d2d47f63229148a3f740b434b51f988fe1ac48fbc7330fbd47d63c284a0a3e70d6c1be51f18cbe1ab28f7cff123db0d448f5c6570d591de629f8778a3cf479c21c51e981ba1eea3bcc4f90aad1c9e3938778a3cf1dbc37d51e58f1a1f7a8f1c5c307991d163a287d0a3c304cc32882e29bcb0d64673c2f906f532c66f28ce700ae01546584ce79bca339c0298cb49bcb0124025804d1bc9477e2cb91dd806e06fa855c40b215504660308118a273193c1479138a30b018c8c2512d80c244b40ad51db80ca444a8b4c49f22d11ebe03187aea3b300f40df51c98b4647228ebc5a3008a46528eac1d50e82443a848c0672121474e3c484caa3a300fc1d951cf8b4601141dc51cd86b23fb28e5c74906d9472602283b6a38f01148cb50b1808642c28dbc595236d47160359084a387163c1cf4e978b1e3a5a212c4250bc1470614782e2a37f16e415c51bd8b2a10342ea51bb8b72100c87c51b98b72101c2ea51b788060ed28dac5c703a946ce1e985d48ec31d8403951b1851e0d7c17151af8a2613828d6c565210146ae2b281bea3530cf481351a7816611228d2c12f1ffd468e0a2811aa343050c7ea519f806e01748cb519d8b2e06fa8cdc5310966466628e8554a32f16ec2cb9195a21e07543a081bea3270ce41bb9191862a09028c7c5a3037d1d8e089808300520e1c3b183bea31b017c2058080a317017c892518980721044040444f85d605d2224c4490a2e113a8c3c6010c4d461613285c120e11ebe13287aea3070d8417143bf80aa0efa8c0c2f906ed45fe37f818aa2fb1524398879ca2f70a3c15751798b8a07528bbc2190b0141962c48083005a08a40539065073d45d629a869ea2e71cfc37b517186b60dea8b7c5bf07a145b629884b2a2d714cc22241298252046a3ebc02d0fad45a62c683a0a2cf0c2417451658072458e2ca83b4a2c316dc2ea511f8b6e447a8afc05d010145762db91049d57255409c897a8f6f1edc7558e9303ce3a7a8adc49f152d456625991578a4a111a8aac51f0aa9454e3bd8758a2a31c2c28850d78a820672858c4af0e2142b602f83caa157017c3d550418b6a442a818c42701253f765d88bb30a5d3d6637a80009d2f10cc1cf4e3f9b2603e40798d689b5316fc1e747d7886642c23e6c59b07691f1e1af82e08f8b1ae41bf47bb8a8206823dcc45508a636a23dbc7b71d4a078c74b47b783d607f474847af8b820752376c6ed00011eb62e383ce8f5716e41e747a38b8a435a3d0c05921011e663488fdc8f2f410471f45af870e16ba3cac66f1eb11e4e34690ac8f2311ac85547538a6e40c20dcc1a503710e761c2839c87470e141d141c7834e071a385c7530e151bfe3a986fe8e671e8c39947718f461e823a2c7a30ee11c663a287188e571d1439546dd8e8a1b72397c7990e5d1b263cc86c88dc71e64371476f8f721dba3b4c7b90ed11c5e3dc87168e631f3439843078f9a0c1a3b6c7cd0ed91cfe3eb873e8e6b1f5c39a46c78f6e1b1a107c7bb041d1dee3dd877a851b1f1c14646df8f8e1b7a396c7c50e591af63e286bc8ac71ebc2b1478f8f5a158a3bfc7ab0ac514463cb85108efb1e4c288473f8f1e1442399c7950a211cc63c88510890b1dfc242472f8efa1212183c73f060d0a36397828c8e5b1cb414647198e660a32363c7310519083e38c820e80031b1c00046c58d8a000235ec6bd00011b263648000a29f16fc1e4514d89f243c2173c38f05cd0ae61c782b889131a3c24440c182fa03021c0c68d07011b0e1c686c2a2970d6c8154441871a1102849c38d2125046e0bf811a8c7f1a3c31f41d5835e07520e9c1af03a510ae1c8842a837f06b40df41d1835e07421d9c38d07650ee61c683b88bc31a442f046a38d1a1a8a350c68d0d411a7e346869e879f0e3c1e7419d82fa06720d1c17d0345066e0be819a8d4f1a343535149866a1a5a1dac38d07690ec61c683b085bb019c16e510380ce440a833c06b20cd41461c69050a04314ec8105147803a15cc0ea42458282007211fc23f061a09128a2c4052101450e02f83d084c3144418382610f2945062e19080a22716fc84050c988120e3c26a82e6a023166c889474186be4042130c7a30e81075e02e81af21921704130826303ad1c4e02e910885ab1d1438941d783ae0b54193513f8b7a139481a50738b7a199216ec1af05ba41ca3b1c6c10ec544f60d782d90b8a074a884c1af221143ae2e190ea8f071f343c143bf870e0efa89dc06b20d10e861c283a0a2730cfc19341d980ce06bc16e81d88d3b166434e5059835e41621dfc4c1077d1f0683a82e48f1714443c587c10f25416616b9058a26f01941e851098b8a442289ac5c50cc944ce29b84b4a26316e41e6c38f00be0f32897c2290b1210dc88b512d802a03aa880c5950956440239ec7d70e7a0c1a895c5b70baa15a43335129893e)) (q (ReplayFast.packedGroup 6 0x16b42bb91208f3310dc832472b8f5e01bc371c30f06420904296851b0896042c7018435126116b63d785b5001605fc0c090870b2e432c2d68b2b182a10dc8d990648b5b0c74294910925f5007e5ef800900160c842968523062e146c18e85290f324b741348abf03e207fc0fd86e3003e2ee464685ad184d1b8e18e852915f22c3c58185ad8b2e16ec88492fc803f146c2968bdf0a4614a43cc8321062e4b741348abf03e207fc0fd91bb089a09b400f800900160c3c12080fb0b5a2e3c63682290a4614a449886e3175e3054619859720b2442483491b909c11b8e114817d1312162489787b30f6a1b8c3ae872b25ee0e8a2d6c5ad187a1624897843707b618be3d9875d073d16b62d683870452175c2dd92f5175630542cb8589225e10dc2c087b110aa18bc35f52f58b760c74294910322124bd42cb92fd8b024bee153863ea5eb148c1dd852909ce2ebc5b38bbd086e132450551bb8012002c18e8529008a2ed45d585bb0b2a44242c0863f23762ec4569c4531c052afe190831725ba09a428d85230a5a14a43cc8bdf0012002c18e8b9725ea4bec1ca8abf03e607bc56f8acb0b76165488485810c7e46ec569845315ad4bee97a8ab504520c3c190824117be0c5c96e826d172e007c296851b030205f42268acf0b1244bc21b87b30f6a2624371875d0e560e8c07192f78186091c07680a7050e021c1a4832d032a1c0c37c8731092a062297acbdf172e4bd403d86270e1e2e1c2298b82a5eb06040be8321062e4b74071826c957f4bd40228039157d4bd65678037175d4b7696e8b7125ea4b7497081f103e607542dd8adea5eb2bd428d852d17be00e4226830f0642090496e8b97162600e497a92f7175d4bd601c81f303b64bd421b8c3d25e62f2a97cc0eb16894b7696e8b96a5e716ec0ea52dd8a3614b40c0817f210e11345ef8037061e0c8412092dd04524bcc97bc43725eb18544f052f3959e07945e581d50b764bc60ff8c3ca5bb06040be80eb15e2115c5845147835e451a589d2ef25ba2c4a977c22504522eda976d2ed049a09245f152ed8a5a148c28d85291646092c5a252eb830205f40754bdf861e0c84120852d0a362f7c6028aff25d6112c5d3822b25ca10d45fd52eb861e0c8412092e982fe06049744c4195f6076c0f38af9233a2c3a5efcbdf061e0c84120817f03023104113822925d22be2620cbdf061e0c84120852d0a3631042268c6d25c94ba60df81ad0ad60072973c34906d94b960bf818110ae216400e4c6d98da10d42188b0498db2c2421b8c3698830c3c1908241188205fc0c0908718da4b8e96f841125c34b840ed81f115854b865d281e5157d4b7e96f81f303ce2e9296fcbb503b62f6a636c18102fe0e3400e856d0a5a146c9704bdf861e0c841208c4102fe06045ef8c6d003a06b496f52e188960ed2636c30f064209046208bdf18da4b7e0ed8bb698db15ac0df4c418a5a05fc28d8181035e00741c6856b089a4b7c5898c41037e2eda620c38d1882089442c843318d94b7e28d852d071a113496f851b0a5a0e34226822710b24b84582843116114b861c692e0a5bf15ac1c692df04522164970c437086a30da96fc1bf15f14b761138af88f2714e419f87928bf302940c545ef8bde17e42c052db8dd21a622efc6910bbe14ba96cc1b1035e099a96bc48709f612ca96ac21704d917de1c68391088917b62fb85ed0b014b4e323864b0b014b468f690950a91400e10680cb20054b3e1b0854302b2067a966c41d082e16e41e852cb86c205240cd52c98a86052c0ce52c78a86052c0cf500384ee0d5430a9002a58b0d840ab819aa58717f422652c1a55e4afe82b8548a57b11cc95dd2af2573415c2a552b7819211cc0ca906f0a994ad6292851f09c14ace0ca92b1a0de1522957c3310136062a2b7c5650ade182431352ad812a030c08650f78bba10aa761d0f7055d09be66d8ec303da3a62135c26f062a09aa955c5fd08894aa623f873ea54f053c0bc52a58caa49d2951c78925433ff48fe529f8caa11fc21091f70d59096630a8258a53b3f9c356529b8a7e4a662808554a52f17140e95295806a02026f2c33b0d6e379282dc33b20b54a4e19d86b706f94a0e1ab865f25054a463678684a51f0cdc17d837aa51b018c0e8528b86ae1aba944c59d037d370e32f8dc28e4f09643938464a4530474914528786b63fb2942c7bf22914a0e09c86b11fe6065a83dc0c320f51c963848724a503070c129527f866e379293ed02d23fd1de62988778a4f71ad41bf527989e6151a93bc2fb06fd10ee210843aa4eb11fc27684cea4e7072486d52718bf617c62f88580a4df01e4088526d8c824522935c65524d30d2c356518186b24602933c7d323f949968f7879a8fab11fc2768655094a1f5435652639fe249861ab9234a4bf0d5c817c655205e47f291cc341247149762998554a4af02bc92b525b872a12c292cc7af05c9495e054801ca4ab0a3c15952538a3e112a928c447249f166c1db5019a0321a5a926d1ef0f91492e1b587471fe247aa924c36b248f403434c5245823a04cc0b952438a02156a91cc535247149062cf83b4a47f018c136523d8916046a91dc1df1d9d1f0e0e480db04cd1a2e345836b0daa1f0a91cc6b3242948de359855aa46b1954356523381a6065a918c7cf0d2d48be19a85e30d3148b619c91f2a457) (ReplayFast.packedGroup 6 0x14a438785608e5305fc0c0838d0072007236dcb7904c20c840c1830f014e08ec010852d0a46146c294844725be1b6c20585618ac22f3a36dd2df0a5a148c28d85290e1e2e942b0c1db1fb909860538b7915f6076c57c4183970e16bc0c18317064216bc133852d0ac20c3c053823b170e00845bc801f0a361b6c394844704c210cc3b0872d044a280c03d85ac8ec31d849724729862e0c8413386db02fe060401c8abf003a15ec394861b25d91d86112872d88aa2c82394d2e310e11b6e0bf818107aa098401c801d0db618749768849044a1ee236fc965014a24ba36dc30f063a0f4c1ef83dd249e31f425484ab056d15862b085af8642029c00f8b79062e4bac2d782688ac30c84053801f0a5a146c1c68447170e2de418b82670306158436bd2ed0b5f187496f456190ea10cc130c455165d060e22a8af0814f2e1c0c0817f210e14b428d8447035a008401b801d014e2de457a818102fe06b401b801d210e2dfc28d852908660f5446c8b7503ce078c5c78b7d08260a942598b8b16a2126c47540a7871e2e0a042c1ad006e0072025c61f18f500861908317030205f451e8021189e0984638804b04d203ac22f8b368097008456b8a3d189e16bc5bc8bdf17ce029c026817f030207c40fd8e03183a421c8819109186e2dac63b83db0ec100862b0802116f22f9c51e80a7003e02140258433160e060c12340858ac22de45f38a3d014e007c296817f0a46146c2948181210e1874042845303e22ee2123c247160d16be0bf8181182a421c5824021804215865bc8a3d17ce2b0c053426196f2007c5f38a3d0c3a029a010cb79147a14b40bf85230a3614a40c0802107c20fb46199087010b07c47ee402196f22f9c51e80a700420214583424788a62c520c1c4550f322bc2042c01f08a63232025cc330c3a0e72010cb7903e22de45f38a3d014e007c29685230a3614a40108fdd08a60982010c04b16f22f7c5f38a3d014e060c0c0817f210e30cc01081e503f62f3c60c85bb03aa443c88182a5048e0aec5b4808516b10a1e6228287165d060e0258b7917be2f9c51e80a7003e07ec0c142878f5e2f2a0c1c2870306114c22a861d0a5a0c8429183170a3614a40c0817d04d24be20c1c18102fe421c01085bb03aa443c8818247057618741ce8453030602145b6439d88a63112143c04d004207945e382870dbe2c3459587af08a6309a025c02116f2007c5f38a3d014e0874112804b0db21b5c3ab90b9073a158430e818102fe421c97480410b5e114c60c8c3316b20a9c8b48c608b5f31140c18c2722d20a9c64d45618a5a148c28d85291fba2eac02692e1220644245b385af17790e760fd8b7880972de45f38a3d014e0e74026804b00922f3c5b491030abf07ec60c439d96f200845ef807284c318745dc41839772309c1528b62814f14b40bf851b03022c3c56f8c6918ae00845ef83e1070e01340538183044a2ed40d69087088e106461e88d511b2025c00e804116be0984143c6d900e509863ab86c1023e0e720c1cb0f15be31a462b80a707c214b40bf851b030207c45da81ad210e111c20c8a0311b206ec00e40a782fe06042198c3d210e021e0f88bb4810b012408980730db21b5c36d87570dbe1bc4394839f073a029c09d82870abe158424a8087010a060c1a4872d04c128f65f38b8f003e164451e85230a52421456590592372442427092cd0f552b2e5bc801f1586188c0fd8c2e95872ad400f4ab9a2c2138255ac62315d928f65a98ac315ae2ad4636801f0b222de4296832102fe0c5c28d85290302078c9708acb210e0a948dc8447159e2ae42598adb0866126c30e826915ca092c51e4b53803e31b42c88b790a5a05fc28d852903022f7c0f281fb25c22bec5e98bc7210e0a948dc8447179612cc5a98bd70866126c088896e991b187458a4ba597a62f2c5d28433044a280a636cbe716f22b7c0f28bda960b00840138b04982b00940108af897cf2de40ff8abc97bf040407d8b0896bb176c8654b5b83c22e9a581c2d90ccd1d863b085ae95e706ec11d4abf82fe060488a48558c46304200fc01f16f11c361e9870d073d16b607f84331261007e5c98bdf061e0c84120852d0a3614a400f85ad10aa08a455f8af3007200d422684b3160601ec5ad8c3718da03fc4984b5b845210dc5048931182a03fc5ad4b038a52146c01c8035096614b4226885504522f9c21b8a09182a2d74581911316b1305624d8b8a97cf00e45bf4b0d810603c40534b038a5a146c1ca83d7089a280a579c5ad15792afe187832104822f7c00f85ad157a215401c8b7f0a3614b401c844d045210dc3d9c0370f6601ec209893125be03c407f87af166d1ece3d9803725be1ebc03c90af12611ece01b80350f6616d487c48558a5a146c55a8039006e00d42268b1315f207cc58785b50f6631b442a841321f121565798b050a3614a458684b3093628223d9c30f063a0ada2d6c5ad15e91e660c0817d01d609940f28afa8e5703ec1ed87988b5b16b4395843503fe31a2395c52d0a36112c07d822900de0c3c1908241022224c22d6c1f10b5a007c395822917be0c3c19082410a5a05fc28d85290302421c020844d03f61ecc15384b903ca2f2c5a98be7086e127c50447b383ca2f1a2d6c1fb0b591cae3108bbe8b5b007c2da80fb04522f7c004800b062e1ebc0ea872b0b2e))) (q (q (ReplayFast.packedGroup 6 0x150435c855890eb1524439d0950d5921c6210851090ab05241b082de8f7309a41368089242d1ece19791fe8f4318041204799813a29e2262c60707010c0604e818a85a7131439842d185a60c0416847298b3a08dc0df470d882244c2376c05d0b8a475a10ec17f0302087236dc003210117c603080ea8b232dfc5c583d71705157e805893e848f180405c421d835a00f400e40a78b0a0e7a043cb930097029c0258247010e021400f806b014e012c0438085003e091c031821d03fe2cfc62b845518d10876053804b048e021c042801f00c62fdc593845517f5021e0438c0103f22e9a043c1ff010d012e0258abc814f18740258abd043a029c60481fb184d029e0258799010a2af410e801f014e01ac2af806308be16422afc55f17ed164659581fb164d08762f885910f32021400f804b157a18748b086db0dda087417a866907861ca22f8c5f100961e640428abd003e019c03480610c3a1bb4386845f17ee07945e7470d964e079459145f18c46012c55e85f10b761c32053c7a1014e2f0a3d0c1e503d22fc22f8c799010a007c001919d0026012c55e8317063a17c417187a10c461c323d0c321062e018c0e9861d04d917c60d68591063a14a4153863f0be1021601e80848f33012c55a87990c462efa3ccc1f110a91b6e1908317227a48fc8844561a5c22f0c5d381df158d09860a88174810b167411c81be809702145ba805d00962de400f86db0ac102160258b7d03c62de2025c16f0f72021488490b306420c5c0be85910b76443c0ea82f90c3a1754025807f1e6209b2042c16302de148c2948261010a16442058ab9215502163dc8261071e02143cc42618f7209848248107003d09863dc82610f6601fc03e81810f42007a3d9c59102c6148c294816f09be0c8418b831d0f651ee60b1816f00ee016402e805f04c2148c29484df06420c5c18e85910f6718748b0827105d21ecc5ba87b91666318c62e8c5304a20b2c2618a228f732e5c22f8b3b16961304165861514451ece58c8b6908be2db236dc2390db51e868688601016d1e6696f8c0116b62f0a084c0c302111d86190830f030202e405e803d04791cb60198080810b05fc0c080848e570a9425a41838a1614041e4404b8e56043400f8003043a0c3c190824100421cac296851b08960c5c5c3804b00ba017c133818318821cb45a18435045224c2396c45518b62f3c21a82491281060e0c18b268097007c010817d00962bfc5938c050e5a10d44a080d3123d1cb65938321062e099c035818388aa2fda025cabd003e000c18783210482060c025919d16251cae10e8321061e007c120805900c6007c001872b18822bfa395cabd003e000c395872d25de46740c1472d980a08ac396472b957a007c001872b1786077c396cba7233a091a395cabd0096060a2d7d153073d0a1e03180ea843b0a1c10e85ae8e531ca40f28bd308a62f3a394cbfb08a62fda386cc1103ca2fb2376cc0903ca2f8a371d0a70daf3fe41b645af86420c5c00f806304d201640be811101cd16b603591b4873b44242704287843a178c1758321062e05f400f802104da0a1c02e810b0b5a0e7449e891704fe0cb41a489290bfe4b6c4a4439d8a5a148c28d852902fa09e448d80d30c2a2d12143c21d050e2af41ce85ad964e2fec22b8c08873b07945918be308ae2f4a143c321043a0c5c1368021003e148c28d831d0a5205f402d805f00ea05bc03b855509be0a1c2c8862322c20ba41ce8c1125da24fc4a2846f077a313a1cec925128e25544bd8eab1b850a1e02e826196f22e3c0f38b74848f091c5e181ff17b5091e0f281ed1801087630f8ba08307007c00181e503e207fc5da8bdb161e32248c7806300d64bc459f872b18ad012e55e8021003e000c0f8804b233a2be45db80630dc5029e0fd8bc680f71bb4091404ba33a4b82010c01f16f22bd407880fb163a016455e401f804201ec025801e80430874053807b0c1600840d787290382060c6198455050d060e0c0817f014e06bc0c1801d16f201ec3d78af501fe14b428d80210e52111c219810d1009060e10e8b790306029c010807b0f5e00dc0f98b2108aa2ec210ecb790306029c01081af02fe06041c7801d006e07cc5b84183803e029c296851b004206bc394844700f618743d78b7915ea0c840bf830f030230f4219802d03060e3c00e803704762ed4112858f0e1a1ecc50183e918f9060e59f845518ad01ee5c38021014e06bc0bf818100f600dc00e838f0b5d01ee5bc8021014e09840c1852d0a3606bc3948447003e0c84187823b043a091c2e3872d073a16b403d9080848f14b428d8447048d0e7661e81f3175d091e123839d086616b403d8a0307aa0fac62b439d873a30ca10ec17f03020074972856b0af21824315846b0d6621820c1c21d0db6060c36b46db806e4ba20c1c5230a521b6c0c185c70e5a08945da81fd1756416488483d121021024270472d95f207cc58746db8776091c112845317711b5e58482251c0509861908317014e16ec01081d504da09842d7cb871706114c5cb456196e207bc5be426188161e82053c5af014d060e29685230a3614a458382251fb9029e0538b79003e1b5c5bc8261062e0c841338183061e029c11d80210ac215d44248225014a2ec44399145216915865bc8183014e008439486db07a64b7c29685230a36) (ReplayFast.packedGroup 6 0x1a3c5fd4e2b8cae3186064920a98b73fcc9454bcb86ce03125d3c363201d2c562fd8b14960b10d434c48f5a52e419c0e8806709c51ea6196836e8e97454c53b4613865e1a5a307c6bb1c8517363368ba286d3263c5d589e68517084419f85ff0d4e080e153823c818b0a14062413d8ca2482a062c0c5027a0bac17b834b06d21d2437c87471fe2080a09ec0c5210a04f4145832d06960dbc8b4874885170cb41a5836f0e8e1d247f886f904060d2c145452d8ca22b0a145c33f051e0dbc3a486f9231e0abc1af87471fee17f429d86a70c96191c34681bf15be002c01e8b050a5a0c9c5ed820b0396481442a8bca840747ac6d6413d818a0cb41a5836f0e9245a4062832d210a04f4147834b06de1d2437c833f0bfa14ec353864b231e0abc0df8adf007a112209ec34b05e646e43a486f91b5a370c0e18ec70cae4a5c78140c5850a46cc1759085067e17fc91483710e921be40628211047a0a9415386a70a72473c7158dc91c3a127c1968ba6818b0bdc175833f0696485c1b887470e921d343a58ff71fe21cd437c87170d9e0cb462e8c5b15fe195c0e18c611756489c35582d1018a0a240d581170516183c309813d0de6080c15b86410d0a17343d4830111e9080e17581b5040603bc0c55229a10a17fc8d99021054e0bac1b887490df20cb411f80950315485e179811d06e21d2437c8fe298c331843a35205813645163a387490e7a1be438e8c718512463c638822ca10b4514196834b210a286c8f8c2830df9460e17b8260a10b1aec8a28ba1065a460c52691e1210a29da8f0c34b05de475e32b91c3a53a0db28c1c32d069609f41b787471fee3fc45d5923513b22acc0a586ad0ca2195c53b828f05ee460a8ddc601047d46e61b8836f05de0cac4f94191818e06428dacc410601441e8838300a3670bcc70d5195813635628b4c6f922d1463e08e8188a2ef19345af4369865a0da28b4c32d06024abc50643818bfa0e028b2c32d0601454e0e18a4ca28b0a1434991438d7638ba630c34b0cae318289ec03f096544860b3819ea22b47b44f95113a11e138a875c6bb0c5943460a783c309c542d656191e1032542ce1de8e1ea15f06d415a4c01836630027aec34b1eb941ee945907b0329426e3698afaa10b2e8c3a050698d32419681d8afaa0c73ff437c8afb0d32412604a85e3235140ce2899252a0173ff437c833d157e2bec34c831b240906467fb872103221cf27eec60b0c4d3d763e487d3156b2ad45a54245828e09125e7c32f179e0dba7adc05901013aae3a4836e8e0f0cf419382af03763f52082c1050e0d3a5e957898e9b874abc4f34dada55e27ca64dc141247932360738d9698c31cd439081c305da3182644c17b02ea016c040424f860a093c1664c7d82fe0a448074c7b866a31a40c44c1d8a0605e2070c0e118391d160dd812b0569027e8518745013d31de6d6928d1d8d31c60da82ae98db031c1a9819498d340ec8a44c638e3e1bea630d227060a094a62ec30114d1316e1808a3e98af06ec8694b7d834202245be4c53957e1c0a627c6d52111311632782b2980b2c546024c41a0360dba5b3c53716cd30f61d28448986f0ad456f84b697972f2c4c7409f8bd2027a619c2ef1c8530be17789ac984f0c6c186832117b5307606f801c9833049400e4c15852618fa608c2b10566302602081be90c3217c4308580980b084419e904504da46a411e81af0112018c3b081bb232a403c2b98c01852200725fdc33d201e40a4149858097ef14dc1d28b270961064612982c703212fc619992af20761a625f6c3a5025e14248354be7825e2d7a5f1c269178609b25efc03f08392f6e8149177064d2f5e13e828313cd2f4e01e919c979f1d247fe87b297970d2459d4bc780c644225e1c063221d2efe80d8370977b28c413d8d971462295c9468bb9838609ec7064bb7a15e356471080f31b2d2ed607e8d5897630a4c1934baf871a0e3c20a4bab818e06525d3c30115512e962b485650cd52c8659082b697270c9c81482150b012d6e19e8b5a971f032c064899e971706f411f4b7d833e068403080e496eb00fc1dc4b71997a2dac7064b6d883a450c20a4b6b80ba07425b4c30504a92d9e1d2844496c706ec11f4b5f874a142425b4b5b847a2d6614c832696a70a64121409f813e10ee236843a963b17a458e4b51842a10925a5c6d506d92d168a4811d0c8212da5a1c34903292cfe37c8300967703240ca4b3785de0db2599c361064d2cbe10a85e0965704e40c94b278a4a1112591c2111fd52c8618d8242963b027c1184b19851e460a58ac33d037a2c4e108823c961f185c30c858096130cbc96d4b0788d610ea582c53b258500ae0158e968e5f0e2c39744858716121238cc1ab0e311b1e0d586c6851b06ac146420f8352083a2fcc3310bf12bfe1a891f095f70cd40c54af98062470a57ac02f22d12bc61c790ea95db0d743dd4ae59eba19bc33b86751eb52b7e022918e95b710448b247ad80d61eb2567c3571fee3fc45674ad786ba4b1a567cac30326194409984e095970db480d85f8958f1f243e98ff71fe21b540ca928b049a4222561c3570d592afe19a86f91ffa06249149148957b0cfc097864d05652ae622284490a4a025425c811d03092ad67fb8ff103260b143564a3da136064a03dc083005201ea4b2c351206524be35a906291ab)) (q (ReplayFast.packedGroup 6 0xda4198809b04ee08349578c6304610da638d81910dfa0cfc35a86a10bc60e040de835508761c0c9758368887706f4506809d0eda10ea38dc1910dfa0cfc35a86a10bc60e040de89e7147e026c95786fb0ede10ea37ecc530dfa06f45eb8347065a076611681d90e8d1bf60de86fc845b0d2c1b7418586621bdc38d81851afe08b26fdc28906aa1cf26e1c3551bf535fe08e90ae98a706440de8c53152a28c44ff8333255e026c13b820d0df61bfc38f87d3045a06d415a812f23fa2a32629c3371afe46e40c8835518a609dc1068dc305120834198873d0dee4aba6e1c09b1b5b0cc415882b3036a4bd48c74c53837a314c14791149aff0cdc0c881bd149a370c37b86ff1fe21f4c8fe8a45025e0acc14791ed144933fe0de80c513fd1bf64f3832d17ae0d2c37e4259a01a0dba0c8c19104b12f2e806914884b306f406289ff255e1bdc39089ff146209dc10683550196096257cc43115f10af629b844482b3150c0ac81a283b33fc46fd4191866e46e40c88bcb19fe0cdc0de86b507020de41ac80ed017a0d5410682770662026c6ad81d9255e1bdc39082531d2226b415e873c83b30d5406389ad1d2e195c37b873d057a0afc6b78d7f03b2354a67fcbcb255e1bdc7fb899f06ae33fa267c65908fe13b409c84ce979706f419b86b513ce263c1a9837906b244525d5c5c50ccd064619b91b903212e3e95787258da61f7a0c8c3370c8249cc1aa8b8f03220a3c1ac8c5304ee083463489d917962eac0e0872498d331a49574c53837a286c6298368832349cc32081bd06aa36b45c7911525f248ec199820d04ee06443e4926ca5f34b8c4ec52f598c608b288ac3690e121f7c88a52738c8206f493952e986ba3fb2767c1f71d9d4b7e37f92e8a4e729346348dc2a4a74b7c171523b98d23a5a392c72504a5481e2938519096536b66d689ad0dee3a961aa8e919fee2eaa681d253197e383c0f68e3899ff2e3c0ca4707a0360db2101c65908fe28f20dec1bd0bfe080c062870705ee2ef41088a57037a340c1b18e2b13712ef651880cb1779334e6698ea5247633fa669ccd303da07e4748500f8ba2189a646c46d240d301665f81011c692ee602c805d04cd1c1e9398707040606f434680c51196231c5dc8203018a231c46581bd0e0e1a3493980ed191a40842ff8c0523521d848074c8d840632340de52738e0e0d7c1898203037a0cf40628a57191a40841598a87023a02740c391eba3de1bda646ca570c8e0bc432b8e1b1c82199c2db85c51c72079c7074bb9851e47ac5b8c14d24e51c1e1018b71018a1c1a14fc31b053e08f25b8c20321e6386c5b8836101da031451889b9018e32325b8c0c521e628c452b8b71177143ce142827b1461340e346833d16b608f428d82a70d4d33866818ed503be3aa2669ccd303c23382101c203125e06f2101d0f3037a0c541ba85ff067a080c35052ef867a48160dd9204a5d70d741bd4605867a192c30286a0a1e749ec0de4bcb86ae0a3c17092ed0ca204cc87946c5813a061a0decbcb037a1b141ad836313720d7c970ce2b14ad419e7fb8b3aa0c70cd41804c7783c6339262ec6151b4530c632a920a8e970cd40c446c597964bac17d81bd06b21b141ae8b6b18ed1b160de835d06b20d0c18a874b067a1b1451289ad17561c0c37c833515f6418c62e46c5837a0d74618420f841e1b12831c0950f4130c661882f11c3603e471a4c31a5c6419a0dec1bd05ee418a0ded2ef17964be446388cb25c2418c14781c9039647ac97a866d037a30c45e05063a5de2f2c970874b20c6295a97ccbcb25de4b8497c8c5b13714be65e592ef1196231c970904502fa403a97bc65514e54bd68f5868f0d221602831c33506a2195c83187d90d59316e1ab8c5aa5e30cd483152ef85f6452c97052ed851e0b7a975ca3104f6450a970cbcb25c228c413d8e2f25c21aea834c33520d1426e04a909aa5d31f4c34d52e185f64b82123c24704754b963e48ff115fd38a67068d9704a238a2380c7010d2936ce6d78acd03fa2b82618c33d186136be5648bf30402300a63bc1c103a64a5c94685bb18ee28941788657171e36ca63bc27b171e31da656c64f056131de6568c77040236ba971c65724154b865e58706a3431aec73d4b7982023672383c707067a0ddc51888cb04f62dec70d8b7916e20a3c19391a105c617140ea8063258a365c06389b8a343386c5b8806703aa16ec71281f71bfe06ec8d04b718382074c5b885bb04023892383c33d06ee28c419e8377119609ec5dc8b7b1c362de47068a5703d20a3c16f8cbd00b6050c3834c31837a164c1584bc1986232540fb8bc0a5bf171403181d4a5bb16dc3335267866a062437f9266a0cf419c4cf52db825e13f40ba52c38fbe2b0a94ed29d03ea07a46fe529d9976077465c5253a4a607ac0f48cc8a4a7384c1008cbaa47f0d5491a50678386419a914cedf19e607d474e5217957e1f62805c33520151d2e5e58a9505f61d2a902c033047547ae076874118fa06040438021003a178c05a87608e971d2c5e591cd15291c1e19e83270e0e04ac7ea474ba3d627645e58a9522961d2a62dc21104ce4114061860b18b606523a5ca77149a1d2c063827b05e231da8f5cbcb152a0cf48dcc35d06ed45a602e9178a2a709b413385c1210b0174887500f962a185c30c900f161d419e1788e0ea01f) (q (ReplayFast.packedGroup 6 0x1d1414f82aea7a70e4c2be85730cce139a9e8c32d03154e6e0d8823ca6cf4d9c142939aa79f3bfc67e81f51d4508b6197822ca79b167430453cba39211229e4c13309c5468e24791a2a51b4a348bc91c0a78f3f8407e8370a78b054497653c3844e08946c353c189223112361d05107621b0c2cf82b4a77f11d4968894ea77b164c2cb82b0a77704cc26f53b98b2a0eda9dbd2d113454ed67fc8c62a7670d2c12c4b21808a2c829d8c4ef09e6273a14fc33d053d2b2e1988acaa70f0cfc96986a6976b4e1c5da53af9d463b340ef8cfc99d714ec2224cd9a75e33ac0ed8cd8a75f07c40f28e94a75b0cb497353ab922a17e448f53a9850609f442453a789ee29f29d2c4f715454e8e058801c82530a4409453a18b3a47728d1c29123454e7e49d8b2b12894e760c280b881eb4c4407a80f919894e6e48a827f26cd12263248488a7332b7c25982ad09612e4e19e8b92a72f192425a4c19807630629cac6f90bf14dbe7c78fb307ce34b29b2c0fd16114d662cd83b096eb166c5ba4ca785220ada07ec2f326c903de9ac936e81df03f407b8d5f01de331207bc0f301ee329a9c9c05f272300dc040538fa0de064a07ecd9d1a9e03f465553119b2e4c4471052b1a562064a7fdc3491ff54e3601b8f5a96b30a845ac538b93d24b044a5538982e60a940bc4b21867a00fc0218b20a70f4e1c6af80fb19894e1e07f8101194d4e1618d830d056d2ed67108bb519794e0e27784f315154e06148812502354dfe0a5850309bd4df6030806325d94dee0ee8dfea6ab13dc49f5351a6aa4d429bcc05f021d10062e784009c2b09341248e14a6ef1dc42a5496789e613dc4b35351a6a22774140893ca6ab0a149aa45718ae215943274cad835a06cc65653758ba60ee29b9c4f313a5096619782590c254dc69b9828526e14dce48b827912354dc613d8994995b15fc2b68caca6df265413989848dd31ecc19786e8a6db4db44c0827d12294db613a8283122d35ee6bd822b1d454dae1a493698a9641bc0ca5367930a0a0448d536585e2268a9b1c2ef13054d861a3908918c626429afc4f709e629ea9aec34d244d4d6e27989c6a6b309e413f8980a6af0d249594c4597ae31129aac27904fe24a29a9c32b065e24e29a8c27b04e624b283dcff11fee08441af907aa68304e40cb501b8bf2406c631475186961d4491a425584e6083412a4fc5866a1be47fe8afb0d3202549a04d7f8cfa3f12002c0051afd4d3e002800301c54cbe065932e96d3070c1788b69244d4d360e88b6b00ce05c29a5c5390961403680687ca84af400412b425b86720d6c12d531986be4c629a4c2511da94d1e19786988c77170c31d532f8c2a4cba272c57109c913161a084c4a667121c9995107a20e2cea8ecc017002247629a2c341064d4d0e00a800f01c94d062f1823ea0470d2c811533f9ab638d407f8e1aa67b4b1c334533b9b4e03e473853399fee3fc483d469b8bc6190434d533784fa38ba99ac27d236b0cb48da533389fa12d2998d03b20c54cbe210846d08c94cb601980b8a6570a54171532986ba4c9e19c837ca6374c6c3a353258bfa1a7a991cff124694c862dc858082b30d840ac511d8292447286cc3510cbe436457f5253a59605249298854a63f0724133531d852a0c9a98dcff726014c667fb8ff118220c6c83d425b842240e43ec870320f5095e12d830304ad4c5e2f18448a62b16ec5e15313868a0db281cc3350df23ff481c507b86ae41ea595c34f16554be63228c68a5bf434c11d5079866a4b7c57d4b8f802e002405c41bd8a3e111a0c2c03d00760aba062c18525f24c345c7835f051e0cfc34681bd018a0bdc4ff92af0dee30444dc817d259641e442a5303817a359a970ca57150e47b439285f8971f4c0c0c292e106c64b1c0628a9114ae19641a88b8ea5ef195c97b531181ee32f2987c3690e8d4b8698180c525c226e25c7c1bd13fe2e3c356530d86b624ba37ec33f0dfa1a9a985c019001602da984c35703254c1e19f864d0a721a9a980c35703294be698092f8a60b0eb4098906aa6030bec980444d8a6e113429284b8a6034c0497cc1bd25f146e68dc8037055d4c0e17d9300a5f34be48a15301830a3d9619b8f6499e707ac67952ff8b2e164c15a52fd95be11228ebc34b23ad4bee7f391eca5f30a1414089fea5eb182c061826aa5d713ec24392d9874a41aa939c3bd1e2548ee0d881af04d147969458ff586ae3fd28ecc0e325b146e61578bd7037d463e24384fb0a6e0e9425851159fe24454305928aa22b0d3c7fb8ff1032a0b24061873d041609b285acbab04d5055e0ab8153003942be6fd806704cd3a5e1a78b3a85930d4456182c903252ec63478bb09d2300ec01e82b49bf709b41338bbd8b82443a0c2c18505ee2ef26d6ccc91976078465c4d7f800603925decd7f018a2ef26bfc2fb030918d631a90430c9d33fe8f284ca98c70cac1b748f391e623dc00e4c5397ae47641574c1186ae3fdc7f890b497af0abc2d082b28e331c642b1472786aa032c30a846d08421c9a599c28f16651c6e5eb8c5314611bf6158859d182108c619991fe83230d5c59d41858462064437e871b037a314c19f818519fd10ee29d843a98a709f413b89fe8e3708c40628a30887717f435341858662026c10681851bf636b21b4cff1158508c637e833f03221ad435085e30e36) (ReplayFast.packedGroup 6 0xc7c8e4812f18762aec5fe83dd17fe05bc62a4abb8ac601741ca83d30b4650bc61d8b1b2392016402d928d15752c6e5ea83dd17b205bca1b4abb87a60c641918267063e2c6c59c83dd07be2cf45c8816f22c213f42da82df15754a3661d942f072a115422f8c730b6a2e440f5928c9877011c2b1942f00b2314459a8c3b18b216d422b8c5ea87b1a4434781ad1722165c2c085b508be2e6261dc563008e01745e881eb183605bc61d543786220c7c5ec8bcd02d63152946c311063e30ec0b7816b182e315687d82b29877011c1e985190a4e50dca2191c90e570a9c3954abb95762c940f18b2c95772aec5e48beb17ca1324162824d14452aee22f81e31851158e0238abb071a15cc1e98311063e30aca1c856321f2316461f83d518d52aee188831f1576516461d4abb87a600dc0408abb002a011c188831f035a30ac0b5816f18aa495c6294c55806e0f4c023852b0646020455d8c2b02de059418c809301ae4a3462a8b8107aa2e1262acbfd183e078c5ea4abb806e0c7c29381ad003a2aec61dc3d3006e020402383230622516c615cc2b187631541ea8c6698770fa41eb8c50985730d461c83dd18752aee0b2816b0235011e0238c2b1576515ca2e944102de4324a1e545d87a630ac55d939306460c44a2dcadf24264142a2cd0fb0ac530ae0239321185630fca29d321035a168c655944f97ba07946014c2b808e0fe41fd944f285e514c33b866f18560a9c63a54538a420e3c0d685190d2214ac19285a30c7631e2a27c68f18763124a298c4a989319dc3378c17054e312264ecc9f0cde327255dc1ad008e2b442d18521071e1464348852b064a18ec575932115c22b641e991c907ea2b7425485858cde2ba2023d457008e0fac2c245a9958a079c5644585835a32ac5fe81e717a9158e0b5806b82de0aca023d45707de0fcc1e985a10b3a15942c28385057246b4023806900d6017c55d8ac515ba2b8c5748ab70b52513c57385d704a20b54a2a8aea85ab069c31882cb0ac60b540e3545797224c860d68597264132ae348868f071e32aa132c5c10d22115430d8265156d44d63479134a8ab1a3ca29c5c309aa1992a28c66f1d09513e3488323063216fc8ed82670c3551361f68c50a6431a44347838f2641512e348852b064a148428c8c4b186a0e3c31d54478cfa31d2a19c5a30d1e1a34a2344d78d0219a426b8c5498571a343379433185612a42b853f5a7ea4722a24c437073d511e254864ea88b195451148978caa225a96ec68f25b95106a208c3b07d6319aa21cc2107c6306a256c4ad0c9d51061f783f5187150fe63c8677183d50f66258677182d50ee616942ca87350e41ef83eb186950e662883d9187150b6a168c20a86f50dc1ec83e3187550de62a83ef186950d62aa866ca86719dc33a8c20a8631594332542f8d221a3c0d6838d0b461602616c6810cea30b2a16c677190d50ae2298c1f0d02319c87d8c748b5f10c42c485af08f535b61138d6ca72301749c854298b3e3ffa666c621199a165c6628453198616e42ea51578a6e455c25c54279b5a07e40f68dfca8230d2ca08542589e61522a11c6010c5150861a490a0a83f0324239936aa83b1d243a786a58df23ff43b886a522914c4e1779312a45315041ae819e863b0c7418b82de89b313649044cdfa45207a40ee8cdea837077476a50cf8b66433a317c437005a18bc897541987d20f747b754179c02383c0ef8cbea82b31047f15377a6ee49a276ec53109613ab6292851709611cb69c7872c9a1b3ab466d8d0d03ba33b2756cead03ea07a474c4ead9d5a077c76e4fff8a6213e47ff4b53867a0c6c5a954138a8e41548a453178f3a1be47fe8afb2436025498b531ba6360dc2a08c32f0a9221d43ce87a51ffa1b54309867306d9486614782f724311efe3df8612a81f0ce48c0540d86761ad41c045f38b720f22212c5f30849502e2778548a8130d5c0cb44d18caa13429efc35510e9447617c911ca2ef04bc8bb5341865a4f7a64dc34f26811ee60938c9a86430c8404385e3061e0902012c0251c051d8e91d87b880a301443b15119870a44629d7c35114391c1e196870699b333649d74ac7868e2b1a84bd0970a91345668a83eb1a75501e15890b1055d50161998696a8070cc40c554018df24f429ffc30905c54f7e19893dea7fb2bfc4d153fb801a000c05f53f9a5a227a28d1c32d06961c1e383818a9daf04948d14d0599f6077c7654c7798ee3b5c0f28d0498ef07ec63b4ec999ee3b240f48efaa7ef167c1dc53f589520aca81dd03b21454fce37c8afb012a0cf4120831b157d3fbe55f8afb06363fba9cfd39f122d4e3e0068003016d4c469c7854a9957171c2c04b758dee1be47fb879d032a03e42a5444388862dd25bcc2dd09b903d698880f516f232aa10dc21b0bc14fc6292851709694fbe19f86a6a6ef4ddc3ef487390e6152a6c3c5e91b0d4fb621b8e1ca7d70d2c85053e9a13a0dc29f3c4371abd4f960ed81f119d14e6e0d6939a98af0cf411e8c5704814f8e284841a99a7334c5ac8c03159207b45e24db3869642626d7cdb31b5d4f8618d828f17c54f7e19a8a00a7bb10dc46c53cf99b24f3a9edd2d1123104a62458128a7b332f471281ed1c1912261498488a77f4efc968894ca7af0fcc7b84b3382fa2cca9eac5ff260d36ce6d981fb03fe308a3a2c33d0376))))) (q (q (q (ReplayFast.packedGroup 6 0x9ca17802d0b8a1a441c6868f0b46432c2298c9c805b009ca1780e9005a300c2da81a388a6302a016c027285e03a412881a30b6a00b20d1c1e50345094657085b50b1103a607480470b11068e2298be481d3172c1928027285e16f45758677159a0a9c2c2404584a2068c0228ae1159203a40d180270bc6168c1c686910d1e432c31340458346009c56f85e306460c44120942f0ef618ec2e0804518b22fe40f38bd0808b18ec0138adf0bc60c8c1888241008a50bc2e081a308aa1d7a31dc5e30346189a022c027008a0e3418f8527035a18ea3bdc02715be10149c980b320a118ee02c810701123cc484382451832046a0d1c02715be178c191831104820944a1793210b6a18ec2088adb01664e340d1845508a62d1a31dcad50b13114c57345638a421464a1a447b97f207945e8439f8e4a370a192c06f06460c9418c8daf03fe334a128c5e3004e50bc12893210b7e189a128c2511732114c5c24251804e50bc2da85c104a10e762db8626804f11ec9908b91035a11ec1ce8cab0b42423c990802700de07fc6068daf05b243121cec02708f64c84128d44f008f07b40ff8bc4805b07945ee4027805a2c6c01383230622011c9908ad523be0e74120839f18be2ce4128439f8c4231921cec0272642188c6324047808e11ea128c4571669011e0d68251073a011c571859d195616a2074c1e71589011e01381ad073e011c1c78b1b0d1e06b42b185890cf619d464c8ca301d2170c9384589871e1a4429583250a4214640d68c81190a1674337863b190d011e0168b1b008e0c6418f840921921dec2c48165211e10cc5b28a5b16ee0b2c5cf4589972a021457b439d84a20e3c0168b1b008e1a44191868f063206b46458c3f15c202142ce8b1119561604601843317ba16fc07f8c8f04d2092c51a807f128109461288b9117020c6418f8589211e0e743bdd0c902ca05bc171439d8b120e740d68cab0b422e6a1cec58900be171c1e8839d0cf62ffc0fe8c20873b148429390590739162601684310bc60e3c58d80470d221a3c0d686270b7e16042d0858917d21dec33d8bd88ef72fa428c8527081205ac5aa84b922b516260f381eb181a2fcc33d816f17fd0946128838f0d221a3c0d68ae115ce16fc2c085a115d209c6337867b15d6515456e42518bc63f720d1cc5f006e182c02383230a420c649c88f5b01022f4459a827100b6094449f81a30192265a23dc02717090e7e621859d1892512a016c02718a24c84635802d004e31449908c6b071e1a4429583250a4214640d685a10c760a9ca1f40e98d221a349e6402d98ea19bc33d8c7928aa319a013cb8916361a4434781ad004e00b42cb85b50b02002c8ce861d00160c8c1888621048211545a787af0f422cc4577402d95a200b4218843301d2322c0428b1081d3009c568802d086603a2132c61f174500b60168027077609946018b1108aa2d043d78bdd03ca078c5708c23020e2cf49c64265804e00b4074c0e908aa1d7c59481ff03fa2adc5968713054e2d343378b4881d30eec3d780e9007a0e7c5e281ff03fa2b141328bc8873f00f41dd81ed03ce07ac5648bf304cb01640838b7c81d32c040f38afc805b009c56880e904ca1154023868f180e300c5948589005a1ebc3aa8bc5217207ac8678bf3097a0a9c83990c684cb03a45688455004e011c07f862d073e07fc3eb81fd03ce1d643bd847b0a8a19b45bb87af0b82099459682f521090e7e3478c8b1682162401687af0eaa2f7485c90cf097a19548398c9281d3009c30f8027073e2fbc609804703ce078c61182a7054a324458f8b6101d2324a3afcb411652079c592439f8f5e11545a7402795a22c6c348868d035a114c0138c97010a16743048b17181610cc22a8b47073e2b9c3af8c8f03fa079c6148be5054e1c4c64e475f8c4632821cfc3bb0d1e148429381ff03f607946478c2917ca440c2dd8bc709ce2dbc9388c9f099223ba013c45315a2011c2c48431182e2b9c0268027073e1d7c36e8c0b020201ca60bc5e308a62c6c31383230622477c22a8b4704822ce601b8b31820e434a568cb39187e2b44621862318992b4661c8ad108a6311a568cb310bc62ce461f85970d220c8c3478311035a16d42c0800b037e090459c8c3f0b2e06b434786910b6a160400581bf0f5e2f3458d832317ea0794568810718ad2cc661c845516612ce65fa81fd03fe079c60b8ad1179a01748848b3896fb020459ec16f08292ce66248c4a9607114c64745a799164574742402d805a512222cc4590e7d03a60748c3e838f1a3c2e28b0281d32bd43aa80e921722ce42d385c50b7a2f746478057219e12f40e3866896731a3c3328667097a0b648678bdc838f0aec30a81c68ac716842b14b1f992a19bc65245638d1e1a3415685628f432fbc0f28c128ac7481c327404787a6158c3d09051008e2aee55d83e107b630e255dcad907aa2b42023c56307a61e84828804715aa513461a47a19576158c02383230622148418c8b1b15be50bc2dd85b50f42484c1348b7d01ce2e1458f8ad908aa2ada58fc3e117112c6e2958519088e021422247a18a5614643d08adf088d1e8619183110f412aee5c880470ac6430456c83e718a1158e0238abb287230ac18c856300b2004c34783110d1a0c7c5c8816f02d6165c1bb82b30c9e141c3368c65287a2c7a55dc3d30622) (ReplayFast.packedGroup 6 0x3fc46e1401b8036169c19289050fca0af43499267120a15ac2be849f0c9e39b2395c4950e7d0c9615e832509332e1c5c48ab71ce10c96192849909630e3c1c687d6893312640058019102202e400d82bd11d6202404e8d5e893315f4349801b0ad6193c3f284990c8a39da00dc32500361414395401b8b4e006c009800b003212c428985190a3614dc47987e511de1f642d385790ae615ac2be91ed113a370c44088f70f921f443d386d3108217e483d886089630c9428484b091ef15e42b9856b0afa428c3a0886089630e341c984b08faf01fc20b45a7857a152c3eb85a7071a4c5a3ebc7e50fae1e74477c6f91ffa2bec21b921a8faf0af42a545a7857a152c3f28325071a1e743eb88eb0a12169a429c09d23cd1f9615e863a8d071914a09463b871a391a15ec3250d0623bc3f282bd10a618ea15ec7e5057a0e3442988f7120a2e047298b7f156f15442a7901691ef0af43f285030a0a19bc3ec890b0ae60e3c2be838d0cca195485284531ed9214e349856b0afa124c327838d0c8a393a3f2c2bd09d21f9433790ba8fcb0af43f2879d11ed1f9615e838d0df23ff457d921b012a178c22491fd156d1a0e19282bd0fca1a0c429863b11ee1e747fe921b071a1be457d80950bc6112455bc50911d523de274854890a70af4282881111d518ee48288f70a6e18ea341c3250fae1e743de88ef057a140c32282bd09d20e3c1c6854910a6242c20c85cb0caa1a0a477c50b057b0e3c1c68417057a01fc4774a3586960db2481c2f30e0d23be2be86930ad61cac3278811071a23bc48188050c8a1f9472749038e5623bc2be86930ad6193c19a838d0c8a47fc3e886d315f603fc78784991e5523be0058019102202e41c6880911d602743f28d5c857b0e341c782bd082e214e03f87a0902314cc31d47a1818a20423bdc4351c990af61c682bd0f3a1be47fe85a70cde2bec8a4921b012a178c224864511d5120e2778902857b15241c6838f082e0af4279807f090519be19a86f91ffa2c1457d42bd857a0e3c1c6841708e611ac03f88048b4f1be47fe8b450e95120e2398808864b0c9447184830f42237433785a70f3a152c15e846b11b112c63bd84b08fcb10cc21890688cdf120c1c68e490fca1e7437c8ffd0cde2bec90d853727b91f96192854911c51e8619288e309060e343d08e4921761f5e37c8ffd0e96127c8a447a1864a13cc471432589061cac46e864509061cac46e86930ad615f41c691490fa21b4c3a5864f064a39da395c38d072614c4395877b89661d7e320811d18f51cae1c683931db9120e395848311ba12f434985730ad615f432786650c8a195474644838a0e120a337c38d07261be47fe874b2292047432084b889071cac274866f11b21f941c783830036004c005801911c615243ce86f91ffa1d2c57d85f9243600a404a842f0132214c2f1873108fe120c09193f323521bac8a3816f02ce32c435e472b89d219bc46c88e10a02238c2a4879d0df23ff43a58afb2292486c2178731092e13f446e466f871a18ec29988e3262e152231dc391071a17dc22385e30b53025483444998932126c63d42bd87220e341c9853709620af422386410bc6025483c45a79ffa1be41c691490e96190408e849d096e23722d1cc771d9116261fb83e51ecd0e8e24f83a28b0b00cc5ef44d78a82155a255c64d243111ee907933c808f011c7398e6507be395a206c40d1bb6130c730440d898212fc6ef43a1864a372c24c8dd0864b127424d8e4e84e311546d242518966490425a41f783ee094481f8e3884a340f40fe86791c5907de7398e2303fa38da074ce6703ee38d2035d05101662b7a023c0471cce0f8c72a404787ea0f7472c40458a621552016c0310741009e022802d18ce009ca17806b183e0a9c63a867b0ce2011a035c6790d02011e63c85b718d50116022802d008e31aa022c045004e0c4418f840d22024fd2023c045005a307ca239433004d01160168027285e0a9c02285c52186009ca1780450b7600b46354045805a009ca178adf17fa2f540228c6b0b6a103482886010c5205bc0f28ccc808b01140168c79054e19bc63a4045804e50bc2db802d17fa2f540f38c6a805b009c188831f005a011402390fb095601aa023c27101d219a4013942f04e216f402385cb0c5647342b140e9804e50bc13885bd0b8603a4023802d0a42149c26f866304a2306c2298c2884a31a0433e84d72856320a0f5c251178a07ac5f94271808e03a46168047285a03a602285190a4e1caa022c027239e168c016840f008a2b7c0748601190103a601385a3239e011c0228adf0d1e1a3432780e884a3079c0fe8bc881d319ec3008c98808f00b4013804708222e42023c02d28ae0114013942f15be41448e48047025e0c44290831f0a4e0acc87d80e90b6e137430085a7184a19e464040e99846300c63f81e317ba171433c8c92808f009c8e49051005a149c15382a502de44ca016c027005a03a40239453004e50bc62c85bb08f5011e074802d008e07fc5fc4047804e03a40d685a31956011a074c0e9054e00b456a8ae9264209c457040e9805a009c2d181ad01d22b549908cab0b522b82074c02d004e03a4a298bf903f6306a074c5cb1b5d00b6013942f005a1714348838d0d1e168c86585bb01d22c0c2298c9f0cee30a2074c027054e00b4a1785bb1722)) (q (ReplayFast.packedGroup 6 0x43a408c8110a6a15ac0ac85330af22c5a3fcc8110a66006400580b90a6a2c7c2b980130afa006419c922d06fa03941ac8bb70cce1fe432b8aea963f05642bc856b162f182431448118ab214fc4088de50ae615f433288971d1d2bae0ac838f1f923f6c2298fb0906720cc0ac838f1caa366c22b8e5c91ff0324618483382b220cc22a84531b4520ce6ce815908be39aa408c1590ae615f42ac853f0a82199459248059c064f9468247eda05a428a0acc159009a17dc24c8159009a17dc28587ed0d66164458847ed82b201343f685f70a1615641c785911022398a3f6c5f70a16164458f44479d263a7c0f28cd485a73b1c0f08f0082b3182c4198db30c16111c419815905a61fb445990990a960bf459f47ed9b6620023b9c019001602e440b88050af215ac3f98609014a361a169c5790ae6186c169835d02b220cc22385790ad64c343b9861f264e18223b9c019001602e400d88fe85a7056441984470c161fb20acc60b1066111c1698db302b215e42b9800b003242641ab8b170c362e2406e810d021e2bac05f42d39066182c1698db302b10b4e35a88331ce1056622388330c1642642a5835706aa1dcc169882b10de03740ac4ae395c622aa46cc00b003202fa419c4470af215cc5a288330c362364610c0dd169d20ce223883311b311ac23788d890672d14223860b175e20cc1ab9096906711ac4194baf89d212c25a2c447114b11cc2358804911b0c4c7f644ad895a0aba3b9c34b06a22232169c60b0f361e747f887730d5e1aa41a588b311861084169846090c33aa476281e71d39111e47188610c160e441c6801b2132152c17e835706a21e7458b88a50df2062c04a84470a261e9a430c391071a238c430844508922d148d38bae983f030c8f24baf968a0254289860b0af215cc60f861b11d703744754b4580362d12430c61d0c02238c5d788610c16218c198838f071a11bc473841509d2152496090970f3a205c1aa86f9110e062c06e809502192ebe30e861f11c6182c1c7838d10c2211c1ab909709d250645d788e6983f2c5c945801b0fb2218c37c9402983710cc2188d6290a321442fc88b291ff0e3460188fe95d70ce45c38aea8b4f169c4734c17868e0dba601ce4727ce39a244bc657112d2bae57581d722952ffe198822903152cfe59f879c97df009c191831104791fb684c854b05fa0d5c3ce87ed167e20ca5f4c32f213d2f96196942097bb2f744614bdf8036221a5eec3bd11552f6613f8c62979342741b64bc7a72a1e725c2c0a51acd2dbe235854a969f01fc08748d38036234a5a2c473102d2c5e00d8846962711ac4594a3d86c205248e04913871e150c0a592cf27a5242e1a09214920b062437c87491469238e29d8b16919704bc04c404d809a2dbc465832d03121be43a482f3146922761d08dce908314e43f3c6b50bfe416a3d0c5ff162519ae35a87928b5f0cdc5a244b985963d22053c33f056502661c683930c9a14e425c404d8f422dbc4658b4f09d204743358b8502e204cc48988e30a061424485890508fe0134177889d029221041a48655147901365a78b6f11961e84335811d170a05c448988e30a06242c284890508fe03b43f3838f07060e347188e33197e00bc02680730db21d5c196811f0d8216bc71c80a710e202648bf45af9c6a0e3c719838d1c6216bc2298e3b0c3a38f2489cb85071e0e341e98b7d05de227414781510a1a2af44894b858ae615ac03f88e30baa173c1798e388cd72d3c0b785730ad60e3c1c68b850ae6004c17b910f113a2d3c0b7857d0a06242c3358659178b385c6678b9b83ca38b25c2c8e30baa2e0e2e78e4b1cb20f6c6644b7f8c8a2d525beccbf1c620f6c7194b6f96c2244a5b2cea71d36079466e4b618d6a49da5aac32f20312d3e47788e309621e825a6c54326fd2d2603f817a968f0e341c9853909652d1614782f505652d068f688a48d430d042ff86a09213006c4844b3d856e05b41584b39826619442714b35a53a505a598c4790a952cb61ac9326965342542a34b1787220e34955487ba46a1abc30a887a8bef2c5c2ad86b90c461acc2fb801b11a623fc1a582f3065a2b2c383836d10c602543a391a91fe2370c4434b258036211c48786551cde3a2422b920a95d314d4346839107262ba258fc53516212ba60be8ae8962f156c3598baf162d2c6e6e1902d0f652c5e4778b118036239a581c40d1bb92c060f981db1ddd2bf629f84de95ef3c64750822b1aed2bbe18a823a95d70d6c85f49138036244a574c5410a5d2b9e1b192c695a308ac5684ae391660e5c45d4ae183c63ba256ec2251b192b4621b8858958b0e341c9934a956f027442c48f79c92395c1ed8cc691e70d3c98848eb86c60682408c5410c7720bc22a845323c917de29985f68b230e3c1c6863b11d620442c88b8307aa1262475c38f170a0f644758b90902320441c8839311de153c2a8852e91df0e3c4758046902318ec1c78e6310220f5c24c8e7a8c7718ec1c7838d1702394c7228b7f07ba2adc724401b871a2184723801b10c223ac47783d91ccd23be430838f1ca923ae1e988818ae615ac2ea486180360f4c2b9856b0baa0e3c1c688611c8a0f7c725486187aa0fac72c4811871e0e3472983d51cc520264048d1107ba344a404c3e907ae34823f2d03b0bf11f5e17b93c4864b06a40d58306857b) (ReplayFast.packedGroup 6 0x43c8c093508fc714642958445063e0c6417481db17aa2fac5f08bcd044e10c432b89ec8f0f009c5698bba8d9b2f440138bb303b62fe231dc02716e62ddc0ed8b7a895b009c34783110d1a0c7c2c984ac8bef11cc2a545a786920cb40c586f916ea3aaa0c2c00b06be0844147874118fa06041908185003a4df498f459186360c34157450da3522b7a1c1c00b01564e8a10ed3ed1ab10266005859d16b9007e005821d003d013655084ed153d006e9ec801b19920794709401b83fe079c65d401385fe0db2005c099009a004c00584e911de13cc2c888dc803304747f1400b8a1a194400d800b013201342c8935706964ac409985490f4a1b543cf87690f3a1be43cd8ff1212e004c32b8019089e22443668fe3110211bc22e845f0cee1cfc24a83fc8033006400d800b013201349ab834b256215243ce86f9009e425c25e8383065a3f8c0c5909f022600a4041824d027e1f8c7ac45918032004c04c804d09fa04bc4778b470b4d1436005834b013221d402644999b863fcc853401b8032004c005834b0132013400d882f11de13f441b942510ea1e6c32884991fe205446e1881f089f0bdc8d8401980260264026801b0016006441784f7282223bc42388cb0a1900660058099009a006493487df0ee2113c2a4809909de0132227c099009a002c009834b11c213dc43a40198caa0264026800b0026238427b9411121e225c1a5854926ae4ac43cd80c302663fc443d835f10a1004e005834b013201342fb8013175e21d42279357018620ca009c0190026006c2c845f78036004c00c88ab0b23038c419457d85e615ce14283708933006c32b8824889f006c32a883a87273f8c440838f823a113a1c6c4c91cad05661418c62813315cc2be85f70a0219943c3801b02b20e3c2c88499105e238432a920b0c76115c7d6401b871a006c02685070bed006e005801b072615243cd8ff101322d04443926910df0d840a482eb0ca2470204cc00b07260e342a4879d0df23f8c08e809890571524400c79b0ad73fc4935439389d223bc1c6801b09de0e4c3268ac487270e3c1c9890f169a169a258c6d509070cb4989445986c2052417b91c0871b0e34026891308b20d840a4804d08b2002c24185730afa199444382eb23811166005834b090615aa1c6c78700362ba42c888e680170e3440084b100160e3c1c9838d10562d344618787009a15cc2be84e90a12199445d865508b22c4c57588e30d7520ae005882b071a2004437879b1fe22b0c25885030caa230a437c38d100221bc455c503096121be1c687870016230ca05804c871b002c45588ef09d20e3402685010a0e230c45d865508fe21bc4158ac30fb6413c5ee84ca90df002c45588ef071a013428088c30caa15cc2be8665100205641c791e910de2f7430a8fac871b002c45588ef0ae60e3c2be838d09fa230c332865517ba11bc7cb438d8a8a002c45588ef0a1a13a41c7838d122620ac46983572566425c4718ae308be3912484c0dd259522ce1478c108f0f142c2fb445988fe151c3cd8ff10f0e1aa422c84ca900322cc400804c9167002c2fb850b0b2222aa400c909001620042b9857d11662adc41589131186199432a8e6e956f2424459854b156e1e6a459c00b08f2238c4594ab79fee064251ac6450fa9242600588d28ee739ac3b98e5491b30d2c5f448518f4a1b543ce86f90f363fc40ac906d0ae615f4332800b11c6214413692690636225c17182eb110122967fb8ff11fc22ce493448938c2a425a446c54311d5221e2a487a50daa22061968a34902f030c40b47b786b21eda431cdb126923cd242cc35b20891fce27992d08017002c19c81590ae646043f9835b04222f8a3f9d2e900161fcc19c918110b2004c00c80eb02b2368c30a8bde90b3004c2b99071018605645ef88179c2a38a23fccb2923d91fce00581590bfe1ad431447b785ea4702366d1ed11250b4e3db82d303de07cc0ed8eda85a70b4c0ee8ece8c5f425493c448389e6120a2bcc0e304d515ae44b8874872305bc0b184e2801715ac1c7800b0afa0e342bc862f072201fc20b8509281a193c0df8337111a2cf21c8c7f9009a0e342bc930b0892178c1c8862f215250343668579281a006c43146cd921213cc96086cc8ee7117c6ce462f82b218bc44086268c5f18bc3fc804d08de178c31788ef09d21fe40268579281a151c3cd879d1fe23ff490d8dc3250e221a366c7f30d9a205a317c579281a2c422bcc5790ae615ac2ea8b168c1308ac1128f1e8af315e458b800b003202fc45284b08af315e435a800b10b215ac0df8e030016006405f8d8b1e46089455b87f28af3002c00c80bf10b20f4c3b98b1723be380c17d85790ad6182446c8159071a3d3c6c08efd1ea23cec2c5862e91b315e42b58609071a23640f78d7915a23c2246cc1ef1e3d1dce42c87730016006405f8bb4914b104c08848598ff201344528859162e104c46c8110962f05642bc856b0c56189c35a860890b31fe4026800b0032216419d88a50d6a02fc0868013003247cc1be835d01d521662bc856b0c120e341c78417082a477c3fc804d02b222945d78b1708d6216458f84531e2a089c75a4b1f9e52089c75f4b1782b20e3c7e984531f3920461aa861501961dda366c3330d9a1a620d1c1a317f11fe635c85f7002600643fc8811245a4ca4075837f02de))) (q (q (ReplayFast.packedGroup 6 0x440d680170bfa03946d08d931a9e08ac30d8c5d1091090e0d881ad068217fc121404b86b6012a5ddcd951b46092c6cb4105813a04125d9c32d28292ebe19684732141212e04d884a975b06bc0d68d691ade07746b94ba9850a0a044274b9985e62b2a575c1af0366194432b8655111622fc0a8835f05d12ba63598ae90a6a03b400880170ab215045754ae981da002400b80b9816e2ba405c410598da031c0824b978a6a43525cac1b3035a0cf41574b37866a2cda5c9d2fb09052d163208b4490af026c04e8856972306c40d98b9717320c9a58fc09b163d21469d9822d0c821d2442882b496e706cc0d68b7291570d2c4554b898a62141c86a4b818a6643525bdc7471fee3fc45ab4b758c8a13b43df4b73855e04bc6564ad989fe156a564cad91ac62b545644b47868a0d1c5a38b1110c92b265648d5496cb2f2c1b642038272080a5aec32d02112d5e98092f5251504261b687070e8e02547fb810903292d1e1a4834510412d1608e8ffe962306bc0d88363162120ce17d8b4485872d1c41982c31bcd20ce16588331d8d2d1e78188331bd12d160d68fed061206cc15782b10ada15fc93d812f0c9d2d060d781ad1d52506c7824b3f8c2a034c9414b3d8c16218c126824b1b552ce627b92d0964b195c4504b1f835e06b46b78ca903be35a258bc1af035a4f3a589c1af035a0b4c3118d0c95c72d945718ed103be3402588c0dd04cd2c3e74a81e71d7521860d781ad10c12be667a81df1d8d2bae0718bb6809706c40d983392736012c1934ae98c0e0d049cd4ae383e2076c67748f781c603ba123c339001206c40d68017048e4e6a3e5cdc31fce1f2a0d1c1a311ed2b46299921c959b509c6d68e1303be38123e3c1af03661f1a564c2271ab103ce07980ed15922b441758acc95a32b8c5744ac995a20a04562cac915892ba60d781ad1aaa355c0ee8d5a95a303b415d8ad095c7002400b80b695a30a045684ad995aa381c1128e2695ab08ac1148dfe95a70c2416f40f381e603b415d8acd05022b445624acd81da06bc15d8ac515a20a14566911d109d2b460d78e0d035a37fc0d790b7001200440ef8cbd02c605bc040918d2312376471183d302d2387c70e8053098237242c79118959b03b4142827b109e21241ad91d8958b06bc0d68e011c1e076c70d40f3835e06cc175885501da00440d68095002e2b140768011035e005c0ee8e1101e6038c6ca4ac9835e06b49bd8e0c958b380c0718e3e958319348d24abb8b7244da55bc65712a91a0e2798682953f11ac48f496b818a25aa501c26d24760382006c00d000602e2489c35d2525080e27682028daf1b5c0c948d3801a000c469490f851e0bdc1594905813a1c1a477c34704ea406a473c3630f7510961a4832d0fb21f7c3f086f90e121b540c5930101e20dba10cc2190849238e1b180dd033523867fc90a691bb09d43e548d38a82091406c819c9197164c83048c3832222ee83785f6915748d4354cfe71101114622884530e621f643544897865e491c1b74891865a47c204cc21120da099c8138099047521ee196890490a3047437c874a908f04cc41dcff71fc120de37c8ffd20251a8e19f86a2846f0d2c43a4235846a08dc1934833858a0b0476942c39bd20b0c6f1403b80fa01dc00e400b811200ec005482f95be4e84224444d856a2b7c226482585062efc957402d8b1e126c01645dd80ca0f2a15fc117057e0a34379813e80f71d2c03d8afa885714cc2ac4119828605341c1408d8bba0234215400b8016046240fc00b1725202600593868fc7002c60047a3801630620abc00b02ad0916005824481c3002c070478780162fea3b1c00b17b51d760058c268d9b002c3b146bf801649c2332c00b161d04b6005812c8bdb002c2f645ef801617ba31dc00b25a518c600592568b13002c7ea45838016432a2c0c00b0b010076005801c83d70fb457c41a390120fc42c440bb83d6068c2e580bb1b5d07ae05d81eb004e0c4418f816b055d158e01c83b28a4f45e417181d083d707ac0d180bb0ac61a3c29085270f4650ea2b1d07503d514ae8168ac283d702ec0f581a283a7478c26f41a38176068c0e3802717e62ea40fa8ac8838f009c0e38acd03de2b020e3c02703e207ec5d641a3974602ec5c881a302ca071a0d1cba301760c6418883770ac60c643468ba301760c441bb86bb0346165401c8507076d068e5d1913103a616dc2dd81a283a72e8c05d831906220ddc898868d0d1e1aec18f81d305c6140433241d3a5ba42140d1c3230c42188c0138311047a1b343c387e30345071e18c831106ee158a0d2c5bb210902ee5bd80bb172207cc0138b728177002c5d180270d220c8c295868f0622146431d81af0b76071c2c0862321f2160c2ca8621047a11140e9875d034a2e045ca802716e6089c50181f1086210dc56c80bb161506960d2881f157641d461a41a58016146429584450d1e1a440d785810b06071c4128c6f18ea31e43188c73004e380c0d283850bae16ac35f87b1225e2c2c0f880bb15b120961ea83ed103e41d456a481f82d2009c18f8311056d1d760138bfd1752302c6038bf5181a303c0d280310bae10c41c285ab0c621e3c3ae8af907460fb45ab81691591074e5d1863b0c4241d40e981a383462ff20e9c63b0b762e8c1918621063209b40e992f300ba009c1888623047a) (ReplayFast.packedGroup 6 0x3cbc78d802d0b661d5485c83bf02c637aa3acc1ad15911d5e32a88be8487090c00481ad002e38bc705804b044a089c6b38e870bfa02fa397c65900a91c3628380448dc30d2c3fe835706aa209c588886a84df150487141f984de07e477981df1a8507e60fc81e119d91b6615e87468d9b0454397467b919e17a445745db91c242222bdcc1b1ab915ae6018c1b0ef5138666f8edf1d5e077c68744479096382a21fc84f014a22ba204c65700a9101e32a805485431ecc2b587c884e347ec930425f890e13e427041ff835e06b4223857b15f1010656f8041096d07ee8478b7883e718ac2ed862c83d713fc87741d783761f8a080c113009e1af202ac02b1d0209c4728805507d639ba02ac02b1d0238b40ff81e703e607f46678e171c1239041538e8d00aa00ac7408b9d173e0a840eb8e89164a3984204867a80ab38b402a8ccf0056212202ac02b1d022ddc02a802b1d0209c471681fd167a390473c82a702c605a420684b70742138c54e40558e1a00ac5ac8e80805700ac6678e6f23162cdc730402b969639bc015810100aa07ea080ce6f199e040471640558056333c8818ddf009209c472883ed15d2374c01785bb00e61b643ab8af51d1a43e41538e0903d600b47428e790c3a101c5a8402b84e239445748dd3005e2e7421f8e0900aa097c7168da51aca39bc1388e510866089458686e103de1d64720802b02de0fa473c425f80ba1ebc7448e6f08a62e4202ac2711ca22e7421f8e090b1e017497985bb210a0d7c15d8ae91ba600cc5b487af04be041c366918d22be39841e98413028639e46ef805516f52da66d2805d1cde2da45c78b91a24a39825c7cddf009e09c47288b9d087e38242c785bb210a0aec5748dd307760f545bd8e7902de2e3a5bdc40d22312da65ce843f1c12440c5bd4ae997222ba45c882a516d238225c8cb8f03f7333c0fd8e40971f2e7421f8e0916f739040f78e2c96ef38240f98e2c83f707ec7164b6983e238b25acc1e71c5919ee33d8e7895d305a4667427184e238b2386d0751c2d09c61388e8115d21c3459ec1fd16791c361388e811cf22d64704870d054e2da2386c70d1d012da633d8e8c95d32ba46674b5984e207cc7404ae984e221260ff8e808e1b2ba473c42719c5a09c4730870d199e47145ac42719cde09c4424805900c62f125a5cb9b1c2d2cf60b78e40909338b459e8e091696333c5ce884916b3079470b4b4b8e1a398459290411d112cf659e8b4b1c2d2d4673084531d112d2e716911b03e2333a59ec1db1c592c7601c8b1c966f114c74486211d1d2c962298e6e963b017c202808095d31a047204ac185f219a255cc17f0c620c82488c7c725cd160e1af821104ce41b4347869117de17ec2c140e981d2380a04cc35f0422099c0e4868d06820264318817f263902661a0868d06be0844190908d013123ee196909e91430cb439b46098c1235e211ac0270469220e27e8ac084070d3c101487f82fa2e9a1d1c02f074521660138bc08ddb009c3764849804e471a421c027232d12ae19f84aa86470c54191443f804e467a046c43f011917d62fa8b50904314dc55c4819869a2da23a2c12b0e89204e18993e08fe30ccc58e424f869a093a3aec02716b10c8e191875c8fd30d6449747c7a6321d1a39bcbc90a91181e1a086072421099635c932884870d04121424b816646ea025c7f10096099419c939b0bfe092a355cb3d1b8a092477b424b836206b419c823b012a4e6c2f1824b20d2220a125c3392736178c0d881ad0476025483481b1035a0ce411d8095048e1aac0c5818705fa0bfc08e8b9505d60bd43e387370e721db43ed824a8f8f228459292268d571bdc37d8ff10ede092e0d881ad067208ec05988fb012a4e6c2f18b0712221ae4125887f06860d6459286aa84cb1fc40d881ad1fd6012c3f882650f8e0c240d881ad047602542f185ff20d209e444147c78bc6021c0d881b3035a1e8413c888320d2025419e823a8f431a349a24329813a41a2134c2eb169509962f187f104ca02542ff82688497178c0439029035e2ddc5d1824b0c3e2e42134d069119d09963f881b1035a08ec19e87f080971fc4134804b0f4206c40d68feb0ffa06c40d685e30c0222bc1328b8f0475099600888cf06524cc434c404b8fe206bc42c804b04ca2fba3d0cb11104e1e8446781af035a3f143ec870316ad1e860d680b884d31fc40d781b1035a0a143e380b910260cbc1a588190fd20d8c134860b0d5e1f8436a87a106d91f1e19681ad1622206405c884306963f143ec874924d22cdc1b6865110420bac3e34819835e06b45748b7b06120bac0f181ef27360b4c3118e9c8fe320cc4278ba904f21fc44248833109e2c441968819035e0bcc5bdcb7b25cd2ba60d781b104d2099c3058c1e849b4c04126928a90ff06bc70c824b1c5d219628590d490c3205c5dd485f835e2184425c84b1daa0784799484b83b607cc77a47a183de078c6fe457b835e06b422381db03e2338a121c5ff273503ce19693ea80232ba44198011035a02e412180ed0012005c05b80f308e6357a079c0f3109649942fb424381da002400b80b7118e217c141919481730d043d0401181da002400b80b910662ba412180f3002215ec065886b10ca4ea41a28bae8af7032c43f4011848603b400880170af6215c0728d4e8af7090c076857b0aea)) (q (ReplayFast.packedGroup 6 0xe2c1c488570c1221dc42fd1f71b85215e1c58387071221aa266c5750f121332253c63110be2114425881b0fd60e141c58857106a19148fe86090f9e13a43c284a700fe047417d817a90bf212c35b867a909718c4414884b04de2342425c81b0ffe18c4414854121ca22e41c2838b0a1601fc32291fd0f9e1e14253811d094205cc276884a90bb1be4831481d870a0e2c32284a0903718c440d881d10ba2114914813310be18c4422854107160e1c1c4853324ba07ac274886b921a1e2c268485f9036207442e8631108a0d74076886b11f9217642e86e109d2182242ec85d0a824394914813306ba03b442f88e910d7027435c93272605217e87283870a6649740f584e9120213442ba878890bb18c41c5838910ae20d48fe873f0f91215e28286e090a71ae4993484fa46a20e240ec81b11a20e141c583890e7e1dac42788b108da2072427c63110521504299855521ca13a430488b8903b027421c481b903618c41378828903718c44899239281a206c4188245261a2072425c14b118120ce1c2838910a64592413c387071241dc0ca480987160e1c32a84d28c6318c428592368ffb0e2c1c3865f09a51afe1c583890d7d1f563ec92348f5f0cbc97347a39fee1c243a387df25ce1d6633c92688d171f248fe46318c621a2c1c583890e7e1cc43e487d90eaf45243388ac28eab0cbc1c583890e7e1d1c3e492e70e1719fc309468b8c621a2c1ab853f121a142c93087df0e122cec40a807f0e16030c087470b86ae156c93087df0e121f8436a8197026605e435c82eb11022342345c68b121a439427689068d7f45440c9468b8a1615542ad85150a661ae447e88d106920cb4883881500fe2b3c37b87470312220408e82eb02f518c6318868b121a14fc872868b0a161afc37088d08d7f1a2c48383490a160e141c583870712395c72485110efa1014385878503264914251468b8c62142c34586650d7e0d24197838b0712144438586d50dfe064c59d92e70e9604cc40382eb023a1c9e03f81768d7f18c4345850b07160e2428887330daa1f4430993470c82178c5fb914d11da428c097885d067a120c48788948d17142c34586bf0dc31ae42ad46bfa29a2302345c67b0c121ae445c467b8a16156a332c3850716191485e87b28c770cbc309867325cd15b61c5838707121cc42b6463187160e1c32a84cb209e1f6c9304609870a0e2c1c4864523ea1df22b6c7890ad917be5808b0e846708cc3ae45ed84ce4d422c0cf631a9207a477a457f84220c2c14a823d204e00f400b424d9fee3fc412640a7851e029a2bdc34d038609ec129457587120e2c398420f8352087c107456d8caa132a2b5c53718f6452408e87d1213645622b0c0650f5510fe9e18608870715ac2bd430f83ba07bc76541578a82055c0cf430386960cbca08836d0cf219fc8fd926884430c0c11182211882062a123c35508e6185484c4245841a09dc39342438fb21f7c37c870903164ab49804099842e024a004c009013108d60048ab880170024005421d8012234a01dc009007504660048118830b00240c241ff80120e0a0d9c009101106c600487a282af00240ab41af80120912070c00901c106b600486be83330024332412d801204b205bc0090bd9012e00485ee805b002431d402b801218c200ec0090b01005e004801c802308d40df40098012012c0158ac48013004400480ed035e06b401582d3005a15d42b6857f03660abc158811d025e190432785d50d6a1acc03f88b7118e1b843ea84f3117e140c58b4011801206bc0d6802b05a600b42ba856d036215fc184830f062220cc19e833f109e188c2ea807f03fe2c4c178867b1116212489c87af15c5002601580090022091c3fe401180560024008833d16e5002600480171066213c05b87fd0502026c5d6402b805a15d42b68009036206b400b88330486188c2ea8feb005602dc0cc84110892087442787fd087e22bc1408d751afa10c46bc421d805a090c2ba8623035a06c47f58009002e00ac05b856d0baa066420884490096389c6ac8759043a215c4984199835a06c401682430c463fac01588330332002400b80b7109e1ff41408b1e8333012c3aa402b835e06b42ba856d0486175403f8561036200b43118feb05ee20cc17580090afe005c0878111012a02fc42488270d1a0cfc21d90290cce0aa4345817303320d943aa802b00962baa345c02d04860bac41982f70aea15b42ea807f022202543118017035a06c47f58009017e212441385cb09d246f42818ceb083e1a2c45b8757117e1a2423f86cf0ef91a2e2ba856d048617542748017035a06c401686231fd6002403f8111017e0bac41982f7012a2124413833f0876190407686e10b96012c196868a909304bc284877a904f15b40d7857f035a193c57187af168e1c1a3d7c8cf0c8a22da3bdcb670a4a4b623aac1af035a077e6ff8e0d03be32f2121c1ad035e42da016c2430059012e13f804a882714ec992402d906606bc0d6802d08261d540f181ef1d391d560d781ad1d5e076c76f441385d600b42ba856d0096217c13f828104e6172c2ea88cf0ffa21ac1998b11104e2bac56187d90fb63ff436791ff21461a1445b88af0c822f9a016cb41005a06bc0d6816919c10efe2379272805b375c0d781ad19c22d0442f8ed51d5215d42b685d522160f4c209840b1e22) (q (ReplayFast.packedGroup 6 0x45f442284f7066a155c57d9149160a20b408e864116be20c2266c21d07160e24398879d0a961c0c3ec863a894f0e4c10e838b07121cc43ce854b22fa1c0c3ec84cd15ae18ec2b6439387261afc10e838b07121cc43ce854b0e061f6431d8828872708741c5838922fa13a440386ff0e621d2425381490c62238c1c988088c6308741c583890e621e7435f85f70ffd129e10e838b07121cc43ce8749094e17dc3ff84830fed129e10e838b07121cc43ce854b102211bc25388671842223a253c21d07160e24398879d0a9611bc4088631094e21b444688c0894f0874318835107160e248be84e9100e1bfc3988749065a0db47f182eb023a2d24253817490132044436480787160e2428847fd8bfa4c1a10ec21d0ffa232435fc2f311021afc3a346a98d5249a22abc38b0712155a3fecfed043a0e2c1c4835d06b220fc44d86570e664b0a3dcc0c308cd1e2619681390dad1e061a487068efb123460a4775868e4cd2304c6710d2d15d6277890c8adb13cc41a44cd89de1332275c07f022113362798900894713f48d044638da21f746e14461a14609d480643ff8f720e1c0d7819a870f036406a8016870b0d8c070819a85ff036496242d183860b4210ec809043a0e141c583870d7e1e041ff82ff09d6133440384a3094204cc32f811d0c8248a42d7882285ff15d43c4880905fe20b491481330ffa483c44743ff870e15d438183ff10120bfc2308b2b24fe223a230c387043a13ac2b6438787fe1df44048609070e0e242ba877508c61184061860b0c2a21e41ad907d23e51df63be83ff90121adc10e860905fe20cc1ff88de8efb182417f855b09d21df42b688de8efb156c274856d10120874304838b071211a4476877d281a1e1440e890c87ff0ffc486480787160e1c435421d90120bfc10e880707160e242b6873109e21f644064807843a48a40998806843b18244808609043a230441cc5070dc120ce40482ff07160e242b688070e6213c409987d924522036930882c9013182410e82ff11522304278856c900f0e2c1c4878b10111eee29f85350ab11afe1c586be8c13140430446bf87121cfa332c53f21c518ee945845726011826370821d0a7e1d544688555043a0bfc454853107fe22e22abd1730e950ffe27a8608848714d435b8556843b1afc33288330696201c196821d0a660e2c1c490d50ab60ffc41c86b3121a1cfc12187470f9218ec35644cd87160e1c26647af8a664a62332c53f0a02497410ec833043a0bfc1a5880711da14fc280875511fa199447487af0f7620c2332c4f50cc90ffe41c83ff101920ce17f821d11ae15d43ec883324ba150429f882d11be0d2491a483389d20bfc280885711bd209e7fe86f90e962d148a448158d661e4a12fc53f04bd1ebe10e88e9102a0d2440388ed0a7e121c567874705e61eba40ac21d0a0e23a23b3c03f0e210ffe2388766871f0f241e5856500060ed210ec3ff071e0872403c4f110950e3e1c4838b0d7e1ccc3ef834b071e4534427476786921d9a3ddd2c9029643f4243847789be170c15c43ff8a82087435f8044843b1afc17f83ff0a8211dc10e87550f7508761ff821d1066201c8f4887710230e2c1c4885e8eab14d4445421d88ee204435983ff0d7e435423b83ff0a821afc17f85150cca205442b821d0eaa2432408c6bf085a0bfc408481590662052408c385070e3e147d183b30762000c8d6447787fe11dc2a082ff09ea09bc47287a70f664934447447787fe150435f82ff11b611dc40390d50a2a13c4480821d0eab43b40a5914109bd11de17f88db071211dc408887709e20d8c963890087ff0ffc41388350d7e48dc3aa8906904f0bfc41384f51059209e35f838e87ff22141ff88348ecf032441343ff85fe236c1c2838b070e0e2419688330e7e1cc440386f70ece1f2438193d10bf24c0404a885b018648e4483810b00de2c141ff48858cca1afc442488b8d66155a442d237071e2112435c57523a520ce23b88328f77239433288da8d7f1afc3dd481b85761cba3f5c66900a91eee27485010f7615043d3866900aa215c32b88948f77215c41c46bf87160e2439f85750e8e1e043ec8ac309d20e141c586bf094219cc44043fd8ece0ff235fc4e90a0e140442b89008c630e2c1c491f715fd129e0a588de871f0cb41a4838b07121ccc39f86bf0e9e1bdc09992e7071e062217fc81b0c621fac2a088eb094e0e1c1c4834b10d622146e186150fb61f743f087390da21b5423380c30f76435c1b081331146195c17782cf05a20bfc124836a90d71fac2a090e511d621ac96785750fb2370c8f6886690d7129c1a5838b07121f5443c8b1b120118c640d8631108a129c1a5863107160e2439887330fb21f4491a87b31072453441a481b84de129c1a585350c6207ac91b883909d2212a3f5c50b103618c43f5923710891fae285881b0c621fac2858b97094e142c40d886b170223f2435d1650df21d24241920f1145215e1a5884a8fd71fac5cb88148e5f19a4397484b87160e1c2d4c65519fe48d22b5c3a50ad619045fb8ead0bc616a4854481b894e0d2c197838b07121cfc39887470f921f641b686970ce649a23eac7310fa9129e42584a71226206c42b88150a824394403860909da2b5c40648579096215c27486e090af129c2a0884b21ca23ac91481331226215c35c8ad890af) (ReplayFast.packedGroup 6 0x27f48f68211043a2952436c363241e11ec52a865708da3c82116c373093a21dc11687471fee3fc444a886d2602370c4ce4895a41e19a402a8dc310d5223e8da82590c8a2a9a446c397087121de5178373081212644db4409a41e102452a437390f20dcc24e822d108b1d3c3b885f6874f0e9c224437386e64a1c8a1483188e60ce4418854a8d931b243c7456d8bee41bc74b437386e621dc422856d10f3031424e456d85f612742b6887913ca0ccc2d78a4318d22fc496086410bc613a427b8bf7147121e6239887890df14242b5456d8c0221bc4ce8339110a15b43ec91ed1445221637c8fee908b12744428a49111a0be4422488d86ba400c8158a16910b1274442888f05f22b04446488f893a22141ae849d06ee386c18592530cd20154445867318d1223602a888b18d219c4960488b8cae27c2442c339230219a402a824710d521e62a592bb0f363a944c64877952228bc437c247093921b606480cb1339219e1008cf286e7219c1b9486b8cae5112433c49d018a127443380bd10663562433c339230219a402a885b10bf195c533485d866616ba42dcb3110ba1e72419c09d0136282a1b9ca85093a2a4423c8a2f013a032c1b947a993ae0d2c41987a890af1504872485183222632427c68f21191fc608d8016843b0d7c99c420f843a083a080c21d020101ee10e807a85ab087416a4001843a000235ec21d0d791e3e10e878e8eff08743bf46c9843a1b22360c21d0d810e0e1c18c0284ef09dc10687f0816b0d8c0be8601067a084458a91a917622fbc05a819918fa280a1b9c37315f512861ca84a09097182c8114845881229ca231c463265d20fe2048a74906b0d7c52a4833a0ce1d1a07fc8bb18d903c607880ff26d520c681c879c85eb0bd42b6482da6321e6a414c6571355208e13d828113c9208614792528a5b3fc4296481d86c6239c0cf814101c115fe0d6857e902349348ff480d88d6202e21090a701a6185480245ab8e92120a24ec5ab124612744bd880b1226257c29a85410d6620344a28363241e135c8908c3312a52036405849d12f648e449a85ab1246244c35f895e901725f4405895f093a25ec2d58923241e1ffc4a9480b893a25ec40585ab04ca248a405c97d126a16ac491849d12f61f944b8853311a91dee30a90228d7f0d2c1958dc304ea3fa22d7d1ff0aaf4154a12449d8aae127435a895f0b5e1524a12897709ee25a45b7917712e116be1a5832d0b56248c3cd87a51fe21b548f6926906da21bc4a945578b5e24d44be855712e22dbc3cd8ff11b8620322abc55712f918e6978879c8b5f25f43f289710aaf12742a286bb0aae1e6c3ce8ff10df23ff48f6874b2292254c08e86410b5d127624e86bf12fa13141a085ab124605f42ff86a10ef6251410883630172409c3d085a1007a434c31c819904d91dee35f897d093a13144b8846b06aa1afc4be854b0f363fc4356865712a61fa44af832d04f2428235fc49d0d7e257c3bd854b101620363ce92f112891dee35f895f0ef625c433787490605202e19a827927d51ede23586151b651dee35f895f0aae427418146bf893a16ac9948922893b1afc4af8935069612744b88acb0bf21bdc37c8ff10f3a49a433c8548893b24d424e897d07030cfc1c046bf926a1afc24e940d12f91afe3db8934893b1f944b8880b12be1afc237896904fe0d2c9d98bb3112e236424e811d0bc613a43bd89768d7f0cc49f5854b0f3a1be47fe86be9017155c3cd8ff123da49fc4a94809a14e3fdc385c7470f361f241b6870b0a91201e1a48275276a429a399c641226516ae2d5849912890b261ab8ff71fe20b2439e456d866e0a3c55f856c8b571ccc2d547ff865e47823fbc21106be1d0462d8bb117de072c0d64733a50e257c399827f12691ede4b880bd17091cce399897d067e4a1c4af83570bfe409c04a89028e674a1c4af87b70e6624d23dbd28704fe257a399c32d06ae0cf481c87d90e061d24356930906da194409982eb05da46c44a947278dee1f2435fcbff243518c635c8e2e881319a420445ab8d7e25ec2d5897d067e18c449a83570e321acc1c087268b5718c449a880b0b56257c38cc3370c671ae48f945ab843a0cc41ab8c63112e09643a385e70bca08847fb8ff10e7a4c2435686af022e0b2431985ab0e311afe318893506620d5c35f87330d6a257c80d90e712e213cc27b85fd12ee21244b44733867e0e04986872792e2406c4af46bf9c5e18c449a897d0fca25c419883570e4e1ccc4af835b0aae1e6c98c86be8e6724d43f289710662318c44b825910a21d24a0e85e30c822b7c37c882112ed1c9e318893512fa1f944b8854506621aec2ab835b05ea1e6c35fd11512a518c61ab833d250e257c196836f0e8e1d247fb8ff126021abc318897b247240e44be463188ae2f922bac315182115b638187d915864c2432881330f6d155ea12854912ee13a427b856b12d1133604a8706894f1bdc3cd87c915f62c142a5439389621e921c5c59f07610e262848726843b129c1c9853911060e4c253821d07160e24398879d0a9645f4a0584f708d623b48bb88de8727129c1c9821d07160e24398879d0a9645f427487330fa2201c37f84cd0ada2b5c2ba83350aae2bec8a48699160a047404a86410bc64fc4845940b11d915b6253821d07160e24398879d0a961ccc3e888070dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98215bd2d111a9039681086470a764f54967814b034e08dc32884e3256a030407241a792ce2324060865105de1aa2039c12f25d5015e3c885db115101463c884bd0f8239ec16586510abe121c0978dd523060d2c94b8e19034e226c1e982b71cc62d342d990cf00ae039c3b28da70dba0bcc7218707005201440398de102c6334244dd35526ee070c23a455f859619443e08e7b0f22231c96788ce85971f0473d879100aa0b2c243812f0f2643b42af889b116e138c0b9840525ad226e099815111360d2c46f455f81ce369c2af846f1ce1237e4698a9f065e19e436b42cb8f8239ec3c888c702960b2a3e0c54510f21f043288791119e4b3c17b88c705e638da467c2370d520bb446447c18a8a21e43e0489b8a96237c3d28927122e4dc462747c18f8215142e687910d76226c2d688c7919e22a244dc14b118d1f062a287c110f34f5435d47c18f22259c43b879112ce39949df815105ee1f0427143c786c2226a060c14b116e4ad430090d10896242c06040e5a042192c30088e9078e030400280e5076e02b482640c19dae0cf40608879062a4052474c601003a420400188e8921702b407245ad85e6221a165c8b709c6242c2d6892f05ca0b2c46988b9282124be17582f706960b2c46988b9065e1cda165cfbb1bea3bb47e482cb119111d64a68475129d248e2e185b70835231e2ff833d116e4ad427193ef078200b410a8b330bc20d2c3059097117322e446349198cea3a0a489c4f7132d15de2398e70856f170c19e8667224e15dc14982b7096e186c0dd91b70c55243676b862e8f230cb4239828527d506ce29d81b28e571be43ce94248d8b027421086c50e561e42483c27d182d1d7e8c7875f25d5240e27b8548920311bc48e48fd865a23b6179873691d713f473d4895918626d22a1d2cf048e225223bc14b0a8611dc87648e9876e3f7a473c4f712b1239601c87cc91bf152c479879b1076252a46dc6731f9121e643c80ad002d176e279895d128625e413c85da91b3429c49e48d78836105c2ca83b891ab252c49d891901a64d5a469c46b12e923462798a2c919f13cc24c8942917322e4464c4f312a122e68f688b90fbd231e279896e918302543c848bf86961e6c55a87a491771d3c45cc77116dd22de28a91ae916313cc4ae48af9242246c3d98926915313cc49048a392ba256c161893c85d30a3c174487990f2005a433c8670b01226e1478663103d129632284a4912b47b450e488f86960d549d748798b1240c231fc48d0c7d21de328823690db054422747e7829e1f9a428c5ff204d1e8614a87a082ab4b4452c40e18a860d8c0d0819f02aa038241ac4f3136920ce178935c90630ce44188823124d20c68c0891923da1f647fe91fd2292248417d8fed0c82487a411c92f0bfe1ad43508315047a0a9c1bf47e7828a005a34fc3c3082d18be281801700764a9a19dc46b24f10b0e235862f1b850a7e032801684af13cc54741d18c2a095c6e14105888a03c4079833b0d422cb40829171054e02e2082c49d088a03c426288230cd203cc3f385390d4217fc19d82fb053e0de418a83430482315c006939d03a200540ad810501fe1a7c07c8dc6820b0b0c0828a668d3f03fc34f8874820b0b0c51181051355208e079844526511a7e9d8854b0f363fdc63684f31485111607886b501e703c40798823106214d491c85fd0d661a7c24e855b0ab2147c8198445271e43ec79880f4906303c413780f2904703cc24e80f1247220cc05e86b31acd03ce0798878843b210c13540f3843a1274142849d08e603ca3d4c4730a991bd62798a108c7342742a4459fa8021e7210ec49d043a2a143d482470bee28bc3cd8ff7032202d44db421d893a03c42fb879b0f3a1be43b6809d0d8a2c1c3c884210bc61cfc98384951515000609f86f5000103c624e821d01e2167c1408a188b3f03c42cf8339230220fa2cfc0f1043a12741428a9288134c3c24140f1843a127407884090b3e1f1417c8ac100aa0a0444545a78cae29522cfc285050227f2204c0f10812167c1ad88528b3f08742d38409843a1274142859f042210244db86390dee1f2457d9049243518e67f8933923da20d2204c40901e1167e24e859f043903c624e821d01e218e494388228ea715ac4e0463981e2087424e863904f64a1c524463981e2127441880f1043a169e24e833923021fac07fc27b10d503c610e849d0ea603fc4288283131a03c450b40ff8ea6087424e80ff050a2a4431c85f681ff12742d38a91145e03fc4db45a784fa29244ce80f181e2169a3a9c21d093a167c3a9828510a32a443d4d2bd13f91d4e1428a910bee1e7437c9063016a2a122cfc28504f628ba10ec21d0b3e1d4c3e282f9107d1d4e2cf821d093a2a4c3d4920f107d167e10e849d156611cc710410588f20412257c79d0bed11ee2cf8ec286e70eb42578c88845b0034798421d86e618c41b9849d045a0874197847b0696224444b836f0bc61d1c3a48ff70df221449e88095235111ee3a98363241e11ec1a58055112202d444547538696223c8da825911221904505812f067a1ffc4878a66843b0dcc116849d043a1d4c4db81910e061be47fe92af15f6486c82489fc8ea715041b1920f0342067c52a80df035e47b43ec8ffd229247f43208a8b0a0e1d4a10ec373045a1274542886d136e418c37b87e51fe2) (ReplayFast.packedGroup 6 0x1632341cff11fee4c245ab8133222519b61af90cc8c93035c06d801683d3009c0f4463f905a1522312d1ed135d129e19a84a68c3b04340878033017d09561a681c304a9186623587f88c2f185423790988c0b41d49e445f58bf62e2a2cec32b065e283a119c47304650f1e02183c685ab0d3c3c440118b3a0042017c02f2251014e02982d482af0d840ab45ef897a206a2c6c34110a104160288104874716341d1402181da00822edc32d16c916c61a486d685ab16c416a45b386924ac20c2c33d0309167e1a085ff0d4d12ce235846f14f10e6e2a2914287330e6c1cc86c888c30d1c230448594b2428c4f4446184ea17a444b4115868e09d463140a3a292028c08a81230c861bbc2424429865e1f2a1bec32b11b90dce1978460852f00ac086424986aa185459486ae846711ac4ad421b8852086a0f4c211052d01460289287046601442d9884106720bec0978ad709fa0dcc124807303d2234c54f837d0afe1f64381928b08ae06520f4c0510b6613f40978373049223d41198ad705f6121c2a581e90f363fdc1be88730ca2167c45b84e3080a12ca2cfc133261220c21b9c2fb06b205443eb828f0b3e05da124c0510b660bec09784fd090e0924899837320d50926119805115ae092448093bf09324d52124c0510b6613f447a823315ae0bec07382488b87195c49d457f9ffa15fa1bec35106f916ce0288339230208cc56b8fed0686231c84b92d10c2a24ea2cfc05d0a4d00d601b80348b232b947e74035806a164497745819e5e3bc40ed8ec0877300e41dc457fa45e22121bec355127509266ce8e211c6a3844124893b0582245c479893a84670144119922d06f90eae29b83ab096515de355886286fb0144119833906fa0d7471780e72675117e22f84e28abf162411d437997de0ce45ad8378852f072414b801f064d155e3f3817684670144943823288eb072c23a4021810e00842f18760852f0a5c0e5857e8a9b2eac273423380a208cc56b80e684670144239823286eb144c87f423386722edc07a8e210a9a38440f18e3506ea08ca2a6d18116d508ce5c381db0466380a2a1c31b0236162227dcf1d15c23d2a262c5b72245127e2b4904288eb198c172445f891a199a1e3c7cd21621a9a171c05b00be48aa165c31b042a0b8c330801c80db0f0c03642b7a0ea478c17241e18bde3a8c76681e11e49098e01c93f683db16044338d0f03da3b7a0f9c2111772481404041e99c6a33140f48e10839b227473b849f1c91069e31581f30c3502b61fd83ef1a25014602880ad039a1e4c0d3896304c61d7c47388ea84c7069c028895b015a07343c98963067a2dbc3cd879d1fe21be47fe8dc315f6486c81b893c839b02b402881a712ba07342628963043b155c8fe41cd80a2069c4ae84f3015a087448d8ba10a921e6c3ce8ff71ffa47f44b185ff0c0a1a8432381cd11b108760d3805112b62574056817d08d61a0c4b185ff0c0a1a8432388a3039b066410e41a7815a15da060c335059502b62a28879018201442a280ad12ba13cc0d380b512361aeca1292d10a761e6c4a5828b2631069e02880ad12ba13cc2a2866d01820cf435d92d110a217fc4a587610e8102b606082110a8a2c540d3860123520adc7f580ad0d7614ec810828b0c8e0ab40cc85f5003a07342e89186839b3b5c3f3801702e207347ad826a834f03041088051067a151433686bb10a217fc006876118ae1d046fd834306c611cc2a5879b0f3a3fdc37c876d112a2cec36289b28183151443c8051018224f44ae835509e6224a060c5450d7617fc336805104c614ec81086470c96117c0608473034d03062818ed702fa03041e391270b86248c5a6803b0a4a02b4225426380a217dc3cd879d0df21db4123826288bf0144239935f034e15343cd8ff100a2150a165c7d90d4a1f7a15ec549057a1e6a131ca2d0d8a28aa0f3c5391105069e07380e11b3903965298a51072e293a070c0c901962652028c33d00a2084407280e10c0246a411e82b7012a02b43f381a71dae13a400b938900b2017c6d38e6308be11546d940e180a203945d18ba10e821e4419e82cb03ce098c27d8e7b01c20034573822d04d647542e285d112320152070c2630f2201440728ba317421d0419e82cb025e079c10e85ff0bc6420c0dd80e108ea0d242af81ad1026192415982eb161225d445d88808abf17443154475924e0d2c9b2426380a203945d0833d0f222e8c3a082cb0a0622e473d41e781ca01447178b1517462e8430b86190f0e098c70c84750c3a079c74144758f2201440728ba30c2e2e8458a86190f0e0d0c0cc8293067a1d048d48095034e22e4097864905660bac38342cb9ce211d41a282ef09061c1c3a4809520722144469421d84220cf48d4823d18ae189400681bb04390ade19e901481cb01443c8833d0a8a173435d93d5017221440dd809501ca14ec056828b034e24344b341a78b3e1522072c33d10a202e40dd85ff27aa2c54108800d0ec2434c3a08dfb06260adc32880e5034d0ade45c8236834f09ac421862681cb185c30c8199005a18fa02bc515164d014602884e90b5901463c880510c02039473d8057090e04bc424918322664d54324861509323a2c6d9903521da240202bc0e51cf60144262879100ae4b3c0d340e580a21e442a286bb27aa039446385490f3a1be415b82f70032)) (q (ReplayFast.packedGroup 6 0x13600993d50bfe0d0412681b305e60cb447482c7015202bc08a81af026e167c97b92690fb61b3c32086850d0e13a402682a982f20aa40b9404d80fe173c02642c7847e09040dd8315042606bc0cf819b0a3a03644678542849b004c410837d0339002600480db0d4208d43d041b3831e0bcc4708a3f065a18720a6c14d028600aa0cec8eb137104de9648ed7070d04560d785150a26067c0ce831301b20e1c0d8811a80270cfc009843b0c8217f4983940d022a27fc509834b026a285c76b81b313e6102409b898e83670454009833f087617f43209307142650344ff834b026a285c17b92cf02a2263c250849913cd06ae1ab820d0c2a034c18382c704b904560098115067e0e6446e8ed7026f4b241c380790162044208ac33f002610ec323864b0c8217f4983940d022a26e45468357026a2a4424c8a310332086431381b30b6e16ec436826b1082295a08ac331002604dc08a81ab23c226b20d5c2f702a2128435f899e822b12f400985fd260e04540d5840914dd06ae1a581ab066210241264115802617f498382f702a2128408a84991489045600982f702a2128415d84bd067e04541cf44a1867e10ec323864b0bfa066423a841f843206ca1cfc34b066221f4126c27f06de0cc43a387491fee1be4980930927a2062402780a1012e000209bc34b067e004c21d86410bfa4c1c126813725ee19a45618e850fb21f8437c86d517fe318a09bc2f7026d09364e8813513a904de00985fd260e04dc557865505e6243209bc34b06620cfc009843b0c8217f408a81350ef6292209ac4ed08fe48d43ea87d9083e1e0c2508cea822b0d2c198820d04ea045412687470e9245140c48ff71fe20c940508097019d004e09a8a0d16c2004c4ff413596c204dc19f813525c20e6614792cb02920bfc17b80d5119e240209bc13500261afc51f890911bd04d6478839f14ae26e432b8a87069e231445d85f90dee1bec37f8ff71fe21dbc595819326021ac45488137026a079c5468421019a0e64438439f91e226e45438331067e12ac546839f1462108417b8357051e1f54548886d02a219444808ac3023a1f6437c88f2873f12ac5468331067e0bdc1ab828f150e194c5488151120204741cf88f2920346e40b84653a53e2a1a146c11706ae4984356813f0ca60a3437948f18026272c4788409120123c600982f705e60d24478832b06da1c1c43d890d0b621d1c05080970ca204cc7fb8ff1019e46c451f47cd80fe01e43e640bfa7f602fc096913c925f035c96a429586162b4a093c295024e48f248cced5252e3cda486d30f1101242e27a8a7e9203295c0098a68823f07fc08f48f39176063246cca31093226e21d6c8d904d5047e224844b075a109c00b4001823e0002301c603036523ae196882111d3267c1a5827903b12386009837d09321024512437d865a0d042ff82f705e60df2410c2f706c22082382c4cf0e0a326a45cc07f1839212e2188efc88ef11dc96446ab8776119a30ec8e111710df61a4818f0e0e22e404a87470aea0902009c6ab06fa1a3442589f3067e0bbc1968013131e05f457388e306c6037450b813321b20a2430e832690970df4355884b090230bc46fcae711bb19a497b805490970d245cc46ab86fa0cb4484834b0d56263c3e3c2f70ef70bcc3e3836c86fb0df44f386ab85e612021bec6ab06fa27cc19682ef0ef50df619f80a5041a09d4196834706fa0bac6e187d90df21c7463883068e77108495446d9825a05ca1bec6d906f91aae1a388ef0956284c24c898f259e4a7c50b42bf9fe21cf45618653057d1a0e10886aa8b5702a401587e700ea05e2296c52d0d0506ae19681a90356226418385aa8027004c177884a8aeb0c6c2ba42d18cb20bc409c84cf0e760b42355c90906c61aaa46cc0d7002d235603a8016919f04940958016910709e444148c780ea05da45dc0a513fd0b5617782d491734b9c1b68347133d228e0d481ab0e79227632a927520a647fa44ac4210c2a225244dc655254649d2446c88d0221225632a91f8898f131c233488da7f60224075488588420d5c3ea44a588fe12923f6c7ed24691ee61de861509a2132c099850f0f72435a441c2f306d521e6210846911190b1e1639408860b0c1412e47f78a6212d2166c02b047d070619e87f680270d2432b82ef241649a406187db0fc209ac39c86d50382004c1664837866a20da433c2eb161109361a586f70df2093475540cfa47e033a431c647016d1f2e3e583c88fab11fc3ea46118cde1c0a240c34b15950e66306861108ae12041cc843890a317e4424c7252469033e98493011586044c06786570001102632b8408908700ac085467580aa407c73b86751cfd123626f84e3091a40d485a484181864b8a418cf731f660fc4697481ba1020ae49bc47cb8bba16fa3d0c21106be1e8224dcdc90936388a2dfc5bf20ea09aa3e0c41d0b72105a03dc11300f51e26099825e8f0f080c5414765868a22823b0c33719cd1bbe10b80168c3b085c30e46dd842e19b228dc31b061a0aca145c68d0e82061428d828a8daf17e449646c985fa0c02362c5470f363fc43ce86f906020bf491a46ab81ba42bc47146a78cd2101a164c65527bd08861a58609065e3d741648221243518263a3872718c50c0e197834b28220c0c38587491fe23ff430492688d4b2f1c5b746a18056) (ReplayFast.packedGroup 6 0xa9c3f388c680db083c1818135041e0a3434d84e909de13dc4688547145204bc76b807314561f9425389dd1fee041403f806d05ee05441c4406d943a23d41a78193032a04cc061806d10851a6e4348135041e0a342a4879d0df23ff419a818b031245248fe8641145a1a6c19e9219143a0d3c958807b25651a6e516921b0bc6047404a833513ba1f941158a2b080228a423792fd1c0501ee027807b03110a361818994841f04d410782fb051a2d848e68a270c3a47b432b87df21ea1dc4099942525b6291a2ecd39f2582279459589da851b2d844d0420f826a083c14685d9146613bc27b84f3149628ec523807314822dbc23587a526ee1b5433c93ac8bb317642a384ef09e6290c2558409144517660f388d109e6079c27b8a3709d2176403f840914420bdc0a88177023a3f8c43d83698dee19e41b445d9a83e250a146c9a109de13cc4ce81e71335083e09a820f051a17641a488fc8bb328bc2d6d2630aeb1e6ca05428d932a1a144ce420f826a12f42d6828d14660d2419688fb114215249ab92b10f361e7402786f91fc64f4408980290106425c10782be851b15d42a487a525a21e7437c879b1fe24d5c1a492b1009e425c146832d11f63f8c9e88743022600a4041820e8aeb079c19f8ed7097a21a4516942506ae4b4495992b10f361e7450e804f0df21db417b85750e8a171c4ee85ff242609047f58a2b239e0254015819d10f228a22e3c3312806025c000c189005200022d6c5ad1329151e2778a2e88bb0bdc0a8866305ca171c271420f8bb2083a200c3a5187a1a6c8ab4237930201448e6861c846711749544135846e08cc20092e91042287409a91ed0ed21f7c517877109de151c163876a826b208450e854513ba0cc432b91ed0fbe1dc43b48a2f0cd213bc09a8a330d7620447eb8a2d0a121b1209ac821143a1da451784ef0ff2223c09a876b88d628aa09ac33f0ffa04d45164769904228748f687df0ee20ebc28186c5920628a2200c233046e4ba449e8401145611e43b4805101e613bc3624769927a1004515847925762772200d2e90ed628cc19a893d257a277408284ef281616bc3ce879f145a3ff43b491490c822f9c2398a2900e20ef4200476b927a05f434687fd145a13cc96092d113ba28748108361051e0bdc22c88550c96191c2e2881e8e8b24f402892c113b9036603a80d9021d1cd6560840687534e0c1d4869e8d9f070c48c4249a33a2cd2119c23704664ba4124469f89de4e9a124c821049215ec3f545a781862d3a2bdc6550b4d04d62fe843b0c8204d2124ced7075e04dc2748503000601e42bd84b3049115ee0ff8110846708dc97482470af60144119457b848e15ec119c0f30caa48fc3ed87df209e1dc427785470466240c4ac845108fa11fc5f6895c88a31144265457b925a0d5430a8dc30fba1c8c96480c326a2437a127c7350e4209ec1788819049e15ea343c9e909e64b02242c48514a111367fe86f9066a2bec3a58699012a04742f1844c8ca711e495d44a185de1282164c4ef05910e6605986012796092a11bc237073220841a5861d02960ebc09b84e900f204ac0b882eb11411876334886b00a90e6611b88210732187433480550cae19543db8a668c3b18743294399858e194c343833f073219a402a86550d7e222a343c3030d3e13bc2798687025e2ac234fc303110e4f7c96882eb0ca2195451e8a748d0f13a427793a5107e0bdc5a44653826e4b1c0a583af02560c4c184890109d20bac44343a783fe0e9a317c4e9075d187619e8137258e02bc0dd8aee858f02cc19e8601058d085619e83670a8a180490982150c3a186c2da90ea8c3b1aeca1143af826e04ac09b814b00f205ca11bc3af0f2218bc1b3861d0696079c0a5894309e608dc45092d10ca20bac58c893a8c5f0ebc3c883031291128632c8b74875f12841d7862f0ca51a16400940a8ca70af41b384ef09e603cc0f386bf126518be1b380510c3b03cc41585c186ce167e27780f28a87502c991879a875f150c18183470b3e24e408284ef11420bac1d7459f865a0d1c1b382752036427c5d9897509de13dc279811d01e625b497589788a870d9c2a286bb266d12861968845120d0ebe0828347065a0ebc93487e10daa220a1d7c6510cbe28f44ab439f86a648ca1bec119024e07fa182c4fd04c10b7e03c81690fe10b2e0a1932a84bb0ebc00b41b3815a06ca126c30b22cd02b612680ad106109361f483f507ee345a0e7cd2f26de0f8c69041b39a2a34b20d7c0af16c5013629382de8027004c1a085ff009a40841259213042a469c9ea802d054e47242e891870b8201fc681404d80260d04411801327aa013405c858d05161a0c8e78095035e2a1c5468a571372195c21081b315223b5c350819d14fe21e41b4876a836711fc3c584ce835f004c02682f30b1a02548d1419d80ea140c34f404d80264f540268a31150e2a341aa819d14ae195c0e181af015e185444a86b115221f6c3ee81370e721c8c4dc883301a60c120d7c0130386195c1aa85ff06820904163820b1372185406986b1200209720cec013009a28c41aa93d5151a2a1c2ff882105ee06743a281af0152108430a889501a61ddc54884691dae18bc53f41af802617fc17b8745009a28c41aa93d5151a2a1c1a082410bea06bc44a8a90835f0c5417b81511dae1f5c16581cf0b11))) (q (q (ReplayFast.packedGroup 6 0x4ac06f84e91eca029c15e87770a060cfc14e8621233a2cd42dd881309774ef42ea429da1d2340c1568c09053a423c37e85690a2a144c2a642bd8a8a1aec6688e4301fa0af40b881330e65121625d8e82857b04ac0fac20103ea3a0c8ce8e0a814f15147b285cd01be0a3c5b882bd067e0e1446780a722f62f5c323819906be007c3b181cb0af10e160c086dc857b13a406f85450d7638bc31f9366800f43a4681806702b6443c00391aa828f0af44b14141869e121206fc0df01bb0e1447181470282242406e836300f213821c2c0df01ba043a020c2a70081037e1b18769051e052422c82f716e2436c0e592c70f4e4b2c28e80df119e05c408d8385006e441415a43a3a1d2340c56f908f170500be08983a30eb600ba3bfc50300fa05da3bdcaff14a11da63b48363258e1dde35380f28daf1b5c4ad476b89e627ea3b4c3631fd91d7e5d2916085d3072c1744745930a21744da4743880e03c20c3d2bf030d1cce1ab92b08e57085c06b84270156024a392d08f210a17162e284e28e4707fc22446038aca159c30146c78d8e1112380c2491a051bbe1f08f9a83370d8c857819a8977019c25d46c7897a1a9a270c6ef1bf507b60f6919d09c11b1619881888d7f2beca01893888bf117c26f464b867e17f421d864b0c8e066410c826b0c4e16ec016457584220cf45794377842e40c2123c487260906c65958ff70ae90336392807a814703340518337026a091c0828b6105f646043348377107e0154189834310522afc381879d032606542a48133018613a40bc810d02ea01d405481b0848f03340518337026a0bec5b080f1239a3fb441f866906260d0c02a882911161f9455f885f0e06064c0ca813301862404092866a819b028c066813500da2034123469b8fca17e439589788ca725e43f98956848f0bec19b8b61048e2d840288653122a216c4c846538fca194c493466b821e043403a81fe819b01b424c80cc8a8f13dc50240cd814601b409a80cc88c347fc4e3438980f22352066c0cd05f60cdc5b08247a39a0ddc189824706a6485c6e14353935e2ce44e242478a060e2403f84eb021e002e0058178819b0144066891f13124b04274935b0cd61a6c4e640cd819a13dc279854700e6091c48e40cd86a60144066854906661e742d78ffd0a8e501424384fd025e1cca1a9d40d00a209a649392bd1321033612389148147028c0368135019a0d4c40683470d7e275c230898d04d22dba35fc347065a23bc4c693d5276209e484f4353814601b40668135101a26da066c0a3019a01b409a89c9150a0d4c19686bf10122aaa35fc32d100e282c9ea8aa709e609e48734693881229c22ecc4f309ee2a5a2d5c9750b5e25ba2bfc05112c61f94496433b866a4acc958854920ae01ea051c06d0932028a161d2b3256215243ce86f9066a0874192807a857b24b442e895c84d30cf4197879d0f4a09a42bf40a3819a04d403680a306060af43db89cc857b079c15e87b726b5028e09a80cd136601b416189bb0676124c4dd833508422dbc253873f0f3a1be47fe818b0146062219dc9b3136a47f43e8877106750b0e4d981e7058626d208bc77f022e1b1a23cc20d04e64a020d5cdc30fb21f743ef87230e1206aa146c12f09fa460a12cc4f31429092e2798932819b033424c806c846f13dc54040cd80da04d40664215816613ac1cc40cd819a26dc13c8347042a0cb45d9836f023a1d243a786f91ffa1dc49e880950ffa275c2008903138108569d882bc819b085429b84870496033409784fd00e644cc3208237051a041211bc347065a08dc12c827509ee261a12cc259214211bc4e24237868e23ec13a8991046e261a10ac0cd049611e42d582150bb1155e279898a88f301449b693610e9e11e43b885f7115111e63a4874f1ffa1dc43d488ae849703344dd824b090e13f43af8537044720dc11189b084970cd42d789b4819b11e419f843b0bfa4c1c06686932426092c1cc8213055a06ec153807f0a06155a349c5ab0bb313cc35f898a8b570d1c44940cd868e01449b688fb115213cc0664547848e248223cc5fd260e20d415e40d18fb2370a066cfe513150006196834909e650949ab873725621e7406880cd05de1be4000818a846f20dc111c4f72175083e02785c680db01b417d8337041e04d411b822308f204bc2a391811fda0c4c1a182af056618740dd86411dae13f42d58175232604cc2f187010325151e17d812f066e47347f6861d062613f48dc900688f30bec19b91cd1fda0c4c19a8abf0b5e1f648f68a20844704d4107806d046e088c2d68104844704d4107806d046e0bec19b86930a8e088c49483350bb213bc27b80f113be01cc4f0847925720c022ecc335125204bc2a4879b0f3a3fdc37c8ffd157e0c0434b828f13c219042ec85372665088e11b854705f60cdc34987e5044613a427784f701e21a6c4a08073127d1a6e09782fb18d20c1e3208c3684470ccc2a492c10f3a1be47fe8abf03161a64144828f044624ec1a783068a8f151c4f1892909e616bc17e92b68a8f0ccc2d792bd128508de17d8337046e26048c089930afe1f648f64237846e0bec19985af239a266c4c9861d025e4b4448983898a062d2211bc237122e0ccc2d7899b258231a43f284f70c8226645f38996851b121c76b812f067a484c12586010a6e44cc10981bb023e) (ReplayFast.packedGroup 6 0x964476401980320c0c9438019019a037c3a24019819a006406f9287137609fc01140cd8032033494383310a921e7437c8ffd0d322ffc1cd40cd80324a1c09d80cd151d04ee2a4879d0df2500c198879b1fee0d24873935711423f8410f804f1fe248d415f40cda50e15243ce86f90f363fc47fb88cd06ae4b449849301246a083a00cc01901be4dcc00c80df09e64a1c18189b4814f43d490580cd1585026e561930916ae19443024019866200649438257069213cc3e3869280330cc43f284f3250e00641818a8326be4e0c03f8ed701361c0c3848ffd0fbe1d5a04dc8b526124c0403d80c30dee042c7f881ff23da2d5c0e481ec812701ec9844073919e0aba024c21d1321001e00380190d1a0cfc024807303ce1b1c3c94073814e024c06f8007003201cc454868d067e012446484f308122572039c019261a024c00380190d1a0cfc02480df013601cc25e92d1129625443fa80008137024c00380190d1a0cfc02480df27b5024e00c833f0276024c04d800700321a3419f80490ada507c0f6409b8126006419f80df013620d409dc2fb0491024e04980a785f6006419f82488127024c00380190d1a0cfc024941f0401024e00380190d1a0cfc02492c101be04ea039c0f309c215243cd8ff716560bcc9c54049851e0bdc0534019812604bc02480730032051c078928711ce15fc975895a828f13bc039409380320124943814680334af4049812f00e6012400c928709d213bc078918308e50066049804901be26144c882fb003212ba0fac4f30a8d056e27989ee8127230c039804901be4a1c41a407380e6012406f809302b64a1c2a4879d1ffa1be424989630ff61b5c8a4833b0c820d3c22682f71295056e493891512361f9417d891f2176053e7fe926d0899024e0398049000e051c19b82fb0a921e7437c809312721b1408e91b9051e194a049c6f90d7e02547fe83350e96486c08e85e303ea024c34d84490b55024e8fe893280e701cc02480df250e024a09dd2d11305006637c8ffd15f6452400c86410899024e09d8093258215243ce8ffd0df2124c426833b20c645241a789f90c824e2c17b844c82774b044c24073809201cc049835b05f60cdc2a2829d06f5029e07791b881274b04500407380e615243ce8ffd0092001c04980a705f60cdc2a4879d157e0c6c15d834f2566030c1ad9152814f0d6c17d85490f3a3ff43cd92c1014d0496158802701dd029e45991fd13dd024e96091fd13f501ce06f807325822642039c073000e012406f8093066e029c17d8125051e46e45c680ee824b4b044c182f11dfd029e0b78f64812726d497c898480e7037c943936680930d9c0038545009213a409280a70b823b5c09d812f090e460c04982470a6e01cc1d593990102053c02f805d02ea0e4435d9161088d024e09d834909d20cb40ad942106de13dc3a387491fee065406186f9017a121c9e886df0076234c10b80930a2e20da0adc34909d20af209dc349065a092c4b3869b007616ac13f836f0e8e1d247fb86f9032a4f44061809506ed0496a0f80a7809213a41b380df26ce167c04d812f090e460c07e83710e921d3c37c8ffd0ee204ea04dc36705e60492024c04905e6029a024c36701be4d9c011c2f30c720dc200cc09d01362622003c00705f6008c02481e7003211ec458815b000e0bec17b80230092079c00c847b0ada07b223dc00705f6006417b8201a5a24e2a00cc15b004601240f3800705d60d2424284e90402092c195801906d90806a0f815b804601240f3800705f60bac06f812508f5012602484e90046001c17b82fb05d6056c100812f02e604cc13484a30afe239c039895a89474af4239c56d13d109a619685b08403056c024800705ee0bec175826903da0d3c100814684d313a419693ad003316c43a481330df200640b9415b8092008c00382fb05d6037c27b812502b626ec4c289b10fca01cc4d9415b809213a406f800705d60bec092812f02e604cc011848726ce0bdc1b8815b0e921be47fe813b84d2184c32091330bee4eaa092c8350aae209445440498046001c17d85450946012400382f705f60bac0924049800e0bec06f82eb08f5008e00382fb01be03cc27782fb01e60bdc17584e100461214239938a804704bc24982fb01e60bdc9b38e231b9232f40b380231bb2044c02481230dd61bc4397813a89c311ec24285490f363fdc5958a530d0e252a242c349114111ee9b385490f4a1b541b889852582246a239c34f02724ac215ec28504fe14b49a9870b1271080623980c926d107b62798a52824b15243cd879d1fee3ff40538147256e3a5c17e8a5323fe2962053c5490f4a1b541a487370ae64d4a003c0df0a8a029c0bc817b024a04ac0f6829d0d1a0cfc0778007029e1c0488785650b76302487441ed814e05ec09581791cf6334472181ed057a080424243a3a11e443c2dd841a857b0d7c0a887610b3d0a767b286ba84931ad48b841f595be11ec15a4161a11e1714887415b8f4a1b543cd8ff7278d03be1478b71070a233a003c15b000e019c12440a789d2037c7b280a703ea04cc0778e430e6603f2077c1f502c204cc2748f65014e1ddc281814f01be3d9407792ff0c4217542dd8b3504d64d3c8ce40efa1d2340c1d1910f0aca06fc01e934f01de25642d9891c83eb05c4095829d19a207d4721429d82e2)) (q (ReplayFast.packedGroup 6 0x50c09340df86aa185a066cff71fe218ea05bc07f074a4bac20b83c30259028637b86f91fee3fc43ce863b0a95025e2438476809f4b3c07940498c32268a016c3230bc100a6395866b01b607fc9378016800f001c00cc0a3059201b2003c019009e0a3417b802d009200a400380df01421f9404b814f0f3a502c2a484e909ee1d4a04bc097139102864eb8097a81609fc17993e8809f0124014832d000e037c8f0801e805b0124014800701be00b2024c0df000e00a400c84ab03ce013c196804909de47844d5404f931a4d8c4c184ef0ec900b618189908053001c00c812f01be4a1c4c28331005226ec3f289b3005a26dca05879d0df23ff457d8699012a08a420089b10f960efa016c537137604bc27e848725d6088a014d28703ce26dc2778146800f00a405b832d0692001c00c8493005a013c304823311460874274833a809f0d242498bd9009e1d1c4238128805b006400380b700520cb41a4812f0c9a4c1c3fe80a1027500a604b80b7003200a425582f7043d00a604b80b7065a0d2400c84930052087c01682eb02024eb413484e90e8e08740fa4029816e0cb41a48007003204bc32693070ffa00a4050c4e9186e12dc17587cd021100b60168a18812f02dc19680070032124c27e8ed703ce0a340668247009f0d245ec87470e923fdc37c8fe1032a3f8c9e885f90186013c08980950142025c091810b0dd601e403a86bd002e1cac47c40cd8032079c27e80b7065a0d2424980cd1fc2092c00c80b703ce10244fa40b780324a1c05b828d027204fc3f281410a9213a4124869e82831f9400c84ab250e4d04146828f05ee2dc4097879d0df23ff434b86990c822ffc2268c37150a14241e590b314f104fe94384ab05ee20b40d44139803202dc943828d02ed02de0039287003204bc0a0813f016e095c3f2820f027206c42a44139827e0cc4249879b0f3a3fdc37c8ffd0316062434b86990142025c114822b0c8204e425b834f15be29542778ea2841f1f9419892870032124c27485490f361e747fb86f91ffa062c0c48699012a028404b8ad50bc6096409c40b7a50e04bc29c864d0f264c1c3fe861f0c4619a424480b7041e152c2a484b309d201fc20d841d096a423c1e283a909160eb2107c79b0f3a3fc437c85f90ef62a120a0d287003204bc24984fd090e079c9a0820f046e1f941ab81410a92080434b8641226622b433880a684031f243e88ff70da608020a0d341092605043cd423783ce13f4943812f053a152411b92eb05632dbc544429d8a5a1e6a107d341090e13f424989e9109a28041a7833b09ee27dc97589f9094e2dbc0a0c79d041e05020d8c69f0ad629440d88a8484b30d3c97e8a5084af2a4c0d88a5882831e6c3ce8ff71ffa20dc0c985370281087e1968349025e124c12b854909d230dc32082590d2e087410f87c884b3502c50c42578f4a1b5417993ac849708741a481f50e1509262b5940b150904e60ca8193009e044c09186eb0d7a222409c88bc848f0874119c3490c12087e0fa883a843b04bc37c86ff0e921f4c9d6861305d60c1a10cc7470e92083e37c81f48403064c0facff7032a228c03d41a9a8162a4a0adca930272296209fc9e9036227f2066cff70e8e0cb4385848313e900b60d889f4804726bc57f89d6803f0c0c4d74019804600b406f8019261a26141a5855725a2150c4c1801f131900b6011802d019a13bc37a40cd804600b40fa8019067e1a3476b80cd051e0bdc5b880ef070a05443bf8016819b008c016815b0812008c066802d80460064014c5490f4a1b543ce86f90f363fdc986813f02ee0d2419693571fc23f8c9e893ad0726013c08980290106150c01641778b5a27f209fc5490f4a1b543ce86f90f363fdc98684bd003e4fe41a4832d26ae3f847f193d1275a0e4c02781130052020c016c13f0de61b040d482be8047037c011801902ee012427480df02ee4ec476b834b112222a4016935b0bf22b2c37b8ff10eb100b619f85fd0c0614ec21d864b0c8e036c0cc81ff0432189c225802d0b721312024c0df0092080400f85490f3a1be42fc834b0a86272200fc33f05ee1a34077890f0c8e0a3c5eb917b16e20d7c0a88475003e1d8a100c3310a921e7437c85f923c2269a024c0df067e180c21d8647033208640168201051e0bdc1af81cb00910806986834b01fa22820bbd30d106a051e98685490f3a1be42fc89b30bfa4edc19f868d051e0bdc1af8b7101de243c8bd8bd70c8e007c3b1819903960e74170404990ee0b82011c147004600640bb833102760cfc274868d0f463f8498081330186001c32582010bb201245324201869217e41b48aca82ef10240114147804613cc1a483310a924d5c84b92b10f361e7445f804f0df20c9411985c6804700640118007261a05dc9af83570a862a2c76b81470d4a2a0a0bbc35710ea4ac496886510266113c5294023803213cc01141478bfa192c39580db074e005a011c357261a152443a92b10f3619440998ff1089e15ec25e91ed0045012603f82f701de05da011c5490f3a1be419892b32562013c19285c68033037c00c80231316037c0244023804600641818335250e16bc4fd410186920cd42a4935725621e7437c8ffd064a06240c5807b0d2e1a6409080830b0e125c08087310f62108c21085ea819b4a1c3b5402380324a1c50083492682) (q (ReplayFast.packedGroup 6 0x27620cbc0011549056e0008a9a824f0004503411386ae209c3ec87031586064c3288788820b0224083932c8197178c2fd8087020901b63648b3a808b000454a804500da1404549406d80022a5406589bb23d228cc02284e900da2a0432a923f0fb61f7482786d10f71032e06580011512011454a8507032d032e0368a81077a011427480cb209e1f6c0934045808a26ec0d48a9300da2a041de821d15120d5c2788655246a1f6c3ee87df209e1b4438484cb09a2143c23f81c902b62a3c0898a32843b01b4540846903522a4c0368a81077a13c432a8f8f24123ee2022c00103522a4c54a854124ba2a240cb8001152a150402241a9800201b45408a950a7e497454481a9151e13d42348e64835300048788a94814713fc29f925c80db000454a806d10ca07ac05189ba80db000454a85330a622a24547806d04ae2a4a036c001152a13fc10e89bb00da2b0c3288657116e054452c406d80022a5427f807f043a26ec2998a89084214c42898515035228cc0888b4f0112002c06d88cf00d906a63ef87090fba1b440698615073e06a4233421d80022a542998a89084214548f48a33043a2a4c30a8dc30fba1b449648b4d01861aaa10ec001152a14cc5448531032f095c54740cb8002195454a84cb08fe141c54740a395260d5c065800101462a3c54a878d00fe142c95284bd0266056c17b81788147000454a870906ae12f428290e50ab6147c03f8655014628cc10e8a8916ce0e9431187c116d9028e03f8b4f0186036c06b80a3032d08761ab84210c2a08743584257910a26ec0008a950a821c34547920f14b247a4519834d1129049e0008a950a664a6c093406d80020bdc52c8a95151e108412b8a8100fe142c0b981330cae0d443ea86ad15261f7c03687091376169ca044257800210b454a8a8f07a60e5c27a85cf08d2095c54985011ee2424c7d9425788d22a3c27a839704ae0ef41fe42578e762a3a125c68f0d220072124c3092321091e02f83ce818b0004062423d81ce2eda11bc00111b908ce1a592630c11088e1af82cb0051087e2108dc3043b1f643ee87df0e621b4438481c8843301948b741ed881a0e3402a41e986920cb444082190b61072e93e8dc283930e7c30a80d3098d071e32a890c836717f420983750ece40ca028c051137506760ce859115ca3d7c33c8fd8833b19043ca8ae51fa219fc7b041878002242c5464185a2c2138a056c1b3015a061441883ed1efd06161fc93d682ab0554000871a82ab00044b0893704ea251a0a4cb2f0039042e514846314f1037e00088d8813f150440e40519366027c4c24019a5ca1a5a003d2f70003001c00c80010422014406f836302160cf4599814905ee116489a92ec81bf006494380df02aa061434285ef134506160038019250e15142e6820e82ab16b406f410b8cd2101c06f410584220d7c427819904220d7c4279045039607a40d6823c81bf001c000810481971f7c91a40b981722482060c5bb05c902e6065899a814f37f40f28cb881430c2c9ff4049809618a200fd12d169d00267fe86f9066a486c0c685e3012a464a000c019250e0284004801f000e0064108800100920cf490980b906ae150c8f680a681731f643ef90390ee20ac2053ca5914a2295425385030a59012600f800100fe0122050c54500121aec00380df003101261a482f316b90026053800700320844303801f000201fc2c680b9001202548e780a1009203049c192d081833b5c0ce404994a2294c0f683570842042c8be8495030d007e00c9287000e0064341801f009226ec19e800100fe151435d80c1134604d68f690390fb1030617b8185038e304a024c00700321a0c00f82110c0e00244d993d5106a012200fc0c1000e006434185450d760cf400f80df85ee2e8c0c240c1800e006434180090696163407e84cc803f0304241801e81831d1c3a48ff120721892053d3d5000d028e099821480db052c0b9400180da4a1c000806d014604d4003868301be055420491ed0cae229c54080c1066a029a0aaca630606293a09ac0070d06037c05d835f18b6072c0e4823523a9028e000800700da1a0c108858d0012181c04a8965014604d42048657096621ca09aca4f014302849e840a393622e4c4d2406d800201b490685430145037e4d88303138901b609a80068003001c03682110d06000419c940f261a0d6c481879b0f3a40e499c83528003001c03681b1000e01b4481879d0df21db406f84f7000e1a0c481879b1fe23fdc968821d20f62d5c1ab926120ea0b0c0aa889f14ea000434984fd11490876481879b1fe21e74003846f043a4bc44dd421da4d64ddc18189d70ca221b41a940df8bfe1634004809527a24c1c9af92d114a621e4528406d81be01b2085c46b16de4da43ce80c30eda2304085419d833a1a8210ac5090db1083e17b818483cf180410a80b30362422c163810d0222109c91041b18c0202cc8d441a987764eea0c4c0a90422051c76b802b0fce01d40bbd3891fd503be17b80ee808306ec020411f8a6e047a0a7c34d08f102b627480ac828f02bc2ba41439212208209ac683026902de03f8509074a02dc20b8abb0839050621f8e02827f04fc6bd82291ad904fe75e8add1e4d002e005817a827701fc4468b4e80c7018c1d141398cae070c1398918824f4984549412389fa4092089c0290203) (ReplayFast.packedGroup 6 0x40cb8143060e09161a482f30dd207a211cc4091fc62204033811d05d609820fac3571fee3fc498486ad24c204cc328825f01e5072e3f2819682e30bcc1b3834b02b203cc551832f06da1d1c7f8817113820cbc1a5836d0e8e16c43a486f90dd207d20b8c33b23d2370c51c41598caa0bcc354409ba392501a033c171149e019c0ac89a480cf05c4527809b14c6019c1c891e9143e0cbc039914d039629720b8c3910d72156c280807280cf0e440b88a632472019c527817114c625344f5930d281a287c1228a5a82e30cd40338a4f129a0e440b88a5b06021bdc37d86ff1fee1c7c3e986b90472287c1ad802121460ca44f585e304220de211cc067149e25341c8827713d6099485389a482e308e44d28067149e25344b28b3b09321c0c50f86f904b64abc4f5406782e20b1c03389a4858f05c411cc195072108ce27c925c832b15043d7807282e3253452d834b05e624120acc39102b2296c299929b00e50566196834b220e25341c8809b14c601cc245811323fa297204dc3910d6614d41c8922300e5019e24c8a1f00ce25341c881b113d6051404d8a62828b1acc1c0409b8932287c1c8834b0466182452f8ff71fe2140404d40678932287c1c8834b16761c0c7fb874702b227ac91c92f114c5002e881819502c60444005814500ce043c16b918503fe00ac8488171000215ba0cac00b028a058c88182d700ce065400b8171009e2ed42c2803f015a10020cac163032a013c5da80890151065600582d702e314fc25f81fa81a30ed4a1483b28153043c07a804e801744ec88181630836002c16b8073a44a1faa005d10302c6073a004c0930672503c17d8fed06260d0c0058075016a002412480a90056233c76b82b3000e19049004009801601d47f6831305f60ce400480a9047201ca004d2770c46178c7f6831500160ce4a0780b5250e0d0c18992e905f608ec0868171023a05ac15680090fb2034423d8ac282e3030c15986410d2a1f247fb8ff1032a03466e183a680170bec94392e900160a1c681400b9fda503c05a92e9250e0bec93b85cb0c46092408780a9001617c42748171023a0b1c0688396858f0bc416340d180120342163c6570d1200243de42878222043c054828685770e2424782de8563195c3674093818a013e1df804f058e0ac404983ac85630aec158927e8577013c1638459073a22043a38ff71fe20ac431d8e708563013c16382bb073a11641a4832d07360aec22c804f058e0e741a4832d06da1d1c7f88ff70d761024930902326120eb4079860b0266004c14582b10bfa107a1cdc6e307550aee15d91cd07590aee02782c705760efc049c0b5066a0ff404991ec809f0e6c974839d065a11642428655009d0e6e974839d065a116426242b185620e74240839a86671ae433d43318c9a4e12161c50102e50a3616182bf0fca096212bc657071908be197833304b106ae15e91d7072102d606280b503560dec16182ed065a08ba0d5c0b504ae0dec1cf828d250e4ba41d281a9066206aa1cfc3390cae0bec9438fed25d20e9418a81a90c2a2b0c90980d3167e1f743ef83a306361b44384842108ca0e7c23481331172065a05acb6100020eb41ce834507fa49a43f086d5016a2f6415840b580020e741d683fd08b20d1420480b5058d13161ce83fd090908be8eb82c2836f0ccc0db85e7045d10e632284ed25090fee210846d08710f362df83cc85bf01d416f41cf839e13141fd84c71a4513fe1ad928e89ef15a4a1844f38a1613ac03f8467021d13be29a800089c341948a444d186be1f0a266c6570721131e26283df1a7513160e783fb07ea0f7469243fb87f20fdc37741cf839e4dbc1fd83e51f2112fe28a9198896f493c56844b3a29a07ac1db44af897e13046fc44a78a6610ac819851f24a1128e28b9154892b22dc94d41bd8a6606f492e4305825e0c12249c2f30909122e3e487d11fee1b4c5a192ad27a11226276847f0b5112161a591c288f719440ce42438a7e140412144798a6a1a8a23ad2cd08e700fc08842018926147425a820124d911be1468001056111ae32287be824b0a3c092925488cf041c005431f81de45ea157c31f004e0aba22cc2f3018a0e72226c04b0e45066e2ca859b0c5902d61ce832d24d21f643f08ffd0daa0dac13c83ab042202d40cd8c570bc617fc90d8256889706a416a837a81271f643ef920b0df23ff438491fd0125111e178838c887f15c487c44238392070c1c642df82c60b7a209d3c127011046197924883ab01d40ea40b38166180422442e9882200e41db401386be198c17440018002004a206c001185d1006000896a87fb000455b43d3800243ca1e2c00111310efe000880e875b00044aa43ab8002251a1d4c00113cd0e9e000899e874b000452643a380022ab21cec00112c10e6e0008972872f00045124393800229a21c8c00114c10e360008a5686f7000453b437780022aa21bac00113a10dc60008a6e86d300045464353800229121a6c001142d0cee0008aa0864b00044ea432380022a4218dc00115650c2e000883c860f00044e143038002272a170c00113590b2600089b8858f000449242c380022a5215fc001150d0af60008a7e8563000449b429d800227ca146c001143509d6000898e84d300045064259800227fa12bc00112fd08760008a3e8393000451841a98002))))) (q (q (q (ReplayFast.packedGroup 6 0x61e0da807f053e0e34175806f084608148f78714822f0cf400082250252329c0c3843f03c1035e062804f022e0374000816305d606dc1a580d704ea06a4195827f179e0dac1ba874902523ff41c490a30e560c0a06bc0c5009e01fc14f8117036e035c0b782eb016a07141ee81e8838b39cc0d291df04d618842c040d782c60374000807500f20bac06180d70c921f8c15d8129040e0714170832509420dd2103c44b0635071698d827f053a0b541a641b7818a013c08b80dd000201d403c807f02c605bc183838d04b20b2414f814f036e030c06b86490fc60aec09483230e0a0da20dbc38d01ba0b241a7826b0c161abc3ec8ffd0462428c1b48277057d053e38981a502c2423c1458322822f0314027807f05d601bc5b58117071a09640e4842304e60a7c10387150e42053c12a80c30c16000435d8576822f058c062804f00fe01d4175806f06960af40e281b7022d071600083a9074a2f3c1a984110252178c2f4811f043906de15e81c3069602d4197836b0e9a1c5c14f8206822f00041e2837b053a0e5c1978bcf041a0a7c1b5837306e21d1c3a4874d072604a438e8ffd0e2e07fc0db9149243608241038643045617940e2873d022e354a00cc3f100310f961f9801887c70fbc00c407180e200621f0c47100310f7e234801887bb13d400c43db87da00621ecc3eb00310f5e1fb801887ab13c400c43d187ce00621dfc3e500310ef61f18018875b0f8400c43ab87be00621cfc3dd00310e761ed801887370f6400c439187ae00621c0c3d500310de61fc801886c30fd400c429f8b9e0062145c29f05150a0e2768282834341fc0d040978656025a19dc50109290cc61a58488863f0bdc18f412585ee0492194d0e300010c4691b8000860f01144b14301828a056a17fc81502b50abe18882ae85d3165417442f588f2056a137c26f000101ee19a807a8497092c40f42dfa15a17cc05642d78a0a12fc96c42c787d2006215ec27f04f20ea214fc4af1bee13247e841ed83da2c0a145cdf31f36130c7d44283946a129432282fd0f0a48c212dc55d096508e603991db0c5508ce140828513f108a6430861c808f011c00c42258056157a048c0910219080e24d8e1c839f105c0d1c1a30031072e5be8018801f005400780ea815b02b420e8018826304c419841af89de14d404941a1a27644dc1334197877a00620abc157079506564e987e51315036e03f8b4f0a1613ac06d8191259a110c01f93750c4d0646310916f021505c632a849c82af45bc80783d082a72bdc0a98d6b044e36120a9c22504523ae2093c50d047d042e20d81cf003103560cd83b6818f01ac5e98072812f0a0c3a8407388322e0c00c406781220a7a00cc171024e0af406388151502019c00c8171024e0af406388151502019c2988073012e025457d86f703ea43544d8409782e2049c033809715a20af204bc12702e20af40638815150201cc4ac85e317e20ca44fb860114f1019e0938171057a141c0634019803219040b88127057a031c298807312b229e43cc906308421bec37f85110ede11f492d83fa8033049c0b882bd018e006403384f9012d019e00c8171024e096c15e401982e2049c00c81571501006606a8171024e0af40638019046629f200cc127066a05c415e801904e2019c90789b081ab05c4093807312b21e6427040c7824e05c406a82bd018e096c4d840d5824e05c406389b100e6256415e920f032a2b9c08540c7824e05c453d807312b20af40638a7d0a7e03545408645017647f463487c913ee14047fb8ff1159e31b48f68529047228a206ac12702e2031c0a98a7c818f049c0b8807312b2063c06387030321031e093817114f6080c033807312b21be495789f70caa497c9058a81018e0a2c5144073832e0354039419781aa019c0b88127057a065c4d8826f229a2a0453d924d23f9065e0b88127057a4534093817114f605c409382bd0a7e0354033865715861f647fe91fd21c62a0206ac171024e0af406a89b1032e2a040d08a7d022629ec933811d0a02460a0d0c171024e0af406a8197150226c419a835724be29ec2988507025e08043864197824e05c406a815793620af429a929b14fa055c274850714f611fc32a835724c2482c3ea87db209e116c265415782e2049c91b82bc82a70af43598171024e1eec15e40d582e2049c15e854123d20d8496782ff0342067c82390e314fa0354099815302ae049c0b88a81246a226c3ec8a7b1ffa486c2f181af023e27dc3f68a78824f049c93b415b8002024a093c1970d7202d409384cd25d20c1c04980730fca482c0ad80c31dae19aa093c009024d065e35c819702b6002409387e90395065e35c82c7281a065a163c2f525d20c1a119c53f046506460b881911361097e0028f5a84731d0403341ab8caa03ca0b8c25f058e05c40d5853f2536140428a8acf04710b1e0d5834b02e24a6c280914d0a2a11dc4e289bf0dd2499c17582ef023a09840334277825219aa12fc1ab069614d4871826f0d6648dc94d8e710a0e06cc12f8a97137a2a64244865508aa482a12fc1ab246e141c29a929b04de0d2c12f89c1253e26fa12fc1ab0d6639c406681ab0d66438c91b8507036614d494d80731ce21bdc9e882f70d8610cc72942398dee1d1c11c425ba41e01ca0d5c40104b6019c177800106ce065c19781aa84b7) (ReplayFast.packedGroup 6 0x417a013c097002a248405989b5050a009a04bc0b3136a005449083752472262c1798665012e273a059c015124202cc4c582810c620dd2059c3750d720ce400a892110a618cc1ac899b135209ec158401586ea02cc4c58015136a1c6435c885313360d644d481c30cae032c77c8669093e2b648b0829f1de9032e5b582868167035c05989b509fe49fc4cd8139135102ce05980ca81af0dd435c86b3136a032e13f802681670d2c1ba80b3138e0ca429f8851139d02ce0a28374802b0dd491c802713a600544d484b10fa6486c2f182ed234602548d482791335009e4e9832f0696009c490889106de225c4c587470e92178c7f886f915f602546e191a91335009e4e9832f06ea009c0ca89c70a664a6c4e782f30ea1009e4e9832f0696009c0ec899a804f274c197834b06ea0bcc2088751067a178c4e790270a02062200ac9d3065e0d2c19e801512420a141b788970e8e1d242f18ff10df24f446e18095204e266a00ac33d0166266c10884d1028e08d4336802717de089400a80ca81670dd419e828f05ee13cc04d827913a60d2c05989c705e610444258efa81a348d419140b985e6111a04cc0b912ba013c29f849d0a82246c28380990172257440a804e817302e4027853f093a150448d925f06020c1a05cc0b912b6013c29f849d0842150448d835701a21f544ae40d1809e14fc24e85411236141c0688099860e4984816809881a3013c283853f093a195491c86b3125a029433d83d5032e360c26c8d8e8173013c068895d0a0e02e2068c04f12b610842a0891b06ae14fc3ea849c81730254027853f093a150448d851d017a48e41839261066a1f6413886f90c82063408e87f68133013c28e91490c8204bc3fb403b8076001c0b786e08077001c0b781690076045c04c853f24ba034204cc03b0132058c0b782f70171026608b80390076035c081800702c605bc0b480750ab6128c25f81d3270214cc0f381ff07124a6c8568ad10132188c07b8e251c460ef470f41178076035c081800702c605bc0b4919b022e0c440de82eb215a07a421f81cd136a22ac4e741178076001c0b1816f05ee045c94d80b8822f05bc17b803b000e058c0e380b981e642b433481ec8077035c081800702c605bc0b482eb00fe05fc33d86b3097e4e0401d811b0172085c8b682f7025214642998117039a190431a829b0546015419d83270af605c41a189050bb62732094c07f000e0bdc0f58776823705bc003807f02c610140f0820901e502e603f810301ae05a40b780070cf61acc05c82f7023502e616b80b88237046c29f877682374dc417590e50406045e4da81ab1351035e003816302de05a41758541241e435c06b819f24ba1d54061834306c6045c7ad886521ca14543bb90ed03c2194431a81cd040e046c516812912b9081e1038a470ffe2882103c32d06da1d1c7f8820723da2542103c775049e29920e6c3a1039902e607393711b2e080c05c4205813a26ca0d5c345065a120c3a48ffd115e241423089cc830306ac02a417f830205fc01d41e9841a396473983911c9506de0db83d907c639920dbce4906c2391a0c7c2c71ccd040e1038103031e001c0b78169040a08c4128901d020e01e40db855b097e2b6c31181c5070607a454242518462040c102816302de09441188103040a42b4103818f000e05bc07981b70ab62a1431083df0ee50946856911f03d908c60818205215a058c0b78231041308240f64231840a081c081818f01e606dc14f8a8507be399a068c03901a1081e081818f000e058c0b782eb040e030c80e8079097e06f49c0864905ee187413c931a841b08341de83e31c89083672b839b1c91081e0818205215a081c104c2f70cd1081e0038349031e058c0b782eb03da01540798075036e12fc17b938110be0a5c565888a840b040c003816302de06f2100d223038f145445b91e315f9040e003816f02d201fc08180f304020bac0e342018cf61acc07988ff060e497c19a835712ba14c410090e483d31e1c17b8a508207001c0b1816f040a07a2036c09d019211b408186e50dce3fdc37c806c840b07ac45b865118c107a60b4816f02c6001c03f81e90a7e0bac0f590e30a2a22dc328890d12ba0c1c567868a83d314c496b81e18a7e101425f84de83a700e40e283b283a307440e98f7907223eda0e9c39f07023e0a0e8cfa11ed60b1c7ca41c58a6209420a9c3ab07363de20a0cebb1d6e0e44759413f828204fc1cf8152837b14fc25f81d3067502663248098836f001c0b7925d0a46148428e807500f201fc299816302d24e041c481ff0e5606d425a810d011e0bdc1b2829b05460c9a0dac4b70379061e7868f1707223c920a7cf0b077a3c1a094c61503a232340e18a50823728b413d895c822f05a40b78163000e035c2a0819f06c6001486b40d78a82067c18990d700f20e1c25f811a81771954242400785ee0bec062804f01ae000403a807900fe058c0b78169067a02ec11281291dae329c8568711000d02ee0b78163018a013c03f8001017604a476b91c9215a001e35d8669000e3ec47eb83911f1902ee062804f00f201d406b833d0b1200ac12080bb0696178c43380b481770314027807501ae000403c807f02c605bc0b48307066a02ec19e829f029e045c14c818710fe0b2412b8ac30fb23ff48ff921b06d2178c094802b204d)) (q (ReplayFast.packedGroup 6 0x380c01280311a25049e0938f6b075a346a093c3db02a9045e177924a820b062c66240199ca639ec00c8cd081fb394c73883811cc503e62dc881a81cf47442b181108097058c7858f1d07b633f2009c0130a02054417b81c702f101260db81168027024c0a882f7002641d415b82e509aa05e2009d1cd035e1aec00981510a26145427384df0cc6198427e853d00960124316861b0ace1752009c1511dae0bdc8e681af051e144c28a844f16e2004c35d86612102137c27e853d00921cac226825d0331034e289851501a501b603680e71c960e0472c40e787b20eac72240e1a05a184a069c2db09b903261d287e5075102767fd888080e30004027406f9e9a3cec1cd8f4280db3954723839b1ccd018669c839d1f3101760c3814f07360f8c78a403581a60afa019c1ad0291001602e8071018a00d401986690a7e018400280ed00d90186334805900c20194491845e80bb0174076800501c24dc409e807080bb00cc03880c50cd2028c01a8071006603d403b866900de0174135406f85ba058202ec0f500e200ec019806f00ee16f45de912700ba38d40f18eea80e3062401980c5014614fc038803501ea12fc01d84dd00ba462c7aa407180e20014076806100db3cc40364071818a03b40c7833b01e5017602e8c0501f23664082933e80bb031401a800501f203f41428071006603b491c8233017a0172038c2f114a22964308930080df01bc07c800501da01b401980771e6200ec01a8d9f0cfe3662037c03b006a399433f8e3480db0a04142806d000a031403880ed00de02749b38e2b13d10276300812721c101be00280ed047901b614280c5000a01c403680ed26ce268c4d99239013a26ec8f58afa80db00d4038803300ba38ac528405d813a0324236806d00de07946a880631ae100ce02e8033000a03b409c405d976a00ce00280ed00ba08b4076805d000a4d3c02e800501da00d40198f3101ce437410880610c0205da019c0331eb501760628071006a001407680f5007600cc040805d00be016c0a380f901c213ec0d583d501e506ae29f848c828f051c1f08dbc828f017c0d5805b01da0f846c88db7072213046da80f3028e0ba20d5c1ab037636fc1cf8dba83770d841de8db6835736f46dc83ab1b81038614280e081ff15c40ce4071818a1f1401d80c50d720ccc0388cd0806b03b401a850b012500d606280350f8a140401a873501da1114078837f15824a4c6f2805506b603fa0cacd1d070234a20c6cf7b1f2e0e7469b418b9cce0f9472341559a4e0e0469a40fb90c60bd201ac0c50a02055407680c50a0203ec01a8005176a03d474890dd067a062409280e682ab0bdc0c440fb81da024c076850101e6141c01a800501f64d440c4828f05ee2dc40aa857121f244141e78055032e38cc33b8e5882ab0a3c17b8b7101da1a3419f838501de314c47b40fb8a02141c01a92390ae2062417b833d051e026c87c83c900e500d6076816b02ca05bc06285070a020abc07d815521f615c487c818b006a0cf40408f5b176e00340ca81f3062e06320cac5330c02461c7ef861a831b1d040c4418b81da4d440c49105089d055607682b50a364e349c8815506120cf42f64155a4aa062207dc0c501da03ec91c935081f70314280800501da03ec3968139a03a2eda07dc0ed068207cc1af818880cf432409c4005831a055490780fb000a14040b292290329001607d8155031a03b40028aed0666097a002c18b02aa150492e875501f6483c0c6817d01da4b1c0a58ad725920c2418a8319000a4d0c02c810500ce00ec0409351067619ec12086350c460a1413d8a2b08da3d4a07dc0fb035605549078541031a1404890835d032903ee0aa920f0a820634076925d01f61ae49a88195067a4b1c0a592c9062a4e2400292de81f705542a0925d0eaa483c0c680ed0cf6135c28a847701e2065413280bd01f506ae0aa87c50356483c0c6819481f70f5407d41ab8a02412a0cac6690c3a015413e857a81f7331c07d8d6080cf14c4243922b00ce14ba0c7c4bd0311062e0c58155831a055400483d282ab063407692e902a906361b180ed018a4b1c0c687c5261a2b043a1418d818a0d8c963818ba41e0626076877682ff197c1c64171807605ca0b1c16307ae0b1c67b416399f6006478441478a7e0b8a0a2c15b20c104e63d682e48253000c1db411ba29a399473980dd0756395a08bce4b031e39ca07bc16f02ca104a06ed0ad0bba043a069c0d701ee03741c9833d05de0d14197836d01261ba43a3874906ee1c8437c8ffd03164d1c80590391f8a02542f1821d03760a6412082490416084c13c81c307fe094c069830281bb035c07b80c5009e037410e8279067a045c1798bcf16aa0ddc320921881bb031402780dd048a0c0a08bc349068e0c0c06e821c81ef056c1d140d781ee282406b8749022e3ff43d98a0e81af035c2be8930822f09a43a38ff124d6199450540f785fe09a4283812f01ed040e32a80f081ef035c49882690b3a47844f6920f23062624078842524d5035e06b89e1020603dc4f6410384d20bbc2048657131209bc5c48a0f14120a84235862f141503de134920f0932262206bc0dd05e6262406b89ed05ee0cb448840d781ba10244c440cb9a8a3f041d68fa6816704cc9144011851e0cf41908211028e46a41af80110475025e56f916b010a) (ReplayFast.packedGroup 6 0xeac1e88d368013336c0f28e98800f004400380b50126002417091ed0fb21be457d8095004e0c840e38011016a002404982e123da1f6432b83a70c2a003a013c6f915f6024c13a80350149003e7fe921b0bc6024c8a480270df22bec04a80c5009e01540868111227e003c02c8e6b023e19bc18140358df23ff457d921b012a178c2248bff04562b7c6ff40098022001c19b80b5018a013c038800905f64a1c11b8fed1dae0c4c55f87d90e064a2c980860b0186043c3358b6b006a205c0644011a39a02840088259018a01c435d809305920c1c7388e2f019a1c9a008c0a1018a01c4a0786bb018a013ca07809305920bdc0f382bf0022072410f880b06460f7c0a888b880230cf417b820f002204942c18859029a041c25682a8817318b4315810f022208640bb810b0886142480840a985e602ea050c2f306ce034c19780c500e21aec1a590230c1618a42f18b08806b126410e400781720284062804f01a600d419780cf0182001c08440a1812600d420680c505c20c2c050804f01a6033c05481b106061084197836d090a408c2ed8b0910f61d1c32e865b0cbe18342c3873f0f1e125c36640a981260b84197811704e9028601a80d3012602a41d38093081a0282054c03501a61ffc0dd4035871a024c164803506462cfc0e4817f019e031402780710d76034433487df1f921c2464d80c308aa2d3c05483cd1f6100d60698335071a47b43ec8ffd23fe1a5c1b4864109fa121c09791330069034e0628071009e011405a80d308de09fc0628071009e0bdc8d9804481a702d40628071009e024c0d48499074a08440e084d1046900d605a809301a600d40e6830281a7035405c80d281ab031411780cf00e21aec738828d0cde02e48e540d3816a031406780710d76024c19e80d3071a04d406f40d3867a0cd41b687071612062c3a48095086a10bc2f18f7d0eda40e480585f50642480c316862904922d4c27285d10495033e04981c281830314038860e814309e4214409f813a4ee2049c093028608dc2818143046e03140278ad7259204dc04f8079009a027601c84728127050c062804f075e08da041c381196900a62cd83b88033054400085030d66006417286270d3a1e5a00cc15105ca198c18e80010a06006430d856720c21e5a00cc53f090e14c42ef861a80270f5c1638cd703b63392000c0012486004c0008029021e044400c804d007e0352026c061237e08e200cc111021e02240a884fd024604b400c8065033606140854029809e0f84738401380760c1404980011dae0a3c0a8803b056e020c03a801302d6117404e8309009a00a436180fc813b0a3c092809c802700ec48782b5067a477c9d0862c8003004c2808000813717548b080c080270544009809b02f20be4069929b013d026e8e6809b013f056c35d409b82a206f2009c151002600ec15b401382a241d400982e505f2093445b833b02e6027c05685b90135027e04186bb08760f1a009c6630026026e15c80a88107004c0418001812600048e686ba81070bdc182808301260004147857102a2027c43682e50142075483a809b00c3053c030409f828a232c2cc862c813b12ec0d3408385ee020c2809110810714040a882008027004c94d407b813e247c401809d12ea020c4a791ed0fb21f7c37c8ffd0e1247f4971807b2611020e04191cd12b50276041895b009e1adc04e927f129d0276041895b009e1adc3c9896f013e247c32b8ac30fb6413c26782430939020e179809f123e10244a7832d06920d9c401804f090a02ec973809d0ca212743a38ff71fe207d44b7887b0e0e0484041886d019e250204fc113013e256a089c04f065a483c8f0894e816708fc020c041093a027c49680b3065a044c499804f02622454204892b02fa24a43598939158e47fa0bec86d0ca2124a098c04f241e478449541138166013c3598041093a013c24385310a0224e4089891510ca11da059c041093a013c0598779126502ce04f892d016624e41a582f30dd102ce020849d0f76013a04fc04f05f61f12020c041125a027c49980b324fe4a3c495835b06ba24a416889148167013c35b8939205e0bf41ab889d0166245204fc041125a20e40274041808224e40988915013e1ffc4954131a4d61f7c38487d90df2010449c82a1069619543f7819300f6482a020c041125649ac3ec809f122a12ac499847f066230c422d8730813f483c0274041867e1a34027834505de196416a891502fa150493587db0e72413c0e98363013e067c09982cf254a0a244998327157a141c020813083a70d9c19693510ea1029613a80a50605073615f82210725045e13f8116838f0ce41088f6506b61d7484141c386ae0d2c16441bb89320e5a0a1c1430125009e3228026831f063c723416382c634ca0dbc1b719d106ae0d58f0880c301847be41b79dc60e74772416382c63dda0d5ccfb073a3c4a0c7ccc5073a39520c5cb09086e1c1a0c4ccc1075a39120c3c3db1995035e06b89f882ef18ac10c807282c30c34184915304da41cc1654105820a058466083d9199105861bc816082c70e741ed8f9282c3392c1ed818a82ab0e746f8414f829e0e041d68d1e829f34ac1ed8f6e824f049c7ca8d35073a3de20a4c53f211e07ec57e414787b60f5c7c0413da5fe0ad42b885d48273158c09681d28063162c2c78f74804b))) (q (q (ReplayFast.packedGroup 6 0x43a014c11f071e0b7a00ed3b905d2010c0bd4007821202d40bf84150236127c26e40058212034c027803b009600fc00285cb003a001c1ec9295007a05d426d81f6800f034c2e584150782042405a81af0a32030408f803b01a607dc3cb84db20c2449c0ba85a1055600a4003401d800a012c01d80d300ba38c2002c04b000a0074725402981a600ec0ba872501de45a200ec0d3007e0424027801d006e0024040401da316034c084817f009600ec26e84df1e723ac416e81dd1dc100160258071000a00260da8008800b0074069803b082a05f400c819f0212013c002807b005205d426d8e7d08623d52014c03b00510016069803b082a0014014c2ad00510016069803b024209840ba800509b63cb200ec0d3018200ec20a83c1021202d428c817d003205fc08f807702ba062c0428661000e45a400e85a505560c7a00ec01d033200b2003c295063e001a042c0d30076042405a81af023e18d401440778076034c130814905a501c6069804b000201c48c5804880e305fc08484dd225607a201fc04b01a6016c02f8077000200fc0f4405d8d023922025c11f00960424069804f163a00ec719404b85d20424069804f163a3964340810901a6013c58e82e91f360514131867d1f4100fe27185b70212117a01ec141077a0f8c7b3400981a60304084804b028a00fc205840307863b5c00c86210082233c00b918302e6423c0a584db00ba00f403882cd100a077c00480a703e2076c1138ce50862035a004c00903e2076c676407181c603d4135805510c2170a02ec111176a0e0c03d404181a60304310804b0ba604240a2803f0816100c2dc8019004e086c00e805d00d605cc26d877d054e010202ec03f0b72012c2e9801901a60304310821b003a102c0138109028a100c0bd817909b61df4156804180ba0102025c03f002716e400985d4808308fc1c18ac901ad004e01f80d30212004c01d805f25fe013c94a4013807e00040698595211e165c02588050026336201fc11f0032034c084817f026213740d78093119601c417491cf00fe027401f8b21176a0102038c10901a605fc26e8071093e047c08480d302fe137409881af119616dc04280710cce18f42ea841700760ad4159833d23b902160698109025605fc26f815d039e01fe2ca818280e3034c0a8817f0361006606980c10c4604c408f801900e2034c06080ad02d205740c5869d0053034c3cb401981a60304311801901a6030408f807f00761a740fb401980fe00ec06981750262024c08f80290182188c04284150032050433f81d0810b136c0ce407f81a605cc0bd800b0036034c31180c080e3010c220406b85ee05b40bf815f0212137c1e188cf054a04ac0b4818b028a127c0c180ad0c46009c02e8bb5047e0106564804080bb02f40458fea804f13ac044810e803301c40e1401180fe00ec0138075009e04241e5806b0022182c047814100ba01c400c80850c4d023e03f90110c4d01ae008860b0076009c233804f00fe01e403a806b15b64ee41be81a504d604241144071811e0e7c038408f9e760e447a1405980b2023a035c07500fe013c08483cb00d6023e7248e5707023992035c04f021201d403f83cb00b100460278109018201ac03f862100ea0f2c008406b80ea01fc027810907960324027810900fe01ac03c8075079601b41db84f700761c440ce406b804e013c28e807f00f201ac055810c80d701fc03a804f02120f2c060861f0076009c28f851d071204e4080819f177a01ac169402780fe013c03c808f004e030428e86232066043609781a8804f023c03f8075009e04241e58026819303240868fb5077a3e4a086c36107563e7a064cfcd1f4a0e7c7df408f80fe01e40cd80e700ea013c08483cb00da0304062807f00f2066c073810d0192023c03a804f02120f2c3119009233a04fc1c180d681930434060807500fe013c064851d007601e40758311038e188c81981c5119e46a409e92ff23b9071e027807500fe04241e5851d00f204e4013819a827304e403641c5825a06a207fc2e701fe0f3a0e1cf451e960e0479e414182823dc47b483ab1efd05060a08f8f07363eca0a0c38107b23e6a00cc1ef03fa0502003c019000d05260a480068383417400341bda2ea001a09cc139000d06ee1618006812f025c00341b58666001a0d8cafd000d06a60e28006834f45b400340db81b6001a051c0a3000d067e8b58006833706d4003419389e6001a0c5c33b000d061625380068307096c003417f897e001a0bec4a3000d05de42b800682e31c34003415b90ca001a0a6c67b000d051692e800682872b4400341378856001a09ac183000d04c694d8006824b48e40034123a41e001a090c7c5000d047e8a68006823715740034117a1ca001a089d05f000d042629f800681fb153c00340df89f2001a06ac507000d034e280800681a314c400340cf8a16001a066c6b3000d03262a08006818b1ae400340c18ab6001a05dc559000d02d62aa8006814b154c00340a18aa2001a049c533000d01c61638f38809f001c027925d00fe01c472b870d1cca039c1c08e4880e3001c027925d00fe001c38680e700b3016472a83911c8d01661cf82c71c89013e8c5800724ba01fc38680e7009100d60b88174804f001c08d80271caa0d8472c4027873e0ef473340119cd639d41cf8e5c801f) (ReplayFast.packedGroup 6 0x3c06780d301aa432427b840f00da034c067911e801f04840698180800700bc001816f00f2006400781250382026c9448e0301d238d42dd830e801f033c0698003003201c406a800f01ce05bc01780250056447c7ab88db011500ae0338d7f009500660018019001e033c06680d501ce05bc03a816b01a6009402e82b500ae477c148802a804b033c06a80d30059006600780cf0032033406a80e7000605bc03c816b005e034c012802d8ae210fc0484025856a146c80481bf233a13dc06e8067007e19cc025400f800601e403a8165019e03541cc800f019a0094417807902d605940b780cf01aa0ad438881130a4a109c046402582d6033c069807900ea05940b780d5020e02ac0ff87e3270203dc29284910612025c0b08527027a0b4a007c0cf01aa04dc0c2851d270207fa001c0cf01a6037408880030162033c06a80d3005a027c1db84f7004a003a016c0cf0006034c0398025223e01da001c0cf01a60354073808f005a000c02681268007034c06780d501ce023c016806101a6033c06a80e7011e00b401780c50c42188c0b180030bae161c06780d3005a00c4087802f223e01dc33981cb02ce0bdc041857b262a09e402981b6809b033c06980d501ce023c06e804d019a0182026c0cf01aa10fa012c0cf01a6037401780d5014200940938f951a6a027c1e880ca804b035406780d301ba043c0888399085a00bc33980252392027c044806e804b01cc02686210c46031c0124081819e034c04280a500aa03c40cb8e55223e0202052c0d30205021606780d3010a17cc08240a1819e035406980a10ae20f2421f829f0102399a050c0cf01aa024c066809d836602ea04dc0fb0381020604083ad06f23962045cf8b1f5e0e047e34083810637bc0aa8cb68107020c1d683db1bd901be037808b1e860de47a3408b87a20eb47a6400f801e3f0c6a383ad1f51020e0418cb2810333241d58cc280df342468383ab1a15019e033806e806302040d540258006380c0d5802502c600c411391170f6a1b2c0dc408783120e04043407180be022a033c0a107020f647a3405785660ad419e91de805f033c06980d5005e015c0338071013e00b4090875f00aa15ec04d86211ca5026e1798f3908a63d02038c06700ae0354067807100ea026c8e4840f0aca443c169409b819e034c02e4091848e01b2038c0cf01a60354017805700ce043c038809d249e189c8c28d0280e301cc3d685a280cf026c02b80d501a6033c03880a500ce0242052c09d076d01c604d805701aa034c06780a50222043c27b807101ce166c08c92590c4d02962b385650136015c06780d501a6091c03680e70b36189c30d84f70445028679f83ab1e71026e02b80cf014205ac0b292ff0135028606780d3005a035404f80a080cf0594033806c80af033c0b780d500ae039c069808f005a02860178188811f043c03980b923b60064313405781aa033c04791c900ad024606780d300e1023e02b8089819e05bc08880b101aa0edc2b293b9021e0bdc5e18acc80af05bc067802f01a603740c4402f872a022401784490156015c06780d301ba0f6c1c08cc302ca02369c08388805f033c06980dd07b20e0472c808d019e0e0404480d301ba021c0b28ddb02d6023c2c98dcd005e397a047c0cf02de04840b280d501a617548b0809b0b6a16ec31480cd011e024416282c11dcd024625c8ed8811f03945328a67054229aa046c0cf01a6022406e83810862396a044c0cf01a6037404480cf072a01cc311814e811302240b580cf01a6037403c816f07b20e042fe86012512396406a80cf0279022e8558da90c550226067801901a6022406e83d907023eaa044c0cf00320e04069802d1cc5021e1ed8cc2810302041c083db19f1020667b83ad1e0d000e0018ccb075a39a2001ce5b0006061c73440038102021c0448003010a3f2c1eb8fbc800702242f9870f0006047c9dc408981023e1c2dc80871eea04d40a34087810234646a185950b72021c36d83b4810f024c2dc85950be61c3c15c8109000632bc1db80df1a62029431084571a9502060448d19010234f41b08d308103020406f91c90b9641d40fc4081810212a40438d4c81130de4734408795e25142040c3cb01020f22042c0d301aa04d41e580818aca04a2007c00f1a520de47cb4077831a06541ed83ad1ed900f6008803c809f188c0a140498092013c695839f1a71013e1eb83bf1f3101267dd8d41075a3e8a01ec04901820444027803d0216188403b80811cae0eb473240819a5a34fc2298d2280ef01dc0248111009e00f466283bf1ca901de0248111009e00f41eb839f1985013e068809323a1012602480f900b100f605a810901b900a68c58058803300a4311804f007a01dc00c816f00da1eb49c982d280ef013c03b407b801a0f2a03bc0190c4601cc00dc7ad003500f600c80dd0052035400c804f0c3e0334311807302de05ac03c803d056a1ca448782b30cd20a4c03c8075056a4e8439481ad188a243c2e4831303ae24bc9a6403d81aa178c04380cd01fa02842cc864f007a18da025c04b00ee0f641c08fa680ef3dac1d58f8880e30374039405d81ba01b2027c02901aa4d62025cfc102a63e5201fcf971f860e6c7bd403d811a024487b40298052188c024402991ca188c08580ad00524d6201bc3e107be01ea016d0ab0ac2)) (q (ReplayFast.packedGroup 5 0xbac067817f06222d3c0088063000e003c00980f30f0201142bd852b23f9004e545840914d9003e0008003036a03cc067817f00222d3c031819309d6009c06080d1016e02fc0978035096a44b41538b230c462b32003c0f3032619a417580cf0022275c41489b70696001c00a80d1025e12d4934864101c1001e3d9864516fe1f3c6789290800b000c06781b5000200141888193000e0bdc334800f02b6004c3ed904f002e005423f84ed0caa11447dc40178002000c0da80cf0622064c00382f7169e030c7fa8013a4c2005401182a127f9003e00180cf000a00445a78007018205fc27580270002024c06d8009027602bc46b8065002e4e0400280070006033c049819305ee030400080db003e002627580cf0022009c06c84750229001e00180cf018205f40bf84eb0022009c5a780d1016e02fc00385d30ba2188401980d1025e4e5a003c0d10006033c0088027169e02dc275817f000205dc05f809501860c4405693e3072a0eec89d80650432085409680eb02ae04cc25a90450bc619041a18655246a1f643ed87df0eda3ff4827870909a650242878695087a2732002c003036a00140038159060d001e004800680170abc1074007800606d404c86550016246c0918117000e10e44ae400b8132497c0b8895c80130cbc0544005800603340a640038012000c00280c1001e00ec0d1810b0c46050c5da90510015003e00085f3215a000400d400b807a04fc05940098006000400482df003200260048003007a00dc0078003008e004c01c800a8027000c002800f0216013c024400f80060004904910d03ed00260008003018205fc0668009001e004c0ba81a700b6006485580fe8033000c02c4013807a4a5402f8058801f068c056817900d21eaa004c003001242c40218f530017000c0be80c1000a00748b186232115002601e817b00723222002c003000a011c000911f000200f40608407088900160008005007a4e3c1e54005800200148a785f3230d001601e807a800304240698145000a0004004811f0762127c0048005023e0e2c84980d30ce9002600280d30012002c00981a28017001400480d30051002606980ad001e01b2003c2f305e2252a002c0cf023e028c005800502f605e400384db001202b402193f70339001e0858417008601fa002c0cf02fe06d403e8005077606c40a887e70082001a007c3bb0009002e067803b001606ec03580c0801700ec051811f019e002405691cf00162b32001c00f010a003c0018019019a020200cc019001e000c06780d5004a4d641c581bd010100960078003019e0354049809d0101006600780cf010e063a007c16f0006) (q (ReplayFast.packedGroup 3 0x1540058009000606d4003800501da08b40068015001e004410289b308da004c0288463132a008410880cf000219a41af906d0342099c3108191082a0b6437680e8802b05340014013800e001407680cd024a02f46c5400b801e004c1ab8009000606d400380050caa0d541a8899513460c044dd886f136a0a0c3228439023a31a4175800b1309004e0038849001e004c00392af0009004e0048003036a001c0088985024a26ec91a886f0fb24a844da4011800e23fc002400f82b2001a004c0070002048c3534007800606d400080f3000e00240ad4007800600040da80f303260bdc0018001036a03cc27580950326) (ReplayFast.packedGroup 1 0xe000c0da8009001e004432a800b13660014102800108da004c0288463132a00345858d89041e19a2006c0070caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31552 : (runProg 6 (evenMask 217) (s31552,get4 s31552 0) p31552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h46 h60 h63 h64 h76 h78 h80 h88 h90 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31552 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1009 20),Z5462,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1843,(R Z6470 u88 88),Z1843,Z1843⟩,⟨(R u120 Z2776 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4404,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1213 20),Z5715,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2089 45),Z6636,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3072 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z372,Z4651,Z372,Z372⟩,⟨(R u29 Z1473 29),(R Z6056 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2275 76),(R Z6826 u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3460,(R Z7637 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5208,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6312 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6984 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3707,Z7749,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1099,Z5525,Z1099,Z1099⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6508,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2871 120),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4506,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u90 Z1344 90),Z5774,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2157 u46 46),(R Z6700 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3206,(R Z7503 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u14 Z477 14),Z4777,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1496 93),Z6114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z6848 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3536,(R (R Z7665 u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z774 u80 80),Z5233,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3762,Z7779,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z5557,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z6550,Z1967,Z1967⟩,⟨Z2946,(R (R Z7442 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z299 u78 78),Z4531,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1368,Z5976,Z1368,Z1368⟩,⟨Z2198,(R (R Z6783 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3319,(R Z7551 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z539 76),Z4817,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1535 93),Z6148,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),(R Z6868 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3595,Z7693,Z3595,Z3595⟩⟩,⟨⟨Z936,Z5271,Z936,Z936⟩,⟨Z1799,(R Z6400 u64 64),Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7152,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3861,(R Z7805 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4352,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z5667,Z1187,Z1187⟩,⟨(R (R u39 Z1998 39) u47 47),Z6590,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z3041,(R (R Z7459 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z343,Z4568,Z343,Z343⟩,⟨Z1408,Z6008,Z1408,Z1408⟩,⟨Z2238,(R Z6806 u88 88),Z2238,Z2238⟩,⟨Z3375,Z7588,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z595 76),Z4854,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1591 93),Z6212,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3642,Z7721,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z993 20),Z5422,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1825,Z6432,Z1825,Z1825⟩,⟨Z2731,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2731,Z2731⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1015 20),Z5474,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1853,(R Z6478 u88 88),Z1853,Z1853⟩,⟨Z2785,(R (R Z7409 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z4469,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5723,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4668,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),(R Z6070 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2283 76),(R Z6831 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3465,(R (R Z7644 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5213,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7014 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,Z7756,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,Z5532,Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z6520,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z276,Z4515,Z276,Z276⟩,⟨(R u90 Z1349 90),Z5797,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2176,(R Z6719 u88 88),Z2176,Z2176⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7511 u64 64) u88 88),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z495 90),Z4799,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1500,(R Z6124 u88 88),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6854,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3547,(R Z7669 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5251,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,(R Z6356 u88 88),Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z7091,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3767,Z7785,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1154,Z5572,Z1154,Z1154⟩,⟨(R Z1973 u104 104),Z6560,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u90 Z2982 90),(R (R Z7446 u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u39 Z309 39),Z4535,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1376,(R Z5984 u88 88),Z1376,Z1376⟩,⟨Z2209,(R (R Z6787 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3325,(R Z7568 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z544 76),Z4824,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1556 29),Z6160,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6873 u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3615,Z7703,Z3615,Z3615⟩⟩,⟨⟨Z979,Z5279,Z979,Z979⟩,⟨(R Z1812 u103 103),Z6408,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2626,Z2626⟩,⟨Z3873,(R (R Z7817 u64 64) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4377,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),Z5675,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2031 39),(R Z6606 u104 104),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4595,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1412,Z6020,Z1412,Z1412⟩,⟨Z2242,(R Z6810 u104 104),Z2242,Z2242⟩,⟨Z3395,(R Z7605 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z605 76),Z4862,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1627 u16 16),Z6258,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6947 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,Z7734,Z3656,Z3656⟩⟩,⟨⟨(R u20 Z997 20),Z5443,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1829,Z6440,Z1829,Z1829⟩,⟨Z2754,(R Z7341 u88 88),Z2754,Z2754⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z5488,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R (R Z6490 u64 64) u88 88),Z1860,Z1860⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5738,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 Z2128 109),Z6664,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7489 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4702,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1488 93),Z6080,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6839,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3498,(R (R Z7651 u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5220,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7060 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3735,(R Z7770 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4219,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,Z5537,Z1119,Z1119⟩,⟨Z1936,(R Z6532 u64 64),Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z286,Z4519,Z286,Z286⟩,⟨(R u90 Z1355 90),Z5841,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2183,Z6766,Z2183,Z2183⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7522,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4804,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6132,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2356 109),(R Z6858 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3559,(R Z7676 u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5258,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,Z6366,Z1759,Z1759⟩,⟨(R u49 Z2590 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3810,(R Z7796 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4328,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z5654,Z1167,Z1167⟩,⟨(R u39 Z1978 39),(R Z6572 u104 104),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2999,(R (R Z7451 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u39 Z318 39),Z4547,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1384,Z5992,Z1384,Z1384⟩,⟨(R Z2214 u47 47),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3335,(R Z7575 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z548 76),Z4842,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6174 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2473,(R Z6893 u104 104),Z2473,Z2473⟩,⟨Z3619,(R Z7708 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z983 u84 84),Z5293,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),Z6416,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2660 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3878,Z7821,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4382,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1200,Z5691,Z1200,Z1200⟩,⟨(R u39 Z2037 39),(R Z6614 u104 104),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u60 Z3055 60),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z356,Z4601,Z356,Z356⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6030,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2250 60),Z6816,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3422,(R Z7617 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4870,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6963 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3677,(R Z7741 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z1001 20),Z5448,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1833,(R Z6450 u88 88),Z1833,Z1833⟩,⟨(R u120 Z2764 120),(R Z7362 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5497,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),Z6498,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2820 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4493,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u90 Z1335 90),Z5755,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2150,Z6680,Z2150,Z2150⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7496,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4772,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z6106,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3521,(R Z7655 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z767,Z5226,Z767,Z767⟩,⟨Z1729,(R (R Z6336 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,(R (R Z7775 u64 64) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4231,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5545,Z1140,Z1140⟩,⟨(R Z1946 u46 46),(R Z6540 u104 104),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2928 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4527,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1359 90),Z5962,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2187,(R (R Z6779 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u120 Z3310 120),Z7534,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z531,Z4811,Z531,Z531⟩,⟨(R u93 Z1528 93),(R Z6140 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩,⟨⟨(R Z908 u26 26),Z5263,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1763,Z6386,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z7138,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3830,(R Z7801 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4336,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z5661,Z1172,Z1172⟩,⟨(R u39 Z1989 39),Z6580,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u60 Z3009 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z331,Z4556,Z331,Z331⟩,⟨Z1395,(R Z6000 u104 104),Z1395,Z1395⟩,⟨Z2232,Z6799,Z2232,Z2232⟩,⟨Z3352,Z7579,Z3352,Z3352⟩⟩,⟨⟨Z557,Z4849,Z557,Z557⟩,⟨(R u93 Z1580 93),Z6198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3635,Z7712,Z3635,Z3635⟩⟩,⟨⟨Z988,Z5305,Z988,Z988⟩,⟨Z1821,Z6424,Z1821,Z1821⟩,⟨(R u49 Z2694 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3882,Z7840,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4399,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z1206 20),Z5708,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2045,(R Z6624 u104 104),Z2045,Z2045⟩,⟨(R u60 Z3062 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z363,Z4613,Z363,Z363⟩,⟨(R u76 Z1445 76),Z6046,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2269,(R Z6820 u88 88),Z2269,Z2269⟩,⟨Z3452,(R Z7632 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4887,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3688,(R Z7745 u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u20 Z1005 20),Z5455,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1837,(R Z6460 u88 88),Z1837,Z1837⟩,⟨(R u120 Z2772 120),Z7386,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1010 20),Z5464,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1847,(R Z6472 u88 88),Z1847,Z1847⟩,⟨Z2777,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z4414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1215,Z5718,Z1215,Z1215⟩,⟨(R u45 Z2096 45),Z6640,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4652,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1474 29),Z6058,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2277 76),(R (R Z6828 u64 64) u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3462,(R Z7641 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u14 Z688 14),Z5210,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1659,(R (R Z6314 u16 16) u80 80),Z1659,Z1659⟩,⟨Z2522,Z7002,Z2522,Z2522⟩,⟨Z3708,Z7751,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4207,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5526,Z1105,Z1105⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6512,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2877 120),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4507,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u90 Z1346 90),Z5777,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2158 u46 46),Z6704,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3207,(R Z7505 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4778,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u93 Z1497 93),Z6118,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6849,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3540,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨Z1737,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3763,(R Z7781 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,Z5566,Z1146,Z1146⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,⟨(R u60 Z2947 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨Z2199,(R (R Z6784 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z541 76),Z4819,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1553,Z6150,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6869,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3596,(R Z7697 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z941 20),Z5272,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1800,(R Z6402 u88 88),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7168,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3864,(R Z7806 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,Z5670,Z1192,Z1192⟩,⟨(R (R u39 Z1999 39) u47 47),Z6594,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3045,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z348 u103 103),Z4572,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1409,Z6012,Z1409,Z1409⟩,⟨Z2239,Z6807,Z2239,Z2239⟩,⟨Z3378,(R Z7589 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z599 76),Z4857,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1593 93),Z6218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7722 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z994 20),Z5424,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1826,Z6434,Z1826,Z1826⟩,⟨Z2734,(R Z7320 u88 88),Z2734,Z2734⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4025,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5475,Z1042,Z1042⟩,⟨Z1854,(R Z6480 u88 88),Z1854,Z1854⟩,⟨Z2787,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4470,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1267 29),Z5732,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4676,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1485 93),(R Z6072 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2286 76),Z6833,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3467,(R Z7645 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5215,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6322 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3719,(R Z7767 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4212,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5533,Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6524,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z277,Z4516,Z277,Z277⟩,⟨(R u90 Z1352 90),Z5805,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2177,(R (R Z6733 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7516,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4801,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u29 Z1502 29),Z6126,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),(R Z6855 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3551,(R Z7670 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5252,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6358,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z7106 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3771,(R Z7786 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,Z5575,Z1155,Z1155⟩,⟨(R Z1974 u104 104),Z6564,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u90 Z2990 90),(R (R Z7447 u16 16) u80 80),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u39 Z310 39),Z4536,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1380,Z5986,Z1380,Z1380⟩,⟨(R Z2210 u47 47),(R (R Z6788 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3328,(R (R Z7570 u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z545 76),Z4838,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6162,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6874,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3616,(R Z7705 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z980,Z5280,Z980,Z980⟩,⟨(R Z1813 u103 103),Z6410,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R (R Z7192 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3874,Z7818,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),Z5678,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2032 39),(R Z6608 u104 104),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3049 u124 124),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4596,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z6024,Z1413,Z1413⟩,⟨Z2244,Z6811,Z2244,Z2244⟩,⟨Z3412,(R Z7609 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z606 76),Z4863,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1628 u64 64),(R Z6262 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,Z7738,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z998 20),Z5444,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1830,Z6444,Z1830,Z1830⟩,⟨(R Z2757 u56 56),(R (R Z7342 u64 64) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5489,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z6492 u64 64) u88 88),Z1864,Z1864⟩,⟨(R u63 Z2805 63),(R (R Z7417 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z244,Z4488,Z244,Z244⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5741,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2136,Z6668,Z2136,Z2136⟩,⟨Z3158,Z7490,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z408 1),Z4704,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z6082,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z6840 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3506,(R (R Z7652 u88 88) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5223,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3737,(R Z7772 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,Z5540,Z1127,Z1127⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,⟨(R u49 Z2902 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z289,Z4520,Z289,Z289⟩,⟨(R u90 Z1356 90),Z5855,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2184,Z6769,Z2184,Z2184⟩,⟨(R u120 Z3304 120),Z7525,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z512,Z4806,Z512,Z512⟩,⟨(R u29 Z1509 29),Z6134,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R Z6859 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3561,(R (R Z7677 u64 64) u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5259,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,Z6368,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z7126,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3816,(R Z7797 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4332,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1169,Z5656,Z1169,Z1169⟩,⟨(R u39 Z1983 39),Z6574,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u39 Z320 39),Z4548,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1385,Z5994,Z1385,Z1385⟩,⟨(R Z2215 u47 47),(R Z6794 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3337,(R Z7576 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z550,Z4843,Z550,Z550⟩,⟨(R u29 Z1567 29),Z6182,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),(R Z6920 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3620,(R Z7709 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z984 u84 84),Z5296,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,(R Z6418 u104 104),Z1818,Z1818⟩,⟨(R u120 Z2666 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3879,Z7823,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4386,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z1202 20),Z5693,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2039 39),(R Z6616 u104 104),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u60 Z3056 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z357,Z4602,Z357,Z357⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6034,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2254 60),(R Z6817 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3424,Z7618,Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4871,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6296 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6971 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3680,(R Z7742 u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u20 Z1002 20),Z5449,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1834,(R Z6452 u88 88),Z1834,Z1834⟩,⟨Z2768,Z7364,Z2768,Z2768⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4195,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),Z5501,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u104 104),Z6500,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),Z4495,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u90 Z1337 90),Z5756,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2151,Z6690,Z2151,Z2151⟩,⟨(R (R Z3183 u46 46) u61 61),Z7498,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z455,Z4773,Z455,Z455⟩,⟨(R u93 Z1493 93),Z6108,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6845,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3527,(R (R Z7659 u64 64) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R Z771 u80 80),Z5228,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1730,(R (R Z6340 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2554 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3758,Z7776,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5549,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1948 u46 46),Z6544,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2933 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z296,Z4528,Z296,Z296⟩,⟨Z1360,Z5968,Z1360,Z1360⟩,⟨Z2188,(R (R Z6780 u16 16) u80 80),Z2188,Z2188⟩,⟨(R (R Z3313 u124 124) u127 127),Z7546,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),Z4814,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1530 93),Z6142,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6863,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3578,(R Z7689 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u90 Z926 90),Z5266,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1765,Z6388,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7139,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3854,(R (R Z7802 u64 64) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4343,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,Z5663,Z1173,Z1173⟩,⟨(R u39 Z1990 39),Z6582,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u63 Z3012 63),(R (R Z7456 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z332,Z4563,Z332,Z332⟩,⟨Z1396,Z6002,Z1396,Z1396⟩,⟨Z2235,Z6801,Z2235,Z2235⟩,⟨Z3353,Z7582,Z3353,Z3353⟩⟩,⟨⟨Z564,Z4850,Z564,Z564⟩,⟨(R u93 Z1581 93),(R Z6202 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6935 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3637,Z7715,Z3637,Z3637⟩⟩,⟨⟨(R u20 Z990 20),Z5419,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3883,(R Z7851 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z180,Z4400,Z180,Z180⟩,⟨(R u20 Z1207 20),Z5710,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z2056 u56 56),(R (R Z6626 u64 64) u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z3066 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z365,Z4614,Z365,Z365⟩,⟨(R u90 (R u76 Z1451 76) 90),Z6050,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨Z2270,(R (R Z6821 u88 88) u104 104),Z2270,Z2270⟩,⟨Z3455,(R Z7633 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4889,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R Z6975 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3691,(R Z7746 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z1006 20),Z5457,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1838,(R (R Z6462 u88 88) u104 104),Z1838,Z1838⟩,⟨(R u120 Z2773 120),Z7393,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4016,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1013 20),Z5466,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1848,(R Z6474 u88 88),Z1848,Z1848⟩,⟨Z2778,(R (R Z7405 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z200 1),Z4415,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1218 20),Z5719,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2107,Z6644,Z2107,Z2107⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4656,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1477 29),Z6062,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,Z6829,Z2279,Z2279⟩,⟨Z3463,(R (R Z7642 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5211,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z7004,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,(R Z7753 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4208,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5527,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6516,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4508,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u90 Z1347 90),Z5781,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2159 u46 46),(R Z6708 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3208,(R Z7506 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4779,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u93 Z1498 93),Z6120,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6850,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3542,(R Z7667 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5248,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z6350,Z1749,Z1749⟩,⟨Z2574,(R (R Z7080 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3764,Z7783,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),Z5567,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u104 104),Z6554,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2958 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z306,Z4533,Z306,Z306⟩,⟨Z1370,Z5980,Z1370,Z1370⟩,⟨Z2203,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2203,Z2203⟩,⟨Z3321,(R Z7556 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z542 76),Z4820,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),Z6154,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6871,Z2435,Z2435⟩,⟨Z3613,Z7698,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z943 20),Z5275,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1801,(R Z6404 u88 88),Z1801,Z1801⟩,⟨(R u113 Z2616 113),(R Z7169 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3866,(R (R Z7807 u64 64) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4374,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5673,Z1193,Z1193⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6600 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4583,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,Z6014,Z1410,Z1410⟩,⟨Z2240,Z6808,Z2240,Z2240⟩,⟨Z3392,(R Z7597 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z600 76),Z4859,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1604 u127 127),(R (R Z6236 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,Z7730,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z995 20),Z5425,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1827,Z6436,Z1827,Z1827⟩,⟨Z2743,Z7323,Z2743,Z2743⟩,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4027,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z6484 u88 88),Z1858,Z1858⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1278 u26 26),Z5733,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7486 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4687,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),Z6074,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2289 u124 124),Z6834,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3495,(R Z7646 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z5216,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6324 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3722,(R Z7768 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,Z5535,Z1116,Z1116⟩,⟨Z1924,Z6528,Z1924,Z1924⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z283,Z4517,Z283,Z283⟩,⟨(R u90 Z1353 90),Z5809,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R Z6736 u88 88),Z2178,Z2178⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7517,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4802,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6128,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2326 109),(R Z6856 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3553,(R Z7671 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5253,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z7107 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3773,Z7792,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4325,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,Z5579,Z1158,Z1158⟩,⟨Z1975,(R Z6568 u64 64),Z1975,Z1975⟩,⟨(R u90 Z2991 90),(R (R Z7448 u16 16) u80 80),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u39 Z315 39),Z4545,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1382,Z5988,Z1382,Z1382⟩,⟨(R Z2211 u47 47),(R (R Z6789 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3331,(R Z7571 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z546 76),Z4839,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1564 29),Z6164,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6875,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3617,(R Z7706 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z981,Z5283,Z981,Z981⟩,⟨(R Z1814 u103 103),Z6412,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 (R u20 Z2643 20) 60),(R (R Z7193 u16 16) u80 80),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩,⟨Z3875,Z7819,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,Z4379,Z139,Z139⟩,⟨(R Z1198 u88 88),Z5687,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2034 39),(R Z6610 u104 104),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z353,Z4599,Z353,Z353⟩,⟨(R u20 Z1418 20),(R Z6026 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2245 60),Z6813,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3417,(R (R Z7611 u64 64) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z607 76),Z4866,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6278,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6952,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7739,Z3672,Z3672⟩⟩,⟨⟨(R u20 Z999 20),Z5445,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1831,(R Z6446 u64 64),Z1831,Z1831⟩,⟨(R u120 Z2762 120),Z7353,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5492,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u104 104),Z6494,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7419 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z247,Z4491,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5745,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R Z6672 u64 64),Z2145,Z2145⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7494,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4769,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1490 93),Z6086,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6841,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3508,(R Z7653 u88 88),Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5224,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1712,(R (R Z6332 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3739,(R Z7773 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z5542,Z1128,Z1128⟩,⟨Z1940,Z6536,Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,Z4525,Z292,Z292⟩,⟨(R u90 Z1357 90),Z5954,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2185,Z6770,Z2185,Z2185⟩,⟨(R u120 Z3305 120),Z7532,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z524,Z4807,Z524,Z524⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6136,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2358 109),(R Z6860 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3572,(R (R Z7684 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z883,Z5261,Z883,Z883⟩,⟨Z1761,Z6378,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z7129 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3817,(R Z7799 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4333,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z5657,Z1170,Z1170⟩,⟨(R u39 Z1984 39),Z6576,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z328,Z4553,Z328,Z328⟩,⟨Z1388,Z5996,Z1388,Z1388⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,⟨Z3339,(R (R Z7577 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z551,Z4844,Z551,Z551⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6184,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6932 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3632,(R Z7710 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z985 u84 84),Z5298,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,(R Z6420 u104 104),Z1819,Z1819⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3880,Z7830,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4388,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1203,Z5696,Z1203,Z1203⟩,⟨Z2041,(R Z6620 u104 104),Z2041,Z2041⟩,⟨(R u60 Z3060 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z359,Z4603,Z359,Z359⟩,⟨(R u90 Z1440 90),(R (R Z6042 u16 16) u80 80),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u60 Z2256 60),(R Z6818 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3427,(R Z7622 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4874,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1639,(R (R Z6298 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R Z6972 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3682,(R Z7743 u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u20 Z1003 20),Z5452,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1835,(R Z6456 u88 88),Z1835,Z1835⟩,⟨Z2770,(R (R Z7376 u64 64) u104 104),Z2770,Z2770⟩,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4199,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5521,Z1095,Z1095⟩,⟨(R Z1870 u104 104),(R Z6502 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2867 120),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4496,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u90 Z1341 90),Z5768,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2152,Z6692,Z2152,Z2152⟩,⟨Z3195,(R Z7500 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z459,Z4774,Z459,Z459⟩,⟨(R u93 Z1494 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6846,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3528,(R (R Z7660 u88 88) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z772 u80 80),Z5229,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1734,(R (R Z6342 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3759,Z7777,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4233,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),Z5552,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1949 u46 46),Z6546,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2934 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4529,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1362,(R (R Z5970 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2189,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2189,Z2189⟩,⟨Z3317,Z7547,Z3317,Z3317⟩⟩,⟨⟨(R Z534 u12 12),Z4815,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 (R u90 Z1531 90) 93),Z6144,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R Z2381 u78 78),Z6864,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3589,Z7690,Z3589,Z3589⟩⟩,⟨⟨(R u90 Z927 90),Z5268,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u39 Z1770 39),Z6394,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2612 113),(R Z7145 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3859,(R Z7803 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4347,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,Z5665,Z1174,Z1174⟩,⟨(R u39 Z1993 39),Z6586,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 Z3017 63),(R (R Z7457 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z334,Z4564,Z334,Z334⟩,⟨Z1406,Z6004,Z1406,Z1406⟩,⟨Z2236,Z6803,Z2236,Z2236⟩,⟨Z3359,Z7583,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z593 76),Z4852,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1582 93),Z6206,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6936 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3639,Z7716,Z3639,Z3639⟩⟩,⟨⟨(R u20 Z991 20),Z5420,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1823,Z6428,Z1823,Z1823⟩,⟨(R u113 Z2713 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4401,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1209,Z5711,Z1209,Z1209⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,⟨(R u60 Z3067 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z366,Z4615,Z366,Z366⟩,⟨(R u29 Z1468 29),Z6052,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2272 76),(R Z6822 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3456,(R (R Z7635 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4892,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6977 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3704,(R (R Z7747 u64 64) u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u20 Z1007 20),Z5458,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1839,(R (R Z6464 u88 88) u104 104),Z1839,Z1839⟩,⟨(R u120 Z2774 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1014 20),Z5468,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1852,(R Z6476 u88 88),Z1852,Z1852⟩,⟨Z2780,(R (R Z7406 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z201 1),Z4416,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1225 u56 56),Z5720,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z2110 109),Z6648,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z380,Z4667,Z380,Z380⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6066,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u76 Z2281 76),Z6830,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3464,(R Z7643 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5212,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7011 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3716,Z7754,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4210,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5530,Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6518,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z270,Z4513,Z270,Z270⟩,⟨(R u90 Z1348 90),Z5796,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2161 u46 46),(R (R Z6716 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3209,(R Z7509 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z489 76),Z4782,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),(R Z6122 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6853,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3543,(R Z7668 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5249,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R Z6354 u88 88),Z1751,Z1751⟩,⟨Z2575,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2575,Z2575⟩,⟨Z3765,Z7784,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨Z1148,Z5570,Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z6556,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u90 Z2979 90),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z308,Z4534,Z308,Z308⟩,⟨Z1374,(R Z5982 u88 88),Z1374,Z1374⟩,⟨Z2204,(R (R Z6786 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3323,(R Z7567 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z543 76),Z4821,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1555 29),Z6156,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6872,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3614,Z7699,Z3614,Z3614⟩⟩,⟨⟨Z962,Z5278,Z962,Z962⟩,⟨Z1811,Z6406,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R Z7172 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3868,(R (R Z7816 u64 64) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4375,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),Z5674,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6604 u104 104),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4584,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1411,Z6016,Z1411,Z1411⟩,⟨Z2241,Z6809,Z2241,Z2241⟩,⟨Z3393,Z7603,Z3393,Z3393⟩⟩,⟨⟨(R u76 Z601 76),Z4861,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1606,Z6238,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3652,(R Z7733 u104 104),Z3652,Z3652⟩⟩,⟨⟨(R u20 Z996 20),Z5426,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1828,Z6438,Z1828,Z1828⟩,⟨Z2752,(R Z7332 u88 88),Z2752,Z2752⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z5479,Z1065,Z1065⟩,⟨Z1859,(R Z6488 u88 88),Z1859,Z1859⟩,⟨(R u63 Z2802 63),(R (R Z7412 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4475,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z5736,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4688,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1487 93),Z6078,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R Z6838 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3496,(R Z7649 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z724,Z5217,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z7020,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3733,(R Z7769 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,Z5536,Z1117,Z1117⟩,⟨Z1934,(R Z6530 u64 64),Z1934,Z1934⟩,⟨Z2893,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z285,Z4518,Z285,Z285⟩,⟨(R u90 Z1354 90),Z5838,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2182,Z6743,Z2182,Z2182⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7521 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4803,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u29 Z1504 29),Z6130,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),(R Z6857 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3555,(R (R Z7672 u64 64) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5256,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,Z6362,Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R Z7112 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3774,(R Z7795 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4326,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,Z5653,Z1161,Z1161⟩,⟨(R Z1976 u104 104),(R Z6570 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2993 u124 124),(R (R Z7450 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z317,Z4546,Z317,Z317⟩,⟨Z1383,Z5990,Z1383,Z1383⟩,⟨(R Z2212 u47 47),(R (R Z6791 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3333,(R Z7572 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z547 76),Z4840,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1565 29),(R Z6168 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2467,(R (R Z6886 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3618,(R Z7707 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z982,Z5292,Z982,Z982⟩,⟨Z1815,Z6414,Z1815,Z1815⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z7195 u16 16) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3876,Z7820,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4380,Z141,Z141⟩,⟨(R Z1199 u88 88),Z5688,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2035 39),(R Z6612 u104 104),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z3054 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z354,Z4600,Z354,Z354⟩,⟨(R u60 Z1420 60),(R Z6028 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),Z6815,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3420,Z7612,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z611 76),Z4869,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6280,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6959 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R Z7740 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z1000 20),Z5447,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1832,(R Z6448 u64 64),Z1832,Z1832⟩,⟨(R u120 Z2763 120),(R Z7354 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z5494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u104 104),Z6496,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2817 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4492,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1293 93),Z5754,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z6676,Z2146,Z2146⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7495,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4770,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1491 93),Z6088,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3512,(R Z7654 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5225,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1723,(R (R Z6334 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3741,(R Z7774 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4228,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z5544,Z1139,Z1139⟩,⟨Z1943,(R Z6538 u104 104),Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4526,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1358 90),Z5960,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2186,(R Z6771 u104 104),Z2186,Z2186⟩,⟨Z3306,Z7533,Z3306,Z3306⟩⟩,⟨⟨Z529,Z4808,Z529,Z529⟩,⟨(R u93 (R u90 Z1527 90) 93),(R Z6138 u104 104),(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u109 Z2360 109),(R Z6861 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3574,(R (R Z7687 u64 64) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z896 20),Z5262,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1762,Z6382,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z7137 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3823,(R Z7800 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4334,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z5658,Z1171,Z1171⟩,⟨(R u39 Z1987 39),Z6578,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7454 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z329,Z4555,Z329,Z329⟩,⟨Z1394,(R Z5998 u104 104),Z1394,Z1394⟩,⟨Z2225,Z6796,Z2225,Z2225⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩,⟨⟨Z555,Z4847,Z555,Z555⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6188 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2484 u80 80),(R (R Z6933 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3633,(R (R Z7711 u64 64) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z986 u84 84),Z5301,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1820,Z6422,Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3881,(R Z7832 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4395,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1204,Z5700,Z1204,Z1204⟩,⟨Z2043,(R Z6622 u104 104),Z2043,Z2043⟩,⟨(R u60 Z3061 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z360,Z4604,Z360,Z360⟩,⟨(R u90 (R u76 Z1442 76) 90),(R (R Z6044 u16 16) u80 80),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u60 Z2259 60),(R Z6819 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3451,(R Z7629 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z615 76),Z4883,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6300 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6973 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3684,(R Z7744 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u20 Z1004 20),Z5454,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1836,(R Z6458 u88 88),Z1836,Z1836⟩,⟨(R u120 Z2771 120),Z7377,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨Z1098,Z5522,Z1098,Z1098⟩,⟨Z1871,(R Z6504 u104 104),Z1871,Z1871⟩,⟨(R u120 Z2868 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z263,Z4505,Z263,Z263⟩,⟨(R u90 Z1342 90),Z5769,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2156,Z6696,Z2156,Z2156⟩,⟨Z3205,(R Z7501 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u14 Z466 14),Z4775,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1495 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6847 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,(R (R Z7662 u88 88) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z773 u80 80),Z5230,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,(R (R Z6344 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3761,Z7778,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4235,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),Z5554,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,Z6548,Z1960,Z1960⟩,⟨Z2942,(R (R Z7441 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z298 u78 78),Z4530,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1363,Z5974,Z1363,Z1363⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3318,Z7548,Z3318,Z3318⟩⟩,⟨⟨(R Z536 u12 12),Z4816,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u90 Z1533 90) 93),Z6146,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨(R u109 Z2409 109),Z6865,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,Z7691,Z3591,Z3591⟩⟩,⟨⟨(R Z932 u84 84),Z5270,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,(R Z6398 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z7146 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3860,(R Z7804 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4350,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z5666,Z1186,Z1186⟩,⟨(R u39 Z1996 39),Z6588,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u63 Z3018 63),(R (R Z7458 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z340,Z4567,Z340,Z340⟩,⟨Z1407,Z6006,Z1407,Z1407⟩,⟨Z2237,(R Z6805 u64 64),Z2237,Z2237⟩,⟨Z3373,(R Z7587 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z594 76),Z4853,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1590 93),Z6210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3641,Z7720,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z992 20),Z5421,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1824,Z6430,Z1824,Z1824⟩,⟨(R u113 Z2719 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4402,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z1212 20),Z5712,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2084 45),Z6632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3068 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z369,Z4616,Z369,Z369⟩,⟨(R u29 Z1469 29),(R Z6054 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,(R Z6823 u88 88),Z2273,Z2273⟩,⟨Z3458,(R Z7636 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4896,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6310 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6980 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3706,Z7748,Z3706,Z3706⟩⟩,⟨⟨(R u20 Z1008 20),Z5459,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1840,(R Z6468 u88 88),Z1840,Z1840⟩,⟨(R u120 Z2775 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31552 ok31552)
