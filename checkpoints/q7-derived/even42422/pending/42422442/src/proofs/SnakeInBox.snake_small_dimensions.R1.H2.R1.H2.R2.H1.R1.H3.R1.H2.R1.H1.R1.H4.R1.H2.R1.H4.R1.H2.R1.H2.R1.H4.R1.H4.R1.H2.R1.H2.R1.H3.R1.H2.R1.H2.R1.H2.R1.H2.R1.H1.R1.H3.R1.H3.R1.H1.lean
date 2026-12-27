import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 135251742343224) (lf 57349)) (node (lf 11611234443) (lf 774706000279355408) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1117015864970575924) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 1044949472155336716) (lf 7047274569) (lf 7047274569))) (node (node (lf 1138699) (lf 3449251) (lf 1107999870830952518) (lf 1138699)) (node (lf 97318524526761) (lf 1008916274136809488) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027423944) (lf 1135043459901522006) (lf 14027423944) (lf 14027423944)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 783718705078321192) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 8264916056523206393896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346977352) (lf 882795697320525860) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14020088513050675347516) (lf 96767090032662) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414894044026257412) (lf 136351656992822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564831) (lf 1117002670293975084) (lf 1564831) (lf 1564831)) (node (lf 827427) (lf 792723703497785352) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 1044925280483213348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 873787397950750852) (lf 3375445) (lf 129756332163180) (lf 873787397950750852)) (node (lf 130304007577771) (lf 963862685005709328) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747592) (lf 9298077847537477845046) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 8559964868217642598414) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 89620801110032) (lf 1108013059601662040) (lf 42334217707533)) (node (lf 16308953267) (lf 6346436652957855711262) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 1098963530357309448) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 936839991890591764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 14429642899) (lf 14429642899)) (node (lf 1007679) (lf 7527136365566029725736) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715)) (node (lf 2072825) (lf 7305793441184017317910) (lf 2072825) (lf 2072825))) (node (node (lf 30239724199943) (lf 136352327295040) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 9297969756748374245422) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 891809492369981448) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1044925280483475492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 108857557303352) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 864786790262095888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 1117004870659440704) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824868412175078228012) (lf 8707610878401625505806) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080497671) (lf 116561319460880) (lf 2080497671) (lf 2080497671)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 738675560569667598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 936856484565254164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 1135014320024813612) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1135043456814514216) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 127553751547960) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 1044949472826425366) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 1008918479804039244) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 1117004869451481134) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 9002893888271801679880) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 91265371144230) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 114362363347012) (lf 4765048839)) (node (lf 131403519221927) (lf 864791188308672528) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1117015866312753224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909359) (lf 882783598196326414) (lf 909359) (lf 909359))) (node (node (lf 3422740499) (lf 810737553727979550) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 9298023791147809767454) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 85222083723284) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 738672806019235862) (lf 16577880279) (lf 16577880279))) (node (node (lf 1843359) (lf 963869287243235380) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1071965573368102982) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 8781397866791225835556) (lf 3178765) (lf 3178765))) (node (node (lf 97318121808009) (lf 136353804476502) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821732469624815622) (lf 1116992775226048564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 936831195260567564) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 114360350081062) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3457353) (lf 1044942877501489220) (lf 548871)) (node (lf 15771984011) (lf 900806791724777488) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 7527136373262611120182) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 7231790287708884205582) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3391869) (lf 9003056051943247773766) (lf 9597722763)) (node (lf 97318457409704) (lf 136353132675088) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728595) (lf 698140414741495816) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 936831195797438484) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 900812295390167080) (lf 14295670933) (lf 14295670933)) (node (lf 31339772813353) (lf 1116988376374165544) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007709) (lf 1044925283906158628) (lf 1007709) (lf 1007709)) (node (lf 16980549869) (lf 96767090294806) (lf 16980549869) (lf 16980549869))) (node (node (lf 99517145063557) (lf 900825489529700416) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 8265096202707324796972) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 738665111585325064) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8707745998485074772004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 127555160834136) (lf 2483101701)) (node (lf 103915728511141) (lf 810742494416699408) (lf 103915728511141) (lf 103915728511141)) (node (lf 876619) (lf 8265105215404137693238) (lf 876619) (lf 876619)) (node (lf 15906726059) (lf 9076473702282449567758) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 95668450738192) (lf 9076870070726705397868) (lf 112711552835717)) (node (lf 29140480991253) (lf 1116985077168144414) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 747682759690207244) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 96766955814932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100615985488019) (lf 900814494413422636) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 7822320299542938452008) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 107763951951940) (lf 1810525) (lf 1810525)) (node (lf 2040001) (lf 8707745990788493377558) (lf 2040001) (lf 2040001))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 9297978763947629002798) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1071953477465128968) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 882802295128490022) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13959364664) (lf 13221666949)) (node (lf 1433647) (lf 1008901980485435408) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1117009268706017344) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 891809492772634638) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10604372106) (lf 123151745310736) (lf 10604372106) (lf 10604372106)) (node (lf 846776247694688404) (lf 1116991674238009374) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106587207) (lf 882790748645785614) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684411689229664310) (lf 9002902902068126203924) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 156136825651220) (lf 954858789453594670) (lf 156136825651220) (lf 156136825651220)) (node (lf 499765) (lf 7822203208151649861676) (lf 499765) (lf 499765)) (node (lf 1135030266232471756) (lf 891820488761327684) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3350935) (lf 1098960780235833366) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 1135019269370642508) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 9298113871936450363438) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 7305793449980110340134) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541129293829) (lf 3457393) (lf 1098992671441977412) (lf 22541129293829)) (node (lf 131403384971431) (lf 1008906378532012048) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698375) (lf 1117009269511323724) (lf 7449698375) (lf 7449698375)) (node (lf 131407344877742) (lf 936857583674245134) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 954852741804097566) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1117004868377739294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1071941933398343700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 8560027923010472411158) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 1008913530995081268) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 127553751547992) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 891809494249029668) (lf 3457297) (lf 3457297))) (node (node (lf 792726454291169416) (lf 1135024762163740739) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 126457260597442) (lf 7896071253637961613364) (lf 126457260597442) (lf 126457260597442)) (node (lf 6912794663) (lf 792724803277864972) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 1098992669428711462) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 114362498285638) (lf 1204357)) (node (lf 59926403915789) (lf 136350045290512) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1116998272918487094) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 6051207674188580175886) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 3506557) (lf 127557308317784) (lf 13624270987)) (node (lf 1466419) (lf 136353669611536) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 85221278416904) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 7231862348601457147924) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30238650327047) (lf 954870334661230632) (lf 30238650327047) (lf 30238650327047)) (node (lf 1405158271937331240) (lf 1116991674909098024) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 12765696389844770111562) (lf 1107975678689460260) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16980484285) (lf 1098975076168925206) (lf 16980484285) (lf 16980484285))) (node (node (lf 125906229502117) (lf 954870336271843392) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 1117010366875484204) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 747672308692598792) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 8560181053094384680996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 135251742343256) (lf 4630618117)) (node (lf 130304812916909) (lf 918828887084204048) (lf 130304812916909) (lf 130304812916909)) (node (lf 1053954476615417994) (lf 1135043457754038326) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1071986469458493610) (lf 936838891976294414) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112161729912964) (lf 105564055535632) (lf 112161729912964) (lf 112161729912964)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 882790748511567884) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1044931880506163220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419851410) (lf 954857684640038947) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 1117004869048827944) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 127555161251944) (lf 794717) (lf 794717)) (node (lf 138555109933248) (lf 936857584211116054) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 127005875314855) (lf 963880284506996808) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926090784102505085681668) (lf 7896071250339426730030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 114358336552968) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 1044931881714122790) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 130849266401336) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 864790088797028368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960662733) (lf 9298122889031309770816) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598604) (lf 1071953477867782158) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 16644595728) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 8264961087021922041886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 1098992668220751892) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1288081172555022350) (lf 136352529498158) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1024061) (lf 6715425585324827770924) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 1044942876092203076) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 9076897045045469675542) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 1008922871206674499) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 1117015864567922734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1071971069651173384) (lf 15369543845) (lf 15369543845)) (node (lf 3211577) (lf 8707745999584586399782) (lf 3211577) (lf 3211577)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 1107993268392230980) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 918839882200645648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262754990112838) (lf 9298167931624653324364) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 202317522370664) (lf 8781541969884674048014) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7748434236364146507923) (lf 136350045331486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 8265105202209998159902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 85222217941014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130805) (lf 7305658333195195957270) (lf 16712130805) (lf 16712130805))) (node (node (lf 1351843) (lf 864791194952532022) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 7527136367765052981292) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1071986464089030764) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 1062946280089419812) (lf 3195157) (lf 3195157))) (node (node (lf 1044931881915957384) (lf 136354475827296) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 114361021595660) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 107763951239224) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1071965574777389126) (lf 1335435)) (node (lf 11068532865973856059404) (lf 864783491727163408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 1117002670965063734) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 7231799294908138962958) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140957195) (lf 98966985793588) (lf 135253889826904) (lf 1140957195)) (node (lf 12282405043) (lf 1135024762163740688) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 85221278679048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 792724803814735892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777044238822162438) (lf 1008913530189774888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499755) (lf 7822239234749645635624) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 2023615) (lf 114359276077078) (lf 2023615) (lf 2023615))) (node (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581233) (lf 6715425586424339398702) (lf 1581233) (lf 1581233)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1062963872275464228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 114362363183160) (lf 9463472261)) (node (lf 130303739076749) (lf 136350984929296) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 9298059838636526469184) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389501005) (lf 7305658328797149446158) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080514063) (lf 109955995164688) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593337364) (lf 6641611579735509680158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1062934733606715404) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 891794094777892884) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220745) (lf 1008913530458210348) (lf 1220745) (lf 1220745)) (node (lf 1400987) (lf 1117009267095404584) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 135251742646390) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 8781541974282720559126) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583082487970) (lf 1135017070347386952) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 117111747322053) (lf 7896107279136445759534) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 7305793433487435923464) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1107982276497424422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 891820484265033796) (lf 2617368583)) (node (lf 97318524510375) (lf 963869282075574288) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 7822338331533634011208) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 891790796243009550) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 149534722342920) (lf 756694358199435294) (lf 149534722342920) (lf 149534722342920)) (node (lf 65425170178103) (lf 7822284265248361283614) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038389123694614) (lf 698140415546802196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 1098959680724205588) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095695) (lf 864790088797028387) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 114362497851462) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 136353670520916) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839069255) (lf 7527091336166825705524) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 792714907673067532) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 891803991590617126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520453) (lf 3252619) (lf 1044949476047650886) (lf 11342520453)) (node (lf 8781442908838841073806) (lf 136352327270416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1504262754990080014) (lf 9298167936022699835476) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 1990771) (lf 1071971070053826574) (lf 1990771) (lf 1990771))) (node (node (lf 3556941829) (lf 1134996726899245086) (lf 3556941829) (lf 3556941829)) (node (lf 135801968320663) (lf 9298167906335885885470) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 1062934734277804054) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437736) (lf 8707610882799672016918) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1116998272247398444) (lf 12819292319) (lf 12819292319)) (node (lf 1843409) (lf 1108016360619688046) (lf 1843409) (lf 1843409)) (node (lf 3211543) (lf 882795691481956388) (lf 3211543) (lf 3211543))) (node (node (lf 3154468875) (lf 1135030264486920288) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 9298077846437966217268) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 114358604988428) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 127555160834104) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 891820490170613828) (lf 155653)) (node (lf 15772000427) (lf 810734797835190288) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 9298167918430513791028) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 9076861010750892507148) (lf 7047028777) (lf 7047028777))) (node (node (lf 1006739467) (lf 3187075) (lf 1044943972181147718) (lf 1006739467)) (node (lf 106114751783085) (lf 136352864206864) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097868) (lf 1135043460572610656) (lf 15034097868) (lf 15034097868)) (node (lf 16443662547) (lf 9076870019049658892302) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 810740302842593320) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1116987276862521384) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549291054346960968) (lf 891802896575283236) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14020088513050675216444) (lf 882802294054748182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413531813) (lf 136351656206390) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 738665109437841416) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 1098968476816965668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3391829) (lf 130855843790958) (lf 1089541)) (node (lf 95119232770189) (lf 1008898681950502928) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 8265096208204882935862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742763) (lf 8707538820807587446798) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167751181) (lf 107212987154448) (lf 1108015258624950360) (lf 5167751181)) (node (lf 16308920467) (lf 7084306415907579953182) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1107970729612066824) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706483601589) (lf 747678907909849108) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282224791) (lf 810742501865848876) (lf 12282224791) (lf 12282224791)) (node (lf 417835) (lf 8265006128515753967656) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 2072801) (lf 936856484699471894) (lf 2072801) (lf 2072801))) (node (node (lf 56628540203047) (lf 136352529645632) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 114361021562888) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8707908128071660404772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 1044943972181000248) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 900815587817930768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 9298077853035035983936) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 8781397854696597929998) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154370575) (lf 117653515821072) (lf 3154370575) (lf 3154370575)) (node (lf 103915996881045) (lf 7527082316872943042590) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 936857584076898324) (lf 2023543) (lf 2023543))) (node (node (lf 4093812749) (lf 819750800632234030) (lf 4093812749) (lf 4093812749)) (node (lf 532541) (lf 6641611587432091074604) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 129752774836280) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 1107999867609726998) (lf 3293443) (lf 3293443))) (node (node (lf 22542605918217) (lf 136353133387852) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 9298077843139431333934) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 936857583271591944) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 1044926379994841126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1044949475913433156) (lf 1122313)) (node (lf 105015240155279) (lf 900819985864507408) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 9298167929425630068808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 8560172033800502018062) (lf 7449960495) (lf 7449960495))) (node (node (lf 10109185075051545919507) (lf 819744752982736926) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 65424633159703) (lf 8265042151815214858270) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 891797948303196180) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880247) (lf 7231862349700968775702) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843393) (lf 1008905279020367907) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 7527091331768779194412) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 13959913560) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 9002758795676143108132) (lf 3195149) (lf 3195149))) (node (node (lf 128104984289445) (lf 136353803845699) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 9297978767246163886132) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 792723703766220812) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 1044949473900167206) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 1062957276011003972) (lf 286739)) (node (lf 8633859947400709554314) (lf 918821190502694928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 7822284278442500816950) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 7305577264003856629774) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476770955) (lf 3416479) (lf 9076843028238220197958) (lf 11476770955)) (node (lf 105564995961004) (lf 1135019264605519888) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 738675560167014408) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 8559964871516177481748) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 918826693899681832) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558569) (lf 7379508369780556333096) (lf 35737953558569) (lf 35737953558569)) (node (lf 778315) (lf 1062939682415673380) (lf 778315) (lf 778315)) (node (lf 16980549853) (lf 1044931880640380950) (lf 16980549853) (lf 16980549853))) (node (node (lf 125906229469349) (lf 918839888039215168) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028284) (lf 1117009267363840044) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 8781532974780047196196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 129754184122456) (lf 4630585349)) (node (lf 97318390243469) (lf 819749693805658128) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 9298122883533751631926) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 738668407972724750) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 107214061027344) (lf 9076897092324469669996) (lf 94567463469188)) (node (lf 64324987412501) (lf 6641602572536254922782) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 96767426265100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 891809493175287828) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118208171532435) (lf 900827139401121836) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7896107275837910876200) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 108863463579718) (lf 6510321749) (lf 6510321749)) (node (lf 1843393) (lf 8781532967083465801750) (lf 1843393) (lf 1843393))) (node (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1098975075229401096) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 891809494383247398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 127557308317752) (lf 13221798021)) (node (lf 25841409253391) (lf 136351119163408) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 9298113881832055013440) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590573) (lf 114361021612046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11678113930) (lf 123158389325840) (lf 11678113930) (lf 11678113930)) (node (lf 1098981675319574692) (lf 9297969747952281223198) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426915254343) (lf 891797947900542990) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684411689229533238) (lf 114359142121492) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 156136825651212) (lf 954870335063883822) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 891820486613844036) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8707908120375079010326) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 963886879429279828) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 8265105211006091182126) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 114358336815112) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 936856485773213734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 1044942872669519940) (lf 40134926016521)) (node (lf 131403384971407) (lf 136351656099856) (lf 131403384971407) (lf 131403384971407)) (node (lf 5033746447) (lf 8265105227498765598796) (lf 5033746447) (lf 5033746447)) (node (lf 7449976937) (lf 891790797451083790) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013723795) (lf 963877533244899358) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 9298077834343338311710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 738675561106538518) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 792724803948953622) (lf 16577650871) (lf 16577650871))) (node (node (lf 319523) (lf 136351522775092) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 1116992774689177644) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 129752774836312) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490065) (lf 114361021792292) (lf 3490065) (lf 3490065))) (node (node (lf 1044931881915957412) (lf 1135024766928781398) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1035945575462789314) (lf 8265006135112823734324) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 7231871351402665394188) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 1044926379995103270) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 108863463030854) (lf 1335429)) (node (lf 11068316684945203691532) (lf 1134993975837704208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 9298023804341949300790) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 6124994650483552600078) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624500363) (lf 3539325) (lf 129756331606104) (lf 13624500363)) (node (lf 3691421747) (lf 1135023662652096528) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 882790748243132424) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 7305649324896429572116) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832447049751) (lf 963862685005709347) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937314856) (lf 9297969753449839362088) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1827037) (lf 96768164585510) (lf 1827037) (lf 1827037)) (node (lf 1139544861982818492) (lf 1107982275423682582) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8412526040113757855906) (lf 963875879145439267) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 1117015864433705004) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 7231871349203642138632) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 9002902910864219226148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 1099008063262589036) (lf 2483200005)) (node (lf 130304007577741) (lf 954857684640038928) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 105557613084688) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 891797947766325260) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1071953478270435348) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237141) (lf 954857689941966892) (lf 1237141) (lf 1237141)) (node (lf 1564827) (lf 9298077839840896450600) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 129754184507500) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 891795195497594902) (lf 3162371) (lf 3162371))) (node (node (lf 127005875364007) (lf 1008916280780783688) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8265006131814288850990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 74772696727560) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 1062946280223637542) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 135247849783352) (lf 2617319431)) (node (lf 11142328842320922066958) (lf 900818886352863248) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121510062301325) (lf 1117015865775882304) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598572) (lf 1098975075632054286) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1224988445433233416) (lf 138549404860432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098981675319459988) (lf 1116992773749653534) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038939215151174) (lf 1062934733740933134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538359) (lf 1044916484390453268) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1288081174635470870) (lf 1135014320159031342) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559221) (lf 7084360466799689891884) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1062957274601717828) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 792724804888477732) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 9298167915131978907694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1044909887320686600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277113) (lf 8781532975879558823974) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205152082650513412) (lf 3309941) (lf 9003074065242245660740) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 954868679756480528) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504253957554880526) (lf 1135043459230433356) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 24696963180) (lf 9076689875064563744782) (lf 24696963180) (lf 24696963180))) (node (node (lf 1220629) (lf 136350381883422) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 1117010365935960094) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 882790749182656534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 936839992024809494) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1099008061853302892) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1071953479344177188) (lf 3277077) (lf 3277077))) (node (node (lf 1044931881915941000) (lf 1135030259721961507) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259987013) (lf 1117002670830846004) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 96766419206156) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 108863462883384) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1107994371796418630) (lf 1597579)) (node (lf 11068532865973856010252) (lf 900812289282998288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249747652) (lf 7896125297933001785398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 7305586271203111387150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140957189) (lf 100066497421366) (lf 1062977069367787624) (lf 1140957189)) (node (lf 12148170899) (lf 136354475016208) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1044920334828765192) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 747678905762365460) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84023517546408279781031942) (lf 136350717468712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1007677) (lf 8264961092519480180776) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 114360350629926) (lf 1827027) (lf 1827027)) (node (lf 1958111) (lf 82469278122006) (lf 1958111) (lf 1958111))) (node (node (lf 1368103) (lf 1008911876090257472) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 7084360467899201519662) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 9002758780282980319240) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 1071971071530221604) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 1071964470836232248) (lf 10000343173)) (node (lf 130304812884109) (lf 1135001672419213328) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249052438445024641036) (lf 7822338327135587500096) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389500973) (lf 936839991487938574) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154255887) (lf 109964249595920) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025196665124454420) (lf 7084333437505344225310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364932) (lf 1071941932861472780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 114359141859348) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10067542152) (lf 136350985904172) (lf 10067542152) (lf 10067542152)) (node (lf 855787295240175770) (lf 8265105207707556298792) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761933) (lf 107762541953080) (lf 761933) (lf 761933)) (node (lf 3227907) (lf 9002902903167637831702) (lf 3227907) (lf 3227907))) (node (node (lf 1035927981128999074) (lf 954875284275494988) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 8265042160611307880494) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 936856483759947784) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 882796790993584166) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 8560181070686570725444) (lf 4764852231)) (node (lf 97318524510351) (lf 1008905279020367888) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 114358739206158) (lf 1957999) (lf 1957999))) (node (node (lf 149534722326536) (lf 774708756708950046) (lf 149534722326536) (lf 149534722326536)) (node (lf 31339772698647) (lf 7896071241543333707806) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 738675560972320788) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440087) (lf 9076861015148939018260) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14966579343) (lf 864790095440904244) (lf 14966579343) (lf 14966579343)) (node (lf 16980091061) (lf 1116991675177533484) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 108862053744710) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 936839992964333604) (lf 3260681) (lf 3260681))) (node (node (lf 97318121824393) (lf 1135023665269669972) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912925767) (lf 7822239241346715402292) (lf 6912925767) (lf 6912925767)) (node (lf 7047274567) (lf 666609716570521612) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 8560181054193896308774) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490004101) (lf 3277175) (lf 1062963874557165638) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 1135012667535654928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879004368910) (lf 1135043459767304276) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7986913395) (lf 1098992667818098702) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 1134993975838007326) (lf 5704687637) (lf 5704687637)) (node (lf 855784546461073558) (lf 1135043456143425566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565960) (lf 747687708499165220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 8781397859094644441110) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 1008906383028650038) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564855) (lf 9298023798844391161900) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 792710509358055432) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 891802890870915108) (lf 3277079) (lf 3277079))) (node (node (lf 7181033515) (lf 138555109433468) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 8265096207105371308084) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 936856484028383244) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 129754184122424) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 114362364067908) (lf 155655)) (node (lf 11745452171) (lf 819741997224149008) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098123517960) (lf 1135043457619820596) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282128667113555558440) (lf 6124985643284297842702) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3219847) (lf 1071965570348023878) (lf 2885787659)) (node (lf 106114751783081) (lf 963882476215304208) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034097864) (lf 698136016694919176) (lf 15034097864) (lf 15034097864)) (node (lf 16443662515) (lf 792716007721582612) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 819747502097350696) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 114360216412196) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 891809493309505558) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119098552453) (lf 1135007172595253302) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 7231862342004387381256) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 1107975676205924388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3359063) (lf 134154378674292) (lf 872488965)) (node (lf 130303739125925) (lf 136350716461072) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1117009268034928694) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8781325797102559870990) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 92369915805712) (lf 1108019656671527000) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 7379454321087469649950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 698139315498287116) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028053) (lf 8560036929110215540756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429708439) (lf 819749701120606252) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025017898) (lf 1116998271978962984) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1663131) (lf 11812429880) (lf 1663131) (lf 1663131)) (node (lf 2072769) (lf 882787996242837526) (lf 2072769) (lf 2072769))) (node (node (lf 56628003266567) (lf 1135012670153392192) (lf 56628003266567) (lf 56628003266567)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 96766150770696) (lf 1597603) (lf 1597603)) (node (lf 3260711) (lf 9076861023945032040484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 1098987168514752568) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 954858784151683088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 96766553161742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 117660831105040) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 7822230222052832739358) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 96767426281486) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 65428660084791) (lf 891794095985967124) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 156134677839884) (lf 864786796906020910) (lf 156134677839884) (lf 156134677839884)) (node (lf 8389140541) (lf 6715398563727063498796) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 130852286480440) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 1044917583902081046) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 136353132675139) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 8265096203806836424750) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 891787498916200456) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 1071947978161717286) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 1062963874422947908) (lf 22541129293831)) (node (lf 131403519221903) (lf 954863182198259728) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1135043458961997896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 8781532962685419290638) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 1117002669354450974) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 1044920335634071572) (lf 135804653068439) (lf 135804653068439)) (node (lf 135805995245751) (lf 7305649325995941199894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033958558) (lf 1008905283517022260) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 7822239236948668891180) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 127557308735592) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 96768029556772) (lf 3375377) (lf 3375377))) (node (node (lf 128104447385737) (lf 136353804738646) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 7527136372163099492404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 7231862344203410636812) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 1062963872409681958) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 1071964475265761348) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 954849988058529808) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7896071254737473241142) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 936830095883141134) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3441021) (lf 9076861042636729712710) (lf 13624254603)) (node (lf 105564995961000) (lf 963886874261880848) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430150867) (lf 747682759421771784) (lf 14430150867) (lf 14430150867)) (node (lf 1108019665060905138) (lf 6125057704176870785044) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1237015) (lf 918841537642201128) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 7527082322370501181480) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007711) (lf 1071946881670430756) (lf 1007711) (lf 1007711)) (node (lf 16980549821) (lf 1062946279149895702) (lf 16980549821) (lf 16980549821))) (node (node (lf 125905424130181) (lf 954868679756480547) (lf 125905424130181) (lf 125905424130181)) (node (lf 175926223028280) (lf 9298113870836938735660) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 9002749773083725561864) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 936857585150640164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 130853695766616) (lf 1409392645)) (node (lf 130304007577765) (lf 864785690750451728) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 1117015865104793654) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7231862345302922264590) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159649513604) (lf 98966985670672) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 96766419492876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 114361021661204) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 7822338313941447966760) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 13960085659) (lf 6510321741) (lf 6510321741)) (node (lf 16980582625) (lf 9002893895968383074326) (lf 16980582625) (lf 16980582625))) (node (node (lf 100617059377319) (lf 954873083104755784) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7527136368864564609070) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 882780298319167496) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 114361021808678) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 129756331606072) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 1135002771930857488) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 8265105220901695832128) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 96766553423886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11678236815) (lf 16644333584) (lf 11678236815) (lf 11678236815)) (node (lf 1098981675319574676) (lf 7379517371482252951582) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106488855) (lf 114359612325902) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 1044949472692207636) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302559) (lf 1008901984982138926) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 1116988376642601004) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 114362363895876) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 9076843001849941131286) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 963886881576763476) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 1117010367009701934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1044949471886901256) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 882796792335859750) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3506545) (lf 1071964470836396100) (lf 9740061023700435124228)) (node (lf 105015105872015) (lf 1135007169977434128) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449862215) (lf 1117010369022967884) (lf 7449862215) (lf 7449862215)) (node (lf 202317522370664) (lf 8560181040999756775438) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161207443) (lf 1008893184392585246) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 8265096195010743402526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 747682760361295894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 747680005273993238) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 1135006073083625524) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 9297978762848117375020) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 130852286480472) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522833) (lf 96768029818916) (lf 3522833) (lf 3522833))) (node (node (lf 8560081976655523119240) (lf 136354475565152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 126458200121538) (lf 1116998272784269364) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577798375) (lf 936839991353720844) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1071947978161979430) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1044943977013116998) (lf 1597573)) (node (lf 11068532865973856059428) (lf 810740295393411088) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 7822320307239519846454) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 792716007318929422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 130855843250264) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 1008923970718318608) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 891797947497889800) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 936838892378947604) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 963862690173468712) (lf 47832446984199) (lf 47832446984199)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 91269867438118) (lf 1810643) (lf 1810643)) (node (lf 2023663) (lf 882787994900561942) (lf 2023663) (lf 2023663))) (node (node (lf 8412490009117514285188) (lf 963875884313002048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 9298167914032467279916) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 936839991085285384) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 114360215863332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 1108015262517346412) (lf 4630683653)) (node (lf 103915460010125) (lf 963864884028997648) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501035) (lf 792724803412082702) (lf 8389501035) (lf 8389501035))) (node (node (lf 1140973575) (lf 109955994902544) (lf 1140973575) (lf 1140973575)) (node (lf 93089501971846011145191444) (lf 1116987276191432734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 85221547114508) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 1098975076034707476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659209) (lf 954870334929666092) (lf 10134659209) (lf 10134659209)) (node (lf 1466539) (lf 7896161319033439420456) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 130853696135278) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 8560181045397803286550) (lf 3187075) (lf 3187075))) (node (node (lf 819750800968704162) (lf 136352864206915) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 97926681115941660810297348) (lf 1116998272381616174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1044909887320424456) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1071953479478394918) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 1108015258624950328) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 918833285130780688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 9298167925027583557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 1107982274886811662) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1224988445433233416) (lf 138546787147792) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1071941932995690510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130791) (lf 1062930883168370708) (lf 16712130791) (lf 16712130791))) (node (node (lf 1288081174635470862) (lf 819754091852234787) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559213) (lf 7379508371979579588652) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1071964473856475204) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 747687701855387684) (lf 3383707) (lf 3383707))) (node (node (lf 97318121824421) (lf 136353670258772) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 1135043457217167406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1098953083654438920) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 9002893904764476096550) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9740205152083120300038) (lf 3162487) (lf 9076861041537218084932) (lf 9740205152083120300038)) (node (lf 7010555477762724118670) (lf 963875879145439248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1504262753647902734) (lf 8265105231896812109908) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 24696963176) (lf 114358739468302) (lf 24696963176) (lf 24696963176))) (node (node (lf 3556941843) (lf 136350045593630) (lf 3556941843) (lf 3556941843)) (node (lf 105015642742935) (lf 9298122870339612098590) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 85222218203158) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130793) (lf 747680007421476886) (lf 16712130793) (lf 16712130793))) (node (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 7896071249239915102252) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 1108015261108060268) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 1098975077108449316) (lf 3293461) (lf 3293461))) (node (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1062946278478807052) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 13960085560) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 13960085592) (lf 1335443)) (node (lf 97318390292645) (lf 918826688060915728) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 8265060179407863906358) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129196200) (lf 936831195394785294) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3020038157) (lf 116561319460899) (lf 1071984268622545000) (lf 3020038157)) (node (lf 16308936883) (lf 1135030259721961488) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 1062934733338279944) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320629) (lf 7231871355800711905300) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671546515) (lf 1134999476013858856) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 1116992774420742184) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 91269867700262) (lf 1827019) (lf 1827019)) (node (lf 1958079) (lf 1044917583901818902) (lf 1958079) (lf 1958079))) (node (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 96766150508552) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 1098992669294493732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 1107993268392067128) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 810743593928343568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153036) (lf 7896125303430559924288) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315497005) (lf 747675609374965774) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080497675) (lf 112163272884240) (lf 2080497675) (lf 2080497675)) (node (lf 99517816152213) (lf 8264925058224903012382) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 1107970729880502284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 81369766494228) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302683) (lf 136352529481772) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1117015864165269544) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 108862053597240) (lf 1024093) (lf 1024093)) (node (lf 3252619) (lf 9076689879462610255894) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981531652258) (lf 963882483530252364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 1117002670428192814) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 882780299661443080) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 891803990382542886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 9002902928456405270596) (lf 2617434119)) (node (lf 105015240155303) (lf 136351521865744) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 8265096218100487585864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 1044913185855307790) (lf 909415) (lf 909415))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 747682760227078164) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 6125057705276382412822) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191210140077751713934) (lf 954862087988478004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 1044943975603830854) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 747687704002871332) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289447) (lf 1135023667417153620) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839052807) (lf 7896026217641687826484) (lf 5839052807) (lf 5839052807)) (node (lf 7047274535) (lf 792716007184711692) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 8707755006783841157158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13490266249) (lf 3309943) (lf 1071971073811923014) (lf 13490266249)) (node (lf 8781505959783715618958) (lf 918844280247222288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 1117015867252277334) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679219) (lf 1107999867072856078) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 1135014319085289502) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220161190) (lf 7379472340983537303592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054346977364) (lf 96768030367780) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1007731) (lf 9002758787979561713686) (lf 1007731) (lf 1007731))) (node (node (lf 88255274378863047984037892) (lf 1008906378532118582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 792711608869699592) (lf 942181) (lf 942181)) (node (lf 3293463) (lf 114360215601188) (lf 3293463) (lf 3293463))) (node (node (lf 90068884478223274941366282) (lf 138555109695612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 1117009267900710964) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 936857583540027404) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 130853695766584) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286727) (lf 3342663) (lf 107763951403076) (lf 286727)) (node (lf 15772016811) (lf 864777994168942608) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 7379562420672666271798) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 792714907807285262) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885804043) (lf 3375485) (lf 1098987168514900038) (lf 2885804043)) (node (lf 106114751766697) (lf 1008918473160097808) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 698139315229851656) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 7231799298206673846292) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 864783498371137576) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558581) (lf 8264925063722461151272) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 90170356072484) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 114361021677590) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692598437) (lf 1135014320695902262) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 1117004869317263404) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 936838891573641224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 936856485638996004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 135253890302070) (lf 1409359877)) (node (lf 130303739125901) (lf 1134999473395925008) (lf 130303739125901) (lf 130303739125901)) (node (lf 630859) (lf 9298113876334496874550) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 9002686725987477143566) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 94568939094032) (lf 9076861061328427384936) (lf 112711552835723)) (node (lf 1482805) (lf 8264898036627138740254) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 738675560435449868) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028021) (lf 8781397857995132813332) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 864785697394393132) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 9298023796645367906344) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 11812167736) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 2040033) (lf 8560172038198548529174) (lf 2040033) (lf 2040033))) (node (node (lf 88859811084653856798556166) (lf 1135012667535679552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1116992774823395374) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1044931879700856840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 96768163774502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 1107994367903711288) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 963865983540641808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 882802293517877262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988618) (lf 123156241842192) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 85221681070094) (lf 1761367) (lf 1761367)) (node (lf 65427854778423) (lf 8560181044298291658772) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 156136825323532) (lf 878307492130979886) (lf 156136825323532) (lf 156136825323532)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 135250333057080) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 1071939182068957206) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174537) (lf 136353133649996) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 1117009267498057774) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 8560181037701221892104) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 1098969576328593446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133315338247) (lf 3408241) (lf 1071971073677705284) (lf 40133315338247)) (node (lf 96218744414351) (lf 963870381587218448) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 8265096220299510841420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 9076680867865308987406) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8265060166213724373022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1062934734143586324) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 936838892513165334) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 1008905279020490804) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 7896026213243641315372) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 129756331991148) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 882802294994272292) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289417) (lf 1135024764781297750) (lf 128104984289417) (lf 128104984289417)) (node (lf 117661167575234) (lf 7822284277342989189172) (lf 117661167575234) (lf 117661167575234)) (node (lf 7986798631) (lf 936838891842076684) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 1071971071664439334) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1107993272284790852) (lf 1138821)) (node (lf 59926403964941) (lf 963857187447488528) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 8265006136212335362102) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 8559955861018387841038) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3473789) (lf 9076897071433748742214) (lf 11476787339)) (node (lf 105564995944616) (lf 1008922871206674448) (lf 105564995944616) (lf 105564995944616)) (node (lf 16309199059) (lf 96767426232328) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 792723704303091732) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 954855490918711336) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405154423445291048) (lf 8264952085320225423400) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 680011) (lf 1098968479434702884) (lf 680011) (lf 680011)) (node (lf 16980484317) (lf 1071953478404653078) (lf 16980484317) (lf 16980484317))) (node (node (lf 99517413499013) (lf 954868685058244672) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011896) (lf 8265105209906579554348) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 792724803009429512) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 891802892078989348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 134152230699096) (lf 2483134469)) (node (lf 103915728511117) (lf 900814488306286608) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772246155) (lf 9298167919530025418806) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 7305649321597894688782) (lf 15772246187) (lf 15772246187))) (node (node (lf 112161729912970) (lf 100066497314832) (lf 112161729912970) (lf 112161729912970)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 85221546852364) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 96766956077076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 8265060171711282511912) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 11812429912) (lf 8389402717) (lf 8389402717)) (node (lf 16980582593) (lf 9076680872263355498518) (lf 16980582593) (lf 16980582593))) (node (node (lf 127005338443943) (lf 954873085252239432) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 7822284274044454305838) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 891787497708126216) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 96768164036646) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 127550328864824) (lf 1006706695)) (node (lf 61026049777679) (lf 819754091852234768) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1117010368217661504) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 1044931880103510030) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95668115988618) (lf 16643547152) (lf 95668115988618) (lf 95668115988618)) (node (lf 1098977826827436180) (lf 7527091324072197799966) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426915254295) (lf 85221681332238) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130803) (lf 1062963871201722388) (lf 16712130803) (lf 16712130803))) (node (node (lf 1288063580368977934) (lf 1008913530592428078) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 107762542116932) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 9076861016248450646038) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999397) (lf 1008922875703066708) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 9298122879135705120814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1062963870396416008) (lf 16443547813) (lf 16443547813)) (node (lf 3178809) (lf 8560172046994641551398) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205138888510980100) (lf 3539313) (lf 1098986069003272260) (lf 9740205138888510980100)) (node (lf 131404458746023) (lf 900825483422728208) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449665551) (lf 1117015866581188684) (lf 7449665551) (lf 7449665551)) (node (lf 202317522370664) (lf 8707754993589701623822) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161436819) (lf 1008913529518686238) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1117009266424315934) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 96767426347030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 7231871356900223533078) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 1135014320561684532) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 7379562415175108132908) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802136) (lf 1062977065811017832) (lf 193520556802136) (lf 193520556802136)) (node (lf 3424531) (lf 1044931881579905060) (lf 3424531) (lf 3424531))) (node (node (lf 1044928033423917192) (lf 136354475016259) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 96766418944012) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 9076861025044543668262) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1062958375522631750) (lf 1204363)) (node (lf 11068532857727317475340) (lf 819747494782369808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 8265042165009354391606) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 675618013189423118) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155085) (lf 10939293712) (lf 134154378182744) (lf 1155085)) (node (lf 7717969971) (lf 136353803845648) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 114359612276744) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 738671708655091732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777031044682629126) (lf 1008898686447255592) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499763) (lf 7379517376979811090472) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (node (lf 2023647) (lf 891795194289520662) (lf 2023647) (lf 2023647))) (node (node (lf 8412526037914533249156) (lf 963875879145463872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581245) (lf 1135043457082949676) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 747672310840082440) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 1044949473765949476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 891820483057057848) (lf 4630814725)) (node (lf 130304812884133) (lf 1008900880973791248) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 1117002671636152384) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501029) (lf 7231871352502177021966) (lf 8389501029) (lf 8389501029))) (node (node (lf 25840603766799) (lf 109962102112272) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 9297933719155262193694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 1044920335097200652) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 882786895388934164) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237129) (lf 1008900885470511148) (lf 1237129) (lf 1237129)) (node (lf 1466523) (lf 8265096200508301541416) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 134152231018612) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 8707754997987748134934) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707362447522) (lf 136352865214536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 9298023799943902789678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1098953083654176776) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 1098975077242667046) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 936857587298123844) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 954862082686615568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 1135043458425126976) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 882783596854050830) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 149534722342924) (lf 138551552344080) (lf 149534722342924) (lf 149534722342924)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1107970730014720014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1071938082557329428) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671546511) (lf 819754099167117364) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 7527082324569524437036) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 114362498113606) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 7231871364596804927524) (lf 3178761) (lf 3178761))) (node (node (lf 92919941079177) (lf 136353669611587) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 9076861008551869251592) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 936857585284857894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083120300036) (lf 3211639) (lf 114362497564742) (lf 9740205152083120300036)) (node (lf 8781505959783715651750) (lf 1008911876090232848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1504262754990112782) (lf 1117015867118059604) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 24696946792) (lf 1044949472289554446) (lf 24696946792) (lf 24696946792))) (node (node (lf 5704425491) (lf 136352529367070) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322663) (lf 1117015863494180894) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1044920335768289302) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114409) (lf 8560036930209727168534) (lf 16712114409) (lf 16712114409))) (node (node (lf 1466531) (lf 963870386754863158) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 1108015258960576620) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 1107982276363206692) (lf 3162391) (lf 3162391))) (node (node (lf 3154485291) (lf 1135030259721961539) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 1117004869854134324) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 882782497342423052) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 11811881016) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 127557308907624) (lf 1597587)) (node (lf 97318390292621) (lf 954855485616750608) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044945627757707400) (lf 1117004869988352054) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020815994978472) (lf 675618015336906766) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5167521805) (lf 116559171977283) (lf 1108015264664830060) (lf 5167521805)) (node (lf 12282388627) (lf 138555109113872) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1071941932593037320) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 7305658332095684329492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 1135014319756378152) (lf 12282159251) (lf 12282159251)) (node (lf 516139) (lf 7379562412976084877352) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (node (lf 135255903944894) (lf 1107967979624529942) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 30239321546759) (lf 136352328081472) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 1116991675311751214) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 882802293115224072) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1107999868549251108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 114362497417272) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 819750793317302288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 8560036925811680657422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750407) (lf 116559171977232) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573477) (lf 1116988375703076894) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 698139315632504846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 1044916484390191124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 1135001675037114412) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 9298167911833444024360) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 10402594872) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 114359276339222) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 1008918477656555596) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 8265060175009817395246) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 114360349818918) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 9076689904751377694788) (lf 4764917767)) (node (lf 97318524477583) (lf 1135006070465789968) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1117009269242888264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 7305793436785970806798) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 878297595452440606) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 1116998271307874334) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 96767426330644) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775308983) (lf 792723704437309462) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1581215) (lf 954870335466537012) (lf 1581215) (lf 1581215)) (node (lf 1135012671898681516) (lf 7084369473998944649260) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14967038111) (lf 1062958374113345606) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217))) (node (node (lf 128104447402121) (lf 1008923970718318659) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912794631) (lf 8264961099116549947444) (lf 6912794631) (lf 6912794631)) (node (lf 7986864231) (lf 7231799293808627335180) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 8781541983078813581350) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109962438189188) (lf 3342711) (lf 1098992671576195142) (lf 109962438189188)) (node (lf 8781505959233624260750) (lf 954873077803057168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734856) (lf 9298167937122211463254) (lf 123159329734856) (lf 123159329734856)) (node (lf 111830139851395719213236274) (lf 1107963581578280974) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12147925139) (lf 774711505823563816) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161174) (lf 7527046293573482151976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549287205854937160) (lf 90170355810340) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072701) (lf 9076545764274534137878) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1008913531129298998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564847) (lf 8265042159511796252716) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 6125057697579801018376) (lf 827459) (lf 827459)) (node (lf 3326231) (lf 90165859516452) (lf 3326231) (lf 3326231))) (node (node (lf 11745468587) (lf 756691601501437968) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 8265105214304626065460) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 114358605250572) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 134152230699064) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p39161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a415d809d012e027c0b08ad515462aec5568ad708fa0a043fb91599c9610b4064449d83fe0a0413d42bb9052059441482bb075a0da41b18321062a015402791591766153c24e8473175e205440b809f0a621d543a58bad0f0220dc2a1915aa2b3027441482bb06c60d84032806700a2014c02a804f013e4564550899d186a30fc5bb915d1c2a392471a81250a1d45764ce856102ae3c1c7828eeb0bfa10341f682711e161c7c78786d70cd61cc43278f0ca2b7052428880f3091212f28accaa116460a045bb5153902a453e44a8840a26f10b404a51358202041c010482982c620a2898c59b0d7144be0ff827a9053013c02a82bb10511276190854f0a5611cc40a88170eaa1d2c42088370ace1274288482982be2a843948828a17f150c25e4aa18a9e14c4239884d102922362fc8865874e0fb240cc8190ad521860ff911306761144293868b01de0a923a9c283050a2a82395c3a70a1f17f41f6443582e60c762fe81bc857710d421283ad06d60d8c18a8065012e014402a804f05760c743a988610e56143c0b08ad690c30d8c1b4836b10c22b745918b7717660a0478481571c992186394815f10530dac57b48258fea22143e847f78a8211f422f47cd8c9e45023e2c7270e521c8462a431d857610a421a850b0a0e0c540338055009e159c4208843108a1d543a5874f102a1e0c444886908f20c740a4877380120014000865d21be1f1425483b3217e1fe434987410ee50c7628585070576159c422874f10d210d418a8055009e1d4c18e47738ee603f218ec42900ca019c004800122a60c743e2c5af22611f0e44a88148e7b218c3b9467783b206ea320c6810d6d143e2bc84d98a82117a18ed14f0c810c4e89c84fa85d744dc3b842bb85d60b6403384351052456425184a50852143c285850706c601940048007000219dc15d85b50c760ecc3fa87fb0e721d143e8879d062605f489a42bb80ce456425184a506420c7418a806500a2015402787070f9a221c44684790eaa1d3432e882510e21f1c26c867f057519de0338065062a0c7419083630a16143c21a842910520bac16c873d0cee454a39ed159094612940288055009e219443387550e96205441288710f8a11e426c867f0cba0aee28090bf106216f43a282bb0faa0c4a33bc067086a456425184a50a1e142c032805100aa002400085b507661fd43fb87390e7a1f4441688610626140432084d904221f0a175c31d0a16143c21a842910520bac2da85af00ce45642528507062a19dc8978866a2b30024000850322720ec28abc8850fe90bae033805100a60154004800107661fd439c882d0a020bac36386c5217d45562fe81baa2a719cc33b91518cba44b28a7c3b310c221e43fb514d912a20923e1c2bb0f8620928a5d105108545263a7881a8f67222c3d9484d8eaa209e420856a9033432c42147cd86420c54033805100aa205440c87550e9a221c413870709b2128c89e42eb85d61f3426c48298a0e21343aa8841071d1f3641488490f99451e32485a6909b141c426874f108a0e3a8a2c009000e00042de83b302fe450e3fd883f0f3921360338065086a142c2878429009e015440a84790cba44b4438882506420c740288869109a0b6426c913d094619fc89890bea283151c232513f86aa444a89ec00900020ec489dc4ff22731fd489bc885105944d618e831505760524899c7c711021e1285fc009000e00041d98587217e1fca426c86900ce019421a850b009e015440a84790cba44b43e4831d00a2014c175884d226316d433b484d80ce10d4283850b0852197418a8009000e00041d987f30fea1cd439c884d105a161c36284ff094a15ac421912f8e961e0c0a4512d801200042d783b30c0a44ae3fa888510b144a609e814101911d4e04e90bb01ae1414283876d0ea611ca893c6250ca51f0e44a87c2a24b07fc13b51238bda185230fc1ff0c9a061c11f461d8c3a162430f51218f12224288fc0970c66444a88ed0f30c76223c88dc67322331d3c43450f3869a43ca88bc33504fd44560ba817706751d4e3a9881ea22707fc1215111885a149a887c35d0c9e1c4a86fc6fb21bd443603f910b801e0322174c36305d144263a7876901ad441e3f3910591161e0a3b5c7ed01ae1d463a8876aa2070d640ff82810306440422a823e8f571cd43d581fca203060c1ac823ca1ff1f9c87ec88b0f8943ee1d483ab0a4d22de45d88b7004143de054818f04892abe5178aaf21ee43b2866d0cd0ced43e6079868f097d43de05c8aaea1eb18ec10c50f38a7a18ec38250f1853243aa877c0b921db155c86450eb83fe0d6419d50e98a7a0522873d0cb0fcd43960618a08a1c7090c870c18305190ba614982e8a1bf14f438150dd8b9a0f4a86dc79721b3220c3d050d7812e035a3f7c7530fdd1f063a987c0a1ab1cd442685868f7b21ac3de47b9912a1ee2869c48d097d43460c481eea19f19cc38290cd90ce432e4458888a1930d9c1c590c782aa43163f290c3912a1e323cac8490f2943061ac823ea17f220c42650bd86ca0d0c1c5809d0fda052c3c4c7510f1142ee04e814b2173035c85bc78311161d9a5c3d0b7170e027c51c50b7813a028c544438f8a9e15aa1c6c38f062a0e3285ac53106860522859c55121630d9c0a950af8cc219d22b7c42b08b915b62b785050ad942b631883390a4d) (ReplayFast.packedGroup 6 0x3bec2fa8669051a0a2c241862503de11940c185430215456e031813aa2b304cc8ac914f22b50bae07e82eb09fd458e4169161910a1e628aec7830f3e1294749515b80ca019c0298055009e38e47358e0b02e606f425285f70be239c43c18e6ca2b310d41d3806500ce014c0278009000244f48a78e3d1c0a38fc25285af0f060ed472187f50bea1ce41f6882d22a3131c27f514f82ae033277ec06500ce0144029878322a21e7c25184371dba3bf477c8171008e172c11682c7033144f620691398bde1e32876c0e706751e7e2eb85af000e00048a886050142217c0be87498e921e7a807c06500ce0154027817304c2097c7388e0b1cd612943c18e6d0be207740dd40958282025272ece431c1f12943c1486984ba096419d4783801200042d785d71cb90aee16a82bb10d21e0c0b0848290d30194033805100a601540278e0f128e04cc434900f1cd2097c7eb500f801200043c685d50bfa17bc7508fe11fc61294741c5af1cbb181489583b490d30eb4033805300c6108c20e85ef074e0fb426388691d423f84719c4a5013e44f2707c3ad00a2014c02a8063001200048088f071f5a0e9c09981730bfa3ab480e878d07da06ec2528423098e07647b585bd0ea713fc89c83b485db027c1308e3305da39743a98e0e9c670b648a88e82975715e40b24b1f90b62abe431882e90531a1415247838af21e0a3a7c4c709ce137404f86770e9e149c4148889812203223b9c2b117f91d3e7589029094a44f215dc3ad05aa01440298055009e018c15d87731112251c0ab81250e9e39a4552c3a707cd251e70e825f1de51d3e0ab81250e9e38ea444c8891e0d1dce0b0848508660eb4032806700a2014c02a804f00c61dcc4a38aa51c263bc4132840d1df6454477b4aa586fa04f412f815d0abe1d3a4a3c3ad00ca019c0298055009e018c0ab81250e9e38e41d3840d07da38fc2ea912c8e9f1d3c0d781dd10ca107a3b9c06500ce01440298055009e222478287731dd522260ab81251c921cac71a42bb813a0aea3c6c3a707d10aee15d82d5012e1e343c1486983ba1d3a3c6c541075a0194033805300aa013c03188690f1a117c1d4842d019239a471d81730bfa06ec1f481dd08451e3623e878d05022c7c552834321d921a61d6805300aa013c4a3857920221d547d648619e0a0e9c8b5481b89ba149a40ac5f50bfa09da3c6cb6f06862aba3c1c2bb02c91d3e0b9874e8eab0e9c8b442ed84be07540ee8e328577057c04b806700ca0aec04e809f05d91d4e15691448cef44a4662431d830a0082176c04f00aa01440b18753075a0b54029806305da0c741aa81ff047a05c42418676863b058c5588bab17090bb6027805500a2058c3a98371075a0b54029806305da0d540ff823d02e20c7433bd0111f5a0e9c2fe867707d10c761d6805100a601540278063090a1d5418e8f050ee7385420682711e164544787431d83fe08f40b8831d0e9d1d5688984410c8e19340ff823d02e2344c7d5827706760e9c2fa871b0b4e0a74430474f837617c42fe841e863b444c22081ff047a05c4881831d030a06bc0ec841f074e0fb409084e30042050443042ed809e015402881630ea60dc402982ed1c9640447838fad04e20e9c2fe874d87da138c273871e85db0154028804f02c60bb43a6814f0f261d3c40d855708e51d365508ab28853005c09842ed80aa014c028804f02c61d4c1768485040a03247248e35081a09a472791511ca10bb6283804f00a21d4c24282ed08522c040a7838f0e97453c3c642ed8a160dc4028805300aa013c031831d035e10a40a787910f261d343a787cb10360bb423c865b04f510a6285850700aa013c559838f08521c944208843108a2adc3aa874b0e9e0d4440a8783111221a40a4877308f11d4e1418753050a2c045d5c14f0a62154442646778cee108a56ac473157745243c9484d909a1e324a3c7f708fa4562176c37105aa44a406480170036081413882ed0aba0fb40988f0485db1c7c1cb86c306760a44176482985b2395218ec1f1081a3eaa16cc5d922590aee032806700a2014c02a804f05760b641b5836906c60d8416a8097063a2b545518abb013a2ab40ff8281220220a48ae8ac10266059404f8ad708fa0ee475680fb15b1143e12f8e18863b025c04e900f175625144a38b470ac2027c5d6831d077a143c8b19137837a17dc2fd871e8a1f04f40ab811d0042080489b431d8a1e3bbc18e8f20a01f45848ad900f074a45948b5cf051dd645a62fe83e8a2cb055c09283e71c91458604b8561013e05848b29160a2cf17ec0dd5165874a158409e916703fe0a0458f8b23120e2c841de91651542055c08e8425012a00828b3c3a5027a2dbc4938b7716e20ef48b28aa102ae04742128021040a02528b0d16102ae397c1d3850ea2cb04f40ae825f22c73bcc2038ef0a2c304f40ae825f1ddd143e0ab81251cbe143c71b515f82e606f216cc36b06d2057c16c8729157d0b6604e815f012e027c1b587531052457c1aa81ff222608f40b882d90e522ba216cc5c9074a0d84323844d1a5a40447d6833b0bfa169c7fa868905b2409a8afc36b0e522ad2414d003074e20a2807d15b22ba055c807515d9e0e101c782515b9c8e055c781500f9c96101c7244829a0063ea47818ff10bfa0b641f684e7201d0aee1b5836906c60194033804f075a)) (q (ReplayFast.packedGroup 6 0x383440d812707da16242fc81991d330a6417e481b82ae032400b9129111204c4271881a9c1b15d40b2478382660bb41d3806500ce014c0278fad1d323ebc8b284a5227a3ec43c18e331f6a131c8ac47d1868a0e2a176ce0705d91d3611481948cef45843e842ed8cee0bb42fe817300ca019c02784350376097c13081dd03aa396c73c8e771c6204cc8bf8e0c8cef17f433b874ca0170d6c1ae81988e9b0bb40278e4b0bfa10d4138826d074e1d327eec741105e13fa176c2ed1c99399e106828a9c9b17f4704c67708690bb61768e078bfa19de1d3812707d90bb633b85fd02e606ec0ea81dd04c20bb43a7806500ce013c099878d1c12399a176c5fd074e0bb41f648258b7a002400084a5055a0ed4412830e85db139c33b874f0bfa44f4176812708690bb60328067009e049c0b981bb02660bb23a7c25f229d19de0278677198a1d3c7f48e468e9f013c33b85fd00ce0e9c1f68e4d098e04cc7198e068cef17f41d3804f02ae453c44486770f1a0fb4138840709c613743a7900d0a4e15d489e900b20113f261888eb387060592758c8630fa51d3e2fe83a707da453c138815709c6131c89e806500ce013c099874f0aea3ac4175902d1c663aca758ceb11c6640a2175c5d7225a10cc24142bb85aa0194033805100a60154027800700020aec1758fc91e62386c7908f051de2097c0b981bd036a16242c985d50be2075479a8ee50b62181442c87390f3205f4106821123023cda7e4c2d500a2014c0278fc91e0e3bcc4a384349f930b5402880530a1e3bbc203878d0bea3bec8b88ef900a6014489e866b1ded143e028804f0bfa10d48b5850f1e050bae16a806500ce014c02a804f05d63f2473490111fae097c0b981bd036a17dc2f881d5026641f483c8f8d207e45fc7614fc985d6014c02a804f202e38e48a7805300aa0bac80b8fab05763f747e44fdf874a05c402580209fbb014c02a804f1c7209947ef91790ae245f47ee866b1fb6104c242517985aa014c02a804f1c72055c06480170262003c44482651fbe0e9468c847f1fb645dc246866b22f23f7223fc3a50826170c23f83d3230f123429342c5857e0b1419d501785d60aec16a806500ce01540278007000205cc80b81bd036a16242c985d50be2453c72f8e491cda075471785b10c0a216439c879902fa08341088e6f2303113432a501785d60aec02a804f202e397c724804f00aa09848c08e70a30b01940338055009e012c0248e2f22fe382a8c0c17305aa01940338055009e04cc7058e59230606ec2c485930be239b43358e6f089a19541169180a30701940338055009e07740ea8e6d230338bc8bfc2ad22dd405e12f827104ce405a8bdc44d0c6145be00380010bae16c48b7501780aa0bac7f981331d560aec80183a52032055c0b982d500ce025c0648889001e005c098917b0826170c2f8847f07a20f4c0dd844d091a12fc0ec90170c623da412085a7055a08443518b54a2f70154695901522f645dc2b8866b202e45f62268482a2ef45dc293517b874a1234335901722f3172422683d4a2ef15d4225848285d70aec16a8053009e0bac21a9177229e38ea8bbc2d5086a453c71b8cc31fd3101c720c3a70f1a0f9c2c4859309c6137423f8527087e10c400783d088ff15d4225847e85d70bac15d806700a6013c0998e411f963eb471d8ea11f7e3f840ab82651fce346c1d382d50192222400780170262131c27184dd0a4e390e7218fe91fca19ac7f1915d881244e27f4c5c908ae0f52721c49b096600141588fe89c83014c027916522ba38dc2038053009e44f43c68e3f0bea390c3358e4122e31134240515d874e0b540ab82650192222489e9129001e005c09884e309ba4574203878d0b120f442258526a2bb3f4c7e785270cd615d48ae8fd0a2cb0e9c7d48d131c6a101c0ab80c911121e341f3800f0b12138c26e83d107a6150c2934e67880e398a175c2d502e617f40dd82bb00ca019c0278063000e00040998e6705d6392c7068e5b04c207740ea8e791cee38c42eb917085d717f412f90051d5a40748b2901f08121e32002c00500020baa8bac8850ee1459612f827120463fd40ab82d502e617f40dd85ff03e617440259164a2e70d4c0b251659a5a0e9c1f68889098e138c27384dd204e149c335902108ae0f5424d84b309fe409441882b10b5a19ec34c88738e8a21ca733c2d502e617f40dd82bb009e459412f81dd1cce45ac7314e6785aa05cc2fe81bb00ce019415d916503aa097c1308133009e382266accd50a4d38261d3800700021e341f6840709ce38247328e571c5a399c2ef91718b620ab48b7c60502fe45b68b08858a2cb17f402791651c8e45ae203878ca2d3174402583d0a2cb17f41d3804f02ae09c433b913d11121e341f6840709c6137480690090a4e15d4805c66b201645762288482a2b720fc3fd51598bea0fb215dc2bb05aa0144029805522b2456c79884351de5456e032806700a60154099915b20223f5c83b8173037a06d42fb85f103aa41f48ae9078a2b7019c029804f086a38ec7f08ea102ae031c00b8131098e38ca8acc2bb05aa0194033805100a601548ac915b1e0a3bc40b981bd036a17dc2f881d51e723cd43cf8ee4a2b70b5415d915900a2014c02784351c26032c0488017001e03340b0815f227a3bdc77583ad012e018c77a915b1dfa) (q (ReplayFast.packedGroup 6 0x211c42487ec8e9f07fc141827a8e8b14e431c90ce8e8315a425381488e73005c2af80c88e6f1d64287c00d0e721cda23fc62b0861002600480010ea50f361d384e70bf20fb2176c37f0e3d0b662e183cc857717140ec861884c72abc3ad415b8b6205f2003c26300a2056c02a80531de23c140278e1b04be139479a817305763ce42fb81b9000e176438a8f3c8577098c028815b00aa014c7788f05009e386c12f84e51e6a175c003806787320a32003c26300a2056c02a80531de23c140278e1b04be139479a82bb00ca019c003800103aa3b943a08f1682b7098c0288053009e018c1d382d91e0e387477989470bfa10d406680cb07da003c00b8e1d02b6056417642eb8e8a1dd216cc26300ca019c0288053009e0bac7758e13227a3bdc23f8efb0bea09943c68669080e18947778ef9086e0b6438a8efe88ff098c028805305d644f423f8eef080e12de2bc848488ff01440298ef51dee3bac0318efd02750bae17585fd074e098c032806700a2013c23f84b7086a13942878e251c420fb43c686690dd6101c3128e291c32388c21b82d88a1f11fc13182eb009e014425b80cb002e003c066815b02b217f41d383ed086a018c176c2ed027512de12f82611c4911fe17585fd074e098c028805300aa013c70a88611e1e0fb420382711e0610d4131805100ce3c242638e331d0a013c70a82710196005c00780cd02b60564176c6eb0a1d0bae23f81730bfa0bb40dc81d509ca098c15d806500ce0144027800700020bac7108e111c2e175c3a042eb88fe05cc2fe82ed03720754272826300ca019c028878d080e0bac78a8f1d0f3e3b82175c2ed019602440478017001e03340ad81590bfa1e3420383a707da44a423f817303720754272843504c60aec032806700a20bac7748f451e4e20947458017001e17f41d383ed02c2143c17884db0676149c25b8543090512de00b800f02160a9c1ad914508661522175c26300ca019c028806302c204ec28784db05d63b8c293916f054e0abc08584b71e59143e17f84ed0532123408542ed88fe097c28781ad04c617f40b9806500ce01440278063227a1e3471084070bae387c09d8e1905da1e7c2518e111c4e011c2e782c7032d143e23f85fd02e6098c032806700a2013c28781bb03ba0754710879f1c2111fe2fe83a704c601440298055009e3854430913d07da101c78584c71e123c0c23f80cb001e005c131805100ce01947858e0f1d0a175c176879f0936128c76f8f11058e042a23fc26300a2013c70a806500ce099c13685d719de05cc89682ed0f3e38cc21b84a31dbe3a147868f11008e0b1c2e38197033206b411b833b01ce20a2131c05300aa013c131847f1cd240443a78fd688ff098c0298055009e11fc71c8fab02ae0e645d54799895e12cc29347358ac6059223fc26300aa013c0b9847f1c921cd473882610bee13940de81b91cda0be473985d90f311d362f881ba8e6b098c02a804f08fe39240b9873509ca39b42eb8799037206d42c482f505de396402a804f1996019403381331c1639ac707874d22fe397c19d8e2f230a08740ca479980aa013c72484e51cda0aec0328067000e00040ea8e2f1cb21d062d8860510b2216c39c87410f321f4c0be8311041a0e0c145473580aa098c027847f199639240b982bb04ba1cd417781ad1cb221a41ca8055009e332c03280670266382c735874d1cda0a3c87882291c5e20941568b0b1cbd1d36032806700aa013c707917f1cbe38bc8c285d10e991cd61318055009e11fc72482bb00ca019c02a804f0266382c8078e592306397c58b84131cda15e48be866b1cdd11fe0ab873508fd13960b985f103ba06e223fc05504c611fc2724cc389360f4a272cd2b02ae13948a780c904da005c09882ef06760e5c5d54b0b88262c2a23fc15708fe1cd612f80cc89cb023c13380c688ff131c13182bb00ca019c02a8133024e3aac8098e332006453c136826704e2015469581570192222400784e5082611fc2b8848489cb015480c8ff31d5634ac0b9901522fe3da42e884e5163a06ec0ca81970bf643ac15f86f889cb174480c90150bae3fcc69584c702e606bc66191770ae2139480d8fc90f9e1f4c39a874110ea216c71ec6cd0afa1812661c3a5092612342d3917b07a9206e2e086168f07005c06442ed80120004741426385da01940338053009e1e0c40d8e3b02663a8466182629c0b0a8419d4d1b8a86118a131c1571f7e0e9c8a783ed0192098c13285890b3217e42f7800f002e3f9c7f1813122fe0bf47ad8299032e0a040cc4cc39fc23efc0998ea1098e38cc7e584dd09c6131c0ab8d1b074e453c064888904ca003c2938e431fcd206e176804f00a6206c71e81331c0a3a346614e378d5a1be2661c04f00a6330c1d3806500ce44f47f483ed1c7e38dc2fa8e5c9d1b0bb40278053103638f40998e051986019c2638e331fd238da706c84d02a1206e0ab80c90032005c0078783229e0994131913d02660bb41d382bb00ca019c029901710360fb41f381310b1217e420382fd0532065c7068fbb1f863f143cf8f549c1b3a347068fcf1fd63a944128f5e9d1b3f4c7f68ea7104a3d82706ce8d1c1a3f343cf8f5c9d1b3a743cf8e8c9c1b45fc7078f569037055c09383991c1a206a80bc157019200640078783229e098c89e82ed074e018c0f782850502) (ReplayFast.packedGroup 6 0x3e6a8ecc6250cd1475e3d391bc8cf319e47be51d58bd619a2331c5e902d6069c124839f0cc519e67c685e900aa46d4773919b0bd205ac02a839f00e21d643af875d110a1f8c41f884f100e1e9c8de81a705ba092433c51c99f2e47547c680551f2a01d43af87e3100e46c48e451d59f2e17c40b98f8d00aa260c2df80631f2a463e03a875f0fc6201c8ea81bb231e18528ead1b11f3e17c41cf85bf05f23b9c26683e10bc23e6c3128e21035a19a28e8d1990e1207fc88086588cf33e7c331c5ed2376166c33c85870cc619a47cd5195a32a19428e5c6810e121ada8d9c6ef05f23b9a4c1cf971f3246cc8eb8f5b1efa014c7ca85ef074e01d43ac875d110a20fc3fa87a71306472c16d82dd1dce3e7c27391d0a39705ac0d485e723931bd47cf4983a3923e5402980750eb222143fa875d107e1e9c3ea91cb1dce260c16e8f9f09ce477a4c1c05302d606a44c1830f1832179c15384091f3e3be47c351cb80a601d43ac88850fea1d7441f875711061ddc3ea875f0fc620cc16d830f054e472a8e4cf9500a601d43ac88850fea1d7441f87a70faa05ac2f782d523aa06a41878ee70b06179c1538f9f23a6476477c91c8a3cf0b5416d91df23cb139c77351d79efa05cc7cc91d7231a4552711c4a3094e3e1c7118e94a3c744143c751e1840e0cea8efc5ef074e0fac37784090d023e1c8e78f9ca3af3e542f783a705aa475477391d723bb3e1c8edc40907d1475e01591d700ee38e671c87f4a3b30e9c09383eaa3af0e7401583b50766129403b849b086e3a543ae8de701ca20fc02087d5061e0a9c08551d585aa3e5402880750eb21d7c3ae8757110a1f8c41f88830fea20cc43f87d50eee0c3c15391cb23a63e7c365c4cf0dee3e7433d86caa3a717bc1d386df23a31bcc1f58f9d08123e1c8e7c02b2325472e0288f9500c647347c3839d00560ed41d98ef90936129421b8f9f1d2a379c2678041239604628e6c10d0bde0e9c20483eb098e04ec27f81190092126c8e5c0dd02153be601583b52326126c7ce85c11df147262048f86a38f170435e51b3a3663e5a8e2d1af04be470e7cd846f1c6147062f891bf83ba185a8dec16b0bd206a28dac16b05b606a48da87a0a36f17b48db51bb873e05ac2f481a907c20b5426386eea36f17a40b5839f0eb21d7c3ae88850fc620fc42788070f4e0f840d384c7049246dc37751b99f1a39c67ca80551f3e39c48d851b591061d5c03a51b39f1a46cc8da51b78b3619e433485870c423e6a8dacf5b1f2a01541cf85e900ea1d7c3f1880707c21334773816b0eba20fc3d381a723623e7c124914f1c6211bc38a8f9aa3673e3402a8f9500ea1d7c3f1880723623e7c2f8817323663b9c17c918d037546ce1cf84cd07c217847cd91af1ed546c61cf85e509960f828d7c26109c946b6024813aa3570a9c1874fd782d63f5a8d4c1d31ef9469e2018f94a19f177416d90cf1c6646728d2c75700e5468e0998ee6843f08bc10f833aa34320fc3d3519f8a3a11728cec5ab0c09466e01381331d29466638491978ca646562cd86b6a3270e742dc919189460ed28c7c421231b07747b547718eb222143b8846f1c62055c098813301ba3a542538027056203f28c5c14d0eb601cc03a80b922ee3a0c7184e27874e102c71344f1854e1af2277c4ef0a3613c28c4c48d09d9461634085cd0b4d460e09c8e94a30312941da517fa2d645be8b78118a1bb0e9486e517b80a204640018072a2f301047465177805200946f35171873e0f8408b916f85a6200a8b5c5e509a20f828b2cfe700aa456642e8073228b20fc3ae43038bf20faa180c301065e0c0a705c1691c1544b635b829d0cb1433e0b59016a05305ac0e381a72033390c03950178bba01740d443e5874e0f9280ac16b01be0b6c0d481190f4b1e94169c8630ef50b3e1698329059d403e092855f09d93fb620985c30c291b063608bef069e2d4a360c345067e0d045ae46bb86ce15443ba46598d82163435d46578cb2162c32b4fe988fa150423347b590d61ed27f3c5db0c093f5e3d080bb034d3f4e0fb82549f9317440cc4fc58962149a7b0c08901553cf634086b89e731a042e686b89e5b0de41be81bc9e230ddc17d4f0f8b460082786c5c908b6196273cc0bb0cc239e2785d095212219ac8494eff8fc6217a77ec5c9224d05f60b4802f042205f277dc089018d3be634086bc9deb4084811866b203d3bc60b98ee58bf606f23a7c3710e9d3aae065820101120912753c3a50a7e15041ea47e1864a1fc43f047cb91021f2a752c23f048e08040564e8d811202b2745c14101593a16247868c9d0702240644e7382ea08040104e719c5e01d2737c2dd035139b6132828c9cbf0a6419d4e5d82e617dc2d34e43a1b21d5a71fc1710b4d38e644287589c67436442b4e2f8ffe220c3ab4e298df6433a713c03f07a538962d386870a4d388e02483d29c4317ac30b4e1f82d2450c0c04e1b873a0eca70cc8830ffd385e28c852508bd384e0b4817c9c230afc35c47018df61c02707c5eb0c291a0e34185269c170ab42d8803302fd2eae2d783fd0c092c5e18787a111061f3a585c1ff011e031a4a3c4270a5a10ea058c1250abe0572057c0af001e02c23bac7750ad121862a183b908bd20a61b680c302a91f461b287d0904b1abc34f85a68fa70d14297854d0f3f15ac3bac38b0ea7)))) (q (q (ReplayFast.packedGroup 6 0x45448c991cc8c1f160c02a86f51f3e213c8f88f5a8c133dac2c1860f0c2618240ee8f5b02d6014c8da8f8d074e0fac8ee91d700e61d643af875d110a1f8c41f87f510661e9c0d485e71f3e1bcc7ca91511f39477616e82db23ca3e7a8dacf6b03ba3d6c02985830dea3e7c8ee91b4a3e30b748de91dda3ba1ea28e3c1571dcd1fee3fa84a5110a20b428145838b061fec6f391ff23a11fee2c187fb23a1471606f81188ff7160c03481bf1a0a05cc2f881b903760ddc7b591af04b23e6c80c91ef1f0e3e548f887fb05de471419d47fb9f3e177c7738f9f099e0b5417f8299054248143fd87f5107e221443e882d0d9a13fc33d91c6a40b0e748c983b5238f3e7424d91c6a3e317c40b981bf037209640dd8d0523224716117916b872a0a3a80cc5f102e606fc0dc91c51f19160e2c18051009e001c7738e310b66379a2c1d1f11eb645ac7c685831f3e475c80c91b58bce05ac8da5203a03206a28f8d16b1f1a47c48ebc5ef074e475a900c157019147fe0688f6b23fb479c71851f1a2d63e347b5807303ba47bc7c385ef0eb222147ca87f52326206c7ce51e784be13928efc5970b3200828b5c0550b063e7c4278f5b22d63b9c8cd858300aa477c039516b873e0b8c8b591bd2343468440251df9f3e1d7c8eec7e3100e46cc7ca484f9ed6198e8e284e48b67055c74145838bda16cc2df8f6b237e3d6c7be86631f1a47742c146639ed617b42d985bf1efa46fc7ad80530cc6213c8e0c003233647047ca484f80a601ca331c7590ebe1d7444287e3107e213c40387a70cc53be63fa88850eb201ca738c45b07a116ce2d98f5b1ce23e3477c91dd874e17b46828023005645dc7c385c308120fac1e884db09c2476e22c84470a4d3be67be85839f2a014c03987590eba221441f87f50f4e1f548f3805302d617b40d4830f0b060a9c77c8f872393170c8e451d7805647728dbc4db0a4d39c62d98f5b00a63e647ca8e711efa014c8db51c1a3163b9a8dbc0730006462c8c6d19b1dcd462e2f4805305b6133408c91710ef6218c8c54e718eba46dc41f82d523ad19e612480ca8b6717b468281730b663e347ca918d037206ec8f782f105f23e1c773839d005601440398759110a1fd477c9193076a3e7424d8f6b0b821a0435b835b10d116ce0b985ed231a06e48e28f6a8477010405640759f2e08ec2d980751f2a3df40e38f5b0be247c433c8f8c8b6701d48e891c100eb16042bd91db1f3e01d42d98e711f1a17c42d4918d0c3210247c386f70b723e72738ce7123b71bd42d951b98d9e169a8d9c055236116ce2c0857b0b663e7c8d980759eb6014c03a875d107e1e9c8dac1a905ba3df22d9c57b0b663e542c091b31eb6014c03a87590eba221441f87f50f4e06a416a91df1efa139c8da8ee6a36716cc8c7c5ef231d464617882f7067516ce8c885b2a31f16a48c686168b673e342d985a9231e3d6c02a85b30b0215ec03b875d107e1e9c0d3824923b219847cd518f82e63e547c6805500c6463a2d9cf990b6a3e1c1d285b30bde476a2d9cf8d0b6646462f691b88b6701547cc85b31f3a3e5403b875f0fc6201c8d88f9f0d0215fc2bd875f0eba1f8c41f88070f4e0f848dd84c7099a46cc7ad423b9f2e464411d51fb881218628fcc7e310fd47de442884f0b0d47d62f68616a3e705cc0dd5191a3224742439c8730ff547b64418874a32346448f68f9523e317bc0b981bf03723dac12f8e31009e47c48ae8f86a3e300ac0378759110a1fd48c9877087db17bc1d381bf1efa071c7ad817303761b7c1f651eda32217bc0df8f9523de3e1c01591c11eb6014c30b85c123da3e728e0d1911f2a17bc8e051ef8bde10242e1861aa38305cc0df81b91ed6097c718804f2382170c2e08f871f3a00ac8f6d19323d738e403751d19eb6071c7be4679837e071c7ad8f6b02e619e28c8d1911ef947362e18f86a333022406551919f1a260e0df81c71eb63dac0b985f10cf347140dc423b9f2e260c33c8f7d04763e542df80770eb21d7c3ae88850fc620fc3fa88330f4e46647ad816b00a645447ce86f31cde3e7a8a8c5ef1c4610247c3839d00564642711c3a707d6454424d8e22a3333e5411d80770eb222143fa85ef0b7e463430c84091f0e00ac1ce83b509461dc637b8f9c84773df43b88f9f00ee1d7441f87a704763d6c0b580531cdf179c737423b9f2a01dc3ac88850fea17bc2df8d0502e6473416a8435037607743c684091f0e0e740159193076a3e7424d91d123321c2411d8227225a47a61bf833a80ef01d40008076a39b17bc2df87590eba221441f87f50faa0c3c1538615239a10241ce8f86a39b17bc2df861508123e1c0159193076a3e7424d87090cb11dc67ca87711eb6014c03a87590eba221441f87f50f4e1f547be91e700a605ac2f785bf061e06a415385831df23e1c8e4c4090c291dc67be8f950ee2000402880771dce1d6427382f9110a1fd48ef47719f2a17bc2df80750eb21d7c44287e30fea20cc3b891df098e13fc24d861508123e1c015919323963e723b8cf9500ea1d5c44187770eba20fc3ea875f0fc620cc3ac88850fea018c16a82f91dce0c3c15391cd1f0e0e7477c467993063e5c7c6839f00aa47247ad816b0bd219e48dc85ed0de63df47ce91b51dce01d43af875d0fc620fc40387a707c246f40d384c705aa09247ca91d90ee2) (q (ReplayFast.packedGroup 6 0x3e1c41f888310ba1d5c302919d00e616a47cc884f22ed3f16883838489cb0e7c8e04311862204cc27247d5805645645d544e59b0e3f147ad805300ca17742728f7d1d2a471c3ae883f0f4e1b2c7cf85f90fa91b260b98261037a0b5436447cf8d06149c07684988623361c7be80651ed617fc77380511f8a3d6c0f782db0c1e433c3d08f9911061d5c3e78073062245dc1c18233051d461626791cc9f8b1cac2724ee581d2149a3eac75d107e1f543af87e310be0194302919d0b5216b47cc8f9d0d021bc438486ef23561ae2661c4b51f892ee602480650c0a46742d485ad1f323e7434084b9230a0f5432186f10d6d13967ca8d871efa01942ff8f8d084201542728ee719863e7c5dc8f5b233605ac03285db0ebe1d743f1883f10be1e9c8ce81a71f3209248e94cc380aa01942ed91b1099620143ff89b1107e220c42e8757105618145d5807309fe16a47c3802319852ee67c68f6b23863b92272cd871f1a015403285ff08423e547b584c5099a3d6c27291c31771473616f91cd1c7b176471e51e582d6093c0d343b5873a0ed28b8c16b0351183e0b585dd0c1d139612480650bb60e7c6c3805507c21ffc441875700ee01cc001917722e2053405b84e4a3af0d6c19d51d38cc23e6c2f991d8a3a303440384ee582e60be477251c384be09848e151ab85aa46aa8e5c5c7239538f642f887f1c7947363f1875f0efe45ea8e4c5ad1fcd471e0138072a337466c03951c1899a0f828dbc08d0a4d468e31385269dff3bfc3af44e189c246da1f4c3a707d1463e02e90149f2f150c25f40659f2e463c2f783a700ca0fa61f783e8a343079c30c518f9f1a01941f78f971f2a0fe41f88d871f0e00fc7b581e700fd46360ef86188d3316e42548698962f071c16e8b170d95460e80a91828faf22543eb8324a31717bc8e4517f81be4546252803501f940661ac82d0898b13342624e23856212a407e48778b3619a2262c39f09891fd626882df22fd18261ad82c8898b071c2f4860907d70b6c8de40659f2e01946c38fd707d510a61ce87f487d701946c38f97026e3df47c683eb00fa3b9c2148f95099a017c20b8e6f1f0d10a616a82db09890fae2148f7d00be0fac03f8013007e00ec7c38e9510ee3e547ad84cd0be206ec16a8e2287d7017c1f54fd7874e17bc20883e890fb05cc8aa474d8dbe0c02262cf5b02e61d32260c4c10a2a13123fac4a5006a13fc4168831110a20fc3fa887d076a15f4366477180c21dc2738c355047939be8c18e2381be129408c84ff13071dfc3f1883290ef3df416d85e900be0e7c7ca84cd07c2200c431877b0232037c8c148758dbe13ba434c3a507a518268d083e08b07162c33445818a42147427443eb873e06fc0ef8f5b02d617a416d83eb0351139677d8e30885304dc77343ed8b82186a1f5c7a90fc6201c1f084cd1f2901d608c87f300d3220c3bb40659f2e01d430491d700d216042bd8f7d00ca379c00380d123fe38c47ad81c7205201cc124875d107e1e9c43481a91dce0b548ee825d82ae10a406340659efa21dc30480691a0a0fac0df8065038e3d6c7b5817307da13948aa825d1f2a21d42c18ee690eb0b547cf857d0af6043426782ff0d9a0a6414f887510fe220c3f1882b0efe13fc08c849b01be3a542d9c04102150fae43b860923ae17bc1d380690b0215ec2d98f5b00a601cc3ae883f0f4e1b2c0d48f9f23ba1bcc1f58f9d081216e47c345b390ee18248eb80690b5215f42bd89831dce388c2d980729c4705cc2f78d050eba20fc3ea8f6b03ba13940dd825d05aa0bbc10f831107060a3a4c1d1d700a201cc3af87e310fe260c7cf82df0d9a133c7ca49838ebe1f8c4198759110a1fd40b985ef0de63e547ce91d31c46184c8aa48778c12475c03488771306379c00391ff00e63d6c3ae883f0f4e21a43658ee71cde3e7a43bc1c710ed260e4c18ee71ce216ce02785b29ce301a430489831dce39bc7cf91d700e61d7441f87a70d9621da2d9c5b31c6139be8eb85ef074e16042bd84e707d610247c385b91f3a1a0437782d505f23d6c0299202930701a430491d700a201cc3ae883f0f4e21a443bd18f1eb521a62c0857b0c1f0b6c0d446099efa3e344c18f7d1f2a3e34034857d0af6183c3048f9e8c1f1bd4307484f874a0114738460f8c1e474430790191ed5183e7c68f6b1efa213c03485a90c1e000c0138e951f2a198c7ad918b2345198e2f886168c1f01a42c0857b0c1e198c7ad484f80d216042bd81dd1eb63df48e0860e8ee346c48d086ca8c1f015403990290eba1d5c124883f11061e9c7eb81a91c620b6c8e380cc8c1301548d884cb100a1ffc41f888310fa1d5c366807305be4632034c609037e34147be81c71eb63dac0b985f123fe13940dd8de704ba01a42c1c2ef10d2087c8b540698c123df47b581c71eb646bc7cd8583037e01a43318f8d07da3e7c2ef85f102e606ec7ca82d51dce133c3b8867b0d9a21dc43a888511061fd4415884e8c133dac30786091ef9183e029804f23fa3d6a304c60f1f1a475c2c180730eba20fc3d391511f3e1b2c7ad91ff0c12379a365c16b1cdd18262c1860f1f1a475c03991511f3e1d7441f87d50ebe1f8c43f85ef0c123dac68281730376139416a837706220e0c7ca86cb1dce0bbc8dac21f051d45463af87e310661d6444287f523ae1bcc7ca8f9d109f) (ReplayFast.packedGroup 6 0x19e40d351c1952e2a6c27a8a90a37f09c42fb915ea37b09c4445411b836a031c16a814d023546ee1bc82fea3670e640b244e580be13928d5c67b23261b3441c87f8a353133477051a78ad21f64421519b826e3b7a8cbc299059146162fd81b8a3070a847425181840e169a8bdc5930ca145de316808b041545ae2f591698b7e185a76ec4cd1db90ec625283b0a2cf17048b2c5ed0de6185a8aac37b067544de5578802a23b46c4265911ca25717241ea511d90062abc280510f8bea219287ac05d0c1d1fee3fd883aa1e714fc25e50f18a8211720d4c5af0351437e08180f0a19f16e41da50bb9eda133c7bb5029807e170c1e850178bba17a47c85015899a463a805c08d01593f2614f80f09237246c7b24f9f8a863e7625e852108bd3e6e0ed88948f4705ac16d860f039206a43d1857f0a1d12e625c90dc9f3315840ae4f95885a02527c6cd030a4d3e1e169800c9efb455c1d84f6b8b7e18627adc7330fe5361e2df8614962f1c9c30e491b9ede07247a9489584c2222e2fb81b8910b1cf400643e58bfa0f92441c5ef07c9220603091ba8e8314c43a047cfa1f61f3a43dc053205121e61fd91648e8b1bec3a248718df64472435c34d21750ece1ce83b290c7014c58b44c580c2131242ac173226d214e1a790f490a30e946c3484987ee4722423c5eb234120fe2df91be87d701841f5415b82d2056a383c6fb0e0d06060b4818082f705a40bd417f82d205fa1d8c39d07610ede1ce83b685d30c1c17441ab82d606aa1f0c39f07c1069e0b581a68c3f0a0430f483d8df643ca381c6fb0e051c1637d870490770ff448d47f18de2472a3c5c7f10f151db63f8876c8fb721243ed481d9092211a408c84910391f8e42488108e8f1f8c3a3475f8fc61d7a3a1c83f0e8520c641f88308efb20fc3be480f90d6203a404c86b10111da6435876881c7220407147c791021f1a3ecc88b0fb11dbe445876e901b222c406467f912a19fa3eec8950fb91f2644a87c89073218c43d473f90f21cfa3b1c8850ec51cce44187328cff21c433f458790aa161a41bc8530b0d20d642885868a2320f428847df907214423eec8350a211f6e41d85108fb320dc28843258fbe0c923d7c7db06491eb63ee83248edf1f6419241fd8f5e07f239fc7ad03f9038e3b780e2801b1cfc006473b8e760032399c73300191d0e3a1800c8e8f1d1c0064f2d8e12171c8cb4ee78bea0f9274ac06123790c0e1d383029cdf0fe48d94e3d82e63cb22dbc1711f9105f62db817c816304f4058447f875211fa414c5571051382e0e78e0a9c6705c480542d9874a0b6215dc5f1057503c609f80f0841705d410541b982e606e20dbc173036d10c61d48430833305c40cc419782e2065a0c9c171032506560b88194836b05cc0da43cf874a0f3a1eac3a507a90a960bb82a489330eac24c415d827a0572718c35121bd0f461d283d09c4f0e948b44de78a8e443a6c3c44f07a1341619a833105f92ee60108597037106f624684e880cb06f409b80648feb05cc066812303691f5608e80208f53076c03f41bb87fa1fd20d4c5dd02d61f540d440659dce06ec02f8f8d037a019402b8e310bfa3dac123c17303b6097c0dc41bb80ca06ec3d485fd07d10906120832b048d260e205878c8afb0ff42be485f8bf21e321f3c3a7098e0f9a032c1bd1dce3d6c02e81bb00ca17747be87a903920fbc7ca9183074e2ee23d4cf951dce06ec1d381bd00ca3df44c18f5b02d617740e482db202e1ea43f1883310be2eac3028f870b52102c713849b09fe2ee626384cf06063e7a4c1c1bb0bfa1e347b58173037606f40ed915505aa3e54773840b1f0e260c0b981bb0bfa06f40ed81b904c23e6c12c91551a0a4644032866b1f3208c48b549839f3e133c737491b806a15f242dc5f50f1920be312865090470a34875828e8fff0ddc878477f8fc61ea2307c1c90c1d06ee0de813903751dee2168462876700c405083b28eef19ec26882e30efd0f4e2ae82ec83773a540328f8d0bb63df47ca81bb1eb60724417882283773e340328f7d1f2a0fdc74a85db073e06f40b9882f1dce037c266877707c23e7c3ff88030bf6220c431882b0ef613fc8e2849b094e129416a8f9d1f0e06ec2e683a5007e01f41e9482f826e06f2411cee7099a4052402c6250b4d1fd601a8bab225615f23bfc1190d9a47e43bf47d59c6618123d0c17305f2459a3bbc39f0fe906f60328d87235206f23aec983023106f66c38065234e06f2364c88b104515f61ce85af23010c460158072837b0c442638f6b1b0e0194402857d00a601440278f5b1dce38c40b985fd09ce097c7cf81bd05aa04bc71e87e30ebe01dc0038efb1bcd15f62be8133062201947ca8f7d100a361c77391851f3e1b242fc857d074e3dac3ae87770bae17747cd8f5b04c21bac0de477780ca1f545dc8f868ebb20140328d871f2a3b9c8c28f9f0bf20c442638f6b10ae216c42e888310c620fc3bb87a1105e1d74307850100e645ec7ad856300060b5443e81bd022e0a14427c14d02c91b267be80650bfe05cc7ad81ef23ba246c36f89048afb3df44028d8700ca0c442638f6b1d2a471c3af875d0fc620fc42f887f0f4e04ec27384e31f3e17643658e3d0c0a3d6c16a857d02e617f40de86c905d920167ca8d8700ca0c4426385ff1f1a10841cf85db00aa0f843ea88050ffe))) (q (ReplayFast.packedGroup 6 0x8bc70180252472487c854807120ea170c91b85d50bde17c48468fef08de490474040718236375c1178e03004a48e490f8ef900e10c3e3af807280e3486c7d285bd247e046c6eb822f1c06009491c921f23260c3c85587590b82458430c8e130bde0ecc038908ca47f427c85183ef24363e9408d8dd7045e380c0129239243e42a4209840d20ea42342de85e100e2034474091e71fde48fc3cb87f30766384a90dc11b1bae08bc7018025243e42a490d92430baa17bc2f8908d1fde11bc74092390236375c92090a2a487171430c909f2436046c6eb822f1c06009491c921f21521034851908d0bc201c40688e8123ce3fbc920d1a5247f436470c81a709ca48f6124923ba29e3d3a038d0a90bc2046c6eb822f1c06009491c921f00e21d5c23790d91d02479c7f78661034d48de2098618a45b0424166521b8b8a48b28fec42b0c613ac614c82fe861f046c6eb802500e60fbc1fa8eb0845f046c6eb9237045e008c014921b1f4908be91c921f0236375c1878fef045e1d5c03983ef23fa3ac689c908c845f42a42f192372472487c86c81a70492093c1448e81045608bc755430fa0aa427c91b9239243e42a408d8dd70be2479c740923b00e61d6c758846f211a103443e82bb0c320b547d285c1061e0abc855523b8be20fbc8fe82bb0c3242347d285a90b8221f485582d5055e05fc33bc677061d48e608d8dd700a6013c7f791e71d0148d691683ff24691cf639e80fca46f42a40ee8fef0bc6046c6eb805303c63e9484f921f246e069c124824f23323a0291bc11b1bae00a43d3914500e60fbc8fcd0a307fe41d402291f8a3fb046c6eb91fd07ea011483a4e679cce05ea33cc6791d0148d62e19074a467093c0388e439c86069a918d0750236375c1ff90a2a45f10343c6521fa43e42a2916d0a307de046c6eb83f9211a48ae2f78618a453046c6eb922187f2428a90fc11b1bae487c8469221244f44f484f522588120f42911c5fd0371487e08d8dd708de3a0490f9221a14e074c82a521f8236375c81a91e71fde48760e39054a3fb046c6eb83ef07ea47f290dc22b24094866717806ea42f1ccc3b080a4a42b00d4156817ea427017416d9170a423173c0cb516d806e0fcc0bf916d1fcd483e28984eca41b0d64889520b8212434a904c12101e1481e0f2803d23e148162e28194a40700dc2de91ff055a1ff43a4817ea3ff12941da411b823640d28fed09f20ea47e62e18850a3e317c42e291dda3e606e40cb87ff03293e1e2e881968f470cc4121411b8f463fbc7cd90a902363a047c38678a3a717440ca4f878f463fbc0ed8f871c0600e48e9807e9f0f1e8c7f781db10fa0b5409c8edb02363a04041802d213e103c1f2807f098e00fc01e812720ea3e947a7839d02d2015c06f8f870231390611581948f4704dc3d190a71e9e39047eb908c9c8304e476d90a31c82046c74080590bd21394266880305a6471416d90548f471e8c0e49054a39b13942668fdd9fba200a3d1c5dd239a428c720811b1d02016409c8edb23ba3e9401e9055037641d42e881950456380c041802d026e3d3c06f87a2a3bb16c48ee8e0b20a947762ee916110b218128e6ce4102723b6c0df81e703c2429c82a8fa50bba382c8b691dc9c830fbc08d8e8100b204e476d90a31c82429c1fb85dd07fa423483a803f00fe06fc0f090551f4a382c3cb90d9034e093c42d90a89c83428c1f7811b1d0201640b581391db6079c720907507e242342f7807f0c3200f401c85c11f4a380c85582b3010647e480ac035073a037c442917e9c83079c489467988de42320d4c41100fd046e82a811b037e35d40d48fa5007a19e485381c91fde091c12f8589036a06540cb82990452087419d8379019919e633c8419213d19e608d81bf00fe00f47d290550353073c0e090a723ce3fba08dc11b03ce429c33c907523fa19e483a811b03c23e940f390a720aa06a401d91f08cf3046c03e803f023607847d281e7214e19e4701802f0b6241540ed8fef1c823b6c25c813521563d3c157805d02fe436c3074e41823641540f390a703b63fbc85181e11f4a47346ba82ad1c161e6c8b08eb110b20c3c8ee82db07ee3d3c84f8e4121191cf639e879a8237428c09c8edb0236429c4899075006a405401e8fa50b7a4154156817f0f361cf48bf91f8a02b01fc1f781a8922700fc20b807e823704dc8e690a302723b6c0dd9075007e01fc205908d073e0fbc33c8e03005a3d3c27780df09ca017c26690151002200c4898fef0a1e0b4c12f8081023506a60d490a723ce079c7f7807f0822423485190158bd204dc09c90551e9e405476d41a98352428a8e6c5d50bba091c7f741a9a13e4734846840f035201fa8e6c5db239906a60ed81e11f4a3fbc82a81a923e33b6c705879d22b620ec85141a9826a3d3c02e82db035119e684f80890cf206fc8f88fa5045603240af828ea3e3073c82a4679807247c433c807ea3fb0ff485151f1811247c485485d707de103c20a908d20ea428c8e6d1cd1c3213948fcc1371e9d47362d788571fcd19e604481db1fde177425b83ef23a6105484690750cf2215c8e651f184ca032a8eec1e11f4a16c430251d3881e427a8e6c5af0c09472e81a91c984ca4662736d035073239b28e1c5dd0396069a233c0530396471a230c4610a2e119a1d8c035076119e62f4806121b2) (q (ReplayFast.packedGroup 6 0x1ca2bfc06d00e209942fa83e90fe915ee0388e6d00d913262f586f70c2d13160158ef9232512e601391c71c7215f2162c4a9219d0936007808f058a065a08bc06d00e206fc8de811680db093403640e38bba2eaa036d09f0af2428c08d8dd71d02427c03684b901c641d401590a91fde013c039875721b204cc82a8f4f098a183c84690a7081a121225cd23101c7093407190a2849b42a408bcfef023648746eb40e381c6380c08b824d214d045e08b80e31c06046c6eb8e81009e100c81a909f089e02bc11591d0822f12e408b90a68973038c701824da44e427a08bc75721b242a47f7811b1bae3a0402785dd0499038e036804921523fbc740811b1bae038c85381cb0bba132425c90ab0b5a428c201811708d913268548fef0236375c07190a70bba3a040e583ef08da1d5c86c804f049b45c4126905485af165443b424da1523fbc03682db02663d3a071c0e30826427a071c06d2146046c6eb915d211a0fe48548fef0bd20e7c2e180710bd63a040688083004a0124079816b009e35dc1e884330c3206fc23687590eae1d8c28790d91c3202940d38e9509ca0f841a6824b049a0a5426480e30f5d050e01383ff23fd01b60368399206901b684f88510afe15ec76d811b1bae41548548fef038e009c0b58e81009e35dc81a806d00e621ec3ac87570492092c126916121b20a341459171041a0b5c0bd8fa50456060c701808301a2143c0a180f50fae2944733c7e5071505ee156817a80db40d476d88510b52046c6eb905521523fbc0e380271d0201c41f79213214e17ac03686190eb21d5c0f1916121b23e9492582ad0492399a428cedb0236375c82a90a91fde071c0138e81009e47e4853911b10a201ca88dd0a91fde47e485385dd206a3b6c08d8dd720aa071c740804f00e2196c6bb87590eae458486c8e0b238645c47d282490496093416b828b0456380c0a1911b0f5947e684f90351db6046c6eb905521523fbc0e380271d0201b43ac875722c243649248249249501b608d8dd7009e01b403980d107de47e4701524ba1523fbc08d8dd7038e3a0402781a70bd244f48465249851a0a2c0f1820d1c263e9291ec5d12479491e34282a4a48b174402591dca48706e43ff91f2a47f011c2e782c7032d42a68549034a46b138c43251598ba2012c1ea447f811a11fa854d1592151487e316820aa2b301c413085f7037e06e28aac29922a942a603890a9235e429a854c0710bee3a0408d8dd7215245641f783fb0f1a42328acc11b1bae013c2368e0322b247467d2802900e5456608d8dd703aa08ac02181950ba20c4483a50a980e209842fb90a91f4a07540dc50a980e217dc2d880dd211a0fa403882610236375c2fb85b100521d648b0817f054e41541d990ab01ba42343ad87f5955e0f9e03888650cd2131c2cd858b214613fc24d86bd0e421afa06ed14510ba046c6eb83fb1fcd01c603890a72152487c91a83e71f4a16c42eb8605246a0374701921f0236375c42e91452482046c6eb921f01ba380c91a91588cf3097c144446d804a013c8e843e7a14611b47a7811b1bae42a490f83e71fde014c91a80dd1c06486c740923f0eae436403890a7238609248a743e7a47e42a484f87f507ce19e23fac46d1e9e40d412f81d50fe948fe91a80dd1c06487c08d8dd7247e49060038076a47f48d408d8dd701ba380c012921f00e511b691a811b1bae03747018025243e0144039909f0eae38642368fa5246a42a403890a70bae428c272908d07cf48fc83a840707cd48fe8a2885d215201c485385d7243e2eaa1f3c75b155e17440258869093648d41f384fea47b012c434523989ca428a8acc02522b111b603890a70b62046c6eb8051246a037470180252152175c90f846ca46b01c48539213823621446eb40dd80e2429c08d8dd701ba214620190a28e7b1cf40bf40dda06a046c6eb80dd009e3a040298fef04be466206ec071214e03747d285b110a242a42eb921f0236375c236c073022f451442e860481bb214490f811b1bae0374740804f00e60374740923520690376021817110a211b484683a700e2429c90f811b1bae022401080dd1d06053491c80730eae43640349213098e04ac08b8f4ea473046c6eb805100a63d3c7f7812b0e55484e08d8dd70196219412485fd242548d608d8dd7009e010c03890a721521d5c8a290d910ba48d47f7824f23852146236908d0236375c015907500523e942e8909f080e2142236c46d008a010c02090751f4a3b6c90f811b1bae015491c9145238d48e603890a70b5e487c3ce921520a9484e8e18fee88db42a42369212a46b42a403890a70bae487c11581d5032a16a4302521388de3a02236c11b1bae11b40148fa51ec208ac81a446d811211b483a909f089e02b2236c11b1bae015490f8ef900e2429c2d7811b1bae015404b90a90bae487c6bb80730eae38641f0846908da484a038c0712069489e2e1841310a1489602484b890a301144285213876a386c299848b087a203c3ef51f183b247c28d2c5c324490ece15783b2845f170437b861480db046c0368dd680e301c49149227211901c6854807103ba3fbc2f190550236375c1178e03004a48e490f921b1d02484c8d252338b7a386a909d0d9034e484c91e521b8bc60094068923280e301c484f43b38b7605fa038d0a30236375c91a811b1bae) (ReplayFast.packedGroup 6 0x34940e6817d15fe1e740f9915b1c360fbc1fa9295a27234aa945ccfd0076337c94582ad1a494a2e196833725154a4e1f88d6aa5230fbc03b528b85922d5a5c1c4bd094a2e0a687c6f71a1d4a26944804b007e322a944cc93007a340292bc55124ad033e0a0813d019d24be0678cc4834f0cb419c82430a4a04fc28c8141027a34cc655892f19fa0844945846308ca0e9401081730b32236c6899291037e4a240be8d2b0f2e17a403090d9034e092406780c319894a460b98d130b32164447f81c5246e34c2945ccfd042204fc0a0928b086e34b469483a5004205cc2c88d1307a210542098c8f03da070c47f492f995634cc19683390486149409f8519028205c47ef802108ca34a421b892f013a22f2947c13f028206540b8858f00414a361b38388a51704fc0a0892d125e0082944c78d081610240f64fdd89963f748d852878bfa4912942c0a302954a0e0d681f0a503042409d527f89f22a0a93ec3ab074e13aa93dc5c90b8e12ea3f4c36305ca0e243e587e8a4f318ac29352778256008293ac48d097949ce102827aa4e30e941d4845ca4df14b421e526d8d421ac42d3526b884610742f78864a4d314c492a52678a6249548a58568a4cb153c931c53124aa49868a5856aa4bf02e40aa925d8e9615b292dc56d01ae1db63b6884aa4b3148428e84eca4af055410dc74b0ad1085e10d8319042d49561a6809d0295494e2428460a4a3418c6e683f520f11f6e37d87da84fb189c218427984fa0cc413c524f89161f72926c1ad06011f6e3ed8704a4731bac91c4bf397e60c1c60c524b835a341413b52498f720942920c5fb036d48ee24a80f0a473049c17f52319ff61c247ff52298b9606523e0c2550f8211da6ebc0f31bad488629c87048d0f1a1c24c521d8d120f9a909c6a7059547e68fc8254a3f7198412a51f98f2a1efa8ebc32b064e0ca40d682770e2a0bf28e8c7b904a910f6213843ca397156c38f51c98e8620da8e1c68f1c6146fe1a586970e0545768de8300a237060c16450cf8be21852855c299059942a628e8462a14f172443447db8fb622421c3c3872147439c382462d8a42118a21cc62d0871427e2138438a11b042425f50758b9a0f4282ac5f7036d40d624880f09fdf070c7d84fa5847a3d3e2e581969df30d4476dc53d0c661c12740c1831c5e39b6384823e9c5f060c1654e09a23219d2701c48d09d5375e34782cc9aef109c23b48838c66090a43bc335047d214624684ba8feb0cc411f47e386e209ea21dc7e308751f063e0881e8fc7203c3c3462d8fc622422bfc4310a4d15ee11e82030ca113c62e386b90993166c32844b3835a09d21f5d14908e50fa62e28192858f1da43c9427380a60fe42f480731c5e0f8212ec4a5006a44ec1da411b8b8a045e01e819481cb104444140dd8b8647ea038c3b3055e19da036c5c10991009e82a825d00da0394038802704e603742f581170236375c039875922c20ecc11790aa84bb01c4013885b24524232036c071004e216c846811b1bae488406e857b1f4a415408d8dd700e201b4013885b211a07647f785e901ca09cc08b857f10f61d5c12490d91c320972013c3ef04e6045c08d8dd7004e01cc072c0dd0af6046c6eb80291f4a078c81a402781ba0b1c204908d0af6045c036811b1bae1d5c86c83e90052009c0128fa51db6380c82a81d901123fbc1f58f4f01ca3f7a1f4c0dd058e1024846875721b212cc1f49054896709cc08b806d00e209241388fef0bd2069a1f4c0dd058e13c43ab8e1921b21024846857b07de09cc03885eb022e01b4334859b0c5618b42598fa503b20fa47f744b382360374163875922c215ec3098611022e01b40388d7502f20ecc0f490ab237e0dec30784b3095e1c6c293460f8d7a1adc14c91d689e31d5c70c90d901ba0b1c204908d07de09cc08b806d00e2479c1328fef20aa0fa62f4825d87d63a541f0825d1e9d0b1e06e857b0c2618441f780710bd6045c036811b1bae41d4015903504ca078c82a8fa50b7a19a42cd82c70eb2455c8b083b5076605fc24d84f121550b1e139857e84bb0b54263825c84e701c406e85eb00da046c6eb805100a601547a78fef211a09c470440dd8af6046c6eb80dd1f4a09cc02987f484e740d406e8fa504e6423485380710bea01b41f4811b1bae0b1c76d80270afe1d5c86c857b04ca075482a8fef0c1e48ea1f3c0e705490b1e8538273211a01c42fa83e9022e046c6eb90a310a241d401585af00e61d643ad914522ae2abc42e9193215603747d282c7214e01c42fa806d07d2045c30285dd1fde09c41f3485180e2216c203909e84e7046c6eb8851004a380c0138edb005641d401180dd1f4a01b40388d75011217441d281710042039c07f8199046a088c19d827301951fd63fa8fee90a3046c6eb90a707f615fc3ab8e190bb648e485385db0236375c1fd857f0eae38641f084c721b2045c0368f4f10a23fbc74a91c305aa092412e485181ba3e942bd87f583aa40d22bfc117023601cc6eb40dda14e15fc84687f51c06046c6eb811707f600a42d685b1022e03723fac06d239601c22bfc1790af601b4038811b0afe380c04491c903da1ebe13880ca8aff01c42fa83e90236375c01481170afe1d8e3ce91450b5915fe0389035214e17d41f485b10236375c014811702fe0a9c82a83b3215615fc3ad85ada482))))) (q (q (q (ReplayFast.packedGroup 6 0x489c6a981bf03c6342c6a1923322864a3a721d21b037e359c9178c9d227a357c02a813d1972050c0ee8d210bd244a466991df01a24394721521b9ace44f46af8141027a4a4c90d8d530b8648dc2f58d7108de0324669521b9ace149428c83ad24354a4e6b3922f193a44f46af85190a46489c6a983f52252334c2378d710bd618642e085c51ae6342c6b584bb0946350c0e68b28a51f16f40a08e13242a083467380410155477e9478c9d23be244c9498d52a51f0fe46b5428984fe0a22917c5250a32477c90c8913243711942405219807201fa8efc339065a05040f281e7034e08fc01c80aaa3ab04fc0a081730041464e68581cd1a85456e2928519028202bc055804508b944c60f18d329fdb44a466940cf84be033a653c13f0282329a721ce4308d93976023928e9abb14f41a887049a9f10042018d4e9a7314f43824d378f6a1faa1c3c53d070d34d609e8164910b221407e4cc58dae13a2659ccc519660fcc1fe8d5a998b35246a883f71a9d32ce6598d5c8577172401f8415057532f61d3851f0a32148c09c8137097a33842758cf11a7634f469f84a5196b13344e64cb387e235a2658c62523a932ae09f8141074a00fc0104a2f94fa028c5174ca782e200f40104ca583b2185a5d5ccb1196632d465e8ca500aa24ae2528fdc921344c43294857865a0cdc1f48857251d220619683370be2076430b83e9251e1a9c42bc0470599201640283f907ea353a402cd4907fe356a3b8c029004a329a2d6c6251cb9069e0a18cab034e34c46978d2510ae323c01281d3080616b43ac914522ae458442e8771074a0e9c6948d2b0bb62eaa3b8c7711a5216bc8c980e31756220469b8d130baa175c69c85c70d0205cc4028d348ee304fc0a08fdf0ee233f401085b102e618142ee8d1290af069c6988d2f1a4a32ac0a18339065a24ac662817102e608f467e8d1303d600bc2d881cf0bba242430288ff10b2215c05191571fda386c695840b1a5133160d38d311a5e34940a1892b198a04fc0a08021074a0e9c6948d2b0b5e04e409b8cdf19de133412e4cc5807e00f401d8d2919fa337c0e7920292570ff44958cc49e1f0e941d3841e998b0fbc1fe8d291a5a172415d492b807e34a2440c5d90c091dc6025804919fa382c66f4655827e05042d08f0e857711341e841a79a5a32ac0a0813f034e456c01083a51a5200c41d38d2b0b3a09cc0a185bf06720cb469783f1057608f467e86550b7a10cc70d87fd0ebe1dc464782d91a491dc609f8141083224ac04e88b685b301540e6807285770e9c69583a51a5234bc1f880310b420aec20c8c8f05b2015430b81bf03b23494689918d0ee21d5c69c90d91c32220216cc3a71a5610646478055074a34a469783f10062050409e82d900de03440648cc4a31b071c03942bb87e2186430a82bb037e07946898c8f00c20b64039515b9a5e32ac0b88cfd005e0cb419c823d0b3e069c13981430b7e456c32a84331a5a0fbc0b88cfd082610346948d2b0b7a3fb43f98e1aa2b705c41968339047a167c2df915b0caa1134694817119fa0cb428c83370a4608bc69b84bb1a4a0b2c25182af12b9456e0b98d1302e233f41968339047a167c2df8333066e195432986151c2e21a43528d370dea349417e82cb1a720abc16e89569fdb05cc68980610bd205c467e813f027a436470c84e507c233bc263813105aa34940e08e9484e704fc0a091de834f050c00a8013034e06fc1398d2c925f486473742d987fe1d643ab91571c32473c7378d370de634e2139c5bf066e148c13986190c2e1034695912905b218942d386cf0dee1a3216cccc508de34d2139c339066617ac2f885ef1a6a09dc69580cf125d069e0d38d290046050c2df8339065a34bc139862505b2323c01e803b047a33f466f86550b7a129421983b70ffa1d2490a8d2485b309cc2f581430b7e004c00a86250b4e34bc0d38d29004632ac1ff8d2d227a34ac2d6805507fe1d643ab91571c32473c8d88d370d0234e2139cd2d034e34a469782d9191e0ffc011814319560ce41968273008e08f467e85bd0b5a1d648ab91cf1c3634dc21987090cad09ce0a181a71a5234bc16c8c8f07fe34d401185bf19560ce419985190a46337c02684bd094a16b43ac9157076210cc7f681d9030a344c13b865504e6164c9178d2a9fdb027c50f492f88de331216ccd2f034e34a40a185bf19560ce419685190a4600f401d823d19be12f42528d2d08320b642f8918c85b334d419c83331a2609dc0678cc5049e2d2404e8a4484e701840a0813d07ea486c49741a782860ce4196804b007e08f467e8c8f170600fc64780231a5e0b640d385f10bde17b46898d2b1a72132c13942d9882634b20d3c0490a32148c696844d1fda0b6432b86a5097d050e0d38d331956050c694803f191e34bc94a83ef07f2100c8ad5295807e323c0258cfd00462e0c3b1c76302f92e0e0e68d24828732ac69981a70046149428c8523075a16d421b84651706084467e803d008e323c66f8d2f097a0ffc0a184a50ffa31643af809d0b5a01bc0df805500a601446958d1319de1cac1f1812723e5456e94a8d309707146429283ad08ca32ac6998437034e0cb419c824322b6011c66f83ad0a32148c5c18d2ea5170ffc697515b8a3214941d68465195634cc21b81a700460cb419c82432516323c67e84370b6a) (ReplayFast.packedGroup 6 0x17b41f88fdd1a8d0c3e2df85f100f61862175c5230a3200fc25e8039065a0cdc01e82c900c606fc292851f06660bec1758d0719d6336c67d9289094a0b6c03d815b182a0fc47c642eb8a46146425e813d02d207046768cdd1a2e32a41568d1d094a2f6c52b8ac50222026480a42d985b200f4175830f1a8234240e08d1e861f0c3c0e781c919f50c3e67f81c51a290bae01c803d007e008c0df82eb061e33c46708d3f0072069c7cd8d450bae00fc69d80230afa0ff43f98e1900d2139469e922310fa1cac12f82d5098e331c236c05723890c3e01e8063039e33ac66d92890b5e341c1fe825d098e13343958d0285d70cb419b82c919ee33946a08d09196e037c1568d510b7a339428c8523097a35a48a884a505d6295c3ce809d03010b660df813f065a146419b852302820b646728d411a6205fc1648d0903820ab468f8173195600846a884bd1ad212944af42d9837e0b641878d1303923492187c13f028205cc6558021034e0e9c0dd841b00fd0b660df813f028205fc16c81cf038a34540b98cab197a008216cc525027e147c28c8523028233ac66d8cff039233ec0b98cab004212f468083a724fa341c2528cb51f1906ee22a8e8a82ff00f403b415b8b7e48aa0a1c13f028216742cf802080ef08b491440279ace0c3c0138d0b00ee327420c8d6f0286073c6a14143861e359c03b8c9d081e357c20c8d6f08da354c0138d0b0b7a0fbc0a1915710b23f9a0a1c30f1ace01dc64e840f1abe10646b78d6b08da354c0138d0b0b7a00dc1f7813f076a47fc24d8ce70076042c153916c80ef35ac03b8d5f08da354c0138d0b006e0c3c1f7814319f2056c16c8d4282b70c3c03b8d5f07de1d5c70c8e6f09ca35d42f087151ae1050e0a180272325050e03b8d5f00aa11b46a980271a1616f401b830f07de04cc67391ff1c72471a03bc46d1aa6009c6858037061e0fbc6b3840d1ade074403b80730286339c0138d0b1ace0c3c2068d6f03a211b46a985bd006e0fbc09f875922ae45841da8e1b02fe056c24d82a70b66028c65c4143804e342c6b3830f081a35bc0e88d6b08da354c1f784b900ef013c7f6402788da354c18783ef1ace06ec0118043007a011c0a18c9d19ce009c6af840d1ad635bc41d84ff0ffa1d7c233806f00ee348402781bf2446097c6694027804e35aa27fc1bb007a327402184ff1971009e0dd803d193a01540218cb900460c3c1f7802700de13fe0688fec804f06ec0218143061e00f41eb846d083e078c2e28d53008e339c2528c9d00aa008c1f787590eae455c70c82c51cde35cc6ba802723e906ee0dd8d6f09fe22d4898923e916b06ec6b79131061e0fbc0dd8d6f1ace35ac2068d5f0832327402a84ff19ce11b46a984a5004e17147ee91f51ae9009e3798fdd004d13fe0dd8d6f061e359c6b5840d1abe106464e83ef08da354c6b991cf0fe638647378d750ffa1d7c3fc8aaf094601540158d43231a01cc27f8d21037e133445c41bb82e211b46a9830f1ace04fc28f85190a46050445a8c9d081e35ac6af88b71ae612ec25181bb026a008467c927d196906ee6b3830f116a32746b588b708da354c2078d5f0bb605c409f832d066e050467381bb037e00842c782cd032d22de1878d67116a32742078d5f0bb635ac2368d530b5e0fbc6a188b719ce06ec12e81bf0392132c2668d211aea22e63d08cf8916f01f491f48b582e204fc0a088b51abe0e9c01048b588da018c2ff830f07ae107a236cd6708da22d46858141027e3f7a45acd67061e105464e80251ace0c3c20a8c9d082635bc0e885b1080e21e46af473d8b760acc39e446da27a32e206ec5ef01b90c3e7218d6f08da354c18783fd1ad50c3e1878cb91c8635bc2368d53116e44a466980830b5e00c41ce85190a4a119419c832d117232740688a2f116a0914023818f19ce294c07d80f5076a013c7ad48b9916e11b46a985190a4a0c3c2328cb906720cb4291803b007a35ac25e8ce7048a129462c80a316f922de894846d1aa60c3c65c8e431ade0ce409f832d0282334c45b83f30802357c64e83a710b600846538245117122de2368d53061e050c65c813f028222dc0688c9d00fe06fc0f081391ad6350c685920319cd11b61878cb91c8635bc19c813f065a05041d28fdf048a11b401091291ad622e442d8d5f07ee22dc04e89289173334c0b98d2106720ccc6b8827f049e22a404e892088db0c3c65c8141027e3f7c6858e431ade00fc0248c9d19ce07448ef83c72252334c699804f01a2020c017816908da22e453f875901ee143a8efc03f193a0ce4187832d028204fc7ef82451972390c6b7912919a603445178d33880635aa3a4ca2901462952187ce431ade359c89e8d53061e008c01c8043008232746858ce703a21d242be8d6a8e93359c89e8d530ffa1d249478d42861f0c3c6af82730f190c3e7218d6f1ace44f46a985af028234cc8ef921b08660c3c055820d0456342c01b92330ffa1d2470981bf03a2486464e430fa3be359c89e8d530b5e008c01c80431c36327468587fd00aa0744187521ba3be359c89e8d53028202b401c8043008232746858ce700aa074425c8d6aa27b011489e51df9ace0fec1f98c9d1aa600e489ec44f1d15439619c832d028202b40578043047d390e6b3913d245e357c64e921b1c86489c6a983f5005612042198d331ace)) (q (ReplayFast.packedGroup 6 0x14d48df4c9b87fe473a162c035058932462fa9234907f17c441f47718b961dc227fc2c109fd323e1d391d4991b012c8e9411b83ca046a645c417205116de02585b699130dfc33381af2249321e9129252990b14b42b54c598a764a1260ac53b0712441c9424bab86a214f488290cb0292375c7184b8386b6042435982cc96fb06b47884ac58a6e495242cc53b10b129fe1bc829902460bfc36c8730945f15344bcc5310ad125de14c83590ffe4384164492f86160e32495c56107021c7c091915d10710b1e0aa82c701b12216041802d110912ce1bb84b29253144c28d89218d5a4232462c12306f20bea45cc3350652060c11f48b784f60224010487786b221dc16548b58a7a052a439c5791cf1216604f814a90af1b548dc483987023e623cec03d03c201da3b8c043047206623acc44508ae149a33cc5c70b59177e0ac837f0199175e2ab8ad502a116c601485b110f113fe073924689e70b5416d82df1c6a39542fd91f2897300dc2de83b485d717ec92242d9827e050416c42898b8e4652013c1bb004e010417541bb83760a2464744299aae35341f88d628513069c214828888df04dc27644298072069a1f4c0370b7a384a0ddcd2d004e0fa40dd81a687d3069c0228d292516069c0208cdf008633f40228d2900b634949018d2e84bb1c5412e430f8b7a485216cc17100860082144c2d90512009a16cce8b034d0a2622a8d2c84bb0cdc29187090d1905fe37584f280df2064382405b804e016c037415b9a62074c692406f837e01bc0d380cf80860b62037c17f191e2e0c67e405b804e0974037805b02fe1e7202dc05b0cb601bc0df822d06720ccc894828880b701bc0bf81bf00b61e742f586250b7e0cb419b817100ee08b402380150326194c93682cc80b701bc02d8d23038e3512037c05b037e149428c830f00de22540ad80cf074e102420691d51a8a0734686804308be21620adc1bf112a01bc2df85f10c2e016c37983e9045a215a067c06f037e22546b0817f061e19e46b68525019e146428f852319aa0fbc02d815b0ee2013c65d8d7901a224ba0adc30f07de033c292851f0a32148c03b8047076246bc66a8d6d1ac235e46748d55009e24aa037c5d70b7e06fc2f88617061e0fbc067805b02b601dc116804700860ec401188590866385c42b840d0de62eac0378cd7199e332c6648cbf0bbe132c214406f809e0344237806f1ab6338c6a48759094a3df20adc5bf037e17c430b80cf00b6056c25c887d0dbe219225cc5250a3e146429184fe82b7175c2df81bf0be2185c18780cf0a4a147c28c852302b6330425c8d110bbe341c1f785f1074e102443291d51a02131c01191ab1a1d056e28f81bf0be2148c0ad887d10ca1d7e09384ec82b7016c0e680cf02b519e611982eb015e011422a841c8baf17c40df82d523e513fe0ad81cd198212e62378f8c87d334340e68d4482b734f42378cc680b716fc0df815b0be2185c18783ef02fe033c64c851f0a460fa464487a1235e47cc6518c9f05aa177c02d84c709d20e9c20491d51926008c8d586f71941016e64285f110ca325426591af193e177c64a805b2362200c41c86cd0dee19ec65043e9837e056c2f8817f019e32141f4887d036e3254130846f193d0fa60df810d0b7e056c2f8861706660cdc37a82fe82b705fc0ad813b02fe06fc1f4415b82fe06fc0ad83e98f3a011c03b415b82fe06fc0ad879d0763012c03b415b82fe321c64c85bf037e324c0ad83b122ca3244646813f06660cdc09e82fd194604c416e85e7098e10a21d8c17f037e0cb419b879d059a08b41f4415b82fe32640df83ef07e2056c64a425d804e05fc12e83b10972175a1d8cc9109fe326a12ec17f0afa06fc0bc85cb00ee08b402380430046012c0c988950cf20ec49448c85190e327c64d8c990b5e0ff412e84c708de1cac64a43b190e6013c45b8d69196e354467283ff01a201bc3af87fd076210cc45a8656916f013c6a781d319c232bc69d8d3f107603448f548b5865a0cdc440c709059915f62be8c9b191a0724648487399a2074c6634859845a172c44086568f3b1e746458c8d03823242175c14105d51a6637583048b6721cc34c457d8afa16ca3cec79d039a071c67d479d9a2a070c67f45d79a82074467f44b983a612e22d9cd41039634522bec1d3038e347a27fc1cf03a6322a25ccc9b039a3422187c5f11ed50bae11980aa85b3172c11c819482ff04dc09c82d905d606fc09f851f0a46050425c857d0832105c20884eb061e05cc01084ff0b66148c28c84bd037e336467a8cf3094a33bc196833702fd13fe2918519097a06fc196833719c6356c6a484a51a5605fe0bf84ff05920ab44af45b38a46146425e85b31a5e3e6c8f38d6d08de333a2d9c141027e05cc010813d099a273446288eb0b66479c05c8ccc8b67337c2528d2889ff05fc032430f8a3e148c27581bf06660cdc17d84ff061e0b6c0e085d70f3a13342d9479d8a4a147c28c85231a5605fc7c645d79a5e05fc68345b3827e05044bb897900410c3e2918519097a04fc0a08cdd1a3a34641878d168afb06fc175807e89ff06fc67681c119de05fc67544b980fe34fc6708cf1027e147c28c85230282105c20884bd1a7613ac69e830f894a13344e689cb00410bae0df803f061e0bac6788ce11a76345469f805d094a01ec0ad8f6b1a7a) (q (ReplayFast.packedGroup 6 0x21bc86587ef1a1e1c144978535184538265b48b011c1224ba7b5c3450d1e1a7449b863b0e02375c44985a70fde25fc49cc363071524de49b89390b4d3d6e53f81649baf332449b4d0d8cb633ac1a2865709061cc438a8745170a18ec71490210a6a0a3c63386131c6d33ae6eb8ceb0e620d647ad8f6b0c9a191c31983451efa181c36a82ed0a3e1ffc6ad838b0fce432c6864f6b8c9a191c1e9837f027a158468a91150dea1b5442b83a521f611446954f5b9ed60d147ad81ff19da3df430386d505da147c3ff8d5b07161f9c86591c30df13df67be837f202a0bb437890289efb23bc2ab8f7ca0530d641bf8e4110ae0cdc0b882caa02b147c2a58f7d1c813d6e0ff8ced07a60d641bf813d1a2a1ffc88a86f50daa215c1d2897f1e1e34ac1b1806322060e2c92187eb04fe1da471cc0b301b133ae6eb8ceb0e6238e42c485c90b7e3d6a7f6c7051f1b339c4494f5b87a6120c6954e399bae33ac39886510b26189c0b283d303fe0dfc09e85611a2a1ffc37886f5090634ac7cc8cc3059e08b40c18d669ad712743d0827e99d707fc1ac834519d6064412280970e621aac16582cf053203cc71c8d5b07161f9c882814487a71b5c1e94ceb9bae0d641bf8f5b05021cc46758523066e146428f8525215a0bb436c86f11f660b2c0b8885699d70dfc7ad828103fe0d641a287ff21d644547d9829b1fce356c1c587e50fce430c8658f8d1ad6215c67582ec9ad707fc1ac85930c62148428b851d085e0bb424186f50dae1bc46958d6b07aa02b465f84be9fcf345437a86d50dae215c318842f090635ac0104fb3868a25fc4e0891919ae439c4974f99890634ac6b583d49f1b335c5734f7d868a33c44774f5b83fe0d64892827b241a08fc0b9808921ca060c0c791dd21d6165c737c29b0041375e32d8dd70e621c6c7378f5b1ed7064430686ab0ba53d6e1bf86650cce196c7ad828104ca059409e815d0ffe390409b897f12323c3c49785ff1c1338243f54f5b83fe0d64906823f03060594332866706fe04f471f87ff1c82114c4bf891906163fd2737c633068a14f47144e3f8cca199c1bf813d0ac243ec7204dd78cca199c1bf87310e2a375c32885c70b7e1be26ebc65b06b2375c6bc82811cde01b43068e410a460cdc3468e3f059539be69a8e411c871aac37c4e2f8ac238ba720c35921d6445414e85a69af30d146bc4e3980820dfc2b08e8d1c5f04cc0ae4dd783fe0d641a2920d047e43940b8819121d60a742d38d798e8a27026bac5430772336c25d4d7390520db48fc4d7184a20b840a74d6f99a20dac62c87809adb203c21e4c59a186055231fc34f0a7218fc38288910f123162168c68f05a1341e3748d069ad734ac01f8865084135a63a887ec9acf47cc13b420b885610b41054d61840a09fa6afd11523020cea6adc36706c62b426abc043240935560218f609a930d946a44ce986ce33a26a9cc8d083d3546883838c9a9f02e47254d4986c62e926a3c5a70036032a6a2c37f225d350e14e833a9a83044c0a74d3f90b2319a69ecbd1016e2bda699c58d0b121bba698ccc105a134be19d91150406169a696c04507a934ae432841a9a5306d47d94d238cb61c7a690c3bb0905347e047820a9a3b02e42ab81549a33080c3344d178cb634562b083810e3d343e59b8b010a6a18ec3824d0b85da342633385a69a0f1b8c2d34cc7998e1cc267ac55519e133be14081ad00fa07c2663cc0317d634246778b9d0c662fac1a28cc70fa133be6018d0b1a0e2fd4319834512ca25a4323864d10ae33bc38287011a1a14a429a868f0c0e2fec2d383b9091e12ea677c88f112644643f78cf5071615846774d0d8e021a3c37c4d099a162fac1a28d09173a1f443f390cb19ae2fd43f59119220a25944b4853d029238c43478d0d0df21c5468783bb10ae344610191fc9a1f1a3c07984c117f612a4253866120d934365ce85ff215d34265f58d091a1733245ac4d099a0e2fd41a28d090fce432c1a28d0717ea34243f591190fce44140ff8ced12ca25a429e814b029238c4382809701e61a3c68586f510ae1c541dd84c117f612a4253906b0cd641b2685c37f0df217fc33a865b0e3e144c28e84650826118a684c96512d20e2c1b38363158e2f7c36c892b0db207fc140924d0966475c8898129018a02a40104d07868a18e466b888f112644643f7838b06ce0d8c5638bdf0ac21b6467a4d03868a331c1c64cff9c6203cc34784c099f7025c45a4cf98aaa055267bd10510b133d61768cf38cb619ca678c0b9219133be1b38ac699db19948fe4ceb8a9633a605c815499cf1fbc1c54ce586f20cea671c0431c81338614c88c499bf044c2aa815299bb18e48668cd699b7148422e4cd981e6130266bc639244133561dc8cd382121302668c53d24a9333e14c8ccd82460bfa2e9c3bb0ba5332e1dc84c0999320f429e912124a9331e3f390cb1a71330619a8244997f0af41224cbd81e643a265dc241048a07fc1464cb982f2085a36ec6d30dba169a65bc0a1043132d63dc87e4995f0a648dd4ca9830607ca126c14104990bae0eb82ea8ec7153c92f402f805e1d8a3fdc3fd0ff5328e1bd923881c7072407146fd86b238ba233c40308cd05ee019817a8cff1bf433f41fd82da07f23d5c16d0f551cfe0b6873e99130a046444ca1869a316245ac3511169327e01b9232993b) (ReplayFast.packedGroup 6 0x38c4382833501e6025c3478cfa9ae3080c19d4d6986b2064435582ca9a1f430c3dc8d710fad2e3e185806b070a2cbe6b480d8926f0d147334701965e1c0414c8ca3068a24dc6878b8f0715214e4298ab2971f1f9c8828b8f242924de14c88c5024624dc0cd88390cb602cc912908c8e0305946a48b2f05160d142b08381071645b43f387eb016644143d990cb2232057409b813310aa375c380908d059e05e48d78f7d116a2c0406881f11b1e17fc1278674a2db2cbc14586ff054e06dc8b6908ca3a717fc0f851af8c7607dc10a516d9a920d141c587e7220a480c2428e4b1fea453c3308f0705b648926ebc6ff0e612cbe59791af0532343c1ac834524360e2a67dc63319d52cbe0b2856107022cbc059815d026635241ac834507161f9c88290cb238633ec19a82cc965f0e042b08b2f10aa196c6a486ff054e06dc1a2916d17760e2c3f587692232036433a806300d617fc8e98b06965f0e042b086ff1a2a215439886f50de248a46a4834507161f9c8658d150dfe1cc41c0856110aa04f41468dd719ae2cba8b6d2270fa203cc1a2916d0fcd489e91387d10cb635243f287e70f724414865825503ea33ea76dc183048933ee1ac834523860b3c0c1828d1db633ea913c3810ac21bfc68a88550e621bd43788661244e48a60c181ef02720b3a913c6ff054e06dc242828d204548961b28257196a1f42910c7e7071546fe1ac833b0592063c739515d83221aac1674b8f8fca1f9c8619105171d24de14c8d15118a048c37486e3033605cc41c91b9016624dc8df8b4a926f0d141b2915d0fa21f943f3853d0f7244148658bab19ee09440a487030e0a0cac5c280f30d1e18cc8fe82cf031624da90dcbab0fcd46be1ac8299235d44268848792971f48648dd8cd1171d48666688ab2a42b33445a5520399a22da28ffc11d206947e66688b7ea3eb04348c450c5870a43140a94b3b830607aa553caa723762cea7dac0971a35331e0db8fb5198d47ae1b681549f6b3ed46648b769f6b3ed40b2466f8532328c6268555176602dc1b681550f1e0a6433751e78bfe19d28efc13f053643aa338c53d06a246ac0a442c7816e0dac1ac85570cc220a41638d730f26018c0fa87690f7a446406b8257012e066c0ce8b23030609140f786330bfe19c27daca7f070204f44cc899d1f6a43ac14e8d6b0cce19942d387150b661cc26b5c13d070243ac14d81ff0ac2345439886f123aa3f9c6b5815ca3ab063c08282ce9f6b0e042b088551f6a1cc48ea8bb30176303c591828d033a3e9c71a8fb9229e0b7c7754fb59766198438a8fb4a3ab184c8ea4fb5981e0e042b08d150e621bd442a8fb523ab01f48e9c18303dd3ed65d98b23051a06747da4d6f8172155c6b751cf817646fe29e886aa37702dc1b68cf8a37306e446251af86f604f4091833b1072080406551aba24238c28cac7b50f0d464e0598838a31b2cf41858c2ca30321645df517da20a0d64866516da20a43a249bc9370b4e07dc4a7516597561e3a8aec3650fa207dc92487e4a2a31adc166513d819620e2898c33504ed44be883838aa20743bc57b4e67a186399a870c2cf191a1302674cce9156506de0db87309c8701f4086813a9a1f0d941b38abc90df189411f471786b20cd415e823c8cdf0d645d541b790de331c3378e430e321c5c37886f50daa1b64870828b036e01f442a81f0836f0d146a4838b0fce432c66b81b7165e33546878cc91efb2d2c7be8b68a1c3390c36c87190e2e1bd4870828d030601f442a81eea1c7150c87d50e19c861b641a28d4907161f9c86586d519ae34d487081b7165e375e36c8359068a35241c587e72196441488a8dd7219943860c1885503d5375e319864d0c8e375a33cd0c3105119be437866f0b0716242c1466f998e21bc38e87150cb60d1433c828b21c235241c587eb2232438c2ff86130cde415431d8b4b16d23df458050e3868a35241c587e721961c0437c50e185320bf42fb81b90c261be41a2870111261fbc3e8908d99922d2a33cc71d0e2a196c1a283590cf235241c587e70fd6441488c908d0bfe184c337828d0c66433667d90ad866a2eaa67dccfb04852cbe60e8bbf1efa2cba846c3450cb635241c587e50f861f9c86586f90d1e1ab438185070a0a14d45e28f0f817611da33cc35905320bfc17e85f70372060c37e861305921a7433c81351e1d19e62fb81730cf2169c101833b048a01040a1502985322eaa7bec19d06163e9a68ccd19067533ae87182ce90df1cc44378cc719d6390a6ebc70510ae14a487d4ceb99d60592690c33506560ce46af4ceb8db21b5437a86f107a633ac6eb8f7d051e219403e841f1a42108280ac33506560b2a7f3c0c500413df61bf8f6b1ace062c03e81f29ed716442c783350656081416682cb008e03fc0104dd799d6375c36a86f507a63dac147807d1e1e3df432b88651f331084226841e9ed71b6436a86f50de20f4c1bf8f6b00fa21947878421083e45f47bec857040e1b5437a86f107a647f43188f990a42145c7f38103097d3dae6b3833506563822721cd1502c91c0634786ad0e0121be43787309a1b0a7434647018e021c0c31d8535171121be663871510de16ce3068e42858b16cc162486f998e1c5468686650cce196c6758f5b1ed621bc37c4e0985960b34023819490df0d142ff861319aa382431d866f10ce)))) (q (q (ReplayFast.packedGroup 6 0x2e3e355818b059d2cfe5ca81f7013a0d0c1c590bd0fce14dc88287b318f22e2410986ad243529fe6a481b7185e06dc1a1838b0fca1f9c3f587b9220a446442c8c7119e629fc04b814b0a6e31e435682cf199613040c18c63089e2e3c59f4cf381e604240a4853718f129fe0b2915d13f227d453f86330c8e215c6798d1494ff0d645e980bb0cc2095412b81f51db647e2286cd1d01724422170d0c3016e343c2868154852b0a5414c81b705c229fc1ad8165160f0ddc09e8123118a0cec133883894ff0a6453f8ca306862be467a8c7e85c30a5458382e09a4f0d0c1b28cb7a25e21625c1c55521912c1e0b2837b05320d6c09e812306762a9e41c808f019525fe5538b0691030dec1ad8299027a048c4628561222a0cec17f85fb040646e437e870b21f649b2170c295053206dc5e9837b19460d0c1b28c7f1a6a49141c583590fca0cec86187b903ea48fa14ad1811c7e0a5214bd1e31a390a56398829506b60b8414b8b831a6a0d0c1bf9115067607d444087e707160d8c6ad897f16d24a3c04e87870f6a084c0bc82c901fe04145c2cfe71c5d22061a191050f662e2416481791726027410942e186863d6c1a18787220a1ed43f3838b063e0d8c60e8b690c7a32da14bc343231a151c14b86430c920b8488145d583120b3a170c29b053a0cdc19a81770ac243ec2d38667035e345494a85ed00f2434214bc547066e463414b9102852b0e343f391050fca1cc41ad837f1a6a44541a1928917122e144408d2702ca0a542ea8b8306760b2494781f5040a06241b192930fae099c17045d58ac243ec1ad837f222a0cd414e8d3f052e190c8a3429785360cd41ad871319da0afc74042958ac243ec693838d0fce44141a18b890fca0d6c1bf911523f62e0c19d82cd05924a3c0fa82070d1e1ac4646819506c649b49188ff10046010c01e87d70baa199c1ce85b51bde36740b78295052e3ff404c80070c4247228fdc35b06fe0cd414e8d3f1ace19942d3926d0c921c4a69fc37f0cce09dc65cc5fb1a292206398838d0fce44141a18b89170a0d6c14791fb252e22025c2d10525120d0c42c87b306b634fc5c286b3013a32e294bc38d0fce44141a18b8925120d6c1bf8d35222a47ec38486430c924a5c1674b8981e604245c4529785360a7419a8d35031207540b2929586fe158487d85a71fce199c13f51fba5120d0c1ad837f1a6a445438986b323f60cec102825b252a0b240798b898292051429b809d17114a5669a818902ca4a4e2b0883921f61f528fdc35b0e2634d419a829b057e33b40b28e8186b60dfc88a856121f649b433381af1a2a09fc2f68fe700f207ba71fd1810e6207fc1ac92931c7e463464491011d0222e40bb829d0c9e1914384864b0b4e475400d80ac9c7f0dfc3988d2502ca43ac8fd856106b20dfc88a91df0d6604242a291d5059e43ec7f381911c7e3512949c37f0e620d64140918d1a6a43ac8fd86b3021215148ea82cf00ee1c4a8fdc38d0fce44141a181ff06b23d6c63b8de70c9e14dc15f814b012e09128c0d1fb23014a3e5b48ac518454a262a385451a7d46063988d4906860e2c3f391050f664a248c08547251d4a266a4834307161f9c88287e50e622e4c562925503ee31dc2849288a51f0d6c5a5809d158a05145e280f30d6632e638982cf0c6632e2944d2890fad4a2e3598ccaa5130a445c15285813e42e28fdc1651a920d0c1c587e7220a1f943dc8731250a060c7ad8359070204f488a85610a8e379c32790fb0d6647ec19d82451f670a6c7d951fb870207d419a82c901e638bc0a480b30a6e47ec5e25285868635241c587e7220a1f943988f5b231a158409e83430a8e379c87d86b3250a025c0a5853718ed4a16327828d1a4e1ee41ac8d49048609040fa818f0fae4a24059928523f62e92944c839023a39ca942c1b505c3055c7d382e11e014a0e1988244a4bf19e43f25249835a2312922cbd3172a328c1b281f718fe0e2c3f290c30f7248fe8dd8af90246231441c819b0166094260ac343182934fe1a18d3f10b22b145c2522f868621628fccb3f033a2f4a7adc85918dd33de0d682fc99d304c409d4b0199922aca0dbc6ff1eb606da380c34521dd06de66486ff054e06dc2428b010e020d145b483630a7a0e2c3f287e7218644148658cf719d222d40a48e310e0a2e1404b80f30d1e18cc16784610316062491788690a86118c2168fde96031bfc15381b70e0247e4242834519922da45c78b00a47304dc94152378fd60e12674cab30aae33a2919c10d05f548be14d811d23fe03c491e922b8a2a1484232522982120a6c8ff52278426486e0bc82cea3f30d1460b91f906c644ba5c7c06b06c60c2c5c78db10166480e09b883902c946be0bb8e6ea2db10dc81c50a9812e32f6382912111691c0637f8701197a3d6c1b1837f23be07fc1ac83450dfe356c4bd897f027a14f46b590eb0cb6199c332829d0e8a38a42d38c1d0c6606441228fb38152029c0104cbd8e02375c1a2838b0fce1c0465e8f7da196441429e88b50e0a025c319920c997b0d141c587e7197a05926bcc513215132f68659105068a470c65e86ff0e020dfc09e873105020a9c0db915d059e08ac1168f7d0cb6199c3328e41090a35e41d284609efb0d641bf813d222a1bfc6b583a524a63eca6ebcd350ffd33ee865910506b214f45d590e9116a) (q (ReplayFast.packedGroup 6 0xec3848ccd036e30fc04f81b900761acc623853703060d643a882c901e604146638ea50f0e0a043b48ce117651d4604f8ccd036e06e414c88b9181e0a045d983691a8a216418c80bb0cc2035c3a882549a8b1e1c3b48ce18176035a65ed0b701b51a9e3538f6f1fde369a353cd45039607447a941b9999a06e465e8ce1199a06dc01d91df03fe26644ce835902ca1a9c8ea8fe71c5e0b3c949822d0456025428b87128d4f00ec66686a718a53386666828d037132f60b2837d051906e666681b7133226740dc8cbd23be07fc67081b9197a33340ff803b06b234d487582bf1cd933868ea81651fce36a413a4cbd8372333465e41b99df6333401d81b716462ecc0dc8ce1181e067462986a71bce120c7d64efb999a2b7270ac18306b222e4164813903d207cc6ebc5f122bd35166c081c51b1d3336392803a998f027c0a34cbd86fa05925c2c35110b100ee01d837515bb0e040b248ef8592224e39d878b1126470a39dc0f309e70d44874415b89261b4434e8d0c81a71cfc39d403b81a6463401d815b11de05942798da891df4324069803b05022c8c0ad8261231a0a9c5c28add198e32f46268dd711de303a65ec3d30e6123be1b58555022623bc0a94b8582b600ec12f8261050220e44bfc7a11a29056e01d81ff02b6449413a8cbd007607fc0ad8275224a43240698999133a0d6409e80c5167e477c0c88fe7047e08f402085c7252523be3c9876911dd056e86480d300760a04591918d054e1cc491f8c0f02b62b741b58d1d0f261da466388ef817203620adc0d3219200ec3988999133a2e12069c03b231a034c14184f281a700ec666897f0e52057c1418173231a1ffc8fd81a72252163c48c88ef012e3514710815b0172034a4bfc729199a47cc01d828302be33348c686670bf61d3c17680b30a962bdc4bf815506d630b24bfc97f0f1d36a609e81ff1a7e490a692c3f31b85333601d828302be00ec89281ff04ea32f60ff8359019244a4741801b047a064459f497f86a23df24a7c29905f50b461a882d08cdf025c33742c786a214f465e424d91261c1a01dc2c7007625fc0dc8ccd036205941ac8299027a35c437e8183219226644ce824d024607cc4a782fe999b00ec0b28d0b12fd06e60da8165053206e42fd8ccc92ff432401d897f19c2303a689c13703d13386670816492ff0b1c4bf818303d209360c1918d06b204e412682c892ff432401d8bb3058e46348648b23033a3e9c62982a71a263bac16f897f1f71344e09b8d8f198f01ac6638c3492ff43245918fa7231a0a9c37a86f11f6247540e98d8f198e01fa01dc2c7231a13cc01d81b5053225fc8c282fe92ff0a641ac8133023e06e41648597031e39cc944414f8d6e0b2a01dc2c7029e060c0f4803b03d5253e34085c10b4d13ce0c1835906a2093437e82c90d1e03cc718912121d1093629e8351066a22e48808633215100ee01d818306b201f409c82c9059e05dc19a829b11721bdc2e091010c2a165c2c99146829f053c14c82fb049a253c4a6829906b204cc08f82c9031e00840a091be849b053c163918d02be0a6417d813705fa0d640998127023e0b24166871509e609347d38ffd049e3492126c191049a25fc6898e35246202dc477497f838e35f41278da8849b093406344f3a2ca25fa0a7c2c7231a13cc0a78e149a7b388430b8ad18bda1c7a0a7c15f06b234f458d8ad1016e053c5858e351afa071c7224b0b96163bec121414f8a7a0d441b680b70c661c14443889121861e240a790e9252f04344334d3d82be1ca469e8b3d033a033471a529386b20b3c166818f1cdd38563948bd089e704dc163815f1c7e1ca469e8e451c2a13cc6164e3f82be033201dc18306b200ec01c8e3ea51f02dc56e528984e60cea922c07f001e031a163c399058d034e45a90b701a51d463a887be92ef0af419d42c7858e0a32433c0f3027519be3c488b4858f463486482871766219c56e866f058d219e43390c9050e267409e82871a1625dc14c80ff24610b1e1638c0ea47f0a646b5c6d905f9219e143886702c9348e30981ee90cf0a1c864856118a62ecc0c1918d19f61d9c4338d6b00c607bc2ff86f51a4619d267dc35119f547ee3ff91df028206ec0d380210c6602a48724d259a4a47ec722523186b20cec8df81051ce547ee585833aa3f31ca464151b984f609d42fb91f2a31b43243e28c82a303198472851478042029c3285103a20a051a870c3ef0c0943261c181b6967f0dfc59f4f5b894e1c0a76dc37d21d53a0609782fe9c7f440419a82c89ad702ec06c42d1a1d238c407982d09a1f150c8694d0b8ac20e0442a4cc1868a1c0a562c6eb0e3d29fe35690e092731ab4494c109059d0a561ac8cc10591085e1a08938836f0a543908a7f052a0dfc0db82990db20bfc0918164836f06dc617836314fe0a541a18d0f24422e5404e89f913ea44143d98b8910b22b1492a8c7118f214a43568929098212fc16785d1091e05e410b82130c6607d467688571a15356e33382ec9a1f06dc53f89f913ea0a540b28b8586fe477c68786ab22ba47545c24d0f86fe04f46b58b3f8cce19947204a7f852a06dc53f82990e422cfa679d12f02912cfe5e9837b19461b641b28c7f05fe0bf4091819b15f202dc8dd879321861ef43f2825106320e2a53fca7f0e420a5253fcd49052a06dc5e98a7f167d) (ReplayFast.packedGroup 6 0x11949708462a5e708f431292f18b961942899c34922654b6e09192daa5df17343075133a2664852976c019018d4bae0488430a5b720e405992daa5d3005c06552db9a2a4b6c18052e78dae4622972c6d90e3d48960cd9224a3cf1a3c8f386f8a5c7048c18052e18772121214bc29710b14b7e3198240a5bb1a1435c52db8336196c12952d98dd646228fcc35123f14b5e054823ca5ab1a2c24a82a4a56f314c95b8c2ca5a70a8417e52d1850206b41bb9124a59f125c34647e985261fa2966c07d0c291fa618387e8a5970a8c19d52c9802e004405652c786860e2a441c1f5110532de1a18cb6a54b43a471880f325494b1690a912119394b0e1c59107242932d665a8252a583061403c81f2a57f05c40b981eaa26703ec89952bd830a02a412052bb807202b295cc29f05fd4ade1838c00a56b157c8c452b383ce1be2958c07d02751dae3b5838ca327048c8c952af80f204ea43dc3f90bd221ea956c3ef09094aae0918838887b14ec21e52a98e4a0592562c37b15890aa6091919301ad084e1548212956706b42598279066a2aca953c61303e14a9634790d2a2630544086924d16fa1c548985239a4722df28e1c35123854a8e14f8b7c93830cec135c26b13814a860cd82e4a53f03d407c87469213171c484492b8db224aa12bc5cb04ad4a760ff9113047e4a6e02192998b8a065a682c13901e1096612c8d04a52707447fc4257807a065a129c257063e094a947c6df024e1d3491184eea513170430b85950d71490e2e28240a17342e445a523f890a0192354c6a90d3606da918d0f91c61489e31180d2a43f0acc718521ba23e48663c78ce4a42b0d2429b80fb0291484617686f90cb6479a8fdc7e71ef9447e1a8853d220a432c88f51f9970a448466b4cdf86d6337a8e7c5890d71447e45a911f0e093e1e08e82a49d3703ac15247c785663a6a3c2c04b1f0d0ad63c287c70569470e88290cb21d20ac471851bf8b821ae26c8c345070b36441c251aba3562f7c1868c0ea3570c241858beaa26744cc15c513d802e44f28cac6a90b4d4636121823f008648428a3c3ab074a12ea684cdf91b62034472d4215868208520dbc6651a1100ee8a381b718a61c8401d51879cea37fc0688dcaa2cb0b3402382ca9bbb37a416d8ddca28f1c9401d5109813a35ba864c01b002a02aa85ec35b0d66151438950a982723ff2846c54308ca14842614ffd834600f41644c9f87de327a7f7c5950c2d17ce2cb85f31ac200827d9c3e308413df61b183849ed717142e082ce9e2309dc13c820501913bee2cd85930ddd3a062468e5d877242fa717c5c70ca538562fd86ee95671c545594da982ea05cc13b4d998aba1c7a6b9cffb1eca08446f74ccd9d0609ea568c1d11b39068e16487ad032900ee0d181b700762ddc6648c54956709a417e41a3a3f22b4414c8e1503460dc41a9803b15660b34165813316fa3c4417f8e091cba3dac8c84ad182be2b42580c48d0a860ee425d4ad180762c046668c2f15a235be05c910919c935162c98652999b00ec6668e151ade2c02094c129004133961b58d1c995b150c8c349c1811e487a45ccda31c9603446f847b7892a149a3dac34107151ec64df89c100411eb616485cf05991e5614c8ce48a5307dc3a843258a7218e4383424d8f2a0c9210cd15f03d5082e105833a8347068c1ad824d007635cc6d4828b1b320d3404e81f70f62351414885290e2618cc10c87b70f6a1e2492a850911720d943d6452983ee02741a685290a8e42f40578cad117136666b98d989b5336a46b9c725034535b68ca821899a335b43c345d583360bf2170c1050ba9068e86482e08343068c0d091c88f630d343c087b1028a33441094d45869a0b2c166817901e635140a24cd181e6486a170c03b05c233425c4c6d905fd22e614882990fae0da460742e1807635cc1a9824d02be2c041b68e15069a07dc45c8b8905320b846648c2e9c2b00ec3948b929ae742345e94b89813a0d3401d87810f622e2491348b9813a0d3401d82cb059a05e46a28b88849b09346b98d99036e2ecc3598c470a6e22e26d4c1b71765366601d81b716ed35ce1268d729b23439c7184d73807606dc668cc551766473c5bb48b9817621aa429c2991d010936392824c8ea319846b9424d82be1a3c01d824d0ea207dc6688af9117248648ca885299a300ec347824d03ee02dc1b68ab315a20d3466890c305c246ec6178c7f1aff0a646514cd18eca035a559c68f19a11d4601d8b9500762acc1b680b70d1e1d4239bc73700e51d467188751110d33468d58cd09a8b46541094ccd99922da2643c1cf1f6109365e98b4b242a14f41a8863b0f160932580cb0115f1316668f833a95a302745ca499d9b2235fc0e78d9891730274559429786d60a5a3a8c55718b10b062b090fa837317ac568403b8372060c666803b036e0b046f382cf187e03cc29d809f198e1e1c40787510c6610f23a8cccd036e00ec1608de7187e14ec0dc8183059e03cc66387870ed2027c37e832f202a47541ac8877048a0a0474680d7176638bc94742c18372060c01d83590ea2193c160888183fe0a0411f42c180761d443278359199a059409e81b7133226740dc8183070222042b088551c2a22e416081391ae2087c0f7926d0c16321a45cc03b06b21d4466681b9036e2674327899903060b247d982948ea3))) (q (ReplayFast.packedGroup 6 0x4f5c2b6856b139a152c2a8854d135e23944d881251c054f5e45d83a51086441486593d709e638c4079868f098226bc9ef848520c14f8e4d584baa7c344846ae53dfa20a432c27984a91c614e4e1d283ab0a7e4e4c4d5c893097922ee45d89ab0a8215e493848bba3f222ea9c9c3a507564e4a93ec55b21f5273624d852f27ae2734421856b0a96154493e812511c949c61d483a524e2117c9eec63327b7025c16353d98946129433853d7a19644141d28e3109e61a3c07984a7098226ba9eac3a7074a0fe482b5031a062134478453d3883218729e8c6250c5209ea916c6b324594f3e1a7863b0a5e1c129d3c283274d4f3637885c70e123cf29e5c03f21b900c62da8030a0eb12f483a84bea793407c0e78ff4908f105c2e18846a78f2cf43018c60a787012c6479286870f0d441c34fdd826e03c2018c0312785001626580051fb9002626580091fb92fce5f98c36a78b16ac43c53c3886e386a188c40106214f0691e847d22b14efe86d83e8a77b00f40eb807ea777173493d53b98c7201ba9dbc63d0c762a2a9dac5eb0bee07b21f3c2bd07cd18162ee8604832717140f1822d03254ece3798f3ca76302dc9d553af86ce15443cf4529818614a29d6c34f0c7601ba9d5c5510a5e4c7a9d4c55100dd4e9e1aa911e9b6b0ddc6da47418fce1fb488290cb103a1d0471843b78b7a0eda68cc35921d634629d2c42b08c54e8e4828907060e240a6abc1e30456355a9d0c56309054e7e20c91a0a73b00dc0c0539b9ffe128c7f853999f063de42518f7ea25f44bc85a5397a20a210c1c7539589ea28ba6dbd10509e536b66d684a31b6d4e4e29f84baa72307046ca45178a42145c25d4e1f8a8612ea1dbce1f076d4e3e1f286df10f92c1631e8b04a4f714fc8694d3186b2060c69851a3a4f6468c328538d89e6478c0a9522d853248b2851c3450c76428c3da538b871e4e26339911910894e1e32191fca70b19243578712a707158c427475181861d429c0c34902914a2e3f7838c998f14ec66345b182124a2a0e8c1d10b6135061b58d40a3ff04048ff4ced840e33b2967c2a3259d36a619c81bb0c660cb412140298052019245bcda9116d1f6e1a287da8eef01843bb406f8a5e01ba9bec34326f94b2e09f92caa05b40b47d7537f869a052a43ac12710e929fe0848a7e939b27344d884f5135d273627b84f913992ee60b98bb8a6fb3f140a5520981fe48229b5c5c326d5495e05b9256a15b42b412151eb816e47aa9bdc8430ad54cc6998856aa6f32f2427a8bce9a5b116c6964dd38f4213a259ac1d103863f8a595c2090c612ca659a8b2909ea2caa59ac4f909ee2cd26ded06b1b7937161a1879e9b7b36f46e28dd2a6ef148428b84bea6eb0d340a4537386b61c4a9b4c17126d14dc619a82991acd068e008829b0206068a86fc49121bd4dbe2488130a6830a749a0536d880241823cac13d0f2921ae298886aa6d7011443453678686052a835d36720d60fd4841536982ea08fa6e2c3f31b894d9e1fd840120b14d9631981baa4131254904494f824e253a9b1cda3038e3eb29b0c5c10b8a0b2a9afc52f0a56312a9aecf1b20a60b8c7e0535b86de0dc421a535995de13d4579535786b649b438953559eda3ebc0e18da4a6a7151c22e535186864a329a7c17102e607ba99dc171267538362a88e0c83130624026534d85324d2e1bd82faa1bf0a6c86f53498b96045a904c29b2411086e2a8821b02a14d1e1b3838aa68b1e8413c53438d6a0b2a9a0c6a31d094cfe1ac82cc9a5f0d64697516d89261b84276504da2da413299ecc4119422de299dc17303d14ce68828ca0a66f41dc84883fb1b954cd61bd871e9a5b1724696531b95be4c6c554533386f61b8c96953318e96054a863c5510436054a7afc367218d36d6683871e9b1700f403f499d9b163d7c6da81c503a226727afcd8b03a607244ce4db59b06072c7aa4d8b9b1636d40e081cd133936d67e181c31b69362e7c08f5f038e362a997c15702754cb62e686b690ef06442e088769f634cb47d38fb103a6363a996d32d1b4e07246ce532d8396071c7fc5315a62a313a995c29b01fe03c2994c12509d537766ee8dee9cdf4454737833aa64f439c1c6527fa4fe2a42992c5510ad540b6127902ca64716542c486b6829f05c40bb814e9f1b0d147c68cc0829f168c2c8814ea64315441b3931f8ad64c763a58154a6370c2c569525786da495a98cc363174d4c5e7d782db1e114c5627a8c48a6270b3434091518f5a4542597cb2f07194b7e2a684d2a32b16842cb86ee8d371a6c8ca51079942441c3da4d3986a2441486588b51a72025c96f5311a43a0cea976c5bf224d031e97680c70b4d46ae2e58198963739f472d82dd1c750bce8d58b1b161e0c1c59140eb85e603aa987c78302614c3601c8e8ca617003c0654e25a1f63892984c30d18a5031e00d80c6a60f0a9419d5305883e1212966c1eb259a07a275ac2af055a3ad2286c09d06ce1432075c0eb26071a2415252a3823e4a8a980c6ad24591e963d281aaa5ff07146e64d1f8c52347a899c29322650ae619f82b8a5fb08cc1454793868a1c121a3c1f7068e1dba383c34b0e0d08662c485cb043117563c787930ede1ef414885d504a14bee1a190eea5af061496b52f986ba0cea97bcf970a424b8290fc09125c143a690f90e8a5eb470c3b352e18a86) (q (ReplayFast.packedGroup 6 0x10742cb858f074e0e9467f841a91fb0d9c96346bb868a335a250c53113e10b16018817d058a0eac394872113d626a44dc854d0942247c35d84f5117627744b7830d071a1f9c3f69105103a42d464280f31cba272235dc17d006226e425082c513d615341a185310eea1aec1b188fd1256261a4f8c343275d254e018895287f70fec6dd49d3901e21123a9c7530711273646b92691281271e99c884293830d941c5417f874e0eac4f589870aba049c0bf42c1827a0b024dec65b08ed26ee05d886a93671e3c4d8d10524d126be68982fa935700c447e499186f2333a4bac2a5138125a64f880310e4227e24afc3532155252e14c837b171124f62688f48926b130435c8919874a0eac488c545097924360c182ce9197210c8658c9c91830c341c648bd821a42ca45dc8bb13ba27f427a82c513d522ee1d289fd0fc31ab466943df87be165c2c783a7074a15e439386150c2e01f420e45e5850644fa1efc3a5074e0f7c2bc841a87bf05f439183df137115d681890128ae315642754429806226a20bec17d0fc210a42b883a507de15d42f290048fc305f41f785970b1e0e9c1f883fd085222f43f0442988524ab22f2c5970b1e46822b8c3a7074a415c1fb906282fb15d41d288c1119605f445d85e482fb23042ba857103be079c46581bf1fee3ebc0be879721b23a5409b931682fb0e9446085750ae2079c80381e51eda243481581bf07d205f410690c91be515c61d283a7196615c2486c8c10c6624342b8c3ef0ae124362ba83a7074a32cc0f381ba91970e9c2ba88c111963f640ed901291970e9c82083a711963e3c46085752026079c841813702723ccc76290f521b6382a468c37b156515c62b8848491970e9c460857503c2404a460c01507de01fc2ba45e5a0c20fcc848457587de15d42f24805a0d60fe420183ff20b51ec62ae85268eef0fc41fb8dbe8bcb1ddc2f243b7806e0eda162c55d058915d624283a50aea1ddc3d883f107f2324c2b847fd87fa371a3d8c5750eee0e9c3d88c950ae11ec62ba8777074a0e9c40285708aeb15d42f2857187520eac2b845e59b960e9c1d2906107ea41da2bac3a7074a201464c446b8aa20dac9984031806211ac214c3a7074a26c42bc84288ae315d42b8852688d711ac2f287fd0f6200c445ec777074e0e9482b83fd20f2079c80847b180621ddc1d283f107ee418c0f390048eef1ec41d383a50eed1ff63fe85e508d600c41d3907707ea0fcc6e590911177079c80e489d880234923fec3a508d641822f2c03107de005403f85e48fc3186483c45e588d600c41d383a50bca372c3bbcdbb07e2370a2f2c46b00621ddc2f288430ada1ec61ff93d48bcb00c41d291052196179445a8d5d012e18cc230890d00d622f23bbc031123201ac46545e580620e942f293d520c119f69f084f28cdb0a641ac911a8cbb155485845b982da05bc3b7457786da4ec22a5c8d124ce24f2235d2ad006110e629e84391ab90e6e88c866c806300c41cd83df13a64b144b44469893e1f721efc57708d20f7c9ec927d0af2358a1efc8bb139a0e6c4dd91f911810e6e9c9839b0062150c235439b874a0eac9f142c5874e0eac66240318a7a0e3c3bb854b08d20e6c1d483a51082210c422884b0f721f0c88290cb27be1da488c84f3116a38c46ae80f3012e00c434786330fe61ff48468465113a14644608cc90c6a02642a78935058a1a4c33e895f1a6224441ef80bb0cc2094c06c81cb0ce90f7e49a83510df6252c3d593a70ffe1f844c8836312e90b162dc82c521aa4a7c32e80b507be11e23bbc4690b4a210c2f2d105219622d421b8d5c8b4b14f41c7454b8a7a17944e3856b0a9616922f2c469074a210c9ef92708b4b0e9c1d5856b0a9a33144de446b803e005400d89b30f6111a66a683510a7a007c00a83a5003611ac23489af10860e3c3d888cb084e216421dc09f087511a623584691a9a351c4e9446b88d2353445d853d075611ac71888910f12207427980f31cba0e3c4e9446b9a9a11a4347877713a60d4445d85a51356153c03786330a7a0e3c4219105116a025c42587ef1182332449a85e508d6257a3bbc543228d1796153858f002a12840cb82a7003e00541d285e51a760abc7488d010eed34ee00f8015074a3adc69d8777a1c6042a2f2c2b105663de2250c3a7074a184c03e841e88d7441427980f31a620d648be8bab12220e6414c8991125e25d2234cd4d0a7a1bec96289690a9e15ac4208843220a432c2798e310942129c07b87dd074e0e9482c859d0b2e006c234846b20da398433492010e2a09c479290711f9a17943bb49ab8a7a1bec289854b135615ac4208843220a432c2798e3127ae128425387dd074e0e9482c84690e3641b29ebc3a9074a152c29e8513135615ac42190cb1aba18cc88288b5012e11944d78d479a8e26ea4d5cd4d074a0eac4b492c513a626ac8a35271935e26ea2d2c5a51a9a27c429e9397116916962d288d09a8f0d4429e93b919ae18e428584388b4b02742d24951903a0e3a2d2cd4d13e214f437f85a50b3a165c2c785a1074a1cc449e838f10864e9c6a389510cd202ec3308e649a9b15e41d28d4d1361273623e89cca1f7153c2b44cff80fa185a4e6c54124e126ce8fc88ca92d3232c01d8968936315cc2bb90fa935f44148658cff09e523962af9328917722ec4d9853d074e) (ReplayFast.packedGroup 6 0x115411e4e958af2118a73fc307071939ce1838e6f9a7247ea4a1c36306ca250a730c17302ee0de409786df0609394630986f89a4701f46914e4186120c344b8474d824e1d326f9c55502e605dc66f81532466255a352c6a521a5371e2ae92e69b7f05cc0bb934a8cef0ab433b8e0a9b731bd430b4db79ebe0e326dac3072265353603c818503d128c6359920a8e2f06b474c42d9a76e28c431c8a3a857b1c5c6d48353066e0af416c82c89233147c29184e88e2f0dc48ef81ff0e2e35348608191123135361b88353057a1c5c11c82cf03fe350c2e38d4d02be3a0a6a6c27b0b5a09d248cc0431a991c5e3ff837103fe0d4c6a19115241a440411e85cb1b6a1c5c0c785cb06e247c44f886250bd624626dacb3f10fa27c238bc37121d60d4c0ff823d057e44046db86f90e2e04dc2778db49b6f0dc438a89f10bf64dc26dac37106a607fc11e9101031e1ffc8dc8163222a477c49a80b31b6a284454d85311b6e29ac0898e0c9b6f1544533838f06d64c726dac3710ffe07fc88091b901661c5c03181630076153c5684d5f81b21db42b54ad181b21da442289ea8e2f0dc41a9911503fe08f40c791df22021ffc8dc8935241a172c6a182bd0e2e16b48f985fb15a133a601d8a8095a30eac674471786a607fc11e920d0b96247c4f842bd83fe0d4c1b882bd0e2e36a419d42bd86e207fc1a98ad121820af416c833a95a318cc0dd87ff06e207fc6af85890c9a45e413a8ad123e535b63bb8db895a3357c2df8139195127964f28d6d039e2b426b6cd8103a63d926afc3710c6606ec0ff804123be353648f88b69a8f169c59f85eb083534ee0f5891b11fd24e63f08e27127134be0eb91f29a4b042493d4d2186ce399c8f54d138aa60f6423c4207840e4e1a683c5c10c8134063b680d88257125409584ec99ff1b9c37085a699a715448f54ccf813a35b49344cc5868a3fb21d2c1ff04ea444c1d2823c996718cc85e4ca781e636da64cd105219613cc87c8702992b089411b833a992717b434485a687670ecc33d879723da1b3216fc2df05b63ee2643cf1305ba3baa5dcc32d043e02aa302c07b00410c462d7805303960c4477f860497130d64386858e967f18942fa85a6956711842db806493fb0d149a349f9910e2244861878902aa221627988851169175e05c84270bad06f62ac81bc93b31a0437886ee939b455437749b78c4e02342184015802a36d24d5c0151a5d268e00a935692d300548d74953802a39ba34dc0150d3504a600a81288fab00543ea41b7802a06da354c0150d5124d600a8fe6923f005459f4919802a390247bc0151abd23ae00a8d2091cf005468348b7802a22da42bc01510ad0b6600a82d88b5b00542d646dd802a1b7246fc015194d237600a927691af005489a48bb802a49b2455c0151ce5209600a88248b4f00542d34021802a0082451c78d0b2610c23dec3650f7a48da3e6c1d5250d1c3e01f83ce8b430c1c7be459d8bba463a2cbc5970c7618e45ab459797f218f45ae458f8dee46fa2a5c5bf0ca510a62f881df23e50f7e02a83f922390c7600a8243047e022418e43ab86ea36621d4c33506560b221d3c6f50c390e9600a85cb0b590b1600a82d9034d0b0600a9333036d00c68498dff086e418200ac015074e228c1ef8969002a0e9c2988031058a0c5442191050296025c4d583a9074a027c92a88e70f9a2372018c2c1002a0e9c475803107be28bc4b442c5874e005421483df12d20b04475854d05890e9e1ef89690aa210a41b382c5806214c42a542c18aba0f7c4b482c5002a0e9c1d584eb021a0b0447b803107be25a42148367218d00c61ef8969058a005447b83df12d20b142c789d90aa210a429880310b2e03cc93090b48b2f0f7c4b482c5126a246445d458f87be25a42a88429074e0eac2ae84eb021a42cc8618841058215aa2a5c3430ee90b061ef853112d100564db80150ac616720bec343003714c43cf4015874e0eac2b0932902c225a4162817d1a2a46540918839002a1cc4160870f0036247c065858f0a9e152a2c7c96913b205f4785454b82c225a416289d902fa34548ca85970b1e185c968854a885300542148969058a268a214c723002a10a22cec969002a0b0416285450e61005600a80310e4a235a00fc36f1d6100564e6817d0b3a165c2c7801f002a168400d88ab02be237c5dc80c712a60a1c39289ab016e4602455c39902be05f44e689f112a6165c2ce85a10b1e05f44e689f1018e19844558e5093e30dc4141912492a71c944a948df939a05f400d88df0e9d27961cc8f6f1b4e07347fc49b9873207ca48dc91b1372070464349358b1e16841d2893493b3276427a89e4939b1c940b1896902be26ac2a88531006249844e649eb8a6215aa4eec2112041272604f8df091bf057c06448ab939222ac05c88de9393030c05d88a293733e9c0e28ff8936f0f7c4b449a986ce1ed24c3c0b910d52506392865082ff4e242b6417d87be25a40be817f058a1cc20bec17f02fa0f7c48fc1650906151c160417f923e05f41ef89690b3a165c29880310e4a235c334838f24ca21044a090c30f860d54141817f0582114c228911282ff0f7c4b4854f11ae196c00d89ab019202e467284791c1a05fc26884cd0e2a39fa48fc3df090605f61ef8969058a247c1ef8969058a05f44db496f8a620e3a48fc3a7074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e442047c7813e0b1a1abc3431ce50ae60bb81712425028677f839680530c1c14982b8803b1c9400e835d190e238200ec013003202ac050887b01420d5c3918d35005216642c88173002605d400e89011206445419e835b0e221c34390892307161fac3b49119041e1f1c496828f051624cc9a785ff0c2a19d432d827f265e042c7a492e09267018c71c9202925b16642c8817111de185c6b98d3a924705cc0bb8363118a1f1c4d8892492070e041ab49018e461c844f648bda5c203cc9bb487b8e462664932892686af2384050c39906ad00a605083990e462384643893b06b60e04050859902e605c445e80db01ae02cc058828b0492120c4328df91bfe37b4014887b1bf923863918164917b24ec3918767220a238445e896524d2248a470c9bf125a14c49bf48bd8ece441444cc34910b11826720895b0616255a050c8ef113204e430480a11276226e0b981711bc637a40e08dee814305c447f890b120602846f18dd9055a37ba304c17702e2182244cc8ef072e1c8c0b9817502e2226449d81651bb2378c6bd8917120e23fc485886b0166321c193835b04ea240c48082ad1829226644c88ef02e604cc44d890511fe242c0508ddc913724ec6bd4899872e1c8c44bc17302ee23140b247c793020c1c4b54781a50a48ba1abc17502e20d5c11e839686e704f41b9474d8a5e331236fc3430a76052234cc10f12b5092e1a8852f0f3d067e34a86930b0d059e1ac82c881a70d44185838880a70d1437f90cb220a43a4153819f258a1f1c042816702e2130434c8ee1026e055c6c18e2b00a60344125889701a51a660b88f7f0b32043434c813b1f0a260c37a8f7b202e3e041fb91cc8d3301740b385e705c6226c8e4410f833e126c32e896512da25ac4a486991082210c8619105219642d47f680f30d1e1b7c4b0854d1132059c10788e106ce05548598057021e221234cc94909361d3434c868f12ba3fb23a6c17301e642d410787810e9a2384861896106ce0dec6f9469992921a643c090c312661b7e730848d21a61b7c4708513117a13b234cc94909360d0c34c895d913205cc0b388872186083c3a688e112c20d9c2a881552166015c08789f8929314c41a1895706c63e341c5912f0d1e1f9c3f680f3220a432c40e86998d3224ce471896091d313dc51748e38a6222fe2a6856a8d3314c495285130d324c9447046998b32049409d84c11306380a0cfc8e30b22168c35f834302e6273c0cf89db12da485488287e710864e544f3869907120c1c3a68984833f0074009810b033e25741a1889f11c2083c4ab8363225e227c470820f12ae0d8c1a188bf0712153c3a048bf913e2384107895706c614c41a181730616240c1c587ed103a3e349ca84a712c2049436b9317256604ea44fc34306ce15443a0838a833f0074009810b033d083e0b981771189067e962817302ee067c487820f23860c1c3c7884312e61d3446289cb11d228bc27b90b31c8626b2107d2c5033e243c1a1817302ee1f1c107928d1efa23a44628972841f4b1444f86fb068605cc0b3817702e21f943f39105219642d445a8fed1aba03e407a86950d260aac10788c5117e25cc934809906c624cc3eb8e6f0c460a040d08948833f0c343e3819f1aa242d20cfc30d258a227c37d834302e6059c0bb817101f203d44f08f8305560e343f287e7220a432c45a8d5d041e231445f897324d202641b187d70c46067a107d0c3113e059c47483670aa240ac0aa87d700ba092c041820f244d278618682b3264e3fb23e3c17302e23d543e38fc6833f06740cf80d2939f19744fa8965258a273a4eac34306c63df465383848d330d9c1b188f90d322612479c68f1f99238e4fd896b258a275232ec7270cba053c4fd88f30a7a16442d186b906860e2c7c687e71ebe44147f3450d82e2270a0a7c1730cba1c9c0a78327129e058447181710a1a270e29e83430716329c7c6493b813a027c496465d8e4e197481948db8686399a32ec65d138624ec1b38d030c76058446d493b8a7a428c49d49c38cba270c479c36702c223ca4e1c53d068605d40b8838526fa0e1c1c4868f012e18cc31c87e7048a270c88283590a8213cc7af80f326ee3a5232ec9e120da24ec165896b23860c1c3c7898102c236fc479810d0cb941b666488cca0d70d9485142cb86b20b2a82dc367214540ce39389fa8a1b14341ac8727029d143649f816111f214344694ca78d1e1f9c65382cea06305cc0b88f6505be0acc0998ea8a05715448624ffb918a22ba7f6c52f1981321e09e8c868d330de40b98177025e1a62471c36706c6238a60ac36518293f9e2798fcd81e649ea7dcc24f1f593d261dc8516990f0e0488a49b1871a26c43f3495192a21fb2477c5990b2205cc0b892cd257e1bdc37a933b02e605c409c8137059e0c0416f89570e4224942cf859102e2194c7db90331ee20abc7fd42df91de0b7c6438f0085bf0b8c16f8fa691df400416f8f12872f0dd41cb414f82ee05c41648109029d0b2e0bb817111de0b2a69dc17302e234ea1cbc3971e913ede31d89849af705cc0b88de91af6070c6f14f4982ea05dc7a4833a9ebf27ec7af896a9b573dd47db81c31b550bf637a82fc9f5f3d946ce81c31f4d3d7e34b89d49e93004c00c80ab034d3bfe0ba817706aa4da49b2833a9dd7193c1ae936886e70dcc1ab911488ab) (ReplayFast.packedGroup 6 0x209200cc0090b4d004e010800980a605cc0878171123606fc00985a30012007400c858f014227b47b28fa71ffe06a4489807f0d323fc41f78ff700c217a425184b90fe6386427291b11e02400409a86f509823d7a050c175064e02841c1805302e6043c0b8891b02ee0c3430482fd12d50066004801d02ea02841c1810f00a605cc009817702e200641ac814f0156226c0b2809d118a24fc492830b13a90026050838302e605dc11888d30012053c286816506c63fea004c23111a602840298173021e05c448d81bf0026168c456858f061a27b47b28fff0352244c03f85bb119a1a5c34c8ff107de3fdc37a8009200108c60ba80a1021e014c009817100321c441ad835d115a02ac453830d1ae505d605081750e4e0e0c643816482eb05c40298173021e246c2cc81bf0b22185a050c053002600641cb80a111621fb41aa8097015a4da47758633058e234a050c05301420e5c00e89a5059600741cb873d00a605c40ba8741047e0c9c2d1805302e6043c0b8891b003a163c4ad81bf0b3216441184741a7ba269239ec05302e6043c0b8891b037e16642c881750b461fb411e832706b22e244ad82318c2e08c437a860912e240c47ff4397821e014c0098019072e249c05588b1013a226a34cc10f00a605cc0b88f691f5607047f9463f894e00cc39e410f8e9a18fc029810f11de1d041ae87310e9a014c08788ef0e820d741ac8699064e18fc0b9817702e207ac0f489af24061bd4031813701660b7c4b888af131226123a0c053021e23bc9b4863303764454029810f11de4da41b086330e9a18fc08780530b3216440b9817103d607a409b92cd0dea0c0416f897b115e00743a0474d80a602861c980a08e8325c43a689848cbb1564432463f821e014c2cc859102e605c439392cc86e71b5c68a410f86e6241c3a0863f123a05cc0bb810f10460d8c4628904821f0dcc48387410cba245c08788fe86e705c4029839706aa05d411f86330c7e0dcc48e93db0fd918fe31f8741803a229231fc8d9112e241c1b3891d0cba245c2a8853d104623fc31f890b068a3e341c587d3225e1a3c3a0891501e6343c4874897923a014c0ba8171072e1fb41aa8097047e18cc1634823868a014c0b8838b1a721f9a3f6c05302ea05c473883968a53497c3e843958c760ae21c8c38b063f1fb440e896e857314bc714423182e605dc6b5420f8a723312087d2651149014e11882b900a6083c469831f0ac634d41c88281123a26940bb837f1046043c186853112a20e321c8d265127d0c7e11882b900a60a0c49f8383041e234c1c8898711f108c618f820f00a614a4643839504620a0449388738a9e4eb2118c31f0a52321c1ca88b1041e04f4029837f0ac6004c0bb801910462ee4147895b046247e496285a51316263c421854325c244148658521246213ca2cfc551275914a6107856323650c7e1a2820f0706158c02982b902ee05c40b28529051e4924643835f13860c7c1b188af124a3edc667452980a60a041078563070605941be8d350b3216440b985a302ee26ac462838312da0e341c2c7ed103a1692107c053057216642c885a302ee0e644548d351332231c4fa803b06fe0d1447b8165139e0d7c10791f90502087c118896d12f626fc1c683630a864b843f383850a42441434784f301e612fa063c0b90aae36da029c053057219740b1894500a6058415c80530cba058c458859f0b3216442d180c70b3e1664334887280a7225c450820d05720e648d98c87067a0d6434c8529118e25344fa899912f6352439887d10df614f41498307198a3e343f287e70fae4df431a86370d1e1a4c882809b09e603cc07a80528a5346cc643833d112e14a4298894312a20e2a4c4cb2f25ea0362294c39905720a348d988a1190e0d6439886990ac20e040b98171116226948fc92c51316263c4cf871f0d861bc437a86d703de14a44ca807d1f2e262424489b0933f167c2cc8668912f0e6444b88a98e4e0ae432e8163133d22861cc828a872304f415c8391134914a60b98171027207ba1c8c391072a445215cc2b9003a233215cc2b907221c9c56e42b985720074294839511620e343f6881d0e4625bc4634529a22a04f439191b2857300744fd82b911620a141b982871152228429488a6857300741c18c150572233260ac8b102e605dc4568307115e2334462872702c927ee00e89fb0e4e23324fdc9fb073234d40b2828d06fa44524fdc39506ba0a3a4fcc37d25f127b60b981711f5d279e43e8dd293c3151c38944058c0601ac20249dd831e25a217ac03d0b9e4772177c2f505de0cea4edc5f704e247624e5c1d7019d0a263848288936f0a7c91d473d81be1cf2369c6d305420bfa4d8c4f70a5e15342b48841229a0f6496f44c587fe13124d6d3c900c925962ae8964930327746f84973827a3b6a3bbc3f90eed25b630493a292cb049c96c42b986b60ae24b0c17719251a962a286a48257157c095495d86de3a62428c53f10a1255e1ad922c9293079c9e9493b8a8e4e12499c5bd273924b62e093b291d70cc44754449889226da491c6471a21240e207885a920304f494a41a182d606822f9c5fb0be523861a490e890f70cbc9b847e9867e1fa210cc5bf043121de2df8876903f1574176820719fd1f06150868c8a0b0d94282850708ee1f0440f831919cd1d4e3a985688cf3)) (q (ReplayFast.packedGroup 6 0x45740db83ea8c0323bc016447ba20a4332003c00702be1ca463e802d08f62bca2bbc73f1069001e3988c4d005a15dc56d8bb10cc2001c3ba81bf033a24ac6064007805a14bc5d880bb000e0e3a1cfc1231295001e01690b90132026c6648b751762264c4218845220a432c3b4911909e638c46ae80d901e61a3c3198635000e0e7c5f488cf01ea006c39b865f0c0219d2479c843220a2e12426c551109a334a477d1f91879235623e8d7491a31ccc3cb447186b233aa0cfc47110d1006e00d819e910b006c442473780361cda467c01b253d068600d81a0801b006c006474780361d1a399c01b0e6520d600d8834906f006c41b48c9803647da2c3c01b0b0d230e00d90d48e87006c3a1450f8036143a383d1f9183514d629a86970e0d22ee20d85f91a550c66330831890c3210c42591c325150e5642185a4869f0d3c1ca484f812e4b823ffccc917211f666a189cc8eeb169405d88410f72094a36dc34b277115de2bb8bb08a2306b446880b3226111ee2bb8bcc8183155c33080c310522aec6bb402d805a283c0b080c088e3004424c43eb82e234521cfd105116a025c1ac8d31051a42b2060c0c10a9e2a52060c0c1152a00b41cf43a383fe4b44259865b016635da060c0c10e422a5a060c531005a283c09e8a9907d628d4060838f14b2210c4258671220a432c3f7863309e622d471880f3012e1a3c6988a2108e229d43e8892f0746291a238c729152d0fae9d68a98818314c41c78843219638c43479105116a025c27980f30ce218cc1a893b9150a158c96292f7151900b60168723109e1c94016c557153211c40168a94817b1f9c4fe402d82c629d41b3893707d60d9c1a8820d118605540a980bd018200b4910447188e22a62016d105219600b2238c52f07d60834461843b148e0e3c3388841108618cc8619105219622d404b85e514ea4c8485980c1010600b221dc36d01864eaa1f5c43b14ea0fac2508723152910ee39283eb946a2a641f58a750a7a416a1f5ca35153221cc1f5402d80360d4429e84f30296335c06f802d242d0fae0b18a9487471ffc53343a1938e321215ec28305790e7e0b08a0e873b0ef4935401b80360fac1c08511073e0e843ba401b8746006c1f585110a620e741cf88bb13c613dc4da843b138a0ee423886db0cb6352c4468d148877006c43089a10876233a1d1c3eb070221842888531073e0e8446a856910820e8c23d89970eeb232405843a391aa0d0c288853107460e843ba91a680370fac00d86d70fb1239e16a8d0b05bd1f663ec8d1491ab153c28847d98cb61444298847080371f6428888d50a9a1c8400d83210db5006e43089a70686006c28848d58e4227a2464c0b31541209e298882687d70fac47a86db07d61bec39088fa90c31f641f5815f0e4a23ea3ecc6fb0db71444298854f0db51dd6190877487d70fac0a687d90df60c8443088d48fb314442a887d887d705341f592a88fb314c436dc7d926f51b4636d86d1003114461f5851113ee1c844f7447b8aa60e8c1cf83a10f86453426a810d1072134c05986c31a2e11ea42bc37b0dc61c7a2b3c4931a1914461f588c907d61444473899b06a214f437d83a30742159c68a89ef0dae1b644ef885712f9159e1f5865b13de0fac01d8967258a2744288853d0df60e8c1cf83a111da277c2a9856691db04946e3451187d623b41f588e70a22266a473c3eb0e5227ba46ecefd08c5236603c92a300250576267905e8143157c050815c91af43fc01448d38d5a335228bc51708bd23364e98946918f20e40488177019523164218845219644648f38cc088e30e3c8a984709177278c27a89d690a70e04375885288e30e7c1d0854f08e122ce1c080b09163153c23948af816611ca456c41721051f7e01f90a68acf159c3ef48a988560062453c1b90c292296865910509e623cc71848a18ab2462244dc05300260f1c25e486191f602e444d48578aa60d8c42b412f825e1bac95a43eb8e4e0fac0b088f48cdf0ee4337868f1aea145c31993db10c10fae39183ea88770e741d0922f0a7610ea44dc39f0742155c56a81548acf452423843eb8ace14442ab81630df60e8c1cf83a1116614f41f548978dd613ba2b3c5570acd144629e83a307421bec2ab85110fde27f242bcce70a210fae05c83eb0fbd209631c8d5c887318e421c456782c623544d3834319e1141e2af8e028a0b17e44c1431981760d942a785050f3e0e3c18c91d1108111de23b85070acd208e0db8014903f05dc0ae47f3a29622623ecc3a107461f623f6cfc5028919c61a8806e8cdf150c3388e3101e622443378f9c8fab190c00c474d980231dc34b8c828d9707043654741850212ca39ec3650f3d1b7626784cb1e2d1aa66748bf08d371e14356923c8d33081404a460985324cfa302c6051b66070c7bf46058382071c6c445f3808e4a622ddc1ff04fd169e1979116841f18e410745a39e2e3c7c2658f1a8b3317b437a86148013002440f4591801218122c7c009167d14360048cfe89cb00246a3431d80120c72160c009058100560048014897300244d143978012389217ec0090d3504a60048128859700243ea4231801217ca0dbc009036d06a600486a882ef002449a41758012239a0b9c009120105c60048856829f002436e410f801232aa050c00911b9014e00488d68043002445d401d8012) (q (ReplayFast.packedGroup 6 0x251e4598945a6164ba436b8d15070204f41ac812509de17d406588ab1a324764044894508e2239615f8eaa8d4b151c25c446992461432097c9c3025e14c42348a5108e629cc1c78843220a4e040798e8114f229c452880f314e6153c1a486a5277229ea239d397242911a62b18165138611a424684730a8a25bc4219105216a03cc93a812511ca102c09d447388d2123409785311386251c1c7884110861f0c88290b5116603cc0598e8111ca0f5c23989e9151511ce2a7842708e527a64498a88928f23b4234c12f08d227dc4b78843220a26c2234c735025e27d452e412f938604bc4a3846913d214c41c788411086430c8828899270203cc7408ad719ca259460449e9938611a44a3812f0a9e14c41a4838f1082210c3e191052702052c0798e8113de26fa234c947025e27ec2a78531071e210442190c30f86441490a89e9017233947068469181527ee4a3812f13ea27b6298838f1086441490a8c48916302cc4588506928f04bc5f6812f0a62153c2b588410f86430c4fa8ac1017233940a88bd708d304342ae89ec863714c42a78859013e109c663831b08d2251a097c563025e059247ac1b7001104be298838f10961fbc4fb8843220a48bc47a89c3216a03cc7408bf71cfe04bc60f48f593ee23d4298838f10961fbc73f8843220a485409288410f86153c2af88b3016627b461248f58a620e3c4219105027a27dc4e3835d245e158c5fb864f1bce0c6447a8b9e93db1bac4f68ac493f301f499748f591ea263a458c3d71161224e58088931d0127de2b1816513eb14c41c788410f86153c4f7c8b30166049436b8d1513db13bc32d83d708f127a656c92151581270e2b189c302c9278e74189df815224824ebc85b09d12756290935289533abc25490069387270c4e9c48d139b04942af900f10be13aa4e1c9c3138e273445949d18b8a18524e7cbf3071927361ae81250abe04f44c286e10dce1bac3c6864509d6145424a871326061af42e7898f1d55271e2b18730938b07fc4fc49c38dae22cc68a885b02ae13ba4dfc09f188126d60218e8c9363485454849af8782107a4a6c94d1521269e9628a9e934b485452847b7827e1eda4d1c493127d11462288526934308ec09d499f8dae26124cdca03141a4b145094921924226660538012932f48f48538244932b3f8416d90489327080c121498f83fe47a2482c98f120a28524c7c30d0616293a4c5cd710a1926262a8931e930b13bc4bec85b1a2925ee6e68dd10cd6373a4b8c2a3247518ae31592ea92db1b843738645097225146b8490f921e2bba4b5c12d00250c168de830492cf2fb462b8697189120665328a4f103232724adc5910275254628a920e929b2a7c34b8a5c929718c400c4945866a32fa182c2990609250e0909258927f193432380189243248400949358a5e14ac549492f83fe0a0411e489d9a0215b21fdd251113a0fec82b481f91560252306c6070c1a00623b6c37d103d11062b6876d01b5088622082211171249e93c8922924b0f1470f492191563e522bfc55f018a15fc0bb468d89261a322bfc4950afd23364668ae8923b0a7c97c48cd919a0e3a48bd05524820eaa48ac48d0a862482487c6971591242e0908012920f22ac19d4905860e285a480c15f068d23fe0038725068d23ee1d48e6d059d23e6220848291ef06b496948ef88fa0ee420e4835836623da1a3c3470f671c8c00343eb924600621a3c3eb106a001a109c7b3067e0d940fb8213068d20d63908c7c87d7001c01688350e420faa41ac8ef106a059429881ff000e0d74016837f027a1c8419d88f90c9e379c9cb88f58d0a14c40ff9367216a025c0799113048a0a042e782bf0f0a1af447a925291f314c41c78843220a48bc63648f38b9e091241ac8ef005a23cc41a48f5a4563972479c721000d23be0038721189d0036169800c8d9f1b3c0db464b81da1262322c64b0c8a006241ac31917991a268c886891c29001e41a8163000d23160ce8252800f001c6288007005a231497d8af4918b058441a48bd8692052a41ac007106a1ca46404835800e31fc6288835117a128457a48bd8a620d0c2a7879f06c630ac3e88c80906b001c63f8007005a314418c8bce870b4e5c9174007800e058c1c247078c6648aa300c4f123190e561e384c0870b001c016872702c2313c3808af2800f0e141c18006870b00b40038385072a1c045784395870a001c1ca860118fa0d8c3e88c288c0300b429e803b17fe0d141c58f8d198a4b1465b8834870b0e140b243eba4ca2e421c2c601072a00b41f5838506c6499441b8b6687d70e54300838506c61c1c398852f0fa2153c1c786711086212c31991050fde33b4279838d01e6470c1f58bdc8e0f0e540168707106f1cc43e8c12312561b649264395872a14f4016803b17fe001c5e5836523f21f447c692c5198a20d663587e70d1e31d43199105116a13cc3ffc09711790e560b28731000e14bc1c2836506c62e8c36c8d150cb623142d24385868a0e141c542e783420b9a003c0070c021ca463e8729072a1ffc016439586aa0a0c88f83948e971d0c41b46018c021cc239fc8f30ad51cde1c7874b19c91806300800702ca00b439b8cc916e91cde626852f0a9e0e3c33888430c6644148658ced116a13cc718809701e61a3c1f58be9193a4bdc62243eb83fe0df409e83591a86) (ReplayFast.packedGroup 6 0x157456244ff825e011452c815f09fd2506210841d0b8638821e1d159078644ac752461b930a04bc0228a590c3a186c0af89fb09fe362c4d6461b8ac6121409789fb008a29640af84ff0c363fd227fc53109fd186e54a86ed203e17c430d85c500ca07346d146ed83a6368a27fcb09109a2aa2022c12f1c7e0112110c6ed0601011611080450aba01f409b918910be380a11ec28706aa0f8c27383ab1282089e4c98668844304bc1c98287047a089c022823d025e158c2468393050e0d5456a88b9034e121458083b91cba13fc6b88221003a0f8c305841e8443069c45c855d152e08840f88183081a24b42744ad58152029c4858053027527462ae8e02847b01144b28045025e29642b189d1047a0e4c1438355090622e47458725141f157454b81f103d218440c1822306764b745078e032312462c90e84c0941f123409980eb0982462c27449d1825e0a1c52c8563090e02b445c49b9850e061456a89b90be207a2320c1b913a101163208045141e2b6e093807915b5283e0228641136f04bc4cbc393050e089e2ae8ac50dd6265c2838226932f061495e93b523b101164cb807d0089265e320812f008a265c09d80f30e4a04bc0af8a590a620e3c420884321864414298814909e60c5468e8afa847b0a1c0c2823c932f0a1c090823d030a2482022c045130b158c24248fb866a080c17f88558dca00623e0c4930f8119069d08044847b26e40f4860b22bd089e17f829f1241051e21a8adc815b0a1c56a8595015a17b42f583aa815b0e4c1438355258226e46548e8b015a088c00b930681cf4af4053823c808b04bc1c9828706aa089c02281470c8201f405380a9121604ec49080e71945190603e80a7015208f6485813b0152248450681e90446285a0a3c227025e0a1c03e88b8808b089c03e8227025e0a1c2b188b9012e0114298838f108644140a380f3027613742718127086a35343928a98808b107421080450c220f52096c12d136d089e0978287044e08f43208039026e248424a8af115e919061aa8af100f204dc09c8921092a48ec27583350a2614744cb845e847b22e404b80a9014e14c4485838f0276210c0799102844f2bcc113823d026e225a11ec22715e604bc1c9828714b20d5411e803925763a2c00b8201026e04e419d84ef141a4c0c0c188fb167621dc32082ce847b2bcc113823d026e1b9c277423d825e0a1c0d38a5915e6089c1c9835522be08f409b813910aa0a2410c8a0f130a2bd62ae84ea90ab09041218183030e0cd4455898501e108f60c28a671b0e0902113caf3025e0e4c1438a5906aa22e442a823d024e2b6427786330472089c0dd919103d108f61c9828706aa2b5457a85f1047a26e257ac59503e207a42f68183058a088c2778e9b06752b568af89d090ab2b542ae87150bee13bc48c866904060bbc42a4af3825e2bc642f885b07552b764e885ef03e12b6e09c89b712411f0637287c092830864312894093a307c44e881e895b30a1c1aa81270276010411d8ea5002e060c0854ad583e207a42e28e0e957722ac18e4aa1892a22ac4d54a998a9202b474591b6952f157442a49b58bca26d411f40a1802e004497480a0952b4d8c7fa44a9895240ba546c065151a36c40e18fbe951b07349c849fd93fa128c25281391da127f68348139094e3b02302c605151a27f454a81c11b26128c6cd4a959b1a128c6c24a8d839a071c7b18f5d09463d5a302d399151a18140e18dac951b3f1c7e084a31f752a2e2918984950b2a140e781c11fc52a1682581c51f7d29d649f870a94cf06140f54a598e5204ba523c28303fe0d547d285e48af70334228c15f025d08f611c8ef4844308f4120822108a10f0e02283c30af528d62c4917a9463148c4d5492f83fe24bc1d28f95030a4b2c0094a2186e207fc1aa85e513ee4f443284a17827e43b22bdc57b0481283e0c190152201283621a8ef109dd27f63028d9693f70e6409749f78486172c11e49f59c0a24fa4f7d2cb127d27a60ff80c91d06003c11e82431e9e172c3288625249526ae96a833a930b124c96a8d71003125b609688ab05dd256e20183fd1b7525462af81250ed9251e06689208cf319e41c749458a8a28c2385c35921ed15fe28a8cda8a0f04b4490450592a2496427784ed0f6e0f8c490893f01520ef4915447186c60d9451f42bf885e1382097c56302ca11c41be812f03fe0d6409292090abe1db40c782bf015234d46a18245127e1b9c1be80b103fe04bc1ac81252412157c3b6818f047a099468a44718ac604bc15f816508e222cc69a85050dc21b9c49f87310e2a248c3524505870215fc3984471928e059215fc56302ca049409792090abe11c42468109231213ac2fc82bf0eda003c4ad878c857f11c42b1812f02ca141415f44718a0e11c4097856302ca0494904855f0eda04141be83591a6a07fc6a187310e16239603d813a8e1704944e689850a2a148438a86e70c8a18c425c44718a0e158c09782bf82ca482469a83590e620e04459857f0dc21b9c322930b1d1a11c438586b112da26ac15f829488e34c2c1ac8eab115625dc238457f824a0d6468a895109de17d48ec8d1911ca4dca283c563025e056c0b28d350e421b5c45985491a2a25140db86650afe04148ae410382063972234c71508d1141624681090fc2049480785070a0a04ea4e1c5ef09dd)))) (q (q (ReplayFast.packedGroup 6 0x10c0af854f0e5214c450881b50aba1d3c38a9189021a11ac53541b5808614c409780ad06e20a0c0ff83550ac615240da836b131202cc3a78a2108fe08f428281ba847b26ac3d84239837614146d44227a196089a110c5ef09d106d649a881914d9030e0618a4a828720a452540f18c722a4a056c12f0e52010c0a1855d0e4a02b40da8375091a057c1aa8563236608e4512891b1f6200f409b813901e24624701807f11be0cec370840b0982173c7084143825e057c1c98563236602b402183550e5215741108a2507ce050c09b807b047a10440dc84eb028e185c2918877154108f602180ad025e158c0af91b307261ca42ae8725044228941f38143026e110c1aa891b047a106c27783c30ba211a211ec043015a04bc2b1815f23661ca41108a2507ce0e4c2ae81431236237c03d8137088603340a3823d124213fc90482571de908f602180ad025e1ca43928a250442246c2b1854914d60b7c38a84e11dea189c978414382863ec411e81b90776185a1f3c56324fe121480e423d9f6206e430b85c10b8a1814548423b9da6072475141438ac6050a11cc55d0c3a06e430b85c513ba16fc1df85c1047e130458082010475089e77c847a8443157448b888b1589050e2418a9481cf4c0c48340ad825e38fc05680e715b602b44db80e7828601f409780e707262a5a073c0ad028604bc14381e903e2061c3058393050e0d5423483ab044e47640734143815a04bc0a18adb132d050e0978393152e050a10cc8bd14bd050e056812f050e050c56d81e903e2061c0c285990a0e0c020a1c0ad025e08641c9828706aa1574110858903721b9c0f58a670756060c2fa89191542050a110c729050e0d5411081eb0c2a193495e823f066a1102110c55d07260d540c3818308d22a2c4eb83aa843304bc1c982870aba07c43948640815b11440668239025e0a1c1aa80ad043206c40eb8220847304bc1438355015a08640d88239044326141108668847306c4143835506de061c0c282c512da23ec026833b00320a7c009842f012a08e44b28ad8843302b40a3c6eb024e0c02056c451019a02b40a381371419051e056807d015a04bc1438563090e2bcc09b84ef008604bc394855d0e2a380c93f86011e7e265451f40ad815a051c21a85630906375c2104147815a04bc14381f10c1607a40c18185030e0d541c98a8b028e050e2ae84e909d614340a180eb1315051e09780ad0ac60a1c0f482c503e20e4c305818706aa15743928147044e08f41d5813b0dc214341f38d70828f07a40c381f10c16060c5458185254e283c54c40ad8086158c2418451028e186c21a812f050e29644dc881f0432061c0568240903f0f4486783fa8c3729f452180c11411051e097828703e207a40c38599030a29640a380ad09de04844858581103d18068168e748b3b442c74182bd148d13260e4859c896724b420f4441826e04e491d8920876f02ec05c8abe873710dc1db42259326185a110c20310dd01361b78e04808b04cc09b804d1215010e0978045008606cc0af828303fe0d541108e8313ee11a41d54221808a04bc02181b304e20af40af837103fe0d542ae87152216088452380a7121613b42918301135508860978045008606cc0af87830e2a1574138865b050607fc1aa861f036e124c276831d0c6604dc8e98531071e0e6c42241b38e9e0dc414183550366328c150829f13be0e920d9c35505060dc43a781b303fe46e20d9c1ff25ae07fc30f81b725962482021c12f008a0af40af8371050607fc1aa861b0442049c70281b3008626d432286eb13d1010e2b18483008a04bc3a783550506186c0ff8371044238141d284b314b21c94021823922d626b4112404394b208844b2812f0e4a0114141861b06aa263c14f82bd03fe12cc300856309061d3c1b88e05074a025c093823f00861e14085813b1222018c4fe8440844304bc02282830c360af40af81ff06aa1c944c78221136a3a0c3c189f709920a92110c12f0e4a14c402282830c360d544c7855d057a07fc1b889ab02be29642b1874f1442120c38a847f012e1ec42a49189024204cc92384c1075a353c46641b3836608824dac28303fe0d544da48f984e20c0230dc1bb034e141631990e489ff1c5416b8504844b2d048fc8b30808b089430d804514b204bc2b184ff0887057c06684830886103c09b807b1242225e24a8af48887057c06683930732110c0dad223036a114e0938896888715742418fb10372185c2e289dd0886114c05487b71241007e989801e8887120c47c84430481244663491f918f515ee2468910844b15ec11249dd8b7e490a4c9c3e30bda13ba328c513233d03c619a80f1115508964c981370272186c03d812f07320894490849524760a8c2ae84eb09da0f8c2088715127e3bd2112c993025e2964022861b09fe089495d8201002e01ec745813707260e641aa855d0e4a0cec298865109de380c37586e726060f0c20d88770c2d19462ae8063012e11041f18411081626b411c8ef50e2a19a48c4859b0b160e3c35b884313fa441445a8c7a844b04dc03d865107260e641aa855d0e4a0894275465180f6148424a89fa844b069c1f18411135a089c77a8f4f192a08942e589dd0ca210bc04a4227a3b2089a4fdc81f0b21264e09783990c36011452c84ff1fea2a543769223203e10742e18662930b) (q (ReplayFast.packedGroup 6 0x5fc06982d108ef057c52842d182fe034c0af82d0873f1a2c1524321813e02745ab430587b6198423c42d193762d4a15cc3d920ed0806446910f1a2905fe0af82d101a60c1453c83050cc20d640bf810904022984685872126021ab43f08a7b066a24341a8828d1432067415c87451f5a18cc538844f048508061ac8200860b05fc18290bd0c6614c4330938a860b0d6433b817f10a60d1c2a685630e6214c42b5884110861ee408486ad19f624346098793164d05fe4298305262a29e442983470a9a0d6433b8c11017619844bc8321113a496c0bf88410f7e21b404d87c304a619d423b8478860b214c1a3839f0e424d7c2a6830509ea312c2b2ccfb26f50c16390935f0a9a0c1453d856519f6210a182c72126be153487d8845223221043e187b9108602ec67d8c130cc20c1492d817f04a611e433a809b08ed0b460af80d305a2086233bc13d02462a9c8aa42d1873e214c1a3854d0e42207416888c5137613d427b91f916e62dbc469867685a314c440e88c513760c1487d80bb217219c43308b5f004a210442286370eea1f0c88c82d090a7010c0af88530433086453c485390a60494021815f0e421b5c14588e714c22d7c6648c129223062c9a14707916a357404b8706918b26ec5bd481d94f60d3c5164811989e13dc61b479381761b2633088c4895713d49334477833a4f12232c9951e7d0c8640e881108ed0c1605d8d0121f50b4623c8675033a21e2100c305232d053e1008f9481a70e440a78b9f0722053c5258391029e034c16884510a9a14c41c7884110864414364922f26ce2f0404b85471bce193c34786b3178e13d424584ab075a11942128911064205f2168d2651699034e1c8814f17aa1694421884b220a1fbc43890cb1fda1a3c3c98633220a14bc16890b526ce2e9c079809701a634c45844871a4d22d3218cd269172d053e390814f063211442a68991174214bc1a287d300de15ac1b083630c66210c5cc91050db2048c495898b05fe20e41808329066a4d9c04b831d03aa091218cc14f063228a452f8a3d279e439c12b4319829e0c645d08cc91685053e438814f068a14bc228854d070601bc2b5863310864414865917d216a3fb414680f30d1e24320a7c87108a2053c2a68991175226ae1b1817c932315344c84871873e0e0c1458391135621c4003854d0fa64eb41b18b4490e335fc09286d706e6239c32d8871168926ae5269265169d0e461b28343072126461a183798a621cf20a7c359027a0de414c89911ad235c40a7499b91d609da44dc5431135265e8ec8589224d262e1bd86d912ff047c95c49778c663ed2454c4611a360f14454496d924a372a17ec2fd1ca1257668a86f50e61256e130897e926b0d7c19d492592b622c248ecdcd266e0fdc6e148f580920f4235fc2d70b061afa45bc331066a0bea321c29f020240d22b3c29926c2185c33185ed12b9084e2b086430c92146400a81b70e12460a0a2d10526fe0514284821280130024321864911ea143435085668013151c9b98ced0d4a1ac4333800891171abc49244c39276151c33286670e2a06dc00e848f1d0a1c6c4f084c3066e1d62192c383064a300228cc6430c9205d225cc6490d4908560fb82571a6e0852112c2250c3906461ae81ff047e444c1bf91df032222dc3338665123e146425c469786f64b92192d30916790b961bd8e9911161c7a07fc0ff020a004a0fdc3510d2e4854890832483430d4437d829301ea1a4c15886950ede0b940fd81a0923314f4851416f8a1a159a0b6c16d02de1f5a48bc18f002524462a9924e920f14fc25f48fb86a232623a7c74f199a442c52348f98a7618f40518cd1194123de0ba871e91bf14ec9b348cd8af2412a458d06321220ffc6e648ad83fe0ddc48e48859b7a20146b64877884617bc20e486f81be22123c9c52f0f250f6e1ed83dd0e950b4614c830506b20b4240fc205002520666508b6e8fbb478c99e412982521db23dac31510b11e5666f8b5e8ea70dd4142851085a3432c88282d0860b060c1ac879504020dec14c813d1ae206440c781750252345418288388b3b08142ce432b866a0cac16643a385020e8a3a0c8b110711c5e950827e8d830d8c1b38ace8cef310c4398b708c83432c9e7462f86c61e7a312c4890fb9186e1a0833f145118161a293b88c0306b40f7459d86ee397a2a4c3bf09810d3e330834e8a0f1edc0094505a29625e227fd0231f72392a272c4310c5e0cea243d263171511fe01a8e2285870b0c4bb447b86ee23da235c10707290bd620588ac83af075c17a4451808623fa221c1ff0e8111063798d068803323c8f843e786ee1c5a1e1c39913c90e9631284e481a70d8c0694393839e19da038c1cf00e10c461b28367157d0b7e29883430ea5089e1ac822684af0d943da421993762de20dac42f165506ce1a486c0825f100418840ad8aba2b1437588f88087010c09780ad050606cc2988127057a057c1b883550aba1c9456286eb1946153c92682a10ad616741d28843012e441445a8218836704bc39280ad036a06cc894812f02be1e0c05980430a62157405682bd06e207fc1aa89ab131e4c0c276810d248e04cc7cb8e0d133506d609780ad05060d540da8239131d06d609780ad057a1c94021815f0a9e1ca42988a11036a157412b80b30f06383498191f484af04bc05682bd0e4a) (ReplayFast.packedGroup 6 0xd062a88827017a25144ab90c30e4a086a0eacaad10e62b820d1c3c31459056e1a0879e817b02f439281d4817b068c0ad80bd0042280210dc79516e902f610d855102b614c4153835106e20d9c44f893101790e861a8910521963d6c0a4437182b6068c51c87291459086e0ad81a31475056e439815b03460084509415b8436056c29885510ad2212c3f781a3135229ec16fc729153d086e0ad85310aa219020adc15b034600844398a1282b7068c10d872910e60b7c27a84f9094231440ad8c38862b21cc549421b8a3e35fc10d42df8942312a10dc55124fe29ac350807d06d62a7c3df883c83470b7c29881a30aa215a442191050ec602e418a821b113a0524086806310cd0d6e394816483470b7c298835b0ace499435586f9000e0dc40d186ac86b70b7c29892650aa212841ad800709ea2dcc5c683530ad609d4421836b20522d921adc7291afe0f0a0adc15b0dae0d6c1e942df85be1ca40ea435b8b6606da16fc02124ca2ad20d1c1ad129d00260d186a10012042485e86b326920b3a004c6a10042158c36782df142228e42a891c10742002216fc6a10e4a0b7a004c00915110b7e367853105be15442b4884b0fde28e44d48a7885bf1b3c0d186a106b616740108a01140e4c6c50282df06c60d1c883800914151b3e0d186a106b6167436786ec8e6f1aac5c846f989422de2376c1a300c6008455a809d197a49a236ac02115691a862b38a3910e62a7a2b3c6a103aa159c367d2650d6314c4356c73716d51aae27a8b8a8acf0d4c2b381a28d43008457d88731569167614c82591ff9159e14c90a88a3f158c8e04487870607521e1c73716bd0b7e2a683c305be14c42b488412186337c60842df8a9a0d9c16f43c38a6215a442587ef071a2ab49338a0684eb02e44c4425b90fa47cc2f8842084b3076407f41a38042158c95481d50732068c28f810504b2096c43e8fb10c3a48142068a8c84b70754010825903460424082813306fe158c8b9827510f6157428f825b100a13ba13ac51f0ac6001c2a783c31f62481413a93548787158c43e825b0cc634cc2ba827589ea121c8e0425b84ea354c1e141a38276075412c8563004245cc28f839904b6068c098887b0d5647cc7b58fb084b709640ea851f0ac600848b9837f04b63ec41e1827510fa354a28fc54f144a498c58142598ac60084954856300420a648b981d901fe1eb48cb90ab0e6a096435180c9073206dc1bf82c5106a09e212cc5671afe001c2a681d901fe465c64690ab04b24c8c432841f0eee1a8413ac563090a1bb43f0425b9ed6185c331859512f2454212cc29906a61eb41bb931322a23a6412c859b009a098428f801483b305042ce41d58ac60594010c15f06fa00843e8869d03aa031407f82cf0656076408d86f90daa1c54697827703c20a3a0ecc02102be26ec0eac69d0fa20df441c8133059e0cac12d8b8f02e305c40ea81e304fe1b3c37c417184f609d433281d902e21be212dc28f23710086010837d02be04f42b19203018a279407f835b13721ab403e8079090a25444db8953068e096c80e84f713d11ab61ad80c506fa214c7fe828f12d225e401e86b1059d0c6618c8a9e8043057c01089e48d432ca450d926715f900861ad89df0d5a26ec41c811d02661a843ec8d150cce199401088e7059e0a744ca47d9907204cc1ad8d331df6234c3ec82e1103a00823ecc11d06fa04f41658231040a1f62469c35b0ac20df40dc896111cd1a8641c835b06fa0a3c40f86b10d4206dc46949e989ea317a4f2c15f138d277e091883913774cbc06280fe93730a6458346ad824a1ab44a8445f890a117a4a8d20912a126de91480128ddb1bb480f48c594da498c5b6486da23e1e3a1f3c6d907cd040e24881028d5721ec355934110d9221643e91f30bf613ba355c37f0e2a1b84355487b8cce1b9c1d544b98b12162c25c486d836e0eaa402c71510f623123fed1db04891dde6de8885100a1ddc3fe462d8a2a18b2355c8eb1acd1a76355869d0de221b24dac5fb04fd26560c581b6903f46e440f833522c9207e40f91b893233cfc268907692230cd448888ea930f182c308801890df4414298886e92f30cd414e81b704ed24de83884d11e49239e1be813d23c2008416648d3a68a3452462d3611a7921be45a937f147521b60db8d1490a709c465c91f2903b06bc8684819840a3e523c9c61303e505fe0bf88fe869f10cc16c9105219632846ae8a3a82ff1e4c0bf874501a61ca4392881900860d3c55a48198086284c9328ab68fc30e647fa47bf910e2244861878902a64a5c27947938cf21d123bac819186519e629886788e8f4974414474588ee1d1c5cd87290e891d1e069847709422ae23a2cb9f08ef05fc39484768b0f13d424580f70d220f6c3a392df0d8e161a05ec937216602f40aa46ad820a04ea23bc17f08ee034c55f83530e8a2d3422885510a5e1ab42b54745930e292a356c8411086430c5d58cdf05322e9a320c5690c82210a05ec565220a02f22b2c05710de052223bc17f0e4a2f520bfc73501a705fc069847702be2e6a23bc15f176a14c43908bb708ee11442a6856488ef29049328b4685a316548e7417f82fe034c23b82d108a2153433b41a5834a094a33bc5310ad6211488c876910821f0c3dc80bb0cc233846af82530cea19cc23c809b0b56072e0e5887885a3))) (q (ReplayFast.packedGroup 6 0x45e0048117107202b406280530ac23e7c2db83c700ca1db447082ad0c8629ec7be88c481d7150c09e811d01d60a748f0833b0a42081402982cb078e13044968e2f06fb4b8422e803926090d4e10989010a9a02b4004856306a60bf668a835f070204f4398899705160b5c1b8837910720d04974930b054a3d84495830125c206c421582fc86f3048c7c343718676082c8bb92e086a7345400481b30a6202b42a185630e6206a42b58843220a21bc04b814901e6332c2609377090a23721a6c13724d50a6668a856105320c7e099810702021db2109c0ad0e4214c4480854d00120c7c1a9856b10961fbc1a688390ac2031402983710c86084c374876d19da00741ca43718a9a14c42b5884b0fde20e40628053111a1c841c085611df606bc72e8ccb092200743b68591037226ba0d7c563035e121483b83d914de294c73f8a6286a7240418f888d015a1c84298854d02463bec69983530ad6212c3f7834c86a7047408686c30e4214c42a685430702158409e856b108245340ab8137053a122429084d7072e06bc0dc89af04610cae2cc83fa863f1c84298854d0ad6212c3f7831f06560d3610b8a78868325f42429011204e1344783432b9a2a20e405680c500a60a6218fcd15015a1c84298854d024604cc14c8a79059b002430d84710f3d0a762a18527085a226a14cc6670cca130c00e832909823a141e281b682ff05fc12b848d139a032c580842d01122424970417f891a0df405889cd018a05fa12bc48d0abe049427591890bf204f4656842b003a2c044e642198fe615aa10ac543001e041c1e3889b0276148401c807b08bd07562a689aa835f13dc5414005a03a3fd480890271d5a13dc156800483173c1c80e84cd202105fe0298e5c82b73d0c84c84cd210102b6056815b035e02b40bf815b82b6034c056818b152214c410a838e8317056c004818b03aa22ca0c5c15b01a60cfc05689010a9a062c1bc8b4883174994522831f04ad056e056815b031606be0af8b72831702b40ad817fa4ca062a0adc0ad0012056c45981af02fd056e05689010a9a056c0bfca9124ca2e2a0adc0ad0fa2056c93189ab16c9056e2988a3314ca0d8c0ad40ad801205fc0af88b3015a0a640ea821917690a660af88b3001206bc53c926516f102b629580ad08e6034a10bca4b04ae28e2056c17f024a22cc2958009035e085c2398343016621ac29580090a9e1e7c1b180ad16a1085e0928217242a44143f38e7f015a29aa10bc00914b906be0af872106be06ba10ac33f1086212c88287ef138221c20eac12502be0e0439086d706e6267c1af900f04d61afc5188e51125506be1c087d107a61b5c1358a31201d05fe0d789010a9a4e544219105242a05fa0d7c1af0a5600241c183470a9a13d49ca8843220a48541a1926716b6034c00487d10c5e2d420d7c009005a4e544219105035e057c4d241af805a4e544219105035e485406941af805a4e5442587ef1086441400492151452085c52787d114b9062e0af8a7282ff057c004834714a212ac5a9411794be20f4514402185ae25d200fc117059d0026153800901a6158c0b28729054e0024069801f02fe0a741538021003f14c4153800902fe062c23b801f03aa0a9c00481af08ed07561b6849b0a9a07541a68a9f02aa20f20d7c84d1471062e153800908ee007c0bf86b3217a18cc392818b035e0a6410a817912510a664ab84c7102230442d887dd19bd06be39286f883170a9c004874708ed007e153800902fe153426380d3003e4d640c592671421062e15380218012034c55a401f831614c4153800902fe131c23b836d00420a640d781d50a3e28bc86388431096043488287ef26ea095c0798a7906a6007a0eac9b3237506be29884c70e6e495c51c402186da14c4263802124ca147c863811314d5062e153800901a602f62b192a880430db4263873724ae431c0898a2a801300842b18eb30ac60084004837103161ca40ea4009890e00240c58021017a001c0d7829d8a9a498c50841af83161b5205ec0090316008447f854d017a498c3928a06817b1c945564009817a2514004818b004206bc0ea421b86d630220aac8871122430c3c4815321861bec0aa816d0ac9062e2a889eb0042158c75980bd031629fc1f383410ac602f40c58a7f053a001c42090c319be210c2a881a30e52086a14ec109122a24e4309807d1c6e04ec273848308410a163588a388317062c2a889ea835f0b3427c8656831700842b18eb31082430c00485510042158c0c5875302c9062e0c588412186210c00483410aa202f408481a306d6337c0a98007021a12342ae813b09da13ac03e86e70f19068e865883d1189062e42090c3001215440c5875316f1062e19583410a62002405e802103460dfc42190cb1082430c1a9828509f2001c66f8b6d1c622eac6ae868f053a18cc4948ced031600640d7897889f30a14084848d0aba0b3485f83c38c6606ec3ac432b9086441442090c300120d042a8832b0ea60d0442191050656195c42090c3001202f401082cd11fe337c5b68a2b170a2d8a195cb7b145a2e145b842cd82120d4c43d832b078624a4166937703160a740db894a87870a1435a86a3036e00643f188890c610cae48886a306550dc6397816486831544010856313d63acc1a080bd128a23fc4ab88412186337c392926514c1) (q (ReplayFast.packedGroup 6 0xcd43444005800a0a641188217001209ac2a880ad190a210c882834f170a0a12056c299000a02b410b823104d61544298800916ae15ac4219105117a1ca45c3428591322d72135cab7156247e45004217846214c413585430532002414283b912de210c88290cb042e0b641528b5c85b30ee49c088bd01e6025c16c8ccb0b8e0b32142c285015a0a643948b80850b09ac0028299042e0bf41188007156a259414242fd842e001414c8231156a23a442190cb220a0fbc0048563090a0c641a893a9116a18cc04b8ab311c22d6a16ccccb1cba123c35c42a58e0e23ea14cc2a50b3e0a62152c2990aa2498c10b8231153d0a764c08064853308c405680050e5228446648afa84d709ac14c80ad0e522e2a14cc299054a1544295829c854b09ac10b800916b50a769309214853309ac002800902fe2aaa135d265015a09ac392831484d709ac2a892630462002410b89a714b909ae00480050462499450992c5140508c639280ac842f1ca4056421391ae1682105c8c11449081e01a816911a20c3a0eac8cb272906be1bf86d919ed05fe2988472822f426c83184371c0103ae08f8642815b001439a40a18c4a23ea017c14105390086085813f1dc900160af802f070202b409e8009000a22cc0928965091a028498592b5118e4c0c06587b1011e151449a400592020024075835f000a02bc0178381027a158c24186570516408480e82d9022e4ba40bf87150042409c09181a9899e3c1a0bfc95d1de9045e90188b881d700bc00280af0ac6120c390828b170e37c2017c0ad005e158c07588ed0e6103ae0028563090603ac05680c500a600bc1c08901022e05fc03d807d0b220b2c14791ff0c860a8c19a87311a7e359c0d18549036d045e2a680050cae02b406280530a6200242b1856b1086212c39887ef0fa2068c08b84f720923b2c84990970562165a0d1c6f1035234520bfc0c500a64cba075c563116624042a68839040204cc0919203000a00bc298800906be02bc1c080ad027a120c2b5884310961fbc07584f7022e07541e083bf08420b2c4ae8205036e025419d868526ed045e882800902fe1dd473f81a316c103ae32b918705b2424a017c005015e1584056813d0ac61514241872101d6045c1e0802f018a06bc0bb81571a2a190c2488527084a10c477d896f10821f0c3a0402f8ac200bc1c088b3240620e410082cb084208140dc809526ee10bc00e4117815a274c05680050a8a03ac3908117035e34540628053040e00fc03f817707a24a8c6994207a65e045a0d7c561027a18ac2938491091e05dc1e581b6822f00142b18483015e002445992031072240409182010a9a27ac42587ef035e461c68484f717e503ae0028563090602b42a280eb03aa0314029857b097a045c93541d591660d3441c40eb815a00142b184830a8a002407580c500a6130425e86af0d3e12440db81771a2a4f342cc932f00f20a3c77a40eb815a00142b184830e42002445992031072240409181330402153426089eb0d5e1a7c421884b036e44143f780eb1a2905fe529926916a903ae699832b139e1dd2002c15f015a00242b1800511da05fc459400581d6001448080ad0012158c17e888d0e620a2c2b18009015a0bf4069835f070204f436c81d5040e20e4974930b1ec24c0c105833b1a3e4b82103c3b9026604dc2598cca83ab158c2429011203a1bc426690251fea3c1c15881331d5903ae0048005015a158c0ea888d06be0e042b080eb1072031402983950de23ce448490bf059a124410a8f6083ab150c2b08d150e6206a4235802f098212fc1e2848f036d00be08081330ed9001600280ad0e422404004802f051607541dc820710724ba49858f61042614649159141111610ac0ba42138e420e0409e83d30e1a0a62103c3b9111a1c842a183810ac204f4091811d1df634cc14e8521026e0e5c0dc841e83ab158c242901d09ee20441c88bbc805f001444683810ac202b41098839018a014c1ca86af0d3e06dc103801d037200bc1dc8e5d083e045e2488590805f0e042b080ad042620e40628053072a1abc34f81b7040e00740dc8009000a4f3400a80b3111a1c8408b89010ac6121410b85b7078e01940bb91ff066a34fc14781bf046200bc27b81d4805f018c8499337005e496a118c54d15a1085e4ea90be8427001444680ad0e42150c1c08561027a158c091811d1df634cc14e8521072e06e410983b9083e480c0628590842700142b0813d015a150c39081231a663bec08e829d0a420e5c2fd83810372123c0db80090ac612140ab8133026e09e4118828f078e07bc7cf877126a5075640881d5183100162b18009015a34544808381027a084c14582d7000a20e41a092e9261609ac1dc8f61042e0ca4152893b06a6450421687af06010d4e2d68300842f085c19d82999c3e1c4491540058ac6240468a82d70702126c09e820102660de410b8ccb098212142db800500c9085e386870906e1084e14c80ac822f084c29889010a9a0d4c08b8216859b48ac85f42178ad6212c3f783e7059a1b6410b43e7945a21cc53d43d39df64c0c62c411786a62234109811712010e562a184bf098212441e3876c822f00241af81b30a6215341c08561015a158c0758839018a014c2b5884310964414865886f0fde025c0a48117090a0ee46658e5d245624b424885911f31) (ReplayFast.packedGroup 6 0x75652f922f17f105fe5618605159505e60b883670a9a092c0b88367002a034452f8bf90a5a09d200ac00501a605e43278ced08a215342a3872102e2034452e84a115921584298817d071e0d8c4228be10ed24aac17e80b304ca05fc00a417982e2034439081790a620e145fb417981a21c8452e417181a2001c0bc8bef02e22b040698a5103aa153c2d288731082210c5a9914d220a432c2288671116a38c427986330c6e18d404b809b013203cc347800701a22fbc4ac85630e621f445eb820b25ee2f9a105c54f09ea122c2c383dd022a13520eac0d1000e47e45f2417f9bce193c1ae81ff0b9e435c122417981a2001c3908bec82e3001c9c140d381a2034c1cb40d1872e03441058171000a1c84228854d053e082c3e88531000a11442a685610ad6210c42591050fde48549c08e7f01e629b461383a3050905c6298800508a215341188531041600140038721067e11442a680430702158c0b8873d0ad62934421817d220a0d8c9c0922f175203cc5e1892b0db20d3c09192ab13160c0409d821505fe276c7cd8329157505c619f873d17924de41b840d1800e0e5c105872102fe0af40bf820b000a0d24228854d0ac2158c36d817101a2068c235806f0c660c7c18682cb07290346003800508a205fc0ea820b0e420d24298854d0086158c15c898d0b4a01bc42088430c6e18d43e191052196470c9c088bd0e0603e407a80990d260f6c06880b308f2080432d866b12ba410a068d203040236bc0688e5882e300140ff820b0fa2001c228817f03aa14c42a683810ac6120c61d8c090ad6068c1498843220a432c8e1938111c203cc03284c11c4e05e42e889f902e10af61a48531069a0014228854d0ac60af42a1806f05be15aa15ec00508a2153436d82bd061e2eb21a6c00508a2153415c834d061f169405d866100de210442290b91abe18dc3dc87c32232026c1298479039619d20bfc007054e082c00287210a6211442b08a7b071e05fc4208843108a1f0c882876922324e0444c80f318860c3c5db83a383460e54235811d02ee2482187c5430ac204f400380bb0cc20c3c68983b918710e8636381150e950c360a78089243d0b7e4218633220a23ec45e8521109d0af653d86db14e10ae653d81d514e50866215850c841700141cb83a10416086429881490c9e0d746f384510a9a0cfc2b1856b0f3e2104421884b06c61f0c88287ef071a0c3445e809725c21094215801d05720af46448b1c857324ec9558175016626f468a42198742052410580070ac60014298804308a2193c2a6856b108644149c088bd01e6025c9708521059a397421f82b9186d082e1d08397000a001c10c833f05be0d1c29881490a8a22fc421884b220a1fbc73f820b13820e34153830d245e307c5e083cb1661082e00382df068e22fc42587ef1cfe21043e1833f0a9a2a24535873d14960e8c105421985be0d1c2a6853114f2086462043a1872e001c4f683a1000a05242a384510a9a0cfc2988149054e1e7c1b283630ad6210c42591050fde0e341869215178e309459c83cb85020bf21d0c00713da001c16f83470a6222fc4219105136248549178c6885fb07fc69f835d070204f495582fd1c0a0e8215ccaa505710e863228713063a46321cbc0070e690b7e0218004857b0d9498c429f8a5e08c6430856a8293271c003c00502920af439287290292001402180070a9a14c42b58843274e08c46024129853e04a2118c15f0e4a08c4298800508a21ca445f884305be44140a4800505060d5488f889918e50b7e002835502920a0c88f82de84630524002835508a20a0c2a68729046214c42b58843223e2bea118c149000a0d5439484510a9a0a9c11884f709ea14c41cb861f073e15ac42088432186441466f8c1905b230921cfd2d1035a0b021cbc00508a214c42a6856b1082210c8618cdf073d08c60a4800506aa0a0c39484510a9a15b442088432186337c1cf8231072d0e7e0a4800506aa0a0c39482a706ea0de4333871507220e5e88f8c30872325fc4f181ff05060d542f28da913e90de60ff82830e9d0da688282d882931c940a4430f8cc233841878673012e1094319922b0a4d05260af8148860b0da40d04285913230820a4c00506f2052418287290086001c2a6852f0e7e1d140ea834b050a0d542b18abf17822f1c2b593a91082210c4228633218644144048cdf116a0b645d38097177a494c07584f7075a0f1c2028b09050e22ac12143058e52292a0a4c00506f20e442978043000e15341a886710ad618cc42088430f72441486588b5029238c404b80f30d1e0c14394852f109a2b244af8d31076e2b4c3648aa8860b1534297856b1086432c7188351220a052445a8099013621043e186710c6e18d442680f50d261ca41db88f106090e4621d872914210de61bc872917a90de60028043000e153433b8679142502b605685a686e3141490a43538906121449f85d2856b116c7ca417986920a9c0bc878519b20ad49c0411f823e3f221a7c5610d2e1cc20bfcc4b02fe2fba1a6c745258a2eba1a0c71509d90cd638a89d6865715742468dc706330484017c02f11350ae627b82b8862b14f41d0430f8a9e3c3a0b7c58d02dd0bf609f88ac85cf04f44e242a58e8a2e7214cc0ef073d053e053814e850b0a9c23b426b86d20b9a118c37f0a21085e140892e815b))))) (q (q (q (ReplayFast.packedGroup 6 0xee420f45a192761a7c411459f8a5e332422185398e42101224fc5390d76223c4078639213e109c44887890dbe127c3ed456d8c2e21dc30e452996822aa45928529161114ae32683bb1fd114660328b3525fe3652196c50d06050c8e48e933708060fe483c43178dba411a17dc37b11ed0b1626584cd1e990aa61939282853f47bc93540a18a7a1bec3f280a10fcd095619183170f7a0952128c1f506461c5a0fbc5891a89069e0d382c506720cb40dd8633047e456a0c6c13f0282004a075c2ff0c7214aa069c72908a1001620b840501d60a7c0be8005068614b404f88591a4e1e1c1658769035a051c15480d282a70d9467940d3868e101420b817d000a11441b385551a420b2c1c587e5218633e40a980b3021a034a075c165080a0d0c20b8123255602cc0758d150602196c0cd8271059632d44e040eb882e4aac20286e90e62146407580c519da05d435280052546492446c8013065206344f085c10c0103ae2028343082e4aac05980eb068605f425082cb00760d9496183a281d71cc420b86e9024610141bd8957000a1c540758175003a24ec6f3832916fa0bec165819b06ca27043f287b904a207dc1a640eb81d6048c28c81b50026014c95744178ada0a7e01d817c84270af4109829e8737105c01f8868848f17f4123421184220e6a1d9c2dd0cf60ecc366800110fe1dfc365432587fa44ec41d4005800a0c922cec0050e99161e00286a887bf00141ef457b800a4f1a179c00505e515b600292b68ad700146a44569800a1fea2b3c0050f89159600289f28ac700145344551800a29222a7c005169515360028abc8a9300145e94545800a320a298c00518e114be0028a768a5b0014637452b800a2a1a27dc00509f513f600284fc8a0300142804503800a140a28fc005174914460028bde8a0b001460e44f9800a305a27bc005181d13d60028c2c89af001461744c3800a319a25ec00515d912e60028c228967001462344ab800a2f12250c00518ed121e0028c7888ef00146264473800a2b8a238c00515cd117e0028ac688a3001457b4443800a315221dc005187d10de0028c34880b001462943fb800a258a1f3c00516b10f760028bf487a700145fd43cb800a2faa1d1c00518010e7e0028c02872f001451b438f800a2da21c2c00517290dc60028b76869b00145c94345800a2c3a1a0c00516450c6e0028b3686270014511430f800a2cf217fc00515390bf60028bbe85bf00145d942cb800a2f42160c00515f10af60028c628573001462d42ab800a2a0214fc00517e10a160028bba84eb00145bf4185850206141cf91d70c3d08be991822e84cb099413a8285038a3c742669042850b3ef42668eec84eb413c0e28fc084cb3dfc8d48f7a835f29745488a8903f62a7a0c2c1ad030a4b4414081af19de277416041af85020614968827513ba099419485eb035e185213ac18525a20a041328329247107b632c868c830b0614194844324923a0a0c2c28125a2110c0d681ff01124b2474692bb063a061441785bf03d909960ff92f3222509663da8d1c849b13ac42f84ec800f1bac003424b8dce356a122c5bf105d08c604e809f15fd08562e28ca4834b001453b8a69060e296a05fc3270f45029603e8d230f26097c68540858a7a0d1437d935126fa36441c387e50fce1a4c34a86350c721ee40b6910509e603d407c82ab0fae021405287610e661eac46180bf0cbe0692109c005258a3172105c9851206114a0ecc715036a14320eac7190dd64c420e5c96d124a4db445841919fee3fe47f883fd000a3fdc7fc8ff11d5220ec252831282fb001454d4179800a31820b9c55d068102f60028a5b017a2a720b8c90f15f5052619f821281a70ddc0d6924d116e1c5413f40d180fa49aa01dc005007502f664e8a8e80e70fbc03940ad86961bec149824d1a8101be2aa8d2080870cfc4e04009a20a0d249c085b9119d001e4b584ec800b034c002800906fe477c00a800703fe0d642b18043072e04f42b08d430e621a748ea81770eda04cc8ae890d036e02b440f40438086034c002800906fe477c00a84510a9a1c8405e806f01a2238a037c1ff06b20dfc09e8d4300de15848ef85470c9e12e4676870b032205cc4ad876c81a303444d58843220a48bc60f40d18a6229ac1b18dc48087034c002800906fe477c00a800703fe0d642b18397027a15846a180430e621a748ea81770eda04cc8ae890d036e46e4056c95b04fd010e00280d3001207fc1ac837f072e04f46a1897323be001c021872101a2193c25c870b036e05dc0568d1481a3002422888e31082210c882880d14f231044df831b24de32cc624406f86b2060c6448645110100561ac81d904b2245c8cb4005800a05f40b880d1002a14c4228854d01a615ac42190cb1fda1a3c1a2806f0c6a18dc3198397108a44648828841229a05e42b181cb0fa60d8c0a487d112aa22d485a80970136026407981d525ee2f6a0eac68f0ac213d4245869101ee0f6c96f86c32421072e1a284510a9a034452e87d10c5e293a0bfc14f059505f61cb80d1002a11442a680d302e2001c2b1817d06c620dc5f1417988a2153406880150a6205c406980070ac605e40bf8483071e210442188450f86441488c81d5068a4ee40378a550c6e1f4c45a836301362f641a792ab0cb602cc13282710cea357c23c81cb1f59) (ReplayFast.packedGroup 6 0x22e40c18203002e023c048810b0446146c316893f046e124c345833b221e09b442b84348447101c45c85fd10ca088c271813a84471d64293831d0a820d549978164840717f44c184071172004c43280c9019604ac13881ad12461b44101404f8096323c2fe85d1009e02240098e8d1aaa088c8ed873910c9088e24a8497221e0faa027c291009e012c64787550bfa260c11183b9027616e40468cc28447012c6478755080e1f349e185fd1306013c14284011dea088c6548c8f0156022c09d871d0585088e02585d10bfa260c027822285234f0c0258c8f0f9a17f44c18755080e4074200901f009e0a141f781bf0a26147443284c709c21404418885d2042409c2ec919c846b17f432e4223a2b2111c22c8199124208d411185fd0276285c010935b1c7a156c0b242878f622192142c771250234b2027c04b191e1f342fe89830eaa101c6d193c30096323c3e68755080e40741f781bf0802392c02781331d5a471c3ad8aaf0a06140424d84a7098e4564696902508b2111c77a8c910f9d0a0e1db80c3142109d62b681cb8396108c075425183ca1872113ce27247a10fc656421387b203aa107c36306ca14441ca82a4840705840af841683f3108419180ea83771ddc0754179875e03aa0a5c5430a7a0d4488290cb11f6052c6ae852112ed03ae07581bb02f210da0f6c09f087906ee0b181bb0556332439282bc8377013413a41b1891a468a075c0eb02f31c9c0bc40eb81d60af4390817881d71bfc0d8836306ca0d9c0758285072a11ca0d8c5870a7a1bfc19f82ab0076083c10982b9198a0e2c2a186330fce23ec8828521109e22d20bcc1b102f206ec3918c64837706ec5418ae50e0230da0ddc16302f106c60b081788343477c00a418786421d220bac299126903ae0758c0702c613e2075ca6301d64bec56640eb82c213e2069c3d127760f3a05bc3bf01d502b61bf91ca809b01340af81a5017a0d543948725236602b405b82cb08a2151427a8349034102de394872506aa151488f84f524321142056c729074501360af80ad034a1ca4392804d016e261447f91b3017a06fc2a280d307460b2c22891bb0a7a4b148fc878f094214b488291c305b215ec7fc40d3837e17fc30e928901a6117c15291f923760f743c790cb1a7235747188785253617cc319908d0b39034e1a58cdd0596114429691bb0a7a4b143c78369094102de02680ad06de057c0d2871b0cb602f43928729037e033430d85831a7a46cc7228e4f03920b2c1d1854504a6470c3dd404d815a1c94394836f02be06fc0d28283016e034c3338715009a0e4424190210a8a18e4296404d8cce07fc14183550c6606ec02681b70b96171c1a989ac81a70dbc1bc40b785060d5494e916b0b7e1802056c0b7015a057c394830f05061c9405e8355030a034c88f91f90f1e1414672847081a71c940c28283034a02f41aa80d302ea061c88f92c50f1e33942884187a43612e20bac3550c3e034c392818503fe0a0c394817511fe13d44368cde82eb0dd40d283550aba28c423483ab2312275c0998e80815b02b405bc7250e521512056c15f01a6061c96280bd23f202b41ba872906aa06c447f82cb061e0a1c1b680b702ea46ea0d8c0ad02be1c9439481a5017a0d542ae8965028e07b432c831b0956167426181b1050e02dc49f8b0b1ca5061e056815f0e4a0dd40d280bd06aa117c1a2839f054a02dc143836d105205d629e83510df61e3c88290cb1a72052c3828187012e18cc12181f5040605d42ea40ad82be1c9439481a5017a0d541878287044e23fc27a80ad0521068629e8250815b151422882cb016e337c1b58555022602b43c78791271a07e486587cb01f20684718422789ea02f4113829188be0e7c152853d06a209466b786610ea2025c4418e28844f157405e82cb0a8a47e4962852d0942224c24680cd090a0cd473c41a5807602f20bec30d019502f605e817c8253031409440eb8e2a4d040db40bd86b6057c1a7839706b60e042b085630a5e0d8c1a1813d0e420bfc37d853d034a03ac6c8838707124df434786330fca1f9c04b87c9220a432c27980f325ee02f41ac91d5121a45745d5822705220a6c146876f02ee1db448f8250834b0bfc2b1852f06c6069418583130a7a0d0c1c58f8d0fce1a3c882873b12190d3e39082ff0a6a14bc1ad87d10db24aac1a7855125c602cc32d92248a6b057c1ad43978a6a0e5c31585510e5214f4835852e8c571bfc315839506b518ae2b1862b06c61ca4297462b872e0d6c0af852f123214d639082fe85434854890853481d714bc37f80eb070d07b609386e5054246240f6462586920d0c1e5461b817202ec2a645b181260cea2d0c0bb05bd14e61bf81b71335051619f809d02890e560af883685cf3fcc2668f00825307fc173835d0c9e379c39082a1025233b42d080a911e61af20d1c5390a5e00ec29784430b3e0dc48fc843b0e6216c40bfc1a30ac2186c18f839502ae05fa30dc1a308d5184e01d85b08c0b47e421d46018cc627c22f3c5e7160a2cca2f3c63b0c722bfa2f2c5e500760e7a2f2c73108860cfc3e890ef058114261b18e7f060e0a4c9be87e50a121f5a2e9c5e323c90ece2f383b284a3043412845cf97ee0c1c60f4325894a0c922dcd2bb134116ce32487d48b630f2c25992c5088516b601f91ac82a70d0c0a945a58c26)) (q (ReplayFast.packedGroup 6 0x176c2b48e8f026a3b7c143805f067d0aee7b684cd026a3b7a14dd23f1eda0aec7b4824b1ede088c7b38c8b02aa019421f8cfd06560a6c47f432b8ab232b214dc29b23350aee3c6806512063dcc7b685ef1ede09a47b382bb06550a6e263829b1ed90cae3358f7080ab3db4133805500c90be634086f304e2126c39186b680ab0be47b384130af23db402a84cd1dbe0cac0318f6f1eca07cc0e987a1061e3d4c1a2885d228a119c0998e8e868b3db442486f11ee9015619580551eda0d144018aaf050d0d2e2ed8349850e0cfe89b826e86431a04190432b9eee0f7c7b642f99eda0be41ef8f7685f30f5c03183ad083e3db417c86f306550be61eb8063075a107c2f6802b00aa3db419f81bf0c2213140398f750eae1a0470c82f9068b09bc2f087151ee50be67b684c7099a1bbc76f82f925990cfe1eb8063075a107c7b68335a2ce0cae7ba83238946326c3fc8aaf04e10c860d286bc816306b40758f6f01623d9a18bc5a3062e41042689052862f133418b42b986861fb20ccc2b903310c760b180bc8637323487880cf09b10c6625e872715dd06861bb81a08627170c70742b9857224f4852426d84da2aa217fca0715ae47e457042ef828204fc2c842d984da2892162c03f01a5035604f80b901aa1d943b390c3220a0962161d07f20d2088c84b42bd8a7e41d2052c559014a380a15cc4cd09963d4215ac93720b10aae2f285488537133485d83031ed10a461f784fa850f0fbc280428587de0ed213ec3ef1c3509c61f7850284df0fbc1f040eb87fe03aa136c60301d509a61fe80ea80d701ac075426787f203aa125c3f701d5090e1fa80ea845f0fcc075422387e203aa0d6c40301d5024e0d68092842f2054432421583820eca003c55d000d082637b822e82ef011c39840c38172030a02cc0590ba505be2f8821482af166c0b741558b860e6a095c55d0495049629e81548217085c24e40b18b8623d2052c85f1141011e393835b11da1c8410487290dae0d6c1c080b1024a04ac277815712fa05dc085930b008e20dc05282f282ef049447292b102ee4a3c179415786b6055c059822306e6196c36b838d0fca1f0c27783d7046f11e4285847484471ca405e87210886184c195860484131c9c0d24203891a0c648c441b58aea13342658f12835b0b147a284d12141066684790871e7613bc26787b282b317b46dc40b79e0a15d4267901a81273cd484184cf2115023e2728526809f344c07540178bfa17440258401191e1f343aa8407009e02dc77a808f017a3a9c11a8017086a05641ea81ad0c4e006443284310f821b9404986a324b20a140cc41ad8406149a0accea710ca04c400c842b0f6e004c10482b5036904c63e086e50d064964216896a816f005c2fe8669016e013c05e82350ba2012c7538c8f002e10d404785fd085649e4432849509c2137449085b706f63ac205bc04f017a08d42e8804b1d4e323c00b85fd07aa19a41019278802f023c027804b191e174400b80b707aa04c42c7848f017a3a9c11a8723234504c60258c8f0f9a023c098837f24e504c602780bd046a17440258ea7191e023c00b80b707aa004c248827d0a4d02de2fe845b088a115c40c80bd050e004a00bc04b0802323c3e6875502b217f44c18017016e04ec0d6810b01d204c20d6c5fd130604ec258813182e6443a05bc5d10096100464787cd0eaa4f0c027808f035a05641348017033202dc11a8ea702c6066c1d6810d221e137448582230a4e053c12184251c661c9c098823714e210e453d42378fd229aa098ca5f0872295205bc04f0179005e2e8804b191e17f44c193c30eaa013c20087cd011e06b40ac826f04d232a4161813b04d202f400b910f12163e5405b83d4802f05840558223002e13740984223991e3a9c11a91db2016149a0acc4071de9023e0258c8f0eaa101c3e68401044609c477a85fd10ca023c8ac84570446099c136804f0096323c2e885fd1306032c148851b02b20a6c0cc823713dd0a6e14d82c324750a4622b84450a4e124c49f85b7058604ea143c865046a1eda111c08f22b2013c0258c8f0bfa174421a8e4d04460a1c222872b09c203342af8caf0a4e268c0cc42878ba21d54027808f22b2393411184070bfa219421a85fd233218b46bc846309da10ac42a42238a8202f2065c4dd09c61d62047c0cb0962023c025804f020205666478013012202f411a8526819717f44c1813b0096323c2fe808f02ae080c0ac408f809e14fc05e404f8096323c3aa84070ba217f44c187cd009e22e404783d50446032a142c23705dd088e64785fd0406088c09d84b500a6024414342238266055c0ac853f009a05920acc4bf246a0562101c48d10c9032e04785d100960f5464785fd13061d5420387cd009e22e42db92810076055c11a80cb02b322243cc40cb9a4a2192047c5d10096323c2fe89830eaa101c3e6804f1172080c2db803b1d4e08d4047852710ca10ac21688890032004c065815902ae25c413382c2811f012c2e885fd040616dc01d8ea7046a148404787b710c9023e10185b70096323c2fe89830eaa101c3e6804f1172004c047815902ae0314432843509b63ac2047c04b191e17f44c18755080e1f3402788b90026023c10185b704460b0c13680cc844704ec26e88648407012c6478755077217442fe8983080e4f0c3e6804f1fea) (q (ReplayFast.packedGroup 6 0x241a183071efa1f9c8829215090e0d8c65b853102ca08043f58769107209dc05980d7013a0e140bf854900ce06fc012400986860c1c7be87e7219644143f287c906c60a4c37d8e311aba332429e84f3116a05b43b786930d2a18d407c80f5013200a408a80090e86006c0fe86c704d500a607c86950d260a4c1a183630df61dbc17483050d8e15da002c1a5070618943908005071a1f9c88288590a5a06941c18721000a0e343f391050fca1f0c759804300520d8c2b58511242a12e412b80c511fd00a61c18721000a0e343f391051d6600a41a3825702fa1c840d283a28053069439083a300520e0c3908005071a1f9c882817da42a1282014ceb3098e08040d283830e4200141c687eb0ed21f943e187e707021894021813d018a095418f80291bce05f406b80bb059500a614990fd034a1a3c384870d248e0cec0fa80290a121dbc079809725c20b3421f83b90426356218fc7211d66010c27a4255823a44f2062c4c70402154c2a383810ac204f418f82550e121a7c3578ced036e006417685fb037203141bc849123fe149c72e85a7084a084c4574379805e004c29084af06f9095618f81a51bce095218fc561063d095626382011996130424282130b6e09540324377887647e42b3437585da08642704091812202243fb43738e4e0d9c380891914710dc60d68da2828f051c229436f894e1dca1b6d04302aa40da0a3c755028d02161b38a27010a28521b4c61d056e448a1b2cd631aca06b464b435b94ca293c1508a6c86a72a2439380bc86a328740bc8a1e83d74b3415b81ea869f229c15b861c868b11c40218504867f1534021851e82bf4014134901e818b03146b0404382be010a19ac59f06e10c8e14680b6861f34b477a42e78c3a0adc707408f828a023a0dac5610a4d02de0da80b684ef0b9c7fb41a383460a320efc1e703be09da17ec5410ef50b7e2c4878c842b396c71d8e7b042a39f215bc2b70c2216243c685c30c220b7c0f382aa85bf401480882232039099e19387f48487099c12142c195a630c43808c1084cf099c6e082231b91099e13380eb20b9090e83790870486375215bc611096d0aae15590611b76099c82b42ab855603ac12190768557370c1118dca854b0c3c80942538396094c23042559d860acc83f425389b2189c2a542378af2072a107cee706061c7a0e8c55910fa279c2b841458b62149a094d0932136092c83d4123a09a37e2021c0bd0086048c0948165255602cc3c0852c8253048c02180bd000a031c0218123017a06943988005028a114495580b302521dac0bec09d0699051602180bd0e6205146f3868f000a069409181d106ca05f20e8c043059505f61a1838d0fd644643b487e721fa1f943e180bb0cc242bc11b80d904aa0e8c0e882b6828b010c0028123017a0e343f287b9028a0d9405d86611fa60d320a2c1230086001405e81a5018e0e343f587690fce153c15280bd024602740a280d723261532091c043080901be16f81a302c9010e39080430886011c23b86d9034a0f2c0b287d12556345409192e305be02cc887865b0336094c3dd91c3062d010e1a187210db2011c05e81a5068e05f4155839f008601bc3f282c10f724b6a0bec0bd008e0d1c0d283230e421b641bd8cc923f205949558d1502464b8c059910f0cb617dc369819b066a0d94107854f05fa4b1449f817d09550cd629e834307163e343f287e70f72441412984f3054a0ac418b43238fa20592094c5610251009605d8e7f0fd644643b487e50f86198485780d901ae19cc11b85ab004a21e2190c57903f10c3e6d28243200d0be613382231b3d0aee2a185168537188446442978f324cb2138c80f03d907ce0f98e7482b7056c4c884cf09963cc20f9ce69099a38720f4caa3164e2c545908351052d074e05c8ade838f39d473b824b1cd104d66fd8e0104d237fa097d27b26de241a039c511258a12e202ac77f106501463fc8aaf052100ae09a8d81025e3b7c7b2805503e600ac16a82db1ea621f419f402b826a36047b280551ede074c7b681ad025e3b7c028802b00e61d5c3ad90d9155e43d41438f53098e13343958f68805704d46c080551ede3db40d6812f1dbe0144001802b1ece02c4266829a81631d741434055826a36047b680551eee0f7c7b483451eda04d46c080551eee0f7c7b480eb1ece1d540f480dc80ab3d9409a8d811eda01540df81c71ea602c413380eb1ed23d9c9c791ee816304d46c08055037e3db40588409066a3d9a058c135067e360202ac1351b020cfc0978edf00aa0e9c09a8d8100a23db42048f6700560c8c0398f750eb617043798aaf05f20c3a02ac1351b023db40f4834f1d1e015415d80b080ab04d43c98611026a36040978edf00a23db402a8f6908123d9c015832300e63dd43ad8aaf04e20be424d8320869f04d40978866857704d46c08f6d19fa099c07580651ed23d9c225843f09c20f92097c1351b020cfc7b681351b020aec7b380eb025e3dbc1a2c40d00c90aee0978f6f026a36047b682bb026a36040978f6f08120cfe02a8f688577099c89c8f68825f04d46c08f6d035a17fc15d8f67083e0cfc0978f52867f04d42ff81f31c0e21f215dc1351b023db40d6805505373da42038064826b019414d8f6d0832103c20a8f6f1ed23d9c2b48e8f05763db414d84191ede10547b3840f1ed2) (ReplayFast.packedGroup 6 0xdd41bf827b04fe20fc20d4193a412051429080c1008a011c07a80290f1a429c0fc81c3027204dc74182cf09de071c4e5879d0e323c44141418f808a030408292090025063609d80f3031a19f497d8c1322122dea0c6c67d153d0516022814d025704940094105820a0b848ea82cf0ca610ac11a41258176050488840c1829a011405d80470b8e1c240608f2d0cb244b435b920906b2124c16581330592063c49080130caa177c0a240c1829a011402387090b8e12341018f3d241200ba022c045004e011c07c8125018204542ab8633146a091462191690052357403e87bf130a086a060c0f9008e009c0228125031a03042ab88f9148228e40ff811502560dfc1228a7b22d2077c4c2882514c20dac3df418d804e18cc0f6880b1026430c3c58258824b03e40228027008e049403181899882035453c4125808e0494022802701f2072c0fc85c907aa0f5c2d6810d1882175c53c4125808e06240b680530282045409240678f0a005c03341898e1213c432b812502120d6419b8239045a0b22022c04525f6009a022c353004e04540238633008a2a7a092c14d0361011621385570a760d0c1b3814d0cfa35743ed849f087203cc3df8489024a0eb423782a7059a1bac1794027808e03d407c8633004e01145038353022a109c1628a13087219f41d680f3059a0c6414482f8808b009c02380f501f218cc08a82ff008a09c45754045a3f22ba2013c04701ea284417e80bb044a011c07c814d061a16fc18d818d07c6462c8b4802709da011429381c306660ce489481a7107e4bf4119827f0b1e09749764045826603d421684491112242c02288b90312064a013c047061a089417e85bf063606348c580bb0c6605341e6813b004e08642934027804e385a0c6c0bb029a107422283bd031a149a18dc14d026e3f5c275430d85fa0534112804701ea03e4263829707c60c3409c813708de01f420582cb0dd64c6c49f828f03210c360a681cb077a06343ac42fd829a08940238221052e0b1c1b2875903950b1e0a6885f08dd0a5e57a813703f108860a6802906d20882112c04701ea18cc0a685210a46123424982fd044a045457d8319058e19f4150809701e6070c91e8297059e2b2217ec0f5091a0c6402380f90c660a24162811505fe0be6508827105f22baa138c09f04e10be629b867d0f8e0a8466280f315861824360427191be0b1c3c3827114250b1608a8656844b124c290804701ea18cc11283e30b660b1420581c327b62bea162c047092616cc26e80f50c6604ec07982f8844b125424980f5044a10740fc845b077a0b1426f890b05fa0c1649f89210256033217ec521022a152c77e86291b32177c04a42c5844a03d424980470c6604ec16280f30b660be633e8afa844b12342918521008e03e409c813700fa13bc11287f10836172408a871908a611a428682350c520b3c0ba42f3929a0d6c6da8a9085d330c41838c56859b12340fe41d183a2267451242258b7e0892165c14d22d9021604289fe858b264c7d942bd80520da44e141b1823a06c20fdc35309fe291451e81fb14990ae6057808b21810a9605e820e845f427484a824b20f902468309077045e4242002c09100090a4e1b98004846f08dc002427791aa0012135c2fd0009095e58b800484a7094c00241d183a2001212ac2c5000908d618d8004833306640024213857a00120fed0f3000907d61958004825f04bc00241f1846a0012052c0a50009070e26c8004837b43c400241bb920e0012069c0d300090696295800483472334002419d914a00120bfc8a1000905f60de800482ef2144002416da4f600120b2d3c10009058e7f4800482c31fdc002414d8ab2001208ec53f00090456391800481f3058c00240f582c20012075c47d0009035e3968004818b1c9c00240bd8ae6001205dc541000902d62bc8004815b02b400240b386fe0d3a04dc0050a8217ac658856f0cd1021e2c4886880e72c7c870406f942a2c4c8fc8b0c80cf0a040f8404f883e06ea026c265039e070477b40438642001201dc8ef000b001405e40298c3a0adc30a4025854a009417c9002803700ac00d8fae804b0a9417c80eb1b41006e0e081cd1b1d00267d481c31b3d00160028725003600242a2401b800a00240268cc9069900263948005800a01bc0b28025003609240028009054e18942b38029102e011c47f87210492001430983770b420804330804f00fa1692014c3352196327466b8e311aba12cc21d868f0c6611ac1868255002500960028404803709240218d0b000a13dc00482a706820bcc0d1819d1f4d0026002803b07960024392839e801300ec00283cb009a33241f34005870600140bb88ff02ca010c1a1803b00120fec288839f06c647e429e838b1f1a33141ee87e50fce1a3c31986370c6a453488284f3116a03cc04b809b01324bdc1e9848b062a1a4407b855307b613541d084d280130e0c002873100760594021814d0012135c03991f9199214f41a2838f02fe15ac19f8f8d198a02ec0a9868f056218cc3ff876a80130e0c0028177068605941c0856111fe0c1c1b18f7d196e1f943f387eb0f9244143b49119242a00242b28531090e006c086811d05d200bc36186c50d8e148438f865b0ce619d431985ab25c2025c15c850901ae03e407a80870c4602d43a5401b800a0e0c0bb88ff0e62)))) (q (q (ReplayFast.packedGroup 6 0x20b48ab9175050a16a42de85b51e9601bc7d1404180b2010403cc0b5083501be8bf82a7032d019e18c8c6901aa2a42020c45300b201ec013841901f204dc2778af50a2a1bd400e92990a46225c2c8852122ce007c22e8139059a03d403188850e2a0a6408a871900824c34057808b043e039c8dc833d03f601bc033931a80df39149cd80b90631010609c80f501f20104091835300de031c0b8808c80df03e44fe8c3a8083018c98d8041051e32ec19e8067809243bc0d7404184823c4406681fb0056010475a81c10b2e34a202cc13709de009c1d380b5008b01140379062804f009c05a8058804f02d4087802700fa051c03c8137027203e400f806713a213bc57a8897247a43743168013059e022c05381150e3205d2033c07d00f204dc3c680a5010d016600f802700fa04dc0a6857f058e13aa024c18915bd009e013807d0901009e09c807d00f2034c1668147037e04dc07a80f9003e011c02c804900ce482401380130102023c620806318d214dc04a81e102bd025604a80db216e4d9a04ac097052a2e1a047d06120923b2c79f80df15d2307c2328111277a081c03240679882173c81c82bd00cd0166023813900fa01e4069835302720b3403e8147026e03e402c90391d823c8c8308a9114d603ec16d8a5d1f96009c0ed815e811b2b0c18c8ad71b6a2b3a02cc04900fa10cc38781bf003e131c0bc805903ce0784032808d041a0fa43cd8aaf152213f406b80f12125023621980af1466028c09a4059809201f40bc84330e1e007c02c80af14660a74051811b0269016603e814714ca007c046824100b24aea046c1e50306295c0338307063a29ca033d04b04d2412202cc08b003e0ae411f8a5706aa0d7453983571525012603e84330e1e06fc02481e703ca0194802817900b208341f4879b155e407426384fc80b310cc02481e7015e2722024c07d009210cc387805910b6011202cc07d08661c3c024909120c6088c42d9078809301f4219870f003e0124986809f0269012603e84330e1e06fc024806500ce01643aa8091008a01be111907880b310cc0378269022e42747f180591ced01be219909500623f8473a8059815e016410693be80cf419c832866b20c501260f08ef4808b0244125826920ad01062f382311be9009e00e80258bde00a200ec01d1ed6008607a801d2412003c00f814d022a008427784e9026e124c35b82cf004e187491e8024804f05bc0a684e9092610748ac8fdf0c5a3a0c0538d57191a182c29c8026805f284454f829314f1009e80e82831c9239541ef8d7c8043045490485ed06d2185c958807d00421072012c1e3004900860a684df08820b3c8ac81251fbd007600f8139026613bc15e841d0b86076407f400f829a003c099918913a217e43c6800f026627440a69189020e042409c8021003e014c00e81cb077e076200ec1410bf204748d28177125a0afc00e400f8042123400f816d03fa173400783c1004e46940be89d103b2242a013c48d03fa003c14b840b004e139c09d402782da12340fe85cd001e0a5c1f1840b0782008408e80f5029a007c263817f024e242c0a08799085e2224046801d00321a8c3428027005e0b5c77a828d037e3c2c4bd828704c64a42017c14d06fe023c1af806704820a040e84027891a04740a688b91a12009c1bf82ed011e098419e835f045207bc4ce931b00de07a49a382e9033a1f9a013d15f05062c6c160400f891a07f40b68021029a088412a8213052e0d9400788a30f310086246814d00423a04110820310be0a5a010c48d029a0404017401f829a011c02280c1003e12345808e1f02da08843ac813906c9007e08a802101f2011400f864d0182172c2df85c9039604e416781b3026e16240238027098e1e34958828f0056064475a8a5d21de2fb2010c0f9008a007c32680c10b9616fc2e481cb02720b3c0d98047004e106c161896721de253200fc045008e007c23480210e3a010405480490b0213bc0e18137077a0c4c0fc404981ea442c02280a90022003c32380c1008e17d42c7878d0cd21a342c883bd0652042c13a4041808a053423480c10082163c24992cf02550106022814d017611a407a858109d21edc2498304804301140a680bb003e11a406080f5015a3664066832f0d1a24fc02087b700422482020c045029a1484222858108de17bc0e54021803e0114054814d0176011c23480c11b320cbc346893f066603d405680cd004e131c29381c3009616b401f84dd03f217c4061821500c9007e00f80f9008a011c07a835f0ca6449c2158629130a00840828095028a01240ea80411c2d051602280bb020a03e4023898506be03d488580950e3208f451881a7051e0a2c03c827f027607742738296812b07dc056828b22be0252082c03d0ee216dc129409583ee07ac8b4891b0a51008607c814d008a02ec023842b0f6e2614314835f018200840a291ab14620dfc2ef828b002600ac0fb84c7012a457c78681eb22d2064448d8eb51621007e07c814d008a011c060802701ea18cc9048d7f02ae04140a2818f060a07dc89381930362033417684df031a04e403e801e8363194c314912703ee148c29080f9008e35fc15380c101ea025478681b10516457c0e384db1b320cbc1938e0900fa0a0c6be8e451c6a218c72a41c7883a106c03e91688363053402280bb008e) (q (ReplayFast.packedGroup 6 0xadc2cc8137016d003609b8316801702f406280b2800704e409b8027000200c44e884ef15ea225c29184930006002c01b8035082a164400f8049001a3e3c7ec82f51d8a22148c282f700660b5443a820500e24bbc843400d804e000409b803113a200d420a88970b22007c02480370016000c57a84930a4605542778139098e0154442918505ee0b5443a820525de0b3c0068e9306de3e4a006c0571d8e4224156800c80af0e4c0e78ec9055e2c4202acfdb1d3e3d647059163050d01266469159014e09aa01bc001004e00fc03f84c7026e0004013803113a205540018037082a3f847f185db050e20ac70c826f00be3bca01bc137004e000401884ef0dd62212006c4a717f9002e0018001026e009c01889d102aa04e4263800b001a3f0475e8f1b2082413c44280df00be176c16a8058801b04dc01380010062225c00585910102000c57a852313a2055427783ad0272131c01b836d1f863afc78e82eb110a037c02f8f8105aa47140b48033001900de09b8027000200c444b800b0b22000c57a84930a4613bc4e88139006e3ef475c82eb110a461417b8f7b10ea081497782cf208a129c1598bfc806f04dc000800b082a131c1a5805f1e31002e0018001026e009c01889d102aa051c4428fc11f7a092c7e14003801617a40308003098e0d2401ac001004e00fc03f400b8002009c01f807f0016000c0008137004e00c44e881550272131c20a801f006a3cd479b85dd039216ac0398286806b27440aa84c700ba0b6c01a8ec701be02c201ad0f500aa0a1a005c003026e009c000803113a200fc1d681391d723c5c1b6800b082a40fa005d23d21ba3dec82281c50c7d000e0138001006204dc09c800300164102018c03f081601fa005c03f098e01fc20582f51e6613247624003826e000c05a8f3e8007000409b83d713a205542f48061007e009c09c84c70006002c137807e80170b6c0cd8803100e0b4c3bf811922e2037c11d4003816a4122000c0b5000600dc0008137027203d4263801f0016015c8498fe11d963cfc23280490b6a01747418031006a037c03a827c80af002c00180010272009c09b80f5098e4434024cfe1212a3b2c79f84651cea01742f180df049e1e9408c400b808e04dc02480030002009c07a80f900c61c54180811508ca0b040054049803e04dc0de80418e2a4962005c301009229ac512830b26b9000e0008139004e04dc07a8063110a000c7cd800b008e007c16681151afe05cc32c857f0952019a005c027026e082c4424003827204dc0138885025a051c2c8808105de0b5401b8001098e000c76b90511e8e425420784ef210a17ec02f8040800704dc0138885028e00040018411081e007c7854003826e009c4428139025a051c2c882ef05aa00dc00082cd01f2131c2778af510ea1b0c8c285fb05ee0bc437284890a42015c005800320823af402f85e101be01668b7826e80af081434c91b504f5002e12f8f0880070814040800300ae017c735825f2025000e16a80411d8a178413788011006455c8b082d30232002c00180e100b23a5c2de8c9f050a10cc29980691db212b430788210b8e19fc14d8ed480d33a5c34782af059e060410680af030e376a02cd20700f1010601a80df02321de416991750a1e200c23f858502d209bc7c781d7210d00de00080b520c100060138137027203d426380410002051c43e803700b23adc78a8fbb00d20b8c42f903c80d301746c58f7902d2037c03f80391bee008c8e287790efa143c3d380831cae491442d824900de40ea02cc0370082009c000807f0072008c0a3887d1b1604e409b80f5098e01640348f571dc637940b5805d01be0b6c08c87790efa143c3d380831c5a491442d82491f1601be2f181aa80d303e407a8139026e009c1668001028e01046c5887d00fe00e401b805900460ab4023931b00de129c0348b11144a2c7407b82cf0752021c16d82dd1bbe3cbc04e809f0bf21a045818a751661021e0b48eef1bd6044404c809d0e661e5c0bd4069839e07047e78fd50bde0fb202cce871d223a740e082db008e2c7201bc041004e000403f8039028e21f46c58137027200dc03480b500b101be6248b390616309202cc269028e0b3400f846100ca016476640699fae010202cc4a5055a01646f682111fc901660e08351165a2c6404f82db1bc100de0208fd7000209a40d140018082009c09b8139098e104403d840f003e000401b80591d7500de0008041081e40e2000c041081e007c1778411004e04dc09c84c7006e3b040008f2701be01a47e782db00ba02c2034c4c7027204dc0208411081e007c01b8ec1004e0bbc0008f2701be221416a80691cc6015c05840698822091c804400187c6131c143882d105645d48b090d900d2382c0378f891e52037c87a8fd1110a075c16a9073238a0ac4253800101f901be2638287105601a486c840f0cd601bc79190f51f9501be263888505aa01bc2368f2b112a3c0a037c06f1c8e46f4806406f848e3e6c73240378082103c00f82ef00f610441f18139004e04dc263805900de16bc143882d1062455c8b0885d01c600dc043828513fa01940eb8ea0810f131c143883110ba038c00080031d123a8405882d5110900de2d781cf193e00dc709863d1d9d01be2638137004e104403d840f003e016409c8ecc80b3129419280350522) (ReplayFast.packedGroup 6 0x7e400b8fb0800f163405d809919c60ec4114878508c614946a14005817a4cd2000c007037e000400480eb01ea003420d808f00ee171408d860d05de001490380150132388413c400d801203ac0008007037e012c3c28c8d06b200340a7800f03f20bbc4b4898f002b03e40df828d004d003e00380f90002174402581bf191a00241dc800d001e03ac04387850c0e00741a385f10bda17ac0df80bd0372028c19980bf016e192c03a400f80120ee400081bf0f0a174405d80eb01f2001c2238ce3004e07e40078333017a03140108527068e056424c80ed016d003e00480eb000e06fc00085d119c6009c0fc80bd018a34f2006c009077200040df80eb01ea003402480c8801b002407580f5019a00040df8c8d0f0a1e0c00a800d04b6001c0fc83b1127e17ac1bf9124801b02ec00480eb01ea00040df8e831112118c1d880268013000400381bf0012362c0068785191a03d43c180cd002a010c91e878501ea04246c5861d0d3604bc09d400d816a023a004c007037e02d400482570065002605a800101f2001c0df85d1247a031430e800f00860d1c9de8137001206dc38a8322801303e40df80a3004d00060df8009001a244c00d80b50001006e0068009003610a407a81bf122617c409c80f901d601ec0028023051e24fc490857f023d008e013800c8037003400d8026800b0014064401b801a002400381bf016a008c00d85ed01f2000c1a3802b826e056a00dc0f501f20a3c00d828d003224fc2e184611d060112011c0f9051e006c1068003068e10cc12b85eb108e1834032881b0e2a04dc01a8199062e0abc02a401b8b16164c21589230c8e4e7c42381bc801b001c0068009016a06fc06289410036023c2e181bf02b202ba00dc08f0b8606fc331801a801b002400380b5011e170c0df86190be22a32004c007001200340fc844f009d003609b80f900060d1c0048039000e06fc006807f01d6106c03283bb08b6008c18b85fb230a23ac00c91fd112a009a011c0f900060d1c00381bf039e009c049828f112a17ec1f5400d84ca00ac006400981f2001c0218003068e0024011813704ca00ae0e781c91eba3b747ac40238086000c07c834700e203e40218003068e04dc006c00d009a07047f584cd1fb500367d08f91099a3ba2004c0070086009c004800701d6106c1dd804301f2000c1a381bf051e021c03285fb0046073c006402381f2000c1a38137012500260038043016a00cc032803f27921ea45424007805600f42fe81bf004600c404a800700122672015c0f9012a008c1dd81bf0062001c004803d01d602ec00c8087085601440158462804706fc04a8007001200f401185f50bf217f4057891a8047025400381bf001203ac0e580031a5500262f7840902c2058c215860d22d1001e004803d000e03e401181bf051e0242028c1bf051e1a9a011c1bf051e000c395891a801303e404a84090bde001c01e80eb017606fc00480190ade0a3c011802b803e1caa011cfd7003500262048fd701d649ac07585c10b7e102432881bd0afe022c7eb842d0b5202ac2638433037e008c147802b26aa36ac00484a300a209f2045c1bf0e5621f4375875e800f00f404a80eb037e02a4053809f011617bc49f857f014a1cac003887c814b3f5c0758a8c81470a34022c37f0089022e04f80a7015200f404a80eb037e022c00980f90272000c07a872b221e3a0c48d804504660cbc2bf8fdc8117027c0458094813f06fc018803d012a102405d80a9014e111c04f872b1339027e0a68506810f02ec00c893f274900f60df8095010e00f203bc0bb00ed021e07580bb0bde10242e2801900ef10ac2b780cf038500f604a80eb037e01dc205803d000621942c481950132021a03bc0f9012a03ac05d81bf0396005c1dd83bd191a15f47d88ce300ee18b46bc8927003217d42fc80a4813308b41158162812b2a940018095046e02d40008095837e03740df8099013e17d404a80b10146174491e8ce3115102c6773814d037e00c43aa80b10afa089a04fc09f01631d540df80311339027e04f843f037e05942e8804b032a248c00c8aa504e607d204fc099037e027c05185d1247a338c45485f9015f0e64052c0ad0519028e0df80310eaa146204fc1bf00621d541d8899c813b032c5524099837e00c404c844d0119026642d80b51de902562e4858e811b023480f4091812200ac0e681cf1b4d024601592931b39023e20e82aa811b0dc480e408b81d6072a041c0f501f22c9451292fb155101ce07a80f9164a28940398aa8804f04e4013808b016a020a045c08b01f2105420581370006062c1a3408b816a03e40018347004e407480f824b20220c0c09b81a9204d009e07c808b011a131c0728026811b131c0728419026e062a045c003068d021e0e5813901074074802901f0ad23ab2040c58d1fdd000689c800080f317ac0148137053e250203ac75907a901ce1a18cf480e304dc132406f827206ea034c0bb08c5019e0a6824c80c303e4007405f920a298450c830914a1015e02b909080bb123c34081ba80b304a4117866b1e16015e83c84cd1e81015664f91431265011614785bb051900de0a18a10806b0ad401a84cb099a3cba01ac15d1e4100ce022809080030aac00082ab11fe00cc0f3861d026e1bd40ad4033855623fc013c0270c3a04dc37a80b6804f))) (q (ReplayFast.packedGroup 6 0xb04672878f220a432c27988b51aba38c407980970c661a3c69881570002020a002c009068e15548fc800f016a001400a810d261e031400481d302a21e3c0098e74802b002406282c119be044c3c78f3f0027052c18a8c48800b00248fc800f016a0d1c0028013001203140e9801102b607cc37180cd000200c40394013801202f48fc800f0e5603141bd820f00663124962934d17d9001605a83470026443c44680048027002405e8133026e04342aa91f9001e07e404785c3018a074c008815106f61e3c69e90cb029619b44b38e308023002462b8cc916f1001e0048063000e01aa006c00919922ad41c180d9165e1d9c3b491c3220a432c3f58ac909e638c41c5835901e61a3c1b190ab0581002607c80c514f2045407a800d00120d4c47e87e721961aec0628a9e801b03145084009806a00240628115070603d40174009817a00340098009018a009400c8011079a2a9426e871f064e0cc41998003046e48f404e87fc8023006c0018011001a00240628014803700240068aa4802300240068aa5017a004c006923d0032006c00880a90792019c026871f0552113400f401b8026003400482df10d10066006885b0011005601282368013031405e8013001a0454004861d069e00a410482b7065e0c9c19885950dfa253400a82c304862524128845504cd005605e8333247a4dac1548759089a007c0cf400980860034009800927961f7c91e8115016a04dc0018139005a0b3c4a681990e2a0162004c00d0011004e05e80c5022a006400680290c3a00541738d15069e0cbc00d82d1191203340a7846b00a606ec24880128037060c08481668033031405e8035001a005400c801b00860804107836106fe236c01b401b805a2a9405a802a803302f41014015818a005400bc0b500c1005608a80c5001a005400b830300123ce425780bd024a010c09b90df1135005e3798368802b02d405e800d018a0da438c87151246005c1e383c505f611a4196802d03f204dc00a8019092203d400d8c89128d006e06282d900ad006603781f8802b0da40fc81390029005e05e8177041e0082006c0bd01d6031400e83b9004600f40068719117606e44ec86ef091e006a006c01d077203ac006801b0576124401c400d817a008c00e83b9018a03ac08a800d0e3e177c0a780171a56072c01d82d0802f02f4006871f0bbe053c1b083331a2a248c075801d0772008c027868f007a00b408a80c5017600fc43b8019091e4d043418e5d084a03cc01a83430aa60e2c3f280172186052466f8a02802f005c536403f807e1ae401dc1030b210036075801d0772008c027871d001a026c03681ff036e0a0424782171cba04e401d403d877203140758115007a1c5402080450092013e2c485c11a55012605e86b9036e042433682e4808b165416b847b103634aa020c3b901d609dc8c1864d074900f605e837b077203ac491871f10ae0bec37488bb127e170413b4023803a03140758060803b02f405d801d007a1edc4a18469077602f401e80350706007401180bb0f6e26144a186e10002248c0758115041a03d400192090396261c02f8084807b00f40d280eb0082021c011802d003a031407a8783142201141bf81ff136a02b2020c01d01d6165424b82a310ca01040fc81371a09010600e8023005a031404080f50f062844022837f093900f605e801d027e0314075803d0b2a125c43291db0042023c01fc07d010100f605e801d027e03140758001007a476c0688a24807b00b40118923003a0314077803f007a0dfc1c08048807b02f4011801d027e1c7c10f81b9007900fe0758019127e0eec2bf403d81d60c3c45d4023803a04fc062811501761c5438e8023007a0104016910f007e013c077821f016d013e05e801d017603ac38a803d0082443c08a80c50e3a008c09f927923b600840dc809b130e477c40d894d009d00fe05e910f027e03ac05d803e808302f43db81210081013e05e8715027e031407580bb005a443c0cc803f81da49e48ed8021130e01e201ec0bd022a031400e87150e3a008c07581a50d6e021c0dc85f5083607e401e862d09d200b401f894d026e066201fc137265500f605e813f022a02ec22287590f6e03a407680ef005a066464a90191299008e16b92cf23be196200ec0bd007a049400e8591002603ac01180a9003e118201ec01d01d614840e180398152266200ec0bd07760ef400e8039009a0bb468a8946807302f41de812a803b02f401e8633018a007401c87590786016c1408a2480730eec00e803d0c6604540628523123e00e200ec715007a111432380bb0cd20b5c2fa803f229e033427784990039013623486868097004c490808904d501265088045806a0d0c0628283170500f601f80f5007900fe1de8920807b03ac741888900d100e654f8a9105422972013c027011900d607c80c514f100ce075866e806304540c2402381d60e72010c41b0065007609e81b4801f03e4007401b823a12ea00bc11d0141005602e86ee801f0314620400781d6001a006d10f0835002605a8032800f00042c681bf010207e413a83bd000e002435380bb03e21cac43e8c8f02610026000858d037e09d41de80bb037e0a34000808103f2163405e899d0e56323c1308374800f00042c681bf04ea3234004828d043a0dfc0034009800216340df82750102) (q (ReplayFast.packedGroup 3 0x2ad4001803306324b1456480eb0a7a0dfc0ff81a123be2b4c1b18cc50c661c2c0254003818a00240008383022a2bec0088ab5016a002c0138015001a0dfc14082a5155209b400180071b9900360628001068602d4005811515f60a0c066800d1cee06b473a400b85ce004c00585df001e2afa00ac0c500020e0c1a180b5022a2bec0088ab5004e010c0318003026e00341a3805705060a041364009800200140628ae9018a002408a8afa802702f41a74009a3f20022008ccc90011003e73c8008800b4bec004400181f2045400080c515bd000600080c518ad000600491f9001e00140238011002e31249628bed1afe) (ReplayFast.packedGroup 1 0x1ea00040028001018a002408a8afb0a7a000c07580330632001c1888283157e03347c68153094e39d2003c0c50012000408a8afb0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39161 : (runProg 6 (evenMask 217) (s39161,get4 s39161 0) p39161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h60 h64 h67 h72 h76 h80 h92 h103 h108 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R (R Z7641 u24 24) u92 92),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z4769 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5644 u60 60),Z1834,Z1834⟩,⟨(R u56 Z2634 56),(R Z7010 u40 40),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z194,Z3861,(R Z7774 u40 40),Z194⟩,⟨Z1228,(R Z4863 u72 72),Z1228,Z1228⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5860 u60 60),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4258,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1410 u92 92),Z5322,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6362,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3180 u64 64),(R (R Z7332 u24 24) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z908,(R Z4502 u60 60),Z908,Z908⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5470 u60 60),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2494 49),(R Z6794 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,(R Z7516 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3707,(R (R Z7662 u24 24) u40 40),(R (R u65 Z34 65) u67 67)⟩,⟨Z1125,(R Z4793 u72 72),Z1125,Z1125⟩,⟨(R Z1869 u108 108),Z5678,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),Z7062,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,(R Z3982 u72 72),(R Z7821 u108 108),Z263⟩,⟨(R u93 Z1293 93),Z5193,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z6018,Z2146,Z2146⟩,⟨Z2979,(R Z7219 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z542 76),Z4314,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1476 29),Z5364,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7353,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z953,(R Z4543 u60 60),Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6820 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z7546 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R (R Z7698 u92 92) u108 108),(R u65 Z66 65)⟩,⟨Z1144,(R Z4815 u72 72),Z1144,Z1144⟩,⟨Z1953,(R Z5722 u60 60),Z1953,Z1953⟩,⟨Z2759,Z7102,Z2759,Z2759⟩⟩,⟨⟨(R u39 Z318 39),(R Z4024 u72 72),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨(R Z2186 u108 108),Z6114,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,(R Z7249 u40 40),Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4364,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5415 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R Z6510 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,(R Z7371 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z991,Z4604,Z991,Z991⟩,⟨Z1753,(R Z5556 u60 60),Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6845,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3543,(R (R Z7581 u92 92) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R (R Z7741 u40 40) u108 108),(R u1 Z104 1)⟩,⟨Z1181,(R Z4838 u72 72),Z1181,Z1181⟩,⟨Z1973,(R Z5780 u60 60),Z1973,Z1973⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7130 u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4202,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1374,Z5266,Z1374,Z1374⟩,⟨Z2232,(R Z6190 u92 92),Z2232,Z2232⟩,⟨(R u127 Z3037 127),(R Z7309 u92 92),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4446,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6586,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3372,Z7497,Z3372,Z3372⟩⟩,⟨⟨Z1027,(R Z4682 u60 60),Z1027,Z1027⟩,⟨Z1789,(R Z5595 u60 60),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6924 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,(R (R Z7605 u40 40) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R Z7646 u24 24),(R u1 Z11 1)⟩,⟨(R u93 Z1088 93),(R Z4774 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z5654,Z1847,Z1847⟩,⟨Z2663,Z7043,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z221 65),Z3874,Z7784,(R u65 Z221 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4873 u60 60) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z7180 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4274,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1415,(R Z5337 u60 60),Z1415,Z1415⟩,⟨(R u45 Z2300 45),Z6378,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3195 128),(R (R Z7336 u24 24) u108 108),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z923,Z4514,Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),Z5489,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6799 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z7526,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R (R Z7667 u24 24) u108 108),(R u1 Z38 1)⟩,⟨Z1132,(R Z4800 u72 72),Z1132,Z1132⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5693,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2714 113),Z7066,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R Z3994 u72 72),Z7844,Z292⟩,⟨Z1315,(R Z5205 u60 60),Z1315,Z1315⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨Z2986,(R (R Z7227 u24 24) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z550,Z4330,Z550,Z550⟩,⟨(R u93 Z1485 93),Z5375,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6454 u24 24),Z2329,Z2329⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7357,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z960,Z4548,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5530,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R Z6825 u24 24),Z2522,Z2522⟩,⟨Z3506,(R Z7568 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R (R Z7705 u40 40) u92 92) u108 108),(R u65 Z70 65)⟩,⟨Z1148,(R Z4821 u72 72),Z1148,Z1148⟩,⟨Z1960,(R Z5735 u60 60),Z1960,Z1960⟩,⟨Z2777,(R Z7109 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),(R Z4031 u72 72),(R (R (R Z348 u67 67) u72 72) u103 103),(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨(R Z1354 u92 92),(R Z5244 u60 60),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2191,Z6130,Z2191,Z2191⟩,⟨(R (R Z3021 u60 60) u63 63),Z7262,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4394,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5424,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2381 u78 78),Z6534,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3328,(R Z7380 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z998,Z4616,Z998,Z998⟩,⟨Z1757,Z5570,Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z153,Z3829,(R Z7745 u40 40),Z153⟩,⟨Z1187,(R Z4844 u72 72),Z1187,Z1187⟩,⟨(R u39 Z1989 39),(R Z5799 u60 60),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7137 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4226,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R Z5282 u60 60),Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6218,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3043 127),Z7314,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4452,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6630 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R Z7503 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z1036 u92 92),Z4687,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5602,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2591 49),(R Z6959 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R Z7609 u40 40),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R (R Z7652 u24 24) u40 40),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z4781 u60 60) u72 72),Z1114,Z1114⟩,⟨Z1854,(R Z5660 u60 60),Z1854,Z1854⟩,⟨Z2670,Z7054,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R (R Z7797 u40 40) u108 108),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z4886 u60 60) u72 72),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5986 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,Z7205,Z2952,Z2952⟩⟩,⟨⟨Z529,Z4288,Z529,Z529⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5349 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6394,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u128 Z3199 128),(R Z7340 u24 24),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z927,Z4528,Z927,Z927⟩,⟨(R u80 Z1640 80),(R Z5496 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2510 113),(R Z6807 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,Z7533,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R (R Z7671 u24 24) u108 108),(R u1 Z42 1)⟩,⟨Z1136,(R Z4804 u72 72),Z1136,Z1136⟩,⟨(R Z1920 u103 103),(R Z5705 u60 60),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2731 u125 125),(R Z7087 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4006 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1323,Z5213,Z1323,Z1323⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨Z2990,(R Z7232 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R Z564 u67 67),Z4341,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u93 Z1490 93),(R Z5387 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6470 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R Z7362 u40 40),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨Z971,Z4568,Z971,Z971⟩,⟨Z1734,Z5536,Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z6831 u40 40) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,(R Z7572 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R (R Z7714 u92 92) u108 108),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),(R Z4827 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1964,Z5741,Z1964,Z1964⟩,⟨(R Z2781 u120 120),(R Z7114 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z354,(R (R Z4040 u60 60) u72 72),Z354,Z354⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨Z3028,(R Z7269 u40 40),Z3028,Z3028⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4412 u60 60),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5431,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),Z6546,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,Z7395,Z3337,Z3337⟩⟩,⟨⟨Z1005,Z4655,Z1005,Z1005⟩,⟨Z1761,(R Z5578 u60 60),Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z6859 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3582,Z7592,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z164,Z3833,(R Z7752 u108 108),Z164⟩,⟨Z1193,(R Z4850 u72 72),Z1193,Z1193⟩,⟨(R (R u39 Z1998 39) u40 40),Z5809,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),Z7141,(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨Z455,(R Z4241 u60 60),Z455,Z455⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R Z6250 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 Z3079 128),Z7323,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5455,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2470 80),Z6674,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3413,(R Z7507 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R Z1040 u92 92),(R Z4700 u60 60),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R Z6974 u24 24) u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R (R Z7633 u24 24) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7656 u24 24),(R u65 Z29 65)⟩,⟨(R Z1119 u24 24),(R Z4788 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,(R Z5669 u60 60),Z1863,Z1863⟩,⟨(R Z2677 u120 120),Z7058,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u14 Z249 14),Z3923,(R (R Z7801 u40 40) u108 108),(R u14 Z249 14)⟩,⟨(R u93 Z1281 93),(R Z4892 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R Z6002 u108 108),Z2133,Z2133⟩,⟨(R Z2970 u60 60),(R Z7215 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4296,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),Z5356,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R (R Z7345 u40 40) u92 92),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z934,Z4534,Z934,Z934⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5509,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z7541 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R (R Z7689 u40 40) u92 92),(R u65 Z62 65)⟩,⟨Z1140,(R (R Z4810 u60 60) u72 72),Z1140,Z1140⟩,⟨(R Z1945 u40 40),Z5715,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2748 56),Z7098,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4011 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1330,Z5222,Z1330,Z1330⟩,⟨Z2182,Z6082,Z2182,Z2182⟩,⟨Z2994,(R Z7239 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4352,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5400 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z6486 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z7366,Z3320,Z3320⟩⟩,⟨⟨(R Z985 u67 67),Z4584,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1749,Z5545,Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6839,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,(R Z7576 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7734 u108 108),(R u1 Z100 1)⟩,⟨Z1175,(R Z4832 u72 72),Z1175,Z1175⟩,⟨Z1968,Z5754,Z1968,Z1968⟩,⟨(R Z2786 u120 120),(R Z7119 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4190,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1367,Z5261,Z1367,Z1367⟩,⟨Z2215,Z6170,Z2215,Z2215⟩,⟨(R u127 Z3032 127),(R Z7275 u108 108),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4425,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6571 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨Z1019,(R Z4664 u60 60),Z1019,Z1019⟩,⟨(R u39 Z1770 39),Z5589,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),(R Z6905 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3591,(R Z7598 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3854,(R Z7770 u40 40),(R u76 Z181 76)⟩,⟨Z1197,(R (R Z4856 u60 60) u72 72),Z1197,Z1197⟩,⟨(R (R u39 Z2002 39) u40 40),Z5845,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2893,(R Z7148 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z476 14),Z4246,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1406,Z5305,Z1406,Z1406⟩,⟨Z2253,Z6274,Z2253,Z2253⟩,⟨(R (R Z3102 u92 92) u108 108),Z7327,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z883,Z4492,Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5461 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6694,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3424,(R Z7512 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u29 Z1056 29),Z4704,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,Z5623,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z6984 u40 40) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3637,(R (R Z7637 u24 24) u92 92),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7643 u24 24),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R Z4771 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5645,Z1838,Z1838⟩,⟨(R u56 Z2647 56),Z7029,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R Z7776 u108 108),(R u1 Z195 1)⟩,⟨Z1229,(R (R Z4865 u60 60) u72 72),Z1229,Z1229⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5866 u60 60),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z7168,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4262,Z495,Z495⟩,⟨(R Z1411 u92 92),(R Z5324 u60 60),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6366,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3181 u64 64),(R Z7333 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z920,(R Z4503 u60 60),Z920,Z920⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R Z6795 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,(R Z7519 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7663 u24 24) u40 40),Z35⟩,⟨Z1127,(R Z4794 u72 72),Z1127,Z1127⟩,⟨(R Z1870 u108 108),Z5688,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2688 49),Z7063,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z267 14),(R Z3984 u72 72),(R Z7825 u108 108),(R u14 Z267 14)⟩,⟨(R u93 Z1299 93),Z5197,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6022,Z2150,Z2150⟩,⟨Z2982,(R Z7220 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z544 76),Z4318,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1477 29),Z5368,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7354 u40 40),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z954,(R Z4544 u60 60),Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6821 u24 24) u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z7552,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7699 u92 92),(R u65 Z67 65)⟩,⟨Z1145,(R Z4816 u72 72),Z1145,Z1145⟩,⟨Z1954,Z5723,Z1954,Z1954⟩,⟨Z2768,Z7103,Z2768,Z2768⟩⟩,⟨⟨(R u39 Z320 39),(R Z4025 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1350,Z5238,Z1350,Z1350⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨Z2999,(R Z7257 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z688 14),Z4374,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5418,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2360 109),(R Z6514 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R Z7375 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z992,(R Z4610 u60 60),Z992,Z992⟩,⟨Z1754,Z5557,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z6848 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3563,(R Z7582 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7742 u40 40),Z141⟩,⟨Z1182,(R Z4839 u72 72),Z1182,Z1182⟩,⟨Z1974,Z5781,Z1974,Z1974⟩,⟨(R u39 Z2803 39),Z7131,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z429 u13 13),Z4206,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨Z2233,Z6198,Z2233,Z2233⟩,⟨(R u127 Z3038 127),Z7310,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4449,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1554 29),Z5445,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z6602 u40 40) u108 108),Z2435,Z2435⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩,⟨⟨Z1028,(R Z4683 u60 60),Z1028,Z1028⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R Z6947 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R Z7606 u40 40),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R Z7647 u24 24),(R u1 Z15 1)⟩,⟨Z1091,(R Z4775 u72 72),Z1091,Z1091⟩,⟨Z1848,Z5656,Z1848,Z1848⟩,⟨Z2664,Z7044,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3875,Z7785,(R u65 Z226 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4874 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2084 45),Z5974,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z7182,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4278,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1418,Z5342,Z1418,Z1418⟩,⟨(R u45 Z2303 45),Z6382,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 Z3196 128),(R Z7337 u24 24),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z924,Z4518,Z924,Z924⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5491 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z7527,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R (R Z7668 u24 24) u108 108),(R u1 Z39 1)⟩,⟨Z1133,(R Z4801 u72 72),Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z5696,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z7084 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z3996 u72 72),Z7846,(R (R Z294 u72 72) u78 78)⟩,⟨Z1317,Z5209,Z1317,Z1317⟩,⟨Z2157,(R Z6054 u24 24),Z2157,Z2157⟩,⟨Z2987,(R Z7229 u24 24),Z2987,Z2987⟩⟩,⟨⟨Z551,Z4332,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5376,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z6458 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7358,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨Z962,Z4556,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6826 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3517,(R Z7569 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R (R Z7706 u40 40) u92 92),(R u65 Z71 65)⟩,⟨Z1160,(R (R Z4823 u60 60) u72 72),Z1160,Z1160⟩,⟨Z1961,Z5736,Z1961,Z1961⟩,⟨Z2778,(R (R Z7110 u24 24) u40 40),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),(R Z4032 u72 72),(R (R (R Z349 u67 67) u72 72) u103 103),(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨(R Z1355 u92 92),Z5245,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2197,Z6134,Z2197,Z2197⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R Z7265 u40 40) u108 108),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4396,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6535,Z2382,Z2382⟩,⟨Z3331,Z7383,Z3331,Z3331⟩⟩,⟨⟨Z999,Z4650,Z999,Z999⟩,⟨Z1758,Z5572,Z1758,Z1758⟩,⟨(R u113 Z2555 113),(R (R Z6856 u40 40) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R Z7589 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R Z7748 u108 108),Z160⟩,⟨Z1190,(R (R Z4846 u60 60) u72 72),Z1190,Z1190⟩,⟨(R u39 Z1990 39),Z5802,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2841 56),(R Z7138 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R Z2237 u108 108),Z6238,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3044 127),(R Z7320 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4458 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5451 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6634 u108 108),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3397,(R (R Z7504 u24 24) u40 40),Z3397,Z3397⟩⟩,⟨⟨(R Z1037 u92 92),Z4688,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1815 u67 67),Z5603,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2602 113),Z6961,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,(R Z7612 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R (R Z7653 u24 24) u108 108),(R u65 Z22 65)⟩,⟨(R Z1116 u24 24),(R Z4782 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,Z5661,Z1856,Z1856⟩,⟨Z2674,Z7055,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R (R Z7798 u40 40) u108 108),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),(R Z4887 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5990,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z7206,Z2953,Z2953⟩⟩,⟨⟨Z531,Z4289,Z531,Z531⟩,⟨(R (R Z1439 u12 12) u60 60),Z5350,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),(R Z6402 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3209 u125 125),(R Z7341 u24 24),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z931,Z4529,Z931,Z931⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5500 u60 60),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2511 113),Z6808,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,Z7536,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,(R Z7679 u24 24),(R u1 Z43 1)⟩,⟨Z1137,(R Z4806 u72 72),Z1137,Z1137⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨Z2734,Z7089,Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4007 u72 72),Z300,Z300⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨Z2179,Z6066,Z2179,Z2179⟩,⟨Z2991,(R Z7234 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4342,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1491 93),Z5388,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6474 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7363 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z980,Z4572,Z980,Z980⟩,⟨Z1735,Z5537,Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R (R Z6832 u92 92) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,(R Z7573 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7716 u92 92) u108 108),(R u1 Z91 1)⟩,⟨(R Z1171 u24 24),(R Z4828 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1965,(R Z5744 u60 60),Z1965,Z1965⟩,⟨(R Z2782 u120 120),(R Z7115 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4042 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1359 u92 92),(R Z5255 u60 60),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z3029,(R Z7272 u108 108),Z3029,Z3029⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4416,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5432,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6550,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3339,(R Z7489 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z1009,Z4656,Z1009,Z1009⟩,⟨Z1762,Z5579,Z1762,Z1762⟩,⟨Z2574,(R Z6863 u108 108),Z2574,Z2574⟩,⟨Z3585,Z7593,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3848,Z7760,(R Z165 u12 12)⟩,⟨Z1194,(R Z4852 u72 72),Z1194,Z1194⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z5814 u60 60),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z7143,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4242 u60 60),Z459,Z459⟩,⟨Z1402,(R Z5300 u60 60),Z1402,Z1402⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨Z3080,(R Z7324 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6678,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3417,(R Z7508 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R Z1041 u92 92),Z4701,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1821,(R Z5614 u60 60),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R (R Z7634 u24 24) u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7658 u24 24),(R u65 Z30 65)⟩,⟨(R Z1121 u24 24),(R Z4789 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1865 u108 108),Z5674,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2678,Z7059,Z2678,Z2678⟩⟩,⟨⟨(R u14 Z258 14),Z3927,(R Z7803 u40 40),(R u14 Z258 14)⟩,⟨(R u93 Z1286 93),(R (R Z4895 u60 60) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨Z2975,(R Z7216 u92 92),Z2975,Z2975⟩⟩,⟨⟨Z538,(R Z4302 u60 60),Z538,Z538⟩,⟨(R u29 Z1472 29),Z5358,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z6418 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R (R Z7346 u92 92) u108 108),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z936,Z4535,Z936,Z936⟩,⟨Z1659,Z5510,Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,(R Z7542 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7693 u92 92),(R u65 Z63 65)⟩,⟨Z1141,(R Z4811 u72 72),Z1141,Z1141⟩,⟨(R Z1946 u40 40),Z5718,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2749 56),(R Z7099 u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4012 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1332,Z5224,Z1332,Z1332⟩,⟨(R Z2183 u108 108),Z6086,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,(R (R Z7240 u40 40) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4358 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5403,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6494 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨(R Z986 u67 67),Z4596,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z6840 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3538,(R Z7578 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,Z7735,(R u1 Z101 1)⟩,⟨Z1177,(R Z4833 u72 72),Z1177,Z1177⟩,⟨Z1969,Z5756,Z1969,Z1969⟩,⟨Z2787,(R (R Z7120 u40 40) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4194,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨Z2229,Z6178,Z2229,Z2229⟩,⟨Z3033,Z7285,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z759 80),Z4426,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1533 93),(R Z5440 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6574 u108 108),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3355,(R Z7493 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z1021,Z4666,Z1021,Z1021⟩,⟨(R u39 Z1782 39),Z5591,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2578 49),(R Z6910 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3593,Z7599,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3855,(R Z7771 u40 40),(R u76 Z182 76)⟩,⟨Z1198,(R Z4857 u72 72),Z1198,Z1198⟩,⟨(R u39 Z2003 39),(R Z5850 u60 60),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2895 49),(R Z7149 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z478 14),Z4247,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1407 u92 92),(R Z5310 u60 60),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2264 u12 12),Z6350,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7328,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z904,Z4494,Z904,Z904⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5462,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2490 49),(R Z6719 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,(R Z7513 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4722 u60 60),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5633,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6993 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,(R (R Z7638 u24 24) u92 92),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R Z7644 u24 24) u40 40),(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),(R Z4772 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u40 40),(R Z5650 u60 60),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2652 u60 60),Z7040,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7778 u108 108),(R u1 Z200 1)⟩,⟨Z1232,(R Z4870 u72 72),Z1232,Z1232⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5958,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R Z7176 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4266,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R Z6370 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),(R Z7334 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z921,Z4506,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),Z5476,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2498 49),Z6796,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3454,(R Z7520 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7664 u24 24) u40 40),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z4796 u60 60) u72 72),Z1128,Z1128⟩,⟨Z1871,(R Z5690 u60 60),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7064,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,(R Z3986 u72 72),(R Z7830 u108 108),Z270⟩,⟨Z1304,Z5198,Z1304,Z1304⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨Z2984,Z7221,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z545 76),Z4322,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5370 u60 60),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2326 109),(R (R Z6450 u24 24) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7355 u108 108),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z955,Z4546,Z955,Z955⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z6822 u24 24) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3503,Z7559,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7702 u92 92),(R u65 Z68 65)⟩,⟨Z1146,(R Z4819 u72 72),Z1146,Z1146⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,⟨Z2769,(R (R Z7107 u24 24) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z340,(R Z4028 u72 72),Z340,Z340⟩,⟨Z1351,Z5240,Z1351,Z1351⟩,⟨(R Z2188 u108 108),(R Z6122 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3015,(R Z7258 u108 108),Z3015,Z3015⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4378,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5419,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z6518 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3326,(R Z7377 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z993,(R Z4611 u60 60),Z993,Z993⟩,⟨Z1755,Z5567,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z6849 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,(R Z7584 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z147,Z3826,(R Z7743 u40 40),Z147⟩,⟨Z1184,(R Z4842 u72 72),Z1184,Z1184⟩,⟨Z1975,(R Z5786 u60 60),Z1975,Z1975⟩,⟨(R u127 Z2828 127),Z7133,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5274 u60 60),Z1381,Z1381⟩,⟨Z2234,Z6210,Z2234,Z2234⟩,⟨Z3041,Z7311,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4450,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1555 29),Z5447,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6606 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3392,(R (R Z7501 u24 24) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z1031,(R Z4684 u60 60),Z1031,Z1031⟩,⟨(R Z1812 u103 103),Z5599,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6949,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,(R Z7607 u40 40),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7648 u24 24),(R u1 Z18 1)⟩,⟨Z1095,(R Z4777 u72 72),Z1095,Z1095⟩,⟨Z1850,Z5657,Z1850,Z1850⟩,⟨Z2668,(R Z7045 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3876,Z7789,(R u65 Z227 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4883 u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),Z5978,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2942 u125 125),Z7202,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z512,Z4280,Z512,Z512⟩,⟨Z1424,Z5343,Z1424,Z1424⟩,⟨(R u45 Z2304 45),Z6386,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u128 Z3197 128),(R Z7338 u24 24),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z925,Z4525,Z925,Z925⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5492,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6803,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z7531 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R (R Z7669 u24 24) u108 108),(R u1 Z40 1)⟩,⟨Z1134,(R Z4802 u72 72),Z1134,Z1134⟩,⟨(R u109 Z1906 109),(R Z5699 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7085,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z3998 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z2159,(R Z6055 u24 24),Z2159,Z2159⟩,⟨Z2988,(R (R Z7230 u24 24) u40 40),Z2988,Z2988⟩⟩,⟨⟨Z554,Z4334,Z554,Z554⟩,⟨(R u93 Z1487 93),Z5383,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R Z6462 u24 24) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3302 128),Z7359,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z967,Z4562,Z967,Z967⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6829 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R (R Z7570 u24 24) u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3765,(R (R Z7707 u40 40) u92 92),Z87⟩,⟨Z1165,(R Z4824 u72 72),Z1165,Z1165⟩,⟨Z1962,Z5738,Z1962,Z1962⟩,⟨Z2779,(R (R Z7111 u24 24) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),(R (R Z4038 u60 60) u72 72),(R (R (R Z351 u67 67) u72 72) u103 103),(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨(R Z1356 u92 92),Z5248,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2198,(R Z6138 u40 40),Z2198,Z2198⟩,⟨(R Z3023 u60 60),(R Z7266 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z724,Z4402,Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5428 u60 60),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2383 45),(R Z6538 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z7386,Z3333,Z3333⟩⟩,⟨⟨Z1003,Z4652,Z1003,Z1003⟩,⟨Z1759,(R Z5574 u60 60),Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z6857 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,(R Z7590 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3831,(R Z7750 u108 108),(R Z162 u12 12)⟩,⟨Z1191,(R Z4847 u72 72),Z1191,Z1191⟩,⟨(R u39 Z1994 39),(R Z5804 u60 60),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7139,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4235,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,Z5293,Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z6242,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,(R Z7321 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4462,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5452,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6638 u108 108),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3399,(R (R Z7505 u24 24) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z1038,(R Z4698 u60 60),Z1038,Z1038⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5605 u60 60),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2603 113),(R Z6963 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7614 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z7654 u24 24),(R u65 Z23 65)⟩,⟨(R Z1117 u24 24),(R Z4786 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,Z5665,Z1857,Z1857⟩,⟨(R Z2675 u120 120),(R Z7056 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z244,Z3881,(R (R Z7799 u40 40) u108 108),Z244⟩,⟨(R u29 Z1266 29),(R Z4889 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z5994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,(R Z7207 u40 40),Z2964,Z2964⟩⟩,⟨⟨Z532,Z4290,Z532,Z532⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R Z6406 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7343 u92 92),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z932,Z4530,Z932,Z932⟩,⟨(R u80 Z1646 80),Z5501,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2512 113),(R Z6810 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R (R Z7539 u40 40) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R Z7680 u24 24),(R u1 Z44 1)⟩,⟨Z1138,(R Z4807 u72 72),Z1138,Z1138⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R u56 Z2736 56),(R Z7095 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4009 u72 72),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1328,(R Z5219 u60 60),Z1328,Z1328⟩,⟨Z2180,(R Z6074 u108 108),Z2180,Z2180⟩,⟨Z2992,(R Z7235 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z593 76),Z4344,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),Z5397,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z6478 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z7364,Z3318,Z3318⟩⟩,⟨⟨(R Z983 u67 67),(R Z4579 u60 60),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1736,(R Z5539 u60 60),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z6833 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7574 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7725 u92 92),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),(R Z4829 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R Z2783 u120 120),(R Z7116 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4043 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2211,Z6154,Z2211,Z2211⟩,⟨(R u127 Z3030 127),(R Z7273 u108 108),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4421,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5433,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6554,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,(R Z7490 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z1016,(R Z4662 u60 60),Z1016,Z1016⟩,⟨Z1763,(R Z5584 u60 60),Z1763,Z1763⟩,⟨Z2575,(R Z6866 u108 108),Z2575,Z2575⟩,⟨Z3586,Z7594,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3850,Z7761,(R Z166 u12 12)⟩,⟨Z1195,(R Z4853 u72 72),Z1195,Z1195⟩,⟨(R (R u39 Z2000 39) u40 40),Z5838,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7145 u40 40) u108 108),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4243 u60 60),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1403,Z5301,Z1403,Z1403⟩,⟨Z2243,(R Z6266 u108 108),Z2243,Z2243⟩,⟨(R u128 Z3083 128),(R Z7325 u108 108),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4488,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5458,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u80 Z2476 80),Z6682,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3418,(R Z7509 u24 24),Z3418,Z3418⟩⟩,⟨⟨Z1042,Z4702,Z1042,Z1042⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6977 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R (R (R Z7635 u24 24) u40 40) u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R (R (R Z7660 u24 24) u40 40) u108 108),(R u65 Z31 65)⟩,⟨Z1122,(R Z4790 u72 72),Z1122,Z1122⟩,⟨(R Z1866 u108 108),Z5675,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2679 u120 120),(R Z7060 u40 40),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u14 Z261 14),Z3946,(R Z7804 u40 40),(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),(R Z4896 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z6010,Z2138,Z2138⟩,⟨Z2976,Z7217,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z539 76),Z4306,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),(R Z5360 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6422 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7347 u92 92),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z941,Z4536,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6818 u24 24) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z7543 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R Z7695 u92 92),(R u65 Z64 65)⟩,⟨Z1142,(R Z4813 u72 72),Z1142,Z1142⟩,⟨(R Z1948 u40 40),Z5719,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2750 56),(R Z7100 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4016 u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z6094,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,(R (R Z7241 u92 92) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4360 u60 60),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R Z5409 u60 60),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6498 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3322,Z7368,Z3322,Z3322⟩⟩,⟨⟨(R Z988 u67 67),Z4600,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1751,(R Z5548 u60 60),Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R Z6841 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,(R Z7579 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,Z7738,(R u1 Z102 1)⟩,⟨Z1179,(R (R Z4835 u60 60) u72 72),Z1179,Z1179⟩,⟨Z1971,Z5769,Z1971,Z1971⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7122 u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨Z3034,Z7307,Z3034,Z3034⟩⟩,⟨⟨Z776,Z4442,Z776,Z776⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6578,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3357,(R Z7494 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z1022,Z4668,Z1022,Z1022⟩,⟨(R u39 Z1783 39),Z5592,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2579 49),(R Z6920 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3594,Z7600,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3856,(R Z7772 u40 40),(R u76 Z187 76)⟩,⟨Z1199,(R Z4859 u72 72),Z1199,Z1199⟩,⟨Z2067,(R Z5854 u60 60),Z2067,Z2067⟩,⟨(R u49 Z2902 49),(R Z7150 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4248,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1408 u92 92),Z5317,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6354 u24 24),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7329,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z906,Z4495,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5466,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R Z6736 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3428,(R (R Z7514 u40 40) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z1065,(R Z4724 u60 60),Z1065,Z1065⟩,⟨Z1832,(R Z5635 u60 60),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z7001 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,(R (R Z7639 u24 24) u92 92),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R (R Z7645 u24 24) u108 108),(R u1 Z10 1)⟩,⟨(R u93 Z1083 93),(R Z4773 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨Z2662,(R Z7041 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R Z7779 u108 108),(R u1 Z206 1)⟩,⟨Z1238,(R Z4871 u72 72),Z1238,Z1238⟩,⟨(R (R Z2082 u72 72) u120 120),Z5962,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2933 113),Z7178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4270,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1414,Z5335,Z1414,Z1414⟩,⟨(R u45 Z2299 45),(R Z6374 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,(R (R Z7335 u24 24) u40 40),Z3183,Z3183⟩⟩,⟨⟨Z922,Z4508,Z922,Z922⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5478 u60 60),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6798 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z7523 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R Z7665 u24 24) u40 40),(R u1 Z37 1)⟩,⟨Z1131,(R Z4797 u72 72),Z1131,Z1131⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5691,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),Z7065,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,(R Z3990 u72 72),Z7835,Z283⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨Z2152,Z6046,Z2152,Z2152⟩,⟨Z2985,Z7223,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z548 76),Z4326,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z5371,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6451 u24 24) u92 92),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7356,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z959,Z4547,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5529 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6823 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R (R Z7567 u24 24) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R Z7703 u92 92),(R u65 Z69 65)⟩,⟨Z1147,(R Z4820 u72 72),Z1147,Z1147⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨Z2770,(R Z7108 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),(R Z4030 u72 72),(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2189,(R Z6126 u92 92),Z2189,Z2189⟩,⟨Z3019,Z7259,Z3019,Z3019⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4380,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z6526 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R Z7379 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z997,(R Z4612 u60 60),Z997,Z997⟩,⟨Z1756,(R Z5569 u60 60),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,(R Z7585 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z148,Z3827,(R Z7744 u40 40),Z148⟩,⟨Z1186,(R Z4843 u72 72),Z1186,Z1186⟩,⟨Z1976,Z5797,Z1976,Z1976⟩,⟨(R u127 Z2831 127),Z7135,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5280,Z1382,Z1382⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨(R u127 Z3042 127),(R Z7312 u40 40),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z830,Z4451,Z830,Z830⟩,⟨(R u29 Z1556 29),Z5448,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6610 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3393,(R Z7502 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z1034,Z4686,Z1034,Z1034⟩,⟨(R (R Z1813 u67 67) u103 103),Z5601,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u49 Z2590 49),(R Z6951 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,(R Z7608 u40 40),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7650 u24 24),(R u65 Z20 65)⟩,⟨Z1105,(R Z4778 u72 72),Z1105,Z1105⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨Z2669,Z7047,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3877,Z7794,(R u65 Z232 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4884 u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2115 109),(R Z5982 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z7203 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z525,Z4286,Z525,Z525⟩,⟨(R (R Z1437 u12 12) u60 60),Z5347,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2306 45),Z6390,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3198 128),(R Z7339 u24 24),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z926,Z4526,Z926,Z926⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5494,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6806 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R Z7532 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R (R Z7670 u24 24) u108 108),(R u1 Z41 1)⟩,⟨Z1135,(R Z4803 u72 72),Z1135,Z1135⟩,⟨(R u109 Z1917 109),Z5700,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),Z7086,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4002 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨Z2170,(R Z6058 u92 92),Z2170,Z2170⟩,⟨Z2989,(R (R Z7231 u24 24) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z557,Z4336,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5385,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z6466 u24 24) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3303 128),Z7360,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z969,Z4564,Z969,Z969⟩,⟨Z1723,Z5535,Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z6830 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,(R (R Z7571 u24 24) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R (R Z7712 u92 92) u108 108),(R u1 Z89 1)⟩,⟨Z1167,(R Z4826 u72 72),Z1167,Z1167⟩,⟨Z1963,(R Z5740 u60 60),Z1963,Z1963⟩,⟨Z2780,(R Z7112 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),(R (R Z4039 u60 60) u72 72),(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R Z1357 u92 92),Z5249,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2199,(R Z6142 u108 108),Z2199,Z2199⟩,⟨(R u127 Z3026 127),(R Z7267 u40 40),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4404,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5429,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6542 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3335,Z7390,Z3335,Z3335⟩⟩,⟨⟨Z1004,Z4654,Z1004,Z1004⟩,⟨Z1760,Z5575,Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R Z6858 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3581,Z7591,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3832,(R Z7751 u108 108),(R Z163 u12 12)⟩,⟨Z1192,(R Z4849 u72 72),Z1192,Z1192⟩,⟨(R u39 Z1996 39),(R Z5808 u60 60),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7140,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4236,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z5295 u60 60),Z1400,Z1400⟩,⟨(R Z2239 u108 108),(R Z6246 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,Z7322,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4464,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6654,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3405,(R Z7506 u24 24),Z3405,Z3405⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4699 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z6971 u24 24) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7625,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7655 u24 24),(R u65 Z28 65)⟩,⟨(R Z1118 u24 24),(R Z4787 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,Z5667,Z1860,Z1860⟩,⟨(R Z2676 u120 120),(R Z7057 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z247,(R Z3895 u72 72),(R (R Z7800 u40 40) u108 108),Z247⟩,⟨(R u29 Z1267 29),(R (R Z4891 u60 60) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),(R Z5998 u40 40),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z7208 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z534 u12 12),Z4294,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1469 29),Z5353,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z7344 u92 92),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨Z933,Z4531,Z933,Z933⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5506 u60 60),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2513 113),(R Z6811 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R Z7540 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R Z7688 u92 92),(R u1 Z45 1)⟩,⟨Z1139,(R Z4808 u72 72),Z1139,Z1139⟩,⟨Z1943,(R Z5714 u60 60),Z1943,Z1943⟩,⟨(R u56 Z2745 56),Z7097,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z308,(R Z4010 u72 72),Z308,Z308⟩,⟨Z1329,Z5220,Z1329,Z1329⟩,⟨Z2181,Z6078,Z2181,Z2181⟩,⟨Z2993,(R Z7238 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4350,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1494 93),Z5398,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6482 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3319,Z7365,Z3319,Z3319⟩⟩,⟨⟨Z984,(R Z4580 u60 60),Z984,Z984⟩,⟨Z1737,Z5540,Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z6836 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,(R Z7575 u24 24),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R Z7733 u40 40),(R u1 Z99 1)⟩,⟨(R Z1173 u24 24),(R Z4831 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,(R Z5750 u60 60),Z1967,Z1967⟩,⟨(R Z2784 u120 120),(R Z7118 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4044 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨Z2212,Z6162,Z2212,Z2212⟩,⟨(R u127 Z3031 127),(R Z7274 u108 108),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4422,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),Z5434,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6570 u40 40),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩,⟨⟨Z1018,(R Z4663 u60 60),Z1018,Z1018⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6876,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,(R Z7597 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3852,(R (R Z7769 u40 40) u108 108),(R Z167 u12 12)⟩,⟨Z1196,(R Z4854 u72 72),Z1196,Z1196⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z5844 u60 60),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7146 u40 40),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4244 u60 60),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1404,(R Z5304 u60 60),Z1404,Z1404⟩,⟨Z2247,Z6270,Z2247,Z2247⟩,⟨(R u128 Z3089 128),Z7326,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4490,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6683,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3422,(R Z7510 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u29 Z1044 29),Z4703,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z5622 u60 60),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z6982 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,(R (R (R Z7636 u24 24) u92 92) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7661 u24 24) u40 40),(R u65 Z32 65)⟩,⟨Z1124,(R Z4792 u72 72),Z1124,Z1124⟩,⟨(R Z1868 u108 108),(R Z5677 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2680 u120 120),(R Z7061 u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u14 Z262 14),Z3947,(R Z7810 u40 40),(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),(R (R Z4901 u60 60) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z6014,Z2145,Z2145⟩,⟨Z2978,Z7218,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z541 76),Z4308,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1474 29),Z5363,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7351 u92 92),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z944,(R Z4542 u60 60),Z944,Z944⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5518 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6819 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z7544 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R (R Z7697 u40 40) u92 92),(R u65 Z65 65)⟩,⟨Z1143,(R Z4814 u72 72),Z1143,Z1143⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨Z2754,Z7101,Z2754,Z2754⟩⟩,⟨⟨Z317,(R Z4022 u72 72),Z317,Z317⟩,⟨Z1342,(R Z5232 u60 60),Z1342,Z1342⟩,⟨(R Z2185 u108 108),Z6102,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R Z7242 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4362,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R (R Z6506 u92 92) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R (R Z7370 u40 40) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z989,Z4602,Z989,Z989⟩,⟨Z1752,Z5554,Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3542,(R (R Z7580 u40 40) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,Z7739,(R u1 Z103 1)⟩,⟨Z1180,(R Z4836 u72 72),Z1180,Z1180⟩,⟨Z1972,(R Z5771 u60 60),Z1972,Z1972⟩,⟨(R u56 Z2794 56),Z7128,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4200,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R Z5265 u60 60),Z1370,Z1370⟩,⟨Z2231,(R Z6186 u24 24),Z2231,Z2231⟩,⟨Z3035,(R Z7308 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4444,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1552 u78 78),Z5443,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2421 109),Z6582,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩,⟨⟨Z1025,Z4675,Z1025,Z1025⟩,⟨(R u39 Z1784 39),Z5593,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2586 49),Z6922,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,Z7601,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3857,(R Z7773 u40 40),(R (R Z190 u67 67) u72 72)⟩,⟨Z1200,(R Z4861 u72 72),Z1200,Z1200⟩,⟨(R (R Z2078 u72 72) u103 103),Z5855,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2916,(R Z7156 u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z488 76),Z4254,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1409 u92 92),Z5318,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6358 u92 92),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3158,Z7330,Z3158,Z3158⟩⟩,⟨⟨Z907,Z4496,Z907,Z907⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5468,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2493 49),Z6793,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3430,(R (R Z7515 u92 92) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4768 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨Z2628,(R (R Z7009 u40 40) u108 108),Z2628,Z2628⟩,⟨Z3642,(R (R Z7640 u24 24) u92 92),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39161 ok39161)
