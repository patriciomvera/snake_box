import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 7969822186296669536392) (lf 900827140743299136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581247) (lf 8264961099116549947444) (lf 1581247) (lf 1581247)) (node (lf 119311441666201) (lf 16510222454) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 6420178589958019465240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 882806692436803640) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 1153040262869221412) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 96216999387275) (lf 3391869) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 112160655638556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323595) (lf 7674674271766769500168) (lf 130306155323595) (lf 130306155323595)) (node (lf 860261) (lf 1153049060304551992) (lf 860261) (lf 860261))) (node (node (lf 10537312389) (lf 86865915215902) (lf 10537312389) (lf 10537312389)) (node (lf 31339772715033) (lf 918829986595848232) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443400389) (lf 7674737325460087685134) (lf 16443400389) (lf 16443400389)) (lf 16443662517))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 83572547584016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744817) (lf 10402988040) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810587) (lf 134153572876356) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3408207) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181033515) (lf 95667712540696) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852041) (lf 6051171642093026263048) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 1153035864956862502) (lf 1892515) (lf 1892515))) (node (node (lf 44531361882121) (lf 900799095143424016) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859493557) (lf 7896107269240841109532) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854107422429315212) (lf 7969930263337716285448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 7969930297422576746566) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879251) (lf 1335336) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 100067235512366) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269451923604) (lf 91269531746326) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986913337))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 819734300642836496) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1044920335231418382) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 17181573200) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 7379508360984463310872) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 114358336749576) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1044943977013116998) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845489248256140) (lf 13087473688) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93694038668630720082395158) (lf 117658348077086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 107761535320076) (lf 6510223433) (lf 6510223433)) (node (lf 15906668748) (lf 9003056061838852423768) (lf 15906668748) (lf 15906668748))) (node (node (lf 7896026205551489900690) (lf 12885450816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11584834534455200006170) (lf 123157516910646) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 122610110881991) (lf 7969930271034297679894) (lf 122610110881991) (lf 122610110881991)) (lf 208914457788476))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 7527082309176361648144) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 14496784472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 17181818990) (lf 14967038111) (lf 14967038111))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995960976) (lf 6420178592157042720796) (lf 105564995960976) (lf 105564995960976)) (node (lf 630859) (lf 6789149491433807593480) (lf 630859) (lf 630859)) (node (lf 7449927719) (lf 1153030368606601272) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465157) (lf 85766403588124) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 7527136360068471586846) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085524113) (lf 114358739402766) (lf 123709085524113) (lf 123709085524113)) (lf 202317522337872)) (node (node (lf 10330573028832560988180) (lf 15033172035) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 1777753) (lf 101166210285606) (lf 1777753) (lf 1777753)) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 963880277192015939) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 7896107282434980642868) (lf 12819226783) (lf 12819226783)) (node (lf 123709622395033) (lf 114361557975096) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 1071957876786708536) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564942032) (lf 1153051257985663012) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96217938911371) (lf 3506557) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871693) (lf 7305793433487435923464) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 7969885260326791331908) (lf 7047028777) (lf 7047028777))) (node (node (lf 1237015) (lf 810737553727979550) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 900818886352863272) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443482329) (lf 1153049057485979662) (lf 16443482329) (lf 16443482329)) (lf 7986896983))) (node (node (node (lf 2483101701) (lf 3391773) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 5829873768000938803216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695665) (lf 828747552714588168) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728715) (lf 118760544075846) (lf 1728715) (lf 1728715))) (node (node (lf 900803497552822404) (lf 3342675) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15771984011) (lf 109961363914776) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485861384) (lf 82472499068936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 1153049059096592422) (lf 1990851) (lf 1990851))) (node (node (lf 79724190736521) (lf 963849490866397200) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 783713199668396062) (lf 134702859460773) (lf 134702859460773)) (node (lf 7449747471) (lf 8560262102494514708488) (lf 7449747471) (lf 7449747471)) (node (lf 893035) (lf 8707836089169320017990) (lf 893035) (lf 893035))) (node (node (lf 100615582834823) (lf 109955995164712) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717040857240) (lf 117659421818926) (lf 101717040857240) (lf 101717040857240)) (node (lf 48934106488855) (lf 114359276273686) (lf 48934106488855) (lf 48934106488855)) (lf 7852597337))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 1008885487810969616) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 10403102742) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 134154915053656) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 7379517368183718068248) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 130851011411976) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 1044953872617767000) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570207763) (lf 819744752580083736) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 7379481342685233922078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223377) (lf 135249326424076) (lf 6510223377) (lf 6510223377)) (node (lf 7449927727) (lf 1153051262549065832) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 13422362691) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 123158187999296) (lf 1548443) (lf 1548443)) (node (lf 135804116164807) (lf 91270471270436) (lf 135804116164807) (lf 135804116164807)) (lf 17248936159))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 30239724199943) (lf 7527172381168909221904) (lf 30239724199943) (lf 30239724199943)) (node (lf 6912925767) (lf 15973179502) (lf 6912925767) (lf 6912925767)) (node (lf 12986944728738600517712) (lf 6789149506826970382372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3506547) (lf 1171471) (lf 1171471)) (node (lf 105564995960976) (lf 7379409283991684235292) (lf 105564995960976) (lf 105564995960976)) (node (lf 15772246155) (lf 8707610875103090622472) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 8781587028970692018232) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 13087506460) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 7896125284738862252062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159329734800) (lf 130851414065166) (lf 123159329734800) (lf 123159329734800)) (lf 7852679251)) (node (node (lf 101715094462613) (lf 864786790463569966) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 127554489745446) (lf 5973401673) (lf 5973401673)) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 1269899) (lf 963882483530252364) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 7527136373262611120182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761931) (lf 134152767569976) (lf 761931) (lf 761931))) (node (node (lf 79791760605869320014209030) (lf 3457353) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 10200875032) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 1044949473161969744) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1044931881714122790) (lf 1892581) (lf 1892581))) (node (node (lf 783705509597364358) (lf 684626312694005776) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323533) (lf 8707745983091911983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 7969930296323065118788) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830836371475) (lf 864777994370547742) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825639449) (lf 918834384642424872) (lf 3825639449) (lf 3825639449)) (node (lf 16443449493) (lf 101165002326036) (lf 16443449493) (lf 16443449493)) (lf 16577880247))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 122606218043535) (lf 7526974222785304559632) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151792) (lf 1071941932593037320) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1810525) (lf 135253218738246) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3473751) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 7969669054559328321544) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1044936280431722552) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 878287699444989976) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 963857187447570462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322848423588385046542) (lf 9076842994153359736840) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7315693645) (lf 8560262142076933308496) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 123158389325864) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 109963242962996) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151174) (lf 130851950936086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693418338862825560))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 105562780467216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 11141341222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338079) (lf 130857453863016) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 7896071238244798824472) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 792723703497785352) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1099005864239333480) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 918817891968114712) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 7084360459103108497438) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395921) (lf 81373390077966) (lf 53331750395921) (lf 53331750395921)) (lf 131407344877742)) (node (node (lf 31337759301641) (lf 13690830915) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 117661435084876) (lf 1466539) (lf 1466539)) (node (lf 122609976533143) (lf 114360215797796) (lf 122609976533143) (lf 122609976533143)) (lf 140753999085758))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 6641530511643681980440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 747687708499165220) (lf 127008023044231) (lf 127008023044231)) (node (lf 1585320401457315920) (lf 1153012775078117412) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2080514063) (lf 3408249) (lf 2080514063) (lf 2080514063)) (node (lf 3691405331) (lf 10469310492) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162629) (lf 882802293115224072) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 8707836081472738623544) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147925139) (lf 878307490923020316) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 12214255656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12470512451469747699730) (lf 8560027918612425900046) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16577880243)) (node (node (lf 119309428007063) (lf 864790095440904244) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 7896071250339426730030) (lf 4362592303) (lf 4362592303)) (node (lf 6510288921) (lf 13154779204) (lf 6510288921) (lf 6510288921)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 846763051944411276) (lf 1008923977362178134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028280) (lf 7896107289032050409536) (lf 175926223028280) (lf 175926223028280)) (node (lf 12765570287955020955674) (lf 114362363281476) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940896786378440712) (lf 864774695634141208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745221) (lf 140753058881640) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 8707691956389057855526) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 7896026204447548293148) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132676) (lf 7969885227341442498568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 8707836088069808390212) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517438318590189256710) (lf 918841536971112478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825541145) (lf 1008911876090232872) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854691524) (lf 127553281785876) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 135805189939383))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459918) (lf 7379409277394614468624) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 1044920335097200652) (lf 565315) (lf 565315)) (node (lf 761933) (lf 129756331606096) (lf 761933) (lf 761933))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 7895990173451506008088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906183) (lf 11812274184) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 972885283463430212) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 878288798956634136) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424645268) (lf 100066161770526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12322920488879004368910) (lf 90169349013516) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906717924) (lf 9003074071839315427408) (lf 15906717924) (lf 15906717924))) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 103367511432038939215052822) (lf 8560027923010472411158) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1693417238545760312))) (node (node (node (lf 1543626759) (lf 3522863) (lf 1543626759) (lf 1543626759)) (node (lf 125356406513826) (lf 123154966773776) (lf 125356406513826) (lf 125356406513826)) (node (lf 13490495621) (lf 13154607172) (lf 13490495621) (lf 13490495621)) (node (lf 15101321431) (lf 134156257230956) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 8265060162915189489688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 8707601867903835865096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 140753998577782) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496403) (lf 1008889885857701912) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 7084369466302363254814) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223377) (lf 11812323342) (lf 6510223377) (lf 6510223377)) (lf 7315726417)) (node (node (lf 48929945329673) (lf 14362001475) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 7084360467899201519662) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061571222) (lf 130852890460196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248821441))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 7895909108658213191704) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 828753601303609382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 8560118002699601379364) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 25840603750407) (lf 3539321) (lf 25840603750407) (lf 25840603750407)) (node (lf 12148170899) (lf 98966515908636) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 1044931879700856840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 8707908139066776682552) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 963856087936163868) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 14362001448) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134419) (lf 972874286065451022) (lf 14430134419) (lf 14430134419)) (lf 7852679221)) (node (node (lf 119309428007049) (lf 963869287243235380) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 8265105211006091182126) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 15570698344) (lf 14564384969) (lf 14564384969)) (lf 3178761))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 918839882200670272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 7527136372163099492404) (lf 12819292335) (lf 12819292335)) (node (lf 15101272265) (lf 2097328) (lf 15101272265) (lf 15101272265))) (node (node (lf 40133852274697) (lf 3342661) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 6641539518842936737816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 936849887965347896) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 8707908128071660404772) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 114912724082829) (lf 8560117987306438590472) (lf 114912724082829) (lf 114912724082829)) (node (lf 860233) (lf 8781713129760258621496) (lf 860233) (lf 860233))) (node (node (lf 12147990677) (lf 10940039198) (lf 12147990677) (lf 12147990677)) (node (lf 3825655849) (lf 1008901980485435432) (lf 3825655849) (lf 3825655849)) (node (lf 14161584277) (lf 7969885230639977381902) (lf 14161584277) (lf 14161584277)) (lf 16443547829))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 738675560167014408) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827027) (lf 135253084520516) (lf 1827027) (lf 1827027))) (node (node (lf 684626317392527492) (lf 3440975) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783047434250) (lf 98966247473176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874249) (lf 6124958618387998687240) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 8560262118987189125158) (lf 1990891) (lf 1990891))) (node (node (lf 1225023080250851340) (lf 900827137522073616) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973625493) (lf 7896125283639350624284) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 8560226073697495678984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 8560226107782356140102) (lf 15772246187) (lf 15772246187))) (node (node (lf 87421443301511) (lf 1597480) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992472) (lf 105564793733166) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1098999269854576788) (lf 11812388886) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986815065))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 864770297587630096) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9932333076) (lf 1630403) (lf 1630403)) (node (lf 15101304989) (lf 127557845188696) (lf 15101304989) (lf 15101304989))) (node (node (lf 15944059559947) (lf 3318163) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318524477583) (lf 7527082313574408159256) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 118756383326216) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 140750777352262) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248256136) (lf 810737553325326360) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 663625) (lf 114358605185036) (lf 663625) (lf 663625)) (node (lf 1957999) (lf 9076843038133824847960) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 109964048269376) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 8707800033984021921814) (lf 135804250415303) (lf 135804250415303)) (lf 1711431637323710524))) (node (node (node (lf 9597689991) (lf 3522871) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 8264952072126085890064) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 15570526312) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 135256305746036) (lf 1826975) (lf 1826975))) (node (node (lf 918820095555379338) (lf 3457393) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12886352046) (lf 6641539521041959993372) (lf 12886352046) (lf 12886352046)) (node (lf 876619) (lf 7674593206973476683784) (lf 876619) (lf 876619)) (node (lf 7986798663) (lf 7969930289725995352120) (lf 7986798663) (lf 7986798663))) (node (node (lf 10182728842672787832836) (lf 107212853018652) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418967) (lf 7896071241543333707806) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159329734856) (lf 118756785979406) (lf 123159329734856) (lf 123159329734856)) (lf 202317388120144)) (node (node (lf 10330573028832560988168) (lf 15033983072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 7084369475098456277038) (lf 499741) (lf 499741)) (node (lf 53332287348809) (lf 108862791794726) (lf 53332287348809) (lf 53332287348809)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 1335429) (lf 1335429)) (node (lf 1286299) (lf 963880284506996808) (lf 1286299) (lf 1286299)) (node (lf 1564847) (lf 7896125296833490157620) (lf 1564847) (lf 1564847)) (node (lf 1008925627905540248) (lf 118759604551736) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 7526983234382605828120) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 972885282054144068) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564909264) (lf 1153052357497307172) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 7084333436405832597532) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510062301381) (lf 7674728314962298044424) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108541542600) (lf 8560181070686570725444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30238650343447) (lf 810734798842003486) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 1008905279020367912) (lf 4362543157) (lf 4362543157)) (node (lf 14832836757) (lf 1153051256509267982) (lf 14832836757) (lf 14832836757)) (lf 7986667575))) (node (node (node (lf 4630585349) (lf 3440925) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 702640709391581200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305118384) (lf 936833943771676680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1728667) (lf 127556637229126) (lf 1728667) (lf 1728667))) (node (node (lf 900803498022609030) (lf 3359063) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1053937981793255562) (lf 112160387203096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912455614661) (lf 6051207670890045292552) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 1153051258119880742) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015053) (lf 963877532305375248) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460757) (lf 810734797835272222) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449698375) (lf 8707836055084459556872) (lf 7449698375) (lf 7449698375)) (node (lf 7315742797) (lf 9076770970644182138950) (lf 7315742797) (lf 7315742797))) (node (node (lf 118207768879239) (lf 109964249595944) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897432) (lf 123156980039726) (lf 105565532897432) (lf 105565532897432)) (node (lf 65426915254295) (lf 118757322850326) (lf 65426915254295) (lf 65426915254295)) (lf 7852597305))) (node (node (node (lf 13221798021) (lf 3326247) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 11953940561512800755778) (lf 738675561106538518) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1826911) (lf 135254426697816) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932933) (lf 3473761) (lf 42333143932933) (lf 42333143932933)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 135249057988616) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 1062968271127281752) (lf 15906676933) (lf 15906676933))) (node (node (lf 5570224147) (lf 819738699561877528) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 7895990176750040891422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 663569) (lf 17181016076) (lf 663569) (lf 663569)) (node (lf 909359) (lf 9076897090125446414440) (lf 909359) (lf 909359))) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 112163608428616) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 11812503588) (lf 118211661586583) (lf 118211661586583)) (lf 17248936127))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 56628540203047) (lf 5829873772398985314328) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839052807) (lf 16375832692) (lf 5839052807) (lf 5839052807)) (node (lf 12986944728738600517712) (lf 7969741127546529169444) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204107) (lf 3252619) (lf 17043571204107) (lf 17043571204107)) (node (lf 12886352016) (lf 7526983236581629083676) (lf 12886352016) (lf 12886352016)) (node (lf 1053954476615417994) (lf 9076545756577952743432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 9076734934150581715000) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876947) (lf 810733699330375708) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 8265105202209998159902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159329702032) (lf 135249460641806) (lf 123159329702032) (lf 123159329702032)) (lf 13651122103080490516530)) (node (node (lf 119307280507029) (lf 963865988708352046) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565801316508) (lf 8264961095818015064110) (lf 105565801316508) (lf 105565801316508)) (node (lf 5973401625) (lf 135251071254566) (lf 5973401625) (lf 5973401625)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 8265006136212335362102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778323) (lf 135252279214136) (lf 778323) (lf 778323))) (node (node (lf 79791760605869320014209028) (lf 3539273) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 783709901133512728) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 1044953871208480856) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 1062946280223637542) (lf 1925349) (lf 1925349))) (node (node (lf 783713206245908618) (lf 702640711203520528) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 7527082315773431414812) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629957) (lf 9076680864566774104072) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638249672) (lf 8560226106682844512324) (lf 15638249672) (lf 15638249672))) (node (node (lf 30238650327047) (lf 900827138461597726) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953443865) (lf 1008906378532012072) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443482309) (lf 107762072190996) (lf 16443482309) (lf 16443482309)) (lf 16577781975))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 855771350710796430) (lf 711647908646338576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231119024) (lf 1098963530357309448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321741) (lf 17181491270) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033271307) (lf 3539287) (lf 5033271307) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 7084333434206809341976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013063) (lf 8559964864919107715080) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 1062950678941237304) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 711652306357305368) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424759956) (lf 1008893184392364062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12322920481182422974478) (lf 1153049057083326472) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 893005) (lf 9076770976141740277840) (lf 893005) (lf 893005))) (node (node (lf 118209782145171) (lf 11677319203) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 112162266251316) (lf 499755) (lf 499755)) (node (lf 103366625961301253300994070) (lf 135249997512726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693418338862825528))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 109960827043856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 1441947) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 778327) (lf 134155988795496) (lf 778327) (lf 778327))) (node (node (lf 112710479093899) (lf 3162467) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 8265006119719660945432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769540) (lf 6789140484234552836104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 140753059053672) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 918841536568459288) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 7527082316872943042590) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436448785) (lf 82472901722126) (lf 5436448785) (lf 5436448785)) (lf 7449976937)) (node (node (lf 48929945346057) (lf 13691805772) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 123158993305676) (lf 1400987) (lf 1400987)) (node (lf 135804116066455) (lf 118758262374436) (lf 135804116066455) (lf 135804116066455)) (lf 140753998954686))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 6715317487938654404632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 828752501791981604) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401323098192) (lf 828759099465728036) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 7717969971) (lf 819740897712603164) (lf 7717969971) (lf 7717969971)) (node (lf 44535388872717) (lf 891809492369981448) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 9002983986652628320312) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 900827138327379996) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 12885426216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761491) (lf 8560036925811680657422) (lf 1761491) (lf 1761491)) (lf 1108019665060905138)) (node (node (lf 101715094446217) (lf 864790088998453300) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 5973286937) (lf 13288996934) (lf 5973286937) (lf 5973286937)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3211543) (lf 1597579) (lf 1597579)) (node (lf 990878240020267148) (lf 5756068777307456864272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223011896) (lf 7896125303430559924288) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827037) (lf 118760409858116) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3490125) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940896786378424328) (lf 900803493189976088) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166948361) (lf 76974940848136) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 9002839861568947552294) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 7527136358968959959068) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117504253868195217548) (lf 8560181037701221892104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 1153040265016705092) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 963857187447791646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 1008916274136809512) (lf 106115288719541) (lf 106115288719541)) (node (lf 990910679371776148) (lf 129752305074196) (lf 990910679371776148) (lf 990910679371776148)) (lf 1112522164304265398))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 7526983229984559317008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 10403037198) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 130855843250256) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 8264925054926368129048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502125705) (lf 101164197019656) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 1044942877501489220) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 10200834072) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 91268860657676) (lf 1712209) (lf 1712209)) (node (lf 130307833233612) (lf 1153051260938453072) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118209782145159) (lf 12215148598) (lf 118209782145159) (lf 118209782145159)) (node (lf 516123) (lf 109963377180726) (lf 516123) (lf 516123)) (node (lf 103367511432038389123694614) (lf 8560036930209727168534) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 208914994790492))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 125355399856260) (lf 7379481334988652527632) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369609413) (lf 13288824902) (lf 15369609413) (lf 15369609413)) (node (lf 1843423) (lf 135255768875116) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093893) (lf 3342691) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 8265105198911463276568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 9076536749378697986056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 7674728341350577111096) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004465171) (lf 1008913529116033048) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 7527091324072197799966) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 101164599672846) (lf 123709085556937) (lf 123709085556937)) (lf 1657385143260479568)) (node (node (lf 48932092846101) (lf 14362894422) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 7379508373079091216430) (lf 4362575901) (lf 4362575901)) (node (lf 9076770979996205891734) (lf 135250937036836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248813248))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 13745036271623) (lf 13745036271623)) (node (lf 819750800901554310) (lf 8264843990133075312664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 1044926383417786406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 8707691955289546227748) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2080497671) (lf 3187075) (lf 2080497671) (lf 2080497671)) (node (lf 16308936883) (lf 100066027552796) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 1062946278210371592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 8781695115361749106744) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876933) (lf 963877533110681628) (lf 10268876933) (lf 10268876933)) (node (lf 3825655861) (lf 15033172008) (lf 3825655861) (lf 3825655861)) (node (lf 14564352197) (lf 1044931880103510030) (lf 14564352197) (lf 14564352197)) (lf 958565)) (node (node (lf 828746454143238280) (lf 1008913530995081268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 14564384921) (lf 15839133804) (lf 14564384921) (lf 14564384921)) (lf 3211529))))) (node (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 963875879145463872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 15101272217) (lf 107764488110136) (lf 15101272217) (lf 15101272217))) (node (node (lf 40134926016521) (lf 3162439) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 6715326495137909162008) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 972878684984377400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 9076843009546522525732) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96216999387271) (lf 3441021) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412501) (lf 123155772080156) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886871749) (lf 8707691939896383438856) (lf 130305886871749) (lf 130305886871749)) (node (lf 860201) (lf 9076897063737167347768) (lf 860201) (lf 860201))) (node (node (lf 12147925125) (lf 10603749406) (lf 12147925125) (lf 12147925125)) (node (lf 3825655833) (lf 819754091852234792) (lf 3825655833) (lf 3825655833)) (node (lf 16443400341) (lf 1153035863346249742) (lf 16443400341) (lf 16443400341)) (lf 134706416615604))) (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (node (lf 10551816850382935736334) (lf 6715299469142098378768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197728441) (lf 747682759421771784) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827019) (lf 17181474884) (lf 1827019) (lf 1827019))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 100065759117336) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 8559928836122088685576) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 8707908129171172032550) (lf 1925315) (lf 1925315))) (node (node (lf 1225023080250851336) (lf 918813493921603600) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449747527) (lf 8707800026287440527368) (lf 7449747527) (lf 7449747527)) (node (lf 1071986469458493610) (lf 8707800060372300988486) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985504407) (lf 107214061027368) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532897460) (lf 109962840309806) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761367) (lf 101165136543766) (lf 1761367) (lf 1761367)) (lf 7986815033))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 900799095143464976) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 828747553519894548) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 129756868477016) (lf 1810637) (lf 1810637))) (node (node (lf 42333143932939) (lf 3375457) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221927) (lf 7896017195049270280216) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906181) (lf 127552476479496) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 1062963873080770640) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248239752) (lf 810731500307120152) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93696104730989123407855638) (lf 6715398556030482104350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 127552744914956) (lf 5436416017) (lf 5436416017)) (node (lf 909419) (lf 1153049062452035672) (lf 909419) (lf 909419))) (node (node (lf 7896026205551489900678) (lf 13422362659) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 112163071557696) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 8707836062781040951318) (lf 119311441649815) (lf 119311441649815)) (lf 17249001711))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 25841275035655) (lf 7527136352371890192400) (lf 25841275035655) (lf 25841275035655)) (node (lf 5839069255) (lf 15838576667) (lf 5839069255) (lf 5839069255)) (node (lf 1843297) (lf 17181884534) (lf 1843297) (lf 1843297))) (node (node (lf 918820095354028164) (lf 3482023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879694480) (lf 6715326497336932417564) (lf 11879694480) (lf 11879694480)) (node (lf 15772262603) (lf 7969741112153366380552) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 8560226100085774745656) (lf 7986798631) (lf 7986798631))) (node (node (lf 10182836929063844724740) (lf 10940022812) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642742935) (lf 7527172388865490616350) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229187940496) (lf 127552879132686) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1990771)) (node (node (lf 10330573028832560971784) (lf 819750800632234030) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 7379517380278345973806) (lf 12953559221) (lf 12953559221)) (node (lf 6510288983) (lf 114360350015526) (lf 6510288983) (lf 6510288983)) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 1597573) (lf 1597573)) (node (lf 1302683) (lf 1008916280780783688) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 8265105214304626065460) (lf 1564831) (lf 1564831)) (node (lf 778333) (lf 127555697705016) (lf 778333) (lf 778333))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 7895918115857467949080) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 1044942876092203076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214430691536) (lf 828759099599945766) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 7379481341585722294300) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 7969876220142187741192) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 8707755023276515573828) (lf 15638249700) (lf 15638249700))) (node (node (lf 47830836387863) (lf 819744752982736926) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638497305) (lf 864791188308672552) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443449541) (lf 82473304375316) (lf 16443449541) (lf 16443449541)) (lf 13798700558169410289718))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 85771570872336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9445602264933595545776) (lf 972862740790706184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1663131) (lf 129755660517446) (lf 1663131) (lf 1663131))) (node (node (lf 900803498022609028) (lf 3408215) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 6124994647185017716744) (lf 119310502125765) (lf 119310502125765)) (node (lf 8929278100447367282850) (lf 1153052357631524902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059469) (lf 1008913528579162128) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 864777994169024542) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449665551) (lf 1153040260990173192) (lf 7449665551) (lf 7449665551)) (node (lf 7315742797) (lf 1153040265150922822) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782161559) (lf 112155286634531) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532881048) (lf 100067638165556) (lf 105565532881048) (lf 105565532881048)) (node (lf 47834326425623) (lf 127553416003606) (lf 47834326425623) (lf 47834326425623)) (lf 7852466233))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 98965710602256) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 1044920335768289302) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510338135) (lf 17181638744) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 7379562404179991855128) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013001) (lf 17180983304) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1071975470382039128) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8264925058224903012382) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436448841) (lf 8707601870102859120652) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 1153052362329145452) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301653) (lf 13690830883) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 117661166649416) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 101166076067876) (lf 135804116164759) (lf 135804116164759)) (lf 16577847519))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 56628003266567) (lf 85772107743256) (lf 56628003266567) (lf 56628003266567)) (node (lf 98531217821732469624815622) (lf 16510050422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 8560036937906308562980) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 17043571204103) (lf 3277175) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466419) (lf 7895918118056491204636) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 1153012773199069192) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1153035866164822072) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 819740898585133084) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 11677319208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 17181032462) (lf 1728595) (lf 1728595)) (lf 16577896691)) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 17181229094) (lf 6510288969) (lf 6510288969)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606868) (lf 1008918473160097859) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 7896125297933001785398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778315) (lf 17181376568) (lf 778315) (lf 778315))) (node (node (lf 84122371432583) (lf 3375437) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 810731499300388888) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 1071984265065775208) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 7231952430489609371686) (lf 1990885) (lf 1990885))) (node (node (lf 783713206245908614) (lf 711647910458277904) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740181) (lf 7896017197248293535772) (lf 101716973740181) (lf 101716973740181)) (node (lf 121509793800333) (lf 1153029265873731592) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638233288) (lf 8707800059272789360708) (lf 15638233288) (lf 15638233288))) (node (node (lf 47830836371463) (lf 918821190502735902) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543145) (lf 900825483422728232) (lf 4362543145) (lf 4362543145)) (node (lf 14832672917) (lf 114359142055956) (lf 14832672917) (lf 14832672917)) (lf 16577781943))) (node (node (node (lf 4630683653) (lf 3440927) (lf 4630683653) (lf 4630683653)) (node (lf 999886538786652302) (lf 86871082516496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620096901296) (lf 10403020812) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 794717) (lf 118761215164496) (lf 794717) (lf 794717))) (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 7379481339386699038744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035271) (lf 90169080578056) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 140749837828152) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316510998665) (lf 734173610880778264) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002839869819446395028) (lf 95668115193886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12322920488879407054862) (lf 1153051256106614792) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315693645) (lf 8707908152260916215888) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615985488007) (lf 12080021539) (lf 100615985488007) (lf 100615985488007)) (node (lf 499739) (lf 117659824472116) (lf 499739) (lf 499739)) (node (lf 103367511432038939215151126) (lf 17181098006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338862694456))) (node (node (node (lf 2617319431) (lf 3408175) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 112159850332176) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758963909) (lf 12349300792) (lf 13758963909) (lf 13758963909)) (node (lf 6376054815) (lf 135255500439656) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 3195235) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715651750) (lf 7896107267041817853976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7969930299079227113608) (lf 7969732104954111623176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 140753327489132) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 963853888912908312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 7896017198347805163550) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223433) (lf 90169483231246) (lf 6510223433) (lf 6510223433)) (lf 7449976913)) (node (node (lf 48932092846103) (lf 14362001443) (lf 48932092846103) (lf 48932092846103)) (node (lf 855787295240175770) (lf 123159664394326) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061571270) (lf 127554355527716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753462083774))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 1044925283906158628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123710025179345) (lf 1044931881579905060) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2080497675) (lf 3449251) (lf 2080497675) (lf 2080497675)) (node (lf 7717937171) (lf 918820090991149084) (lf 7717937171) (lf 7717937171)) (node (lf 59928820162573) (lf 936845488643768328) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 9076770962947600744504) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 918820090991370268) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 13422362664) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 882802293517877262) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 119307280490633) (lf 918833285130780707) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 12691792317210438467608) (lf 13960085584) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 990895282651873428) (lf 5829855753602429288464) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691389105) (lf 8265105225299742343240) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810643) (lf 127556503011396) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499205) (lf 3539277) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 963853888912687128) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7969624018563054534664) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1153022670817132582) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 13087408144) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 7896071240443822080028) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707800064226900869260) (lf 8707754990291166740488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 8707908145663846449220) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301523) (lf 963877533244899358) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 963882476215304232) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269854691476) (lf 135249863294996) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 7986913385))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 9664004112) (lf 303139) (lf 303139)) (node (lf 614467) (lf 738675560569667598) (lf 614467) (lf 614467)) (node (lf 761885) (lf 134154378182736) (lf 761885) (lf 761885))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 6715425574329711493144) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 107761266884616) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 140750643134532) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 10939990040) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339772698647) (lf 109961766567966) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 11812306956) (lf 6510223437) (lf 6510223437)) (node (lf 15906717900) (lf 1153055658985029712) (lf 15906717900) (lf 15906717900))) (node (node (lf 6715326495144419672198) (lf 12885426211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 119311441748167) (lf 972874286602321942) (lf 119311441748167) (lf 119311441748167)) (lf 208914994790460))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682161262724) (lf 8264925050528321617936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931077) (lf 13959913552) (lf 13758931077) (lf 13758931077)) (node (lf 15101321375) (lf 17181802604) (lf 15101321375) (lf 15101321375))) (node (node (lf 702640716170477700) (lf 3285391) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 711654505716105244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443753096) (lf 1153011673687425032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 8560172056890246201400) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496389) (lf 711654507528044572) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669463) (lf 8264961087021922041886) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912724066449) (lf 107761669537806) (lf 114912724066449) (lf 114912724066449)) (lf 202317522370664)) (node (node (lf 48932092846089) (lf 15033172003) (lf 48932092846089) (lf 48932092846089)) (node (lf 532541) (lf 7527082325669036064814) (lf 532541) (lf 532541)) (node (lf 9076798002144061472918) (lf 17181212708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371))) (node (node (node (lf 22541129293831) (lf 3227973) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035927981531652258) (lf 711652306692849688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 118759068229720) (lf 1646665) (lf 1646665)) (node (lf 141302345474265) (lf 8707745998485074772004) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 3154370575) (lf 3219847) (lf 3154370575) (lf 3154370575)) (node (lf 12282388627) (lf 105563585773596) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 140749300629512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 9003056044246666379320) (lf 1908841) (lf 1908841))) (node (node (lf 12147957909) (lf 1008892084880957468) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558553) (lf 819750793317302312) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443449555) (lf 1062946278613024782) (lf 16443449555) (lf 16443449555)) (lf 958517)) (node (node (lf 972861642219094152) (lf 864791194952532022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 7527091336166825705524) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509769) (lf 15973351534) (lf 123709622509769) (lf 123709622509769)) (lf 3293449))))) (node (node (node (node (node (lf 1138821) (lf 3408145) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 918844288233209928) (lf 237595) (lf 237595)) (node (lf 1564855) (lf 7527172400960118521908) (lf 1564855) (lf 1564855)) (node (lf 14564270233) (lf 108863999754296) (lf 14564270233) (lf 14564270233))) (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 1044936279022436408) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942040) (lf 1153049058962374692) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 6641611578635998052380) (lf 31339638464533) (lf 31339638464533)) (node (lf 112713566560397) (lf 1153022668803866632) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 7674737355146901635140) (lf 7047028777) (lf 7047028777))) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 864790088797028392) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832836805) (lf 1153040261392826382) (lf 14832836805) (lf 14832836805)) (lf 2023543))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 8264825971336519286800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197728433) (lf 96767426232328) (lf 141300197728433) (lf 141300197728433)) (node (lf 1826971) (lf 114362497499206) (lf 1826971) (lf 1826971))) (node (node (lf 900799099506311300) (lf 3539279) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 81372987424776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 9076843010646034153510) (lf 1925283) (lf 1925283))) (node (node (lf 1225023080250834952) (lf 918841536031588368) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025301) (lf 10603528222) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436399631) (lf 1153035862943596552) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 8560262136579375169606) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 109962102112296) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992472) (lf 112161863598126) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426915254343) (lf 108861718052886) (lf 65426915254343) (lf 65426915254343)) (lf 7986683961))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 918813493921382416) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1044920335634071572) (lf 1728707) (lf 1728707)) (node (lf 1810589) (lf 130856380121176) (lf 1810589) (lf 1810589))) (node (node (lf 15944059559941) (lf 3408225) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015240155279) (lf 7084369463003828371480) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502109321) (lf 129751499767816) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 140751448440912) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 819738698689306648) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 7084333437505344225310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794705) (lf 129751768203276) (lf 794705) (lf 794705)) (node (lf 7449960495) (lf 9076897081329353392216) (lf 7449960495) (lf 7449960495))) (node (node (lf 7896026205551422750854) (lf 13423108168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 117660629778496) (lf 1548459) (lf 1548459)) (node (lf 135804250415255) (lf 1153040261929697302) (lf 135804250415255) (lf 135804250415255)) (lf 17249001695))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 56628003282983) (lf 8265006115321614434320) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528711) (lf 15838961772) (lf 4899528711) (lf 4899528711)) (node (lf 53332555800657) (lf 792724804888477732) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 918820095555379332) (lf 3539313) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105564995960976) (lf 7084261378811794538524) (lf 105564995960976) (lf 105564995960976)) (node (lf 13758980235) (lf 8560036922513145774088) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 8707800052675719594040) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657363) (lf 10469531676) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 7896107270340352737310) (lf 135801968320663) (lf 135801968320663)) (node (lf 114912656949392) (lf 129751902421006) (lf 114912656949392) (lf 114912656949392)) (lf 7986913395)) (node (node (lf 84122774184073) (lf 864786790262095907) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 7527091332868290822190) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348761) (lf 118758396592166) (lf 53332287348761) (lf 53332287348761)) (lf 3293443)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 1269907) (lf 963882476215304259) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 761939) (lf 129754720993336) (lf 761939) (lf 761939))) (node (node (lf 79791760605869319544422404) (lf 3375433) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1044943975603830854) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 936845490657034278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 711647915559436422) (lf 107212852977692) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 7527055294175667142684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 8560172030501967134728) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 1153030369411907652) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447000599) (lf 819741998096760862) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639465) (lf 900819985864507432) (lf 3825639465) (lf 3825639465)) (node (lf 14564237461) (lf 11812372500) (lf 14564237461) (lf 14564237461)) (lf 16577880279))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 105014031999119) (lf 7084252365015470014480) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 1044920334828765192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 999920077649821850) (lf 134153707094086) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 123155503644696) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 7231799291609604079624) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 936849889374634040) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015049) (lf 702645109250031640) (lf 97316511015049) (lf 97316511015049)) (node (lf 6936804533563976614036) (lf 918821190502776862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322920488879407054918) (lf 8707908112678497615880) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 893029) (lf 8707908146763358076998) (lf 893029) (lf 893029))) (node (node (lf 100615985488019) (lf 112163272884264) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 105565196386356) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 129752439291926) (lf 65426780905495) (lf 65426780905495)) (lf 7047159865))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 100065222246416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 11007123492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 129757942218856) (lf 794719) (lf 794719))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 7527136356769936703512) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035209) (lf 6125057697579801018376) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 140751985311832) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 6715425577628246376478) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 140749300662284) (lf 6510223437) (lf 6510223437)) (lf 16040911023)) (node (node (lf 48929945346069) (lf 13691543628) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 135804653068487) (lf 108862657576996) (lf 135804653068487) (lf 135804653068487)) (lf 140753999085790))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 6420169582758764707864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 2097307) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401457348688) (lf 8707610890496253411364) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 8264852999531353325596) (lf 3691421747) (lf 3691421747)) (node (lf 59928551710733) (lf 828759097586679816) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 8560262128882793775160) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537312403) (lf 864776894858919964) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 12080021544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7718232147) (lf 6125057700878335901710) (lf 7718232147) (lf 7718232147)) (lf 16577880275)) (node (node (lf 119307280507017) (lf 819754092724666420) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 7527136368864564609070) (lf 4362592311) (lf 4362592311)) (node (lf 53332287234073) (lf 12349472824) (lf 53332287234073) (lf 53332287234073)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606860) (lf 1008918479804039244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 8265105215404137693238) (lf 175926223028284) (lf 175926223028284)) (node (lf 680011) (lf 108864805060676) (lf 680011) (lf 680011))) (node (node (lf 110510650499207) (lf 3391821) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 819738698689347608) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 1108013062084804712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 8560118003799113007142) (lf 1876163) (lf 1876163))) (node (node (lf 783713206178758790) (lf 9663963152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886822541) (lf 7674737322161552801800) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 8560262135479863541828) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 918821190502998046) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 918839882200645672) (lf 4362543129) (lf 4362543129)) (node (lf 16443285653) (lf 118757188632596) (lf 16443285653) (lf 16443285653)) (lf 16577650871))) (node (node (node (lf 4630814725) (lf 3473695) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459926) (lf 7084261372214724771856) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 828747552983023628) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 127557308317776) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 11142328842320922066958) (lf 7527055291976643887128) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614601) (lf 91268592222216) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 891820490170613828) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 711652308504789016) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12322920488879407022094) (lf 1153052355618258952) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 130307833233612) (lf 9076843033735778336848) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 123157382692916) (lf 516147) (lf 516147)) (node (lf 103367511405016791359471638) (lf 6125057705276382412822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1693418338057388088))) (node (node (node (lf 4764803079) (lf 3440943) (lf 4764803079) (lf 4764803079)) (node (lf 98967120789636) (lf 117657408552976) (lf 98967120789636) (lf 98967120789636)) (node (lf 112713432342661) (lf 13153894427) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 17181769832) (lf 778271) (lf 778271))) (node (node (lf 112709673787525) (lf 3260771) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781442908838841073806) (lf 7896125281440327368728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 8560027915313891016712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 140753461706862) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 963877532842246168) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 8264952079822667284510) (lf 135802505339063) (lf 135802505339063)) (node (lf 5436416017) (lf 91268994875406) (lf 5436416017) (lf 5436416017)) (lf 7449944145)) (node (node (lf 31337759285257) (lf 14362632278) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 6715425586424339398702) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 129753378816036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135255903944894))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 7526974227183351070744) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 1071946881670430756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490649) (lf 140749300858916) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3154239499) (lf 3473785) (lf 3154239499) (lf 3154239499)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 972874285662797832) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 1153040264211398712) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537345173) (lf 918841536836894748) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558581) (lf 13690830888) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728659) (lf 936845489046421518) (lf 1728659) (lf 1728659)) (lf 958579)) (node (node (lf 119309428007061) (lf 918833285130903604) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 7896125293534955274286) (lf 4228309023) (lf 4228309023)) (node (lf 15101272279) (lf 14496956504) (lf 15101272279) (lf 15101272279)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3293463) (lf 1597587) (lf 1597587)) (node (lf 990895282651873420) (lf 684626310882066448) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744825) (lf 8265105227498765598796) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810635) (lf 129755526299716) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3359055) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154468875) (lf 1008889885857480728) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 8559919828922833928200) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 8560226090190170095654) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 864770297789153296) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447573) (lf 7527172387765978988572) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898132620) (lf 1153030365385375752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1153049061109858372) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834835) (lf 1008893184392585246) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098997070428668052) (lf 9002893894868871446548) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986913369))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 783705503087001616) (lf 319523) (lf 319523)) (node (lf 680003) (lf 828747553117241358) (lf 680003) (lf 680003)) (node (lf 1843421) (lf 135253889826896) (lf 1843421) (lf 1843421))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 7084360455804573614104) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013061) (lf 108860778528776) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 972886382975057990) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 10201096216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 112160789856286) (lf 65424633159703) (lf 65424633159703)) (node (lf 663629) (lf 101164465455116) (lf 663629) (lf 663629)) (node (lf 130307833233612) (lf 8707908156658962727000) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7895918115861830975622) (lf 12886237248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417819) (lf 117659958689846) (lf 417819) (lf 417819)) (node (lf 135804250415315) (lf 140749300744214) (lf 135804250415315) (lf 135804250415315)) (lf 208914994659388))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682161262724) (lf 7379508356586416799760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369543813) (lf 14496235547) (lf 15369543813) (lf 15369543813)) (node (lf 1827031) (lf 135255903092846) (lf 1827031) (lf 1827031))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783057) (lf 86871887822876) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663051) (lf 792724803009429512) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1153029269094957112) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 7379562407478526738462) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556881) (lf 108861181181966) (lf 123709085556881) (lf 123709085556881)) (lf 202317522370640)) (node (node (lf 10330428896601853558792) (lf 15033720928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074909) (lf 7896017207143898185774) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 11812519974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075))) (node (node (node (lf 40133315338247) (lf 3260741) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035923583015338118) (lf 86871619387416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 127555161251944) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474257) (lf 8560262117887677497380) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 87420906365067) (lf 3375485) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 109961632350236) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 7231952413996934955016) (lf 114912724082885) (lf 114912724082885)) (node (lf 860263) (lf 9076843020541638803512) (lf 860263) (lf 860263))) (node (node (lf 99516339626117) (lf 1008913529384468508) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 864786790262095912) (lf 4362543159) (lf 4362543159)) (node (lf 14564352149) (lf 140749300678670) (lf 14564352149) (lf 14564352149)) (lf 7852564533)) (node (node (lf 972878684850667668) (lf 900827140072210486) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 7896026217641687826484) (lf 12953575583) (lf 12953575583)) (node (lf 123709622509721) (lf 16376004724) (lf 123709622509721) (lf 123709622509721)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p33009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e94703835904f504568198e2b048e40a41418e0706ce1e94718407f8d66093a03ec11900a60154028804f088601f46248d531b42368c16186fb022a11ec7f78661080a08da03ec12100aa0144027807d1bea35846f282c30df640cc7f790291c6e0d9c70487a51c7d01f603e807b00fe046402a8051009e3ccc23a86fb108640a46f39039206640dc6b24de78df640a442182c31bce40de6b187af1ab540a612390369087110c4214f338886377c37d90289bcf091c37d82c31aca12d46f38f32a0733fbc37d8443022a06e423d503786b20a026f3cde7050140d620387d08b2712d438945818b02164c3175033848e1bbc13f50318d861c3279bc6450a3d3cce22184b50dda11e2775c2f706d53b8e7998ee31dca1e8c7754f339e663cc43d38f369e671ebc3d28f32a05f005c0df502d829a070a6f3c1ad153511d60278475205a379a23ac44308e940b6027901d1bd2110c817847b0dee40b2817c04f203a37a42e9902d8f4637aa815c4ab202940a680e901508f637e425985d31bee1e8c70050278ae618ba80dc4af203540962868566902723f440950238da6012c230488191862202810c8fd1079407e3b6879a88eb17142598474a03b12d480dc6ed2029210e2e284b308f11fae3f58842902f1fac40b40bf842202fa80cc2c1057a0f5245bc8dd116d3f7605e810e90633f744185017888611d280ac44308ed404e37990118df60b52803c443200d1fd641c866f0fea2342807c017038d3ffe7ff8830a01b14c4805c7f1106d402614186f50df21f5a803c6fb08ed401637c8280a00705340de50018ab61a1244fc89f1fff24344624ffd830205bc0104ffb82d605ec0104ff98d461e1210ec64704393fde322859a9feb110c23d4ff39fbe19ba7f8c4430df611ea7edc20b1fb53fbe12386fb05053fb61f384309fd719042ad851a91d715cc2d0480391d6200a7ecc20b1fb13fa6486889e9fcf059443f881591ba20527f2c6410a353f8e47e887a9fc31bec14048ab921a22aa452cf85118d1fc63f888a49fbf3dac4634fdd921a23fa457c7ef115d3f6e3248fd987ce087a7ebc8811186210245ac87b11fa22d27b0c68f1ec221e27eac20d0422043a7e9c77d07c21efa7e8c7190e713f3e375870a9f9b1b0c3c2869d0e151c5638a87a90f56382a38ace0d0f5a390a389c7130d221c527e5ce111c921ebc7294fc9905a2422471c7f111c53f1e7b58fb387be3eca7e2c3a11ec53f0e1b98f8d87a20b72414c0db043d1f7e124824b07a91f2e273862e8a571f2c2af855b0d0219e4320853b0fb214ac7c68bc310521f7a7e0c7050ec13efe3cf879d1c853ef61448dda9f77018c0538007021d3ee6035810e9f6f0fbc7c84fb587160f6c20c886d0fda24047d9c63d0efa1efa7d4c3ef14b53e9631e8f9c9f2b1fc4405812290530f6c103863d1776272c4e38f9507de0dfc1068413047221b4084810b0fda20a448082150f7e055c3ba8fa91f493ebe4368f85920620a2428cf870825203643981230fe71fcc40647df97863e1457f42a38fbe21441514fad8f0e1d0c3eb4f859f5e0f741cb820b1f5614ec7ca8237047203a4084810b14a6106443887f110163eb47c281229f5b05340c08fac9f63042c11c4faf87ba2aa41058fab1f62086c28180db0c5e3e547d7815382a608da7d8c20b02ce05cc7d7cf95046e08e40d181091f5b271c0104fab888a111c3174fa98b4615dc22e80209f1b2f0c7c68f9f87ba3e565298b3d1f3e3e527d3cf6d0ec53e9631e8829120208547d1c7bf02ae1dd42ce4fa18306106a7cfc0f116793e7620a8f9b9f0e1f027ccc0f11ed13e5e0788f958cae3da27c9c3f30efa3e4620a8f870f7d3e3e103863d04293e361068239046e06e47bf8aa9179a0e5c2f58df71c160b241ae87d69f170e2c3be84131f131ef47c3cf6b10d93e16060821a9f070fa40ba841a9f030fc41f78be49693098c6ef4a5b85de0d123fbc63d0f7d16ee0be82048a57294c52d87430e961f5c5f6878707ba2d241068237047206240358111017a02ec317856d0b9a2fd43298f8117ca0fbc1bf841710d61fdc42e88ab11720d142dd82ed077e0bbc29583d517b618641f4863d16193e06106823706ba3dfc55a83970bd6382a5a4cf7b1691296e52d8ba49eff08340d2823694b7296c1748dfc94b7294c3e28a5b17853dde361870a94b70fc452d8d6987ba105a52dc0f310e21fc440588e302463d443af80c10e4e296c3d1879d18c239246b18113046e01ac08880bd0c5e16042904a5b85d2380251cc83b108b23ec42247cb8abe156c7bb840d08161f2c51c811314b603f46b44f779eee103420587cb02263dec5a480f31ad31d2c6b44f7d85d235627bdc0f10cae3de61ee8f689eef1f64206840b0f962d7c5f680f10e9635a4089c113001e045243ac7f510e921663fa885891a71f7c469868e90a724344294f75829a00827b9c20d04713dc62b9859c9edf1d7c3e08f6d91c23dae48189009ed308241f9841704563d9e4358f65921a20c27b1c3e508553d8647d88d2905b1fcc4164f5f82463d764148903100d3d6e2a38f598c9e19ba10ec20b02ee08727abc6a30d36083411b81a7034a1e6a20dc20b0439106620d83af08313d56103863707b608527a9c2090ca20fcc1144f518e961d82339c4e50a3119c6339860d0ce13d3e1be83ef0831) (ReplayFast.packedGroup 6 0xd9e03883668ba71bdc2e9502980e240a238ec2490e39443e036910ea07f101c81f50238882408a8bec50f08c145ee1d483e5075545e6010869f04fd45de2b985d4a2eb06740105173826a028a8b8c0ff004145be2589014a2db04bc051516b80d23fd2228c49908a145a609790e2a2cf00d4228516580d2458e37990148a2f1b2c28b484b90d2212a1a6c34d07a9458601f84c706e14016003811086cf091c1b39004a2bf091c1ad86f904f90a06123828104fe0d3480c50fb848e43ea2e1c6f70b85114621c86b108a145767d78410a2ab10ec8aa50a180ea3fc22cac5952141439621c845084e708fc139471d8e3a43928adc3590755456608d808c850701c4123836705053f861238fe0a2af009c0ec808ea2ab16a42364fe186b23f828a9c0b90c5d45460378ff4a1f71be487d514f8e3618ba8a0c87b011d066e0a381cf033544160f991408b9f173c88250c580e643128a6c57f0c5d452e376870a8ba7110c03985d308f14526322859ca28f1bb423bc44300d211da88cc1f12231451600b8116a28707d48a0c03b015144fe23e870aa27b196c344513b88fa1c4a432c90d10ca0f02837c6c520dd44e621482e8a1fb1bac87e513789a21c4a89ac7510d461e6a899c6c1012144c63518750a25f0cf4875512d83ea44ae01d80a4a253110c37684bd08ed449e1238fe08b47079c054459f8b3e18742d151258c8e086a891c70d22431a4c3a850fda1fa1e6a88fc2ad05c944763759030a23700d40a38451033621e440cc8fb1031145e22080450a2d44662e3835d0381445e15f83d4862b0c7c18a83d4a22b108c1755113828e066a862c6ed088612e486251118aee18ba887c2c32065443634f86a10041442e1568110a21310ec19f90cd21d6436686c888a8a2f145c23051078a2a141c31751058b9218ba881c65f0fa9439615f80bb055523f602b90e491ab23f446a868ea1631bb425790b0a20321ec04544c5898a1c4a87fc0b50256044287ec6950e19024e360870c81231c6439d40018122000404950fb86b60a0287cc4390056114287bc7190ea140b60f4902ca1eb1bac38650f38d8243b283bcf85106521ee83b887aa1e300ac2ee50ef8d8643b6377870ca1d708fc3738272a0531bbc81450e9848e0a02873c40d0cc61f4a872c43b0dc6169c23650e383f202aa870c40d21bf198c11b50dd9fc6221a86dc79b0de2378a86cc8c31091435e3128518a1ab145c07045dd88721aec22845db8bb6188c2ee500780ea401a869c5fb21a315cc2ec50cf8eda1b3c35650cd8dc616bc23650cb811e1ff646187fc86e307bc03280a886df0dbc1e58370a19300e4094908ea08f08f482350c788023f12862c5c508f1430e00480050379430600281bea17f08fc145827120f6023a239c44308e5207646e881ca17b1344055433980de11da19ac339078a0cd285dc63f0cb21a127f0c0751fc142e60d386610bb142de0bb86470b39170e2e18472a16b156c3a050b3898242c6362870aa15f101c3e941c5838a36440ec8e0a838b075c0ee8d968383071400881c0a15b42b48578dd505223832857c295052e3732856ccc519760a4c65a50ab848a010c12b50a987e619447f750a787320e5455f50a5829a061a3a0c63f0c061a1239ec7410d261cf2851c55b0c82148a12fc6d304bd42862c1862ea13f02d406e509d8eda1e121e4c76d0d9e1e1211cc3c90786197411c509b8c7e42621abc35706a30d441ea50998cb61a1284bc40306d142560a681be9dd33b9477487531dcd424e44b89031141093e11e802f049d424605a810ca11f02d4070508d8fbe0f543b8830082a708340a9862ea11705bc84342838df20a0a844c7d90d151a3620084308d171a3430d868a90c323d443050878c8e106a10fc20b043d421632e8684a10715d43b95081816a043a83fc3fd08553d1e00986ac9e0b1bd43a84ef59e0a1eac3d48ef49e0b3c143d78f46a0fb10ec030846c9ddf0bdc1ea479f8f421e7c777507b908a1fe283cc08d107b20f483bc8fd0ff541d62bd862e910b221447d87f8a0e7004400b810e8edf1ab43b7862ea0e319943ed506f898a1c2a836c6e90e1941ae3648738981f0e141cb8c0ea0d3000c41d88fb0fb9419e11e8fd704a5419630187da9203193c33447ed92021fb4831c8c70cd941861f88414a0bf0f6c20a48f3920a1ed43f7c7ef11e541761ee87bca0b718d43dd444f8872113a82cc8fb1109415e6e58df90512377a82ac23d049d414e03280a48afb15f4317505187c21ef2827c6e90e154136193859aa09731b463087a318c5412621c86b1092a113a823c3070d6600cc128504589c218cc27d5043834e198411d40e78cc610343ea40e381c6001c0734f7f880a3dfa7f7cfef0cd9410632284550a3540fe32f87970fa540f610483f7031608a281dc20907f203f4115503987e235a281bc66f1fdf105c799c8cd119e21ca11bc20d046d378e32d8de29bcf18e43998f6e9bc71f646d0c4010fa9357e32a8209031a089c6a9c5b5086b22bc41a4433848a00f4368832504b902b621a83c3086502ae056800501551f8e00b80110cc2043a3f0c7fb00061f8c3f048438e3e13aa23dc07308f5208e47a882288f7110c2e986f708f511d620587d6822b1b1c387407d80a6015402b8051009e01f46af8da71be6378c1618247206638ac08a86f91c62)) (q (ReplayFast.packedGroup 6 0x16e2945c18f06894a0e32c9282a513041c85f52878c0a4a1631f8686a50717dc34352818dde09f293fc859114d49f637b847690d321a4484527b8da2096293cc9050fde1ee293bc4eb0c5d49d6483889909f949ce02490ce9ec70fec1cd8f62a4e3011c12b526f8ac21c4a936c7f10a6149ae3638258a4d3190c7ec52678c86087a932c073202d498e1fd839f085d49864058836910b015424786e7011e2214236509583ce4252511ca2301fa287292fc03d04b5462625e91889eeb01ac7ba525d8dce09c28a2c06b228a071a92dc0290ff6408403f4001811e01f400052598cb61f4a92bc06f22c549563748114a28300ac0ee91410bb91146013915710f611427d8c06d1f61494e34e91308a2b011428a8460a4a3009c24d90e4a49f010c12d5235808e48d2926c6bf23b5492e3308f72a4931b1c83652478da6012c12d5245915a16c2921c72105554906015808ea4530b0c9145159804a01448ac523f864a097291ec5c10b7a18ba41fc83f04a148ee16190fea4731b1426088e8a46f012c8f948e9808a23a290bc6c5242d48d6363832304b948c61849230a4671afc227521d8dda487283dc6e1004a046c83d52318d7a09428bec6bf22f948be363870ca45b1394392522b85ee0db2914c13305c920fe41f8164a44f1b84138522586de0cf45c752238dc2015408f907b8562023483d8270a44304e4175521f89961c4a90ec4b50671486e37684b90e21486609981108503483c9018280a42f12bc23052158df609fa909c6c721d94846442808aa41f0c7412b520d8fba482e40080cca0a707bc8295209807a029a183c035060e0942903c05d067a09ca902c61b0bb1480e348825aa40306840aa51ff80ca07b405451fd807a47ca8fdc6230d0947e601b86bf21ca0c1c8fbc8830fd609428fac06501453f5e35f90551fae43928f9c6c704b547c601f84c3014d47be03281ed014547b601e8256a3d700fc05351e980ce028a8f3c069097a029a8f2c0692251478e2768566907f205441f51e1807e132405351df82ea0fa4324841aa3bb0b2487f51db806e43928ecc6dd051e09c28ebc7fb20424152291c055051e455a20fc7db083e1f5a28ec51d0c3e148a8d6c845221643ac00b91aca3ab00d4226510b8dce0184422910b04e145c60a6917121293ec61688fb0a29b162c8a6515580be45528e9c39f085510b61fd842ca3a319b43f288c6a39f0bdc19751cd8df209fa8e5c5970661472615386aca38f1a6c39b51c58e4202dc155510987fe10c26ecc6e921ed373e360906c9aab35546e885272212376425e8dce9bb337642938dd0a09313c48244dd9a212376425d8dce9bb3374c6e88dd50f46376c6ee87c50eae37628e1c40707a9470621482eaa37f3e147aa51bd878e087a8ddc34f038546e61938598a36f1bcc7fa51b58c7e166a8d9c40d2363198c7b951af8c8214628d6c33b038546ae0b88154a3530f0c1b951a7807e1b1423051a580ce02a28d1c3e7083546861ff8232a33f0be40aa519d80ce029a804c2fd02a939ce8048e72a337192410d5199a1ba11b28cbc59b232b18a428d51938cc608d28c8c6250d09463e0338fcaa21335548c59108a31b197411a5109a21237428c5c069202d4626034890294931504524518789ce02fa7e1c4031f8546163f38848a2fb13cc22751739aaa047469c516d90d610528b3c5e50be22b52897d0d921d5446e360870aa213149c6e7432b86561662867c6cb08c143360678020a17f19747b950458c86086a804ce75051a399a7e5c2c51f631bd413f4fa9902a000a486c6fb08f1240e376847891f7073c88d48f580aa42fa38cc71920d523b612390088e2b1c547e548e9888245f2472c03922e52376031916c91b7110486748d980c2442246bc43b2199233e030912e8f3f1e743cf407f847a01fa466c53d208908561038214844b0824112422b841208aa414c6491051094e11e825284a308f41284217840e085a225c4390895113621c844c88a710e422948c386ee3ea2116c209045908a61048228844f08241134275847e09d2137c23f04dd11b621d846c84e308fc13848c188123ec243bc49922cd218e43b8862907321dc41c482f90ee20ba407c877101d219e46788669137233c4664869919e226a412c8cf10491fa643487e88fff21a43ff47e791861f9a445c8c31115207e461881e9133239444c489191ca2242427c8e5109d202e472880a90b723d442d484d91ea21323f2c9030fc90f0648183c0912f240c44b48a9921a22a242ec90d10b922fe46e88ec8fbb23ec3ee476b91d21daa347c8db0d1d22f646c868e9177235c34746199182186245cc8bd0c3122a645c861890cf22fc30c47e5917618622b8c8a90ae10f0643383c080071f9400147dd8fba000a3f3c7e700051fa63f48002a3071a8c39c5125841644928c0c6f308e545fe3219084a17717dc85d50bd83f242f2875c06121d523f624788fc8673110c19c425f848a097a127c6b9049d410e106904290871114421503b8cae40ea823c293208d0556107815485570924155427f848e09fa13ec24704f913ae22284ea8433082c10c421b8416086a110c20b04410976122825c84b3091412c425b848a096a13dc24704f511e622184788603092c1804257848a095a11ac20d046908ee106823a8467083411947f787c61fda230c44108c1) (ReplayFast.packedGroup 6 0x30fc0288c371926321c61c8c8d188e126c0ee811b01161ffc44191d509da1cf261bc05119160a5c6228c37190232140ec887702364402615cc25000a3f2c9c78c2a984b31e46178c25051a30a2615cc2b191231046418297192132266448297192931062948c3f98820a5c61f4c6b98d6143431383cf22964dfc9c14dcf9b9e1f5a8a5c62d0c424c0c021804b22954dfe3608dcf186343d43eb4c2b985630bc3ab8c3098e33f2c9bf4c2398e2308c61753ab8f2e0dca9d4c041027d4e0e9c18c2098d74eb49d593a90d9a487c631828f052e314462a90fb26ca31b43ce8c6aa7534ea49d553ada756001498193a8987b310414a8c3c989b1bd416290f69897313414a8c4aa757143461053a598aa0a5c6314c79a74a31e29d4d21f2707313c14a8c6298e7321c14a8c7298f70a5c9c14c7198e231ec1438c7498e30a3c14a8c7098f3321c1478c78984730941448c22a74b0a5c1458c7aa7470a4c14b8c22a70730bc1488c74a21b06b40ff4c4984220834161810c91cb079c051450d91ca14348798c508a1b143462a8285189123962868c5518c60a4c624450d8a1a07e4472910d21f643cc825510d91ca14349c18713013e443404948e58a1a026403388e527074e8c624d36d189d23963608dcf1f9e0f3c31387d68a1b4db4286820f041a312403281bf037a0d741ac8c4f11ca4e8a9b6c03d2605239638986270c5612f426885d48a1b1434316803f0c4200e401d8c5311ca452e28d873c91cb04ec47280aa98d31b048a548e5899a4db2286c1890c5a1884286930318a6237463480a911ca4e9c9c1851b0e764e1e1078211270d4e0e313862b0992131c9c184b10bae091c9d253a7841e084435286a7004131a6286806726064e9c6e78c5d00d231a29d3d3a3189d4e966aa93a398a20a2463151b98de21d42286c50d0276314a286c50d0c4218ac05584cd2371455e43d9156a74304cc7ea523f8da248fa9cec879055a4e729cfc7fb1fc6439241fc6bd061a20fa9cec84504e128e651c9054a737010406e5079a0f241529ccc2c902254e5e316820b0c42084407180dd008a14629c7c2c3271d4e56143808ca72701c41ac827aa723001408b538f842208340368116a71b18f41f187c0a71740ec9c4cf670829322e24e84a5191531a662d852518d1485603a921498ef31dc14a8c949f533ea40b2488583a616a444253878d2e1a64010450d8d9600fc261850ca6df4dbc62c5385899e1c4a9c1c20f0422110401f8020a703023443d844ca6ff189c1e790fb0fad4df637587d69ff33fe439c537b8d9a1ce2808c3d3079e0844106811720220ce2236c05708d94de6220844309b146e62cd820f0416188431591b9030d4dde365850ca423484446b450d8a1a11829bac28b03ba023a886c20f042244329b5d36b049d4dce2599162a6e300fc01d859aa6df316c2418c62a6db1884315859aa6d721043fe8000a673194499c51138b4a0cec02981cb222545e61239178a6d30fcc20a5367831a089a9b2c32504b14d8e22384430bad4d8636586c90b314d7e38f862ea6bb191c05e862ea6b718dc94b5359836206dc01053578ae617e42cd5355854a0b629a9c441088a14629a8c63325e14d3e0408126a69b101433081b9046d4d2e26e84d50dda3fd29a4c405034a08ca9a3c661034e08d29a2c7f111614d0e33081a7046d4d0620281b504654cfe3388123267b203c468533b8c5218942ec533984564cde7ff866ca66b17ec99253338ad61472998cf131a461214791532f8e3613aa996ccd91d060a3c73742db8cbe1f4a16bc2db079a0b5a995c17722494c161f49304a65314ac2b352dda5ba1f02987c797261d4c9e074822ca64b05dc2cd532388161f52990c6431f054c7e06c821aa59f03c4967531d8cb217fc342531b88021f6498a53198df209f298bc6351fa507de32183e7083610043ec865b03ee10ba98ac3e5074210ba989c06d04f54c462e9890d06d54c3e0d6836ca5931814964530d8cb61a1a985c85b061d4c2632f8da0a60f0ff416f842aa60b05d410c53038d9a096a93fc2b924fe14d2958c15725614bce1fe92f2a60318e43e052ff84ee0ea297ec8f30fed4bee3a18de2a27b1f6489e52f980e209ea97bc6cd04b14a0e31f9282a5eb03647ed52f385be3f12978c4e109f94bbe32d87d6a5db09dc84b52eb8fce22f2974c7330f81474e1fd91d2a4ef157c93b52e780ca029a972c54f0cd14b8e2af86410d094b861c38412a5bf1fc429a52dd90ce2422461c78b11854b6e314851ea5b31ccc27092d78f8221a643484f8a5ab138427c52d38e6613e2968c18903f907de0fb868686230bbc1f08310a59f0fdc32a81970f1608b41a2886110694b363678460a5971bd413e52c98cb64a12963c53f1ea14b163be92c38c721efa960c3dd0e663e2a95fc57702a94af61438e90a57721d447c52b99ed61efa95bc65701fa08b2188c31110b624143df52b58e0a1d8a959c5730bad4ac63ba83328687098c1a152af8cb217fc34352ad89c214d2955d1910a3d4aa60be8332a54f1c143d952a580da0082951c5670d154a86484889b0cd14a7e8058534a53b19747bf528988124a2294dc5e50ce14a6637b8472a52f057c10a52959ed63f4a949cde30c7e4a0c200865b0fa644c686d86f122614a46200842ea51f0b7c1fe84309e5717a4795528d88ca))) (q (q (ReplayFast.packedGroup 6 0x51de1498dc8a8eb20b4640547380ca070aa38c1250ec2203c473546fa5964c643e8546d80ce4732766c06721d13b2e7668ec90ea63b2aa35c189046d08863238220a8d318e427a87c099bb33741448d32a8cf151409254658fb6380aa31c3dd0f7d51860558ccca8bf1e5c3eb545d87aa198ca08545b873a4432a2cc74f08e93e562a58f94983f154c60f4f95a76e03c47ca54578e061ee29fec6551ed11be6203839d05ee0694642836d0df24ff2a2ac40b0e9e0b54a29c6f9275d51462b4854b1c11513e3828df8a89b1034476c66311d91d1e15087470571512e2a58122a89303bc7b4544787b631e2a22c74328871e1c9d75441808a166aa1fcb8301de2ccaa1ec1f1046d50ee08c93bea8730fcc9db5437882e50d64358f65276d50ce3818762a86318743148520a85f05f417c9422a85b0e5420c542b84964f9aa14c54b1be9509e3e08fc919011fce3f98124a2eb068c8ba542580c6029a8d8c40d01d246c27cacf95106d508e0ce92bea5cf081497381fea16f17ec2b990b6a83b0fe4115434b8c7a0f8ca0e821485670acc1de834aa7e3042c9f854218fb6439aa0fc0ef07f24daa9fecc85034a4ff413f541d9f921fdaa0dc3bd056542468488005211d50663ba87bea82f3dcc05a93cca82b01c413f54138cc63dfaa08cf7301764f32a07c16d02fe0082a06c6572079502e1cb837f159550261ca837f17254ef632293bca80f0fcc1cb9389190d501619a92470b3d500e7b3822aa8030e541cb8a9e85d31f6c17453ff89ce4f329fec06d232523b6476806d236144863489120a7f7063c0f053f9818232029fbc3d1078e0f4c8e453f58a9604929f9cadb032e2a3a9f8c10900414fbe0b48020982f08dc0a981c296bb2b2c60b818d16b94fb60788b42a7d70cc4199804704b54fa64ef89e30d5920964128872a7cf0be4010530f8c8a11549878598a7cb05f49d953a18f2a4e823f9c7f310e54f8e16a93d905b14f8627284e705554f7e15282dca72f188431693970a3d47263ef91c907a94f7602191f2a79f03a48d893cea7b7010c84f50fb80da43ea9ecc06d21d14f5e10f841b0082423a7d7cfaf08314f560908d3ca7a70bec1ea53d18d2a1a443cd53cf81e603c45a653cd846e3dcc0358110a797028c26b53c9802e070a9e3c06323254f163998e5ca78732e49e08ddea2d713748b584d2a783019c13d53bf8fb64eea9dec4550a314eee1758e02a77302ec15553b781e2195c11553b5a1ce46e407353b388aa181c2cf53b186260f529d7c663081a1f5a110c18304414eb63a786aca7431e443564ff18c8e3fc29cfc39517154e3e43a8414a6ef055c9bac7750b3d4c963039324a6d7195411542e985d2380a916c74d24594d9e43a8416a6cb10141ea4fa187d23e829aec19726a3195411453358e66154c7d39300a61f18a428c53018e664c02808c3e908350d26241834898eb00cc63a4c4b8dce312a624cc4920214ac6105935ca0f701549ba402f805e4daa228c49908a11af602d907a84a31af412852a5880e4c3a94bc5732669498629e9350a4bb19549b3523b87be4a5a000c0250001148e2528522a2fb00bc8be4fd7806e3f5a8ddc1512375435602290d4a2cf17b48b34571887e15c2151c241054532061f18c80a46701b491d5229806e48ca8ecc06124b9469e24d90f0a12b019484a4fa18c8e3e828ccc043241d170e22185c291af017c46b4f8b87fe42fa77ac3dd1f153bce77a879d0f4a1e8c7794829841620a2460c20d1181452e1f3821ca28f13248d3490d80ea243212fc04b04bd44fe1ff9342a20318cc86cc54f0cdd432e32e90af8c0a1a1a7f9c63707be17c433688a526b53fc620d821f016a3ff27eac3e30c7a3e147b5821525621fda7d4c65b215d31e631d8c789e8f19442f281970b6a3d4c30793369b9f03649954d538fb6039a64bc64d0c6e19b264ac397083132466a98228991b08ac930812499170fa410e4c89815e00b47d44c878caa06341144c85834a10141b44c8385aa0b6405a92a4990318f410b4c7b8c92087a63cc0c9042d144e28285130c5d0d2601586b1069231de9cf808e86931b6c01586b10bd64664872434786920edc1a34c75861a0592639c05523b131c67f1924c98a313248a34c4d80ca05340f381c29897455486c9206983b17cc2f885eb1839312603793a0987730d408d8c3a84a30c341284c4780d6045a622cc5918c2120462d4c418d7e00dc2ee830d23ed30de3778c36987f01bc7ea4c3d802a3d1a61cc4c126ed30de360913e860f0c1c0eb90cb10810c1e35f830698671ac42274c2d8f2e177a615c4ab26ed30a67f987c0879f0f3c629450d80864c0a1e7cc670a1a1b0487a8627079e373a47ec04b260514366338c6b0a1a30a447e86cd26ca30ac61b8c2f185a1ea46194c3798c60a3c6284c2b98ce23f46149303000a31c247ec50d184214346118c2b11fa01d4647806d187a14b46268c7691fb31ac614850d184630dc6258c2b18ea00a464981d300a6189c31590fb192e176461c88fd0ff2022c23e848f121a323a47ed05911fa3fc46474c398a1a308c615820b0232312461e811b023e30e4648851101c530de10786270c560834038836706b23f842ea81c698570a546274c298a1a30ac6148c7b18e530a661493a3185d30ae2868c2518d64c0c02380430046012c61592291842) (ReplayFast.packedGroup 6 0x203e5e4880f04d62edc5bd8aaf01022c145a194f91eba4fd2407c4010cc608dc8739557101e545c8bd80acaaaf1004331823721ce046417280ad086245ee1ae917aaaab09ec9e0807103f5554e103820915dd551632481732a8955463898e56aa9f1c1499a554d874a3852aa5c2891a45552633090d0aa8f49ec97b90ab04be49c4a7142bb857638529a4cc8505864d22aa2c0db0435550e1ee87c0aa8333dc67c848d19e554fe28f93ff8c4a4ffa884c3e7221154f6266912caa773dac98055398e662f4aa89c3891f5e48eaa7ec3df2a253e3ea7e8f8eaa6f0e2c20c553589ca46e2a94c6450a4254a428f4dfd9bf637f43a98df8aa67152c2b48d60aa630064009810caa5f1d2437f8760aa5b005c0088110aa5701e40fe551daa3a0dbaa94c4550ad5549e1bc8344a9ef191431785070b414fee2f593faa1a71e5c869518587c653da609cc13230a3012609c38b06f6304a6a7ccfd1a9e048476355258ad63902a91c3e1260154861c4915d24755476074951caa3f0bf41b6551d84c20adaa76c63d29d9546ea8b8e02905710ec415480d901a1062a8cc0f124b9545e07382c92365517e203945eaa2b1d2c29a518586fe3002673c40519cd20ae030918523b107860f0882aaa273f1c436951187161052a80c3e32a01543e16482e6aa1b15dc2ba8300aa170f54a5ac2cf29693fe607390e71eae46e21dcc6c91ff10aee1c78bb6856f0aec1dc82b6aa1309ac5db55078d861c3434e8784aa0b1c9c28e5503a99e18a482054eda9da3ecaa80cf851ed63e3c18587f6a9f318f4a7c54ff8dde4f62a7ec30d0fed53ee41994b8a9f348ec55754f7a92e3f24980535d87ee4d72a7ac6910f0953ce98c92cb0fad53c67c28214a9df1b0c3c254ed921220b491d54eb8012004405147c38c7a0f8c3e18c80a9bf12dc2eb5499a9323832a62c447088216629d6c04300820cba88bc74d2759430e199804706612d26007800501c1202600d800d01b909ae13590c3236620246a982c928c92026861826b2366042407484090cc608dc88b8375041a0f941d087df1011203e8d98409298a10c2404c189155e2dec5a4854b024a2024407882311ce077c0f18fc1256a055c2f085f30bd61d0c3998bcf17aa537c9d78bd30b9a115c7fb54e988ba06147fb54e786ba4ebaa71c6450a4218a42d054c58592039a88bd43b04d6430c204820d07ca10aca6282f7222e46caa62d4e3298a04645bd8b490e0a32ec2a58e0d0156133c7045475a98200f419750c3a8763e841f290c3073651d417b8b43160a2d247ea880727e951d61f290c307360bdc5a192a517aa1954a3a8b0502fa3f54a60832f106600f40fd818929cb03c4113547582ea52bc98250c3a876430c1d08b4928e9430ea7190c31685538e5e08fa104d6102c5828b7b07c605f41c187051c1a4cd43898bd327ca115430386c31fee1c3431192bca1872f0408c8aaf16f62d2486154e18e7a3972676c28d19d9537e4f1935917a9537630785b4a9b70fbc20854d9a90e1b1c3618334a8eb2d0ca3a8bc0a9af149c76154d5831e062c5b554d38d461a6c3cd54d18bf215cca67c4551fed533626f8520a997218c47c54c984aa0cd216ac249048e0b52a63c65f0fad53165658b93070a2a7aa61c3e90442060ca5754c1865e1b4412d54bf8ae617e432284550b3152f6360870d29771a6c39c41b5836a06bc0104cb7996e01c416954b987ee4eda9e7c04100860cd265bc2d905a623b637a90e884d709ac08c88ed07364efa476c11911da0ba25a6c645204d23b6200811904d60b945a68cb711da2eaa65bd3cf297132d66628cb7051232d2a5cc1191756044c5e08d5704c62deaa5bc005022152d605d924296932abc0408b7a91db0ffc5e08b7b11da2d22a59d3c701494a2e3c5928aa96320d40f0c82303c1284e5098a17004152be368924f065d1b4619786d1066552ae39e8dfaa7d710141b5536585ee4d929f0c3310d9a4faa975d3e107a909aea55943a84d309ac13492eaa95b01ac0de54ab823210041f282e5085552a63298fe9115614d430b85b4a94f3e1c20b54a59f0e1fdaa51c4f1245152863228518a93f0e640f14ce78cc206e411d47e18fc2023a670c2931d211f0e41787c2999f3384667829319cd527698991cd06d9526e30d859aa8fb51f465d8de1051e38329bec6631f554af6374937c9ccf03cc0914c918caa3242668ccd11cea4af467c4cd199a20a3c14a8e66991b0fdc646540ba8162b2c5cc549985123782976c1a925d95006a008b9907322b4a668ccd10512337a565c38307322b2aa4bc3e318f152561f18f8ea647197c3ed9322a8eb0fdc9db8837287f202c9fac0f127e9509e2b49428a787120c68b531385ee0da25a6c26107420e6c9e0827b262601c44768b4d27863564a1f80ef01022a3a9e3c065278d2fae1f1863d284d2e0e06094748f87242c3e14b4d97062fac55d8b4d0102062c6545493846e01ac7b954918146523401d8218a91f377c6ac82b11bf9523601c80a2986341b4618548b84c60e0c74654898072029266eccdd19d9521e386906d0dd61f42a42c7131ac9520e2fd81fea903155c8fac7030ec1430e1c0818b1b4a32ec86191f4a8ff51fc148828b1b9151fe65b8285196951f6a3e828d05163312a3ecde9052e32daa3dce451c8e1d4c721547985f20f5227ec4df09f9)) (q (ReplayFast.packedGroup 6 0x51c83456039bee37e43d78deeac03580471b848d1c4d580624f84871c5557fe31f8684abfb196c2b54b9b8e0a1c0c5cd55fb918e3d6aafcc52b0d0d3e961f18fa4abef07e405448e580ca2392afac2ad18e557ce25b813b1d45113e018844e989b0cec2d28c4cabe3015c01381d7011d57be26681f52bdb04ec055482b847e20aa87cc05303a24902824c02b2091303e358849d21f12b366078ac906fe2b32897d12f20f957ae095908e804b0094090808c889f13dc2275241893a4902af4c5c524c948260339208abcf1b3c7b855e58a9e1ccc61455e387ce08628cac645232a1682af0c42905c5577e65a8295051e37229d4c03b275157762ac80ef2bb1576e1f98651206d576632886352ac5575e3288c28abab03c42a49564aba70dfca6d55d18cba0ffc11b50e580561adc8724eed8d7e3bb2625c2851895168e032803b0b4520f641e9230ab9f036428e55cd80c602929cac0292729572e2d2907d8dce41f26f0cdcd1bc20a1c65d55c98c7e1662ae3c3e729a95716314861f0b31419e8338cd91a0a0a146745067a0ce0a441458e6ea0cf39ec1438e989e7b19142cc4eeda0ce114a184cdd11e7a0c2477655c380ce09faae0ca3d01062a42adfc5f10ce156f60c583f71cf13dc631f85f71ee1541631e86691fbe1fda9b0c8c71f0a3dac640938d018254128a7d361229e1cda83bd49520ee08a2954c2f7073a4aa2addc4090cc646cc11b819d27e156e647188caab6f10547998670ab6b1bb423955b38e2638da1d8c3450762104aad8d59b253554461ec9510ab5f19342f2866cab5b0f7c10a55ab80da40caa11c25704b2001434890e8a64b191c992434980ae0d22624d25718914d6e0b59422a45b0a9c91650cb8c7e432a128c03304a1496e1ef935aa3af00cc8eb51ad851e496a641c06b23590b5616a8c82a5bb0f7496e517180d645c247dc43911f53d1e3c58f46985318d4614531180e64c428aec3db22b911e62e28478ab533c24ab98d0d9a1a1254694555d8be25572ad3c5f114fd56960cf8154a403003c00280e4a2bb457410b4c8782d248023b9c3f3190d0bee17d87810ee5417e1f9905ea83b03bca0e447980e611e2ad1c00f000a037273fce7f0cdd3a7e1b385d48e4b0a541438e9e85530aa439255919e125642ad0c3db206d564668695911a51560e314861f2b061682acfc6290c3e1672acec6712b373ccc20c4d4389ee350a83fc3e520fd02ee05d83d485f3002417c8171298108861f48220a35715dc8d55599997237e41478ddeaaef0becabb4f11893a3c429b2c20d26c9503ea07841aab2f3f544635595a15a55c2ac9c3db042d3c267848f17090a3c9aac8c4831a313c26248849d1e1148062bc9200ab1f17b44b9558d9ea6500c20c4e8f835a4c4a67accf505163a3aac5c6c30d8e0cc2ac4c6490a31561e2cd859d0f061182ac2c3dd26d1560e8118334ab03032456f53ada75a0392abfc0d7004155f617b957b880e0da28d5c2f92355480617c9200a66f194499b8226aaf30fcc20b556b864655aaabbc78121055266a4c8dccaaeb491c2cd832d0b3115f62c4857c8ba74ebc20685d3046d4fbe02093eeaae73c8479884911a4155861ba8414a807557cab053b182f201328e1cd5b1c12047469f4ea380d2482273fcfff045139e63289337045139b61f994029cd70c749d84ce585ee470a66bc1fd0646080a669ca9706fe2a62667ccd719ca334c1448295199d339666b8297051a333a669ccd3051e39a266bccd719ca0a141488cce99cb3a5c1438d0299af39e4736828b19ad335673f8cd505120a546724cd599aa0a3c7354e7f9cfe34a41438ea2aae317c42f68a9aaadf171c11b53d587a20f1c19b4cef9bea4f5465c4cdf99de3a34748829719bd33beab78cf9051a33baab7c28f05163ac2ab6c1a70c02175aab5d0232ad30c942cf556787d2082c9f3c7df27ce0f527c3cf870831529e1ee94a728c531ee06c8c7aaacb19441f995638cde3ffc1155561965a0e0c5ac555f86fe2ce21a1c3f5068555762f28aaca9bb226c33854b18be21eda3f9c7f3083150ce32685b0a793003c9e4540b8d521a7c3cd53ed8a9a50ca8bdd4dd1fa540d692392f7215614727aec39f01591dc62f5818d2962321a15dc2bb22f50d461ca8eb4857709ac15d83512816452c1d4435185760f9c200843102320aec105877107ce1004a058f5d06a21dc49f68d6c86a34e6415f835120693d7620082bb07ce10c408c82e486c30d8480c4b5d9eba2d72346c3e70d19556e1c281e2aa631d3c3cd550b8f0a1a4480f52978c8e4a5a183c02b060d5356323821ea8170aec1f39290987b54c461e86aca7e701ac0df510982a20f5200bc01729593d76a6a93f28ee30aec87380e70cc610343788f5d221246cca058f7f26861e6c3b8950b07d2304c1d28eb4a8170aec7ae9109081a198c11b90e7281650041ae8eb4aa17082ca85540b9eba0aec884940b1d6a3e841d343638c8e166a0a8c36302a13d7608c8f5ca96f001ca5b555983da08daaabc007000a043a086d4eb28e5005e00b801102191dbe7d5876eaa130a146e84c3d987a006c08654f986020f529ddc4d90ad505460a8880e85770aec8bdc1192775203e3b88300857754244078119160a380c7ae8b4305760e7c5e08fc729f50aee5bd826b05753d76a8b82e4901f0464407840f2775) (q (ReplayFast.packedGroup 6 0x231446388cb005622a47b588e30f761d6c35d85dd0ed21b7c3a28f60925b077c3e186a50d2e157409d873712ee1ccc6fd47c381be19142b444f788123dca06fc1df0d4a1a5c27b80df0c82190c39b89770e6614fc71c40df83be1f0c06f962089ef13dc3e181df01be20844b944f783be1f0c06f855b09ee20844bb44f783be1f0c06f855b0d4a1a5c39b873309ed2086321962089ef284c72e40df8d4a1a5c00684410036082c62c8973104215842ad80df12ee1cdc61a84f718cd208631387408f87110c22087c283bf110c22081df125a1f0e410895b188a316c23f87c292b7256c22284471426285c33b867d0c5d285e2218a112c01284e22284470cf227ee33f862e92b720842218e33142e12043e18e4c9043208422184411c4a385c62c84872c52386a496c1df08fa110c2208beb142224b470b8e1d0922123465e8e1b12b619c44638f6b0fee27ec0fc87ab1c0927ee00a800d0151256e49684410886385c0ef8beb142238742488cbd1c32256c4fd813b1be1256e49684410886385c0ef8a111c3a123470d8491197a084c1818d451b26057c509895b03f238126a2c01f001a07d40c34a1386061a5c354844106161e14710492d83be2fac508847d002a38bc2428481090638dc7218cc525b2383449680c1026e32048968f85105e3664463890b0ce21fdc18589fa925b077c717848317d6284423e84811c86121466292d91c1a007c00a800d00363514018935327d244b482980a51b3236b40e481471fce231c33889fb14260c0c4964fe7aa023f9c9e153e983be2fac5088e2f090612146628e37027637e29e1cf6b0fee1aec22953538d4a1a5c27684f70e6e393a96cc015001a57da717c1df142211f42218015001a38ac24e8499197e38a471795f71c0d38be0ef8443142238ac71984991c5211049b784451c5e15f43d287c71c6138be0ef8443142238ac3d58e2e97d7077c5f58fc9888611047e48e17091238727e4c47f092a38aa5f5ca1103bd285e22184411c4a11fc7194a1188fa283634f86970e1526c624e93c2935f124c2408d16925b1a5c3548785088a110422386450b4214840ab87271f9252521e0c24104860f02493c3f92bb921a631e886927191f0eb0e8c5d2c5239020efc7c303be180cae444f585be3d8a0efc1df0d4a1a7c34b86a927d1077e27a863d1eb2077c4e98441118e3e147b5949519021fdc9c6815701821dd4b0b41df83be249c4638f851ed6320427b938c924f13d431e8f5883bf13d42208e1909ea20840ef87c3125a249c2ae89b113a526663a58fc0925b13d441081df0c7a32047c288c71eb1249e27a882103be2664060892d135e249c4d8c3e30c7a579498087330c2a21a24d7c4452a5124b6064892c933313d431e8727271a254e484889b1eb124b627a882103be24b432284f51042077c496861b0f8618f42208999118e2834266860712a626bc0408cbc9333110c22386710cde4a6c2f886511422254cab68998925b24b40ab94951f0a20bc463890b0ce21fdc2f08775298924b62208447125a242444d86710bc2166a496c441088e587c3fb482197d6584c22086790cfe31647d541df942e13d43e18443088224b496c84d509a6283403c80a10dfa2084478895b03be26c2496c63d0d2e1aa4220892d13f609ac7e987851212167c4168d9f82ae525250bc4f50f861a5c3548a1726a64b6449689fb04d61df43c286070426007c006844112b6057c0c38d9ea5b30f8c31e801f002a003400d855d25b2284a9a9c4f517d7110470c4a178882586c70c44f58f862fac9a9854709ea14ec50b56298cfa19dc7d544f589da589c484882d190213d4352869708821cdc70f562787c64c029b1c3e508612fae3e1853b17d64d4c2a38a16a6a7180cb084a17942e19149a94a198c9e19b20efc3992c4e055ca4a81df03ca20bc0c485eb121628643fb93630eea186ca62562788861104223859f0b361dd430d87b30f721e1c2f585d5143151a6220844328d127ee496826b13f5588e27a8e1eac23110c29d844128d3134c9bbc69f0d2e1c329b0c3e31f0a3daca348c80941b3e147b593768f87588c50693610c7a5844463864f0cde14ec3e196258a7a281a5f5c4f309e22faa7e4cfc92719588e9b095c98882111c31f95c90b3658663ba81570695572622084472b914d862f09361140e58641f186a50d2e1cdc39995e518ce2834b10867d1cb9588632d8faaac3f1dd42d056198ca6282c2fb9618ac3b1a04637961ea6c34d84b0e865713260834b0f9618ac3b4d4c32096198c9e28329b0d3610a765874b0f96191419587e33a867b1f55587629d86212c3a28343408c6eac3b18f422084470cda541446387751f0a52540ab85a0a6c318f422093530c8228349b0866cac371a04b095619888219c4a8288c70eea3e147b5949519024e340ab80c12c2f1c9ca715353888a11049a9851b0e4e58560608beaac27110471247c3888a110422386450b32528428d87750e4e03043e156119ed63e1422093778fee4ddca4a560f8c5252821a6c3530699471e34891c6ac1b019c882560b80a2047c251808cac13014cb04507980ae00a483c560980520744148808ea93715cca4d92b2a423014c908560787ce3fc2227c6b7089d5806b008e431c6a12247144da7ac0e369c2d58e30ac0f16a42d38db2ac0b166c966859ca0d3) (ReplayFast.packedGroup 6 0x4ebc33192d8803f1a7c34b870d001a096c22281bd0d4a007c00a86a900360b948bc962d187a415ca4789a48f933f4c2f292a0888b11143e48429084e10dc09d956d13451f2600a801f001a006c22282df22f210dc09c813b0d2e096c0de84010faa521c30d87c91fb2258a3e4c01f0d52333c611839f07420c043e4473b837a10043ea940b0e0f10043e84445888a02849bb860726f111164e586970d3e1c3c22292f512c61c1c6fc4445886e1f342b144378e76235c2208443086e02849bb84d6886f10dc3528697088a110446c88088e771f344f1854711ae255c21b873b037a110c7138e3b0a5a35840958df491af10dc3e689e30e76030446b8973124658dc4bb892b129d25de21b88d712e6452c404492b92561f34adf89e292e74bd4717492b9196202c9a789aa91af1a7c34b870f130d1cee220904b0a3916262f8866c89a70f9c8e9443789a610dc4c389ca89a7283421bc697001a10dc269825b1ba1134e220844326ee134c35286970e7610dc23e801f002a11144e9892b18ce3c9478a8f350d7e25cc79c86070b1217e42be91db26fa1f1c43c81bf1cb6416446b8dc292e71eac77384291d8924ae35286970e7625fa410cd27050e3a8221bc4370f9b06f46f147c9883a108c16f963c8d1b3a341448eb08cfb14f42a08a06885b0f9421645198882111c0bb93c289ef041c27b44f189e613c46a341bd8a32278c2a381bc8a3306f429d88210a32077c29f89768a3319046a241bda09606f400684450882006c28c88211e160374072855f235d146628c8a0a8cd70fcc6b44519837a1a343e6867d2096111422087c90c92148428c962b01b2192c32f95fd0c0e19ac4f147cd8cfa412c3318a0b2c561f264e98e5c8cfb412c34681bd0f921f3433e87da8f9b3eac63389d304164df422284410f9a146434089e3125628044b995db1325412e35286970e713c2e35286970e72196c78586410cf6274c71c4f0b8d4a1a5c39c844508823eac29089d318cd25fe4e98f3a8d1b1a3450547cd801a1114220801b0a3214842ae80dc8d1b1a9434b844508821a343e688d98e7256223e6c1bd0f9a2084105864722963eac32f860a8f9b0f9c10586a50d3e1f343238fab0f924a3c3a847cd8d1a06f4006801b01c20f9c34f869708861104386895709ae07d410c468d8416584c352869f0ea2082c0de8697001a197c33187c90f9a1a3416282df12fe096c23e84cd0d3e1a5c386801f002a452c0df84431cae36d47328e331bda577c46c468d8f921a324b1c1df12c5255e34f869708860054006844112ad350e70c8d431c71282e0ef896892af1c349e5492b8d3e1a5c22184410e164dba404c6a50d2e110440487390a391f0e32394c48dcb0f9c21541bd8e2206f437287c32c5638ba3e1c0df13c61c4432f87c91416179472646e5837a1b942ae86a50d3e1d4478582c92366037c4f189570f86197c3e48e4d1ada179449580f11339255e34f86970e1a255a785cf0b037a1b9426789570f861f2470147c38aba1f0c7d5495798de1f1482546e5ac86037c21bc54713c506f606f89e30e2206f4b089624837b590c0de8c6101be158c72687c9086e3eaa0dec0df0d3e590c2b186970dca037c2b489e30886007c00a84472c8204c44ab91b30cbe17542eb87970379590e34f86971c6a51a43858e371c821e8c3e28e3eac8315a40508562ac7f041c8d94fc987ba4c024edc7731ece4da24c3cfc90886110470c8e27090638da335c9c31282261c4ed86350cd558f6352801b05560f52a7cc2ab29f158ee0c68da8abb718dc1ed95daac7318d41ee95daac6f15642aa8922ac6b12446854d8181e23602b19c899119519ae2f3866b0ee558c644f86689e673ccc20a4c2d8cbe110c22381ad18594b667bf92d8a6fb08349be495f83be257ab17c669252b4a54463562d881a198c00d93cc92e3077c4b8540b8cbe502a335cfff0cd558ae10586491f5558a62038663046e439c1ae80acac430e6c217561f9ffe56fa4abc5f10bca255a93ac53f09c249d2b0ec7051e91586e322817d0b41585e06092f18a7e4bc2b09c6471f5557de06c8220abbb1c9c29055c98ad238e2ab6c69f0d2e0054006930704fe1c3412d8cceaa771a5c3548fa10f094fa634b86a90f090d8e220844706c510b61cd842ca787191c2d0535384b60cd2776c3e51dd94c7e3a893aea5b31a7c354879b249710349a150538c924c7a7f3c48519893c2e34f86970dcb110c2208f0a84eb1b9413a4f91881a4f327b0c3dd1f213c2e38684d89e1354ec4634eed85ee0e6c199436985ee0e6c1fd83689cff1c14a584e2f83be25ca710cccd050e37b270fc5590cdd364ea3f8de09a8b1a9434b844508821ce428c4c65822246ca410c20b104131163ec930c93a71ccc4e94c359b4e36aa5f5c6590bad285e32f85d694230ffc92547118e222fac2468a170882284470e4beb942e110c2208e16942f1c442408499088628447154a138cba190c343497f8ace15ac32096208e23110c714847d0d3e1a5c38884411c86120c70d495b9e12123c252849b1e1524b632f862e921f12042468d0e8f7700dc77647458932346a36fce1b1c52121466145dd8ca20fdc73f44378c8e18c423e80df03be1a9434b8443086e11044bf890f0a8e51a449693790dfa1f0c2ae873712ee1ccc270864f1eb6387c7168c65198e))))) (q (q (q (ReplayFast.packedGroup 6 0x372608c8c851a7e0dd44d0800b0492004c00c833b1bc2372488a82e11306100c2088d45075934fe4d0800b003234fc06e91731bde378417551738016006406e80e11342091c009824528fe3784a4689bf23be0e1c4db4d3f848e091469c8d3b050a34fa6f0c20b1bc139b67368418990b32144d04d57848e092cabd4c859aae32126f0c3fb07ce1f7a642c1190016004c85e8c851306470c20880a3127a02046108de1137e4f2c1d64de187f6108c3ef4411873a0e7c4db89bf07e60f64a1a8410990b0464123800b0026092c12291151bc232140515115880a083408c91150fbd42f608c833b1bde37261238ddf048a372c12390570016004c1438cb923de42f405380a323ce47846d18df708fa07cc6f98df100ba16a46c786bf11f5355e08c82470016004c125824506ea51fc0518c85021f04640058013048a091ca3f80a7018200646e481190016004c122824728fe029c00c8285052637a42678de5023a043c6ab4dc99b920a346ea84cf1ba2043c8b951c381820464123800b0026091400c94991bc2029c267810f23854f2e20793e70232002c00980a327954f9e123824500f20204a3f8de1073a24f29e5c2eb19714f0e1779526a75314fc95650838f2e197c8418c3d08e94e863998a54a72b049499e866e935f256cad489af1a13243c68441e183c2525252dc19706f61e2c1fb8a5aa7134e2411452d9801e001496c538182fa3dc2199c2f7073a0cca795c4651e554df67098e0b0f4638329bcc65d1dcd4dde20490bea6df194c2a2935988ca14da9a7c18d0bce39e27c8c6631f214b862049170844b06241124f679ece40ea96cc65d19c2040c11a52a1a67a0492947c5e70cd9496e3868ccea4230c541d4400d81fe00328e4c3e70c86499c8e4841aa3b73dcca498a0ca3a71e4c3c786aca39b179c64b51c9aba2412c7c54f9b87ba3e6c20b51bf8cb61f6420087d2a35b055c7c29494904b07944128414a2f3197446051779eca3d4a8bac3d90c7a54828b8c65d217e003411b516f872e0f744ed4fa39f0a3dac7d19494a2af3d9481d51178c864c32866c5610d1528e6014828700aa28e413950c1813e0264010504b816a01040064ffd9ee63fee1e1821e9fe3491c9b6851c9f570cd492394e29eeb0eb46f749878396261a43dc6bf130e21ec8ed4f5980de405a79cce3f1ad6047c6654f35abb20ebc6144c89a92a32246404f0b8cb245da773c6410abe1a22762c12d211d3a86672879a9d1b1c6c05c84ea801b00347ba4e73801a581a717c00d2b753886006940e9b870034a154d69801a4f9a6a2c00d2acd349e00693ee836b00340da4ce1801a45d261ec00d222d30b600693f0970f00348e44a99801a4fda54ac00d274128360068ff085ab003416a4a0b801a4d62503c00d1ff528060068ffc93ff00348b846ad801a1ab2010c00d0041278e24b94a28113014c0e8808893a7405434d84ea939700ac2429210938746b44a749ab826250924d2c06922dd268e02391f2933b455c9284993932632fc2408cbc9327126c2478e1686db47341b6827a930f00a4029808e92ff2424416925a92f749f42eb49778792166a4b9c733176525c6032814d2176070a4b4c6c10e71258e033914292bf1bbc7664957a2fa21ec012494f80aa4e524a0c05518e64e54156811905cd24e609a90e292631bec23c4153807601940f380a4829f053c0a987d18786106a3e1c5491eb11c461c489da8b3315cc2fb85988d2f1004a63467d87a20f1c1974519801a0344abf4447801a03548664443801a4ea401080cf030d11062208a9907162a52220c391072e2e1a1b1c02b2701077e00490c0837b08141a781fc801b1a5c006851912bd037e1ed8fee801b037c335800c81bf037c4f181bd10e6226c2a38670837b037c4f181bd0d2e11040ef85e5133a4a5c4af41df8bc206f422181df088e05dc1b1444781be278c2f2897a8887037c4f186510bc206f40068443088e30b432f85d703123d4c7b2886b118a19f438894690a7618d433747118bc21c4406f89e3001a27fc34f958e8cfb197c06f89e32c5618d433796110cf916be2d78e288d530f64970469f87b6574a34bc7d10379003600685199f4206f434b86a90f0a14620dec1bd0d3d00360068970837b077c0de87c30be224c23e1c1bd0bc21f0c0de85e127d2060c1b141bd801a06f44e1492b8ab256720dec665037a151c33888d110ea3254b1c893892470e5cacd95be923b231c46cc5590ce1235e8df88c690130f7485447cf8cc213da3e6c65b0f9d1a7e06f89e2837b06f434f430785220c1a39fc4070fa91a9632f85d48d3f039c00687da886f03a4a4742b18102049200ac3fb002909761cd8eea803f37ac72f82b11ad5006e484889b2b7d00360ef800d12d100561cd922a801b191c00a800d086e3f6409c89d30d2e1a9439f8dfa802b4bd4006c3e70c8e106c0ab8fa126ee005400d800d01461a5c12e84370f9a007c00a800d014614ec4f1844308820dd42b5869f09b217844a086711192208c0f289a30102247239dccdd050e0a54754469f8d2e1aa43c284cb29891a367108ddc888b39cc346828519c1006e22284370f9a100450583e7003610ac505953b0d3e1a5c386800d04b615a4324841b0e2a57bc00fd0ad1345006e22287d1003e1a7c0de801500360e7c874873b0852043c16b47d1837a) (ReplayFast.packedGroup 6 0x1de6ce8e4b03b220fc03c818903fa01e472592471bb6406c6f58077050e1bb42578a9b2166128471f501b9ad61bbc03a90b318d338c44d3c5271c7d20fe4d3800500da37ac41f91f31bb5269e4d392371bb5269e6ce89a71bd6270e8878e00934f269c71884af24ae487472f8e3f0eaa31a472d49a79c024354665828700661b1463685151c7e04cc91c84c11a92269c4e1848f1c96406c72d824f107621148ec82ad0ad6044433a800722ad406e26081332049270e1438055011e00bc3fc8e5b2216001c61c49a783b2240e90f8e4a8a2b380486a8ccb050e145424581190256253c2928d490ff6397c81082c91bb2093c72d483f9c0243546658287005201ac0378db31c622214725858f0b1a367473181cb028e20fa3f1d01b1c6114564e18e550a2a12bc71889c31caa1b14292906d1cbd14564e18e551c024354665828723c200a402a86c518da29144d381211a92011405a851508c2008428385770c5e1f8c4818e3122161fe441d808f2516392c2c791eb8b1a36741288e62a3c31b1424584a11c62486c72550d580c604bc8f049c39c02270c6a480b5025643543ac8e5a938747ac66584a30242270a8f5ce0100c604bc3ab8e5f059247ac2638e4b1c021ebc7099139a2723992a62c58d0f56398aa53ce3f1d1e397aa52d0b11c61528e420888124993136373806118e2211c4438273189a41f2a34c7531cb5512e3d78e4aa7f704bc9f8c7af1cca47068e08e12a7cf1ebc70953e592ae0c1c6a492bba0963672945c1d903a636748258db2a35b02e42818842a2cb082c32f8573220e4a5a479c6350efa23cc7e94ffb846a08cc30d8ffaa2af11848a0c50b09fe41d263bc02b18ed43e624d9140a1bf002400281c2a1a71a04265860aa17b15b48da4faf8cbe3eba84bc87311363d6a826c3db10d621b47b28f851ea6073c10a4453806a114a487c48f121d3ef614b90f8936312544d84faf835a434a341c63f0d05239601d88e49e1717dc785425d87f609722ccc63f0b313cce268896295330f3454c4c4980de3122746c5091d193a3e25b916484d308fc1344c17a926305a159c3f5056538861f48e209ccf0e149454d9f870a4fea2e9c6630ba5355e32f91d30fa534fe3ed903e801b437c00691b2992f505c9954c858aee166a4fec3f10c1a184429a927f114e0ecc9b349f99e6619b24f6d1571189275e17e819f212d26de0cb8db493131584304908492cb1a9c3508d3e929b3ef46f549358a92399a355c327074d0dde32d87d4866f151caed432f8e0a1d7218fc5e3192d00761bb85f7126a0ddc4b2831f003a091c12586ab065e0cdc12289bb07b60fbca6d91ad27e11aae4f6824704960cbc19bc3c3066d007649a83770d32002c00e86ab13110cde3cb836a863f24d41bb869900160074355898906ee0c7c3c386590c7e15cc78595ff129a41342cc431f926a0ddc34c800b003a1aac4c4896506ee26dc1f68337063e31b43ef49b786ea0f6c20a93f110da1dd47c293e7292926363ba93e6866f24d41bb89650d32002c00e86ab066e26263c281871ee10cde1ba83db049609143cb831f2576263420a93f110da1dd47c28d9f066d0c7e18f83211ee124d61bb8965126a0dd44c4839d136e4e043ba89cf87b64fc24dbc3ed268626324c4c6990d561e142ff86590c7e16647b881e925662534aff493586ee24d42ff86990d561e14350870d0e2924d6123837728960f0c7479343131a2594122863d07b6105c8d694a686ef0ddc4b2893513120fcc1f789b6938f3e1c9c649b793764a744c1498987b61a8434c801327e23e943ba873313ae26dc4e78ff50c0a4f9438589c70bd21c0c2328f26926b0e544d04377927a25941bb8397081e24d417586a10d32091c0058013048a1c340518cd1134124d620686a10d564a24a3490df0f360d741718dee86ef007400981bf081e27f449a83751aae0dda49ac63d07b624d448587bf217a32141f989db2a4227e249ac3db10ea20bc9b49495126a057c4c449fd93fa52540ab94a30eea1fdc485887508320e5c49e49fd803a004c0df840f048e3ebc1ba957d13f9528e122833506ea0f6c49e89d713b6260a8d6c77510da46b419a43318abe3732197c24b048a0cc4b0c832ea90f197411b544b84960914a25547f90e6226c50c54698d4e1a84944931ea89705f4197542b8c6a3e4e1ee838b1f2550767ef95aea81f179473c540b8ca240f29fbc63528c54fc6a528414a7df17ac3c587b4a577083495d498d87e60fbc4c646838cb217dc34153eb8ca217c49f4c6350cd94f9e0ab8f70a79718d4a5352bb881a1f7a955c7870f6549de123818903160dbc4dd51c38b8e182a4a4c41525761eda1bbc377129127f64df89ed927a0df44dd494993da27f41c48948a2e71944a0e51158af6441a85ec77d131140ae39989ce9f1f15843a04de18d421a6412382450e1a415a4c9c2470026007412581bf27d6070a36fc9930dbd373632092aa996b577c65a8de9050e37526e4cf851ed654047c78dcc9a7f58fc3a880e693e303c4a25494d8d42004c81549438d4e006433a927686f3156c341437792860de41bb894c9287250c1be89f09a77156c3454d3981e6358264dc6352b5d26de3be89b6990b1df44a14411990a0464123800b0026091400c89a11a7e0dd46e480dd1a7234ec85e8287222a326c4c184110145)) (q (ReplayFast.packedGroup 6 0x35ac08d8d48806b130403b805f1996009c711802f1b3a00d4700910f1ad6014405187fb1fc6131a051d13b011501de02f8ccb005e36740eb81cb1c2640a46d9405f804e388c0178d9d006a47f46ed805f1a92270c6b580af270a38fc279811d1c02463c72f80cd100621f43aa917d186e396a02fc0271c4647f46ed86bf00ce40cc3778ecd08060cec0178d9d007201dc8878fb1059604a416a91e7233a028c718847d09a2067c7258db300be093a03bcd6b00ce01dc8948e30849f369c47d40779c0214b48c78e5e805f1bbc123802718da01dc2d2802f049e332c79980671d9a00ec8c48e4b2066100c6d3814d03ce239484a835f004227fc7b982a50c46186c31283d5017e0cac221424f8a2a13146d9802f1c7e148c7098e01049e57847324523804e388c24b81d1052221ea262c0770b4a1bbc03884c51fea38c2262c9a31bb640a47098523004e388c0178e3f092e00ac03c824700ae4f9479c808d096b31c43fd402f80ee1bbc0138e230b82332c01784cb096a392c7188da700ae40a4709852321f240c4731402f805e240a129d609052220f2017c5c11996009c71180770b4a243471884850dde446c72d82471b4e40a4a0a8e131346131429181dd1bb635ac01782528b8301dc2d28f33099e462472585a31b4d01de03b84c10b82332c267960c8b83009c71190291b66131c43f88b7243e392c24d81d30bea19947008e6508521f6a263c0271c46487c8778e4b234e398a260ce3f098e56ac90a84c0898f38fc700824f858a397c3aa824e80ef01dc38944c5898e131203bc0771996384c23e85c11c6212e472589a30a46376c4e180271c461afc66581dd1ad6014463b45c180ee332c70986ef08c61704ad59033282a09f46b58db3268207444d384cb0406176c55c80fd151917064e184c71ad5148e14885159346376a263c52d1cbe0b147004077848e019c01d903300ee168c0a688e5099e12f401081011c7e13068f98e3080ef01dc26784bd1c7e38c429389c31ad5093e8798e5a80ef3ccc72580271c46131423184810bb62f32013c0771caa009c6658e0121aa4092013c02700ee39542c7824f1bb648d47258e130b2e1eb4731424f80ee3954a5280771caa093c14384c0849f01dc72a824f098337ac4e1910b1ad5093e01380771caa163c725848f098200a40248c6d110a1b9c6d984c71c7e48e461c84ff1a92396c2ca86b9049e00bc41d8a3920f20724422833b0232046c8ec8d6b055a08c400b44c78052009c03b8e550b1e145472544c18052009c03b8e550b1e392c3628049242e118471884c11c7e131c6f582870a2b22146d985271ad601ac28a44c780ee3954700910f20361f8a129d04b1a9109467e58e0080ef009c2cb8e6300ee01fe3d48e4a80ef163c013404fabd236ca013c027009e384c03b94c51ca9013e70080771caa013c36d84c31c61013e02792471bb5013e013807f1bd638041178ccb00ee39541288fcb1cbe013c25f86d8809f380403f8deb004e08bc66582511f96397c03b8e55052a013c6a4851728d1094603b8e55052a3674013807500e238c46d98491130e1fec8108252845f00fc26381f92349013e02785231cc5013e700807f1bd6009c03b8e551b3a094441d8819009e08bc23e84911c623f84893890d222636ca027cd9d04a221043fe823d00fe37ac700804f1996261c0008e651b660724214915a80ff08fc9238ddb00ee3954144807f009e332c02a8e011b3a148c73182511076210442287fd04e2253c15681192271148e2c68026809f367401980271c0200fc263858d22d207e48b080a9127226a47318d6b1b66013c6a48251015e41a203fd2471bb6009c70080771caa01fc117cccb007e08ba03fc47d00ee39541448261004e380402a8491094638c471f807f000e00149b985231076211413882ad2432007a291d1eb004d094e128858d1cc501fe6158e5b00ee39541448d9d0066009c636807f1076211413882ad04a61d4c72f42538de61d4423986930b82455a117c47d03f202a4af680691c7e1224718419b8eb238fa013c0771caa392c1298e13045e01dc72a8e4b0336332c6ce86b3052a009c6f591d70a45009e03b8e550336332c14a8e01004e38c41298e131b3a392c0ec84a51fc201d40fe8fcb1536397c25586d98eae38fa261c6dd0db237ac72f80751f95094e03b944b1ca9009e72580771caa4f9c03b8e551b3a392c0cd8ccb004e08be6ed804b247e3142013c05703b2129401386b3052a475c047419b9c96380403b8e551b3a08bc6ed86b323c2269471887af1c2639942618429110e22244469021103a212c0cd8db303da456c1d58deb06760a24875419b8066017c2d4819b06760e941818252898701dc72a86db007e38048aa8db323fe47bc261812f243738fc8f9c5271ad5413e8038dea934b380401f84b1209e38fc03480a7134a04bc3798d6b0a52397a8f0c03f1c0201dc72a847d091a127c7188e3f209f01a409d80a6845f01dc8278e548177044411780baa09f392c9f3843318a31ea4731483f89560ce2262d0071c6101de262883f1ad61b1403b8ccb18a2132482791e0a04b35ac6288e310d8a13248124077907e01dc3f1cd6b0d8a1f8c260904f2162478672f852d1c611f8e6b58e3f0a4e1f8a03bc83f1ad601dc6d980731c62442e4d386c509824096827852d1cbd) (ReplayFast.packedGroup 6 0x14946b58e3f058604cc0369005050100d670088470ff600bc66580271c46007c72a86b1006a392c1a487a90f5e38c47318e131cca130c214805f248226740e481d31b3a36cc1938fe1074e37ac19d827280bf01540298deb1fc236ca01ac7fb004e388c0178ccb0056399401a81c9011e015402980571bd636cc4988e3080b7007c72a82ad058a31cc6f540358ff6009c711802f199600ac00f8e550dfe00d4718805b1cbe1d5c71f86810c1617146d9805300be023202dc0271c4600bc665802b003e395492b8d6b00a2582c04680771c7d00d644387fb004e388c0178ccb0056015c236808d0b4a152c30586811c7d00be700801f1caa00bc6f5918f006a392c3d78e131cca10a43ed865b0fae11d41a993c0806b00bc6f5805b1bb6019c8a18d9d006a028c7094035806a0224718405ba412007c72a918f02761b6472f4035a09e00be00f8e55005e376c01e8035051a384c2198e6300b638c403480a903f201fa02dc0271c4600bc6ed801f1caa00d4700936d1cb6016c6a4844f10f2416401e828d1c2647fc6d986dd22aa392c044d0e322d204ec90d405b805e376c00f8e55006a0a3470984331cc6380449c807e806b00bc6ed803526da396a01ac02f1bb600f400f8e55004e388c3ac8e011c7e57cc09d95ed135638c452280a71ad600d47f1844f1a922d24ad191df04ad00d642380f323b100be00f8e55005e38c401a8e5b0eb21d4ca534035803e39541448e01005e38c403480890e4e00d472587af1c2639942148b9508320f747c44035803e39541448e01005e38c403480350112398c4238261228636740518e1322d235ac02d8719060d028e00f8e55004e388ca5190468113009c711801f1caa1ea46208e4b2286367201ac02718e2388a017ce01004e388c00f8e55051200bc71f813b18e2211c88f91d8805f380400f8e550512152c522812f23e5007e00f8ccb1c0202246ce803b005e07cc46e8d6b006a4414af6806918d100d6700801f199602246ce803b005e07cc46e8d6b099e12f4634402f8112367401a8ddb2276007c665802f1bd6009c7118e13050a02ec72580a3097a38c46258c4d1b65028e01a8ddb005e37ac70982850112367489d801f1996168c05140bb806a376c0178deb1c260a1400f8ccb0112367401d913b09a20dc4051d2251b6502260178deb006a376c89d80271c460224709828523f102260178deb006a376c700913b003e332c0138e230112392c926887920b21c4c26784bd1c7e38c4293907d1ad616946d3852500c604bc0f68e5f23de53ac08681bf0592001c1aa82312799022600f9137199500d600f8ccb006a4e1471f4035a45e1ba472f801f199647942928e30803f009c711801f0936125c01a8e4a803f00bc6f580271c460224051801f1b3a02ec9248dda8177015435f82871339007e00f8e13005e37ac91a8ddb050e009c7eb8e228147009c711802f1bd6007c70980a3246a376c1438fd68147007c7098e5f0146396c38b80271c461adc0178deb0dc2022402a823f087236744ce9251050e21e46ed88d30eca02ec731832529dd02ee04480270bc24dd2051c0890bc2007c709802f1bd6009c05182871bb648d4ab4926a8147022400f8e13005e37ac02a80271c46028c6ed92351b3a267435d8e63064a49aa051c02f1bd6397c3708089003e384c02a80271c4600ac63686bf1c0226746ce80a31c7e02ec6a486bd1ad6487438e81331c6222146d981e900d60b9417582ad058e108c13883d5109246ec44595ca8177010491081390a220b9476283fd27be0382051c089005e37ac02a80271c461afc4ce8d9d1c021b840158957244635246b5812b05964e7417240899c96380400f8e130e2639942149064806b487c71f401f805e37ac02a80271c4600ac1458035003e211c4248fe30ffa41ec0478e4b03ae02ea01ac0891bb6009c711847d090a38c43768114803f00bc6f5828b00aa009c711802b003e21e444190590ffe41ec047808d1c9607240e88119014636cc8628e3120fa1694641401f8112376c0138e23003e38c401a8db3218a01cc725901d234e38fc731926b065a36748ea93dd09e6352201ac0891bb600bc6f5828b00aa009c711833d240e09bc37082ad1cbe376472d844f27ba352200fc02f1bd60a2c0138e230056007c44687ff20f600d472580bb9b3a16448788e62814702246ed802f1bd60a2c02a80791e720c1c2659254802f01ac05d8016803f00bc6f5828b21d60cec8ec82ad119e36cc83e85a50146396c6ec801f275e4512051c02721ca388a044c0271c46022425a80a2860f37ac72f801f244d0b2e0138e23245213b40178deb1c020154015895713c6352472d8041226657ac72f92231ad5028e0178deb00aa009c7118089060e36741458375005601e483d9609011e02347258db3039204648628e31014638fc79c93e5132631c42d2888720f9028e0138e230996028c918824f8b22398a051c8411102478c9144089805e37ac14580271c4600ac23e84850936125c7188e4b1c7e1bb48628db31eee398c91888410ffa399404480778d02017e08c856a806b1214af8402f804e388c0178d9d00be332c01a8ddb1c02443c6b5805100ee384c89d830680ef130401a8ddb00ee017c665802f1b3a40a426390ef1b6621fc7318147102a31d201ace01006a017c665910f27ba))) (q (q (ReplayFast.packedGroup 6 0x1f9445685b10f0e082421e843f10ce24243f2886d0d660f741f994630f421052359d1bf13811ac63188603087210ec32d86851c5212ac70d46ad8ab6426a353c43f087606342d946a18cc24aca0f2c081071a079234cc3e51ddd170630186868b470b1c11d45239e0234cc1458ea88a3310f421f87e48a2b0f8c614434b8c8a0d2c3fb815712122e0c8cb451186fe0e141bd8abe89e30f747db41dd86ca46f405f4115822a0772263c16706c902ee32e81b5046d00de01b80ba829f082c0a7862e898b0a9405f44c387963e32260c1292919009e364871b03d1002e0058026896b002c6ab400d80160032228c00b2095113e00592d8888f002c841444380164302219c00b23a5108600592e08823002c8b843778016476a1b8c00b23910d96005844686bf002c28c4355801639ca1a9c00b1c5d0d260058e20867b002c3b7432d8016349a0dac00b03690cae0058ce0860f002c61e42c7801630b2128c00b1529093e0058a0c8497002c50542498016281a123c00b1401091600588da83d3002c35640218016008205dd24d0d7e47da005c9a100163782051c6350bda193c2a0962e80ff1f6c76a405b825e46ca00ec01d1d4a0a1c697401d852a0a24674400b80b61a9c3508699048e091400582df0ea2007403f89a10112028c39c870f017640ac3aa855d1042374203fc01d0d4e1a8402d800b05be1d4434c813b025e1ce403f8f3b1e9a14a46c5407f80b6002c34c86a70e7204d409d801d0d420b7c3a8902b00fe147c3128da080ff1914815401d8d4e016c00586990852109c210807f0e7226840f4813b026a00743ef41e98d321a84123824524b5007631683cf0a3e40aa00ccf672071004e3828ea51a5e0a1c741400b937e094449e824f04a20b1c00e83dd13060fcc20b886b1eca1dcc0f482470016092400980190cae40ec81e82290456062412580e908160b746a287c5075a49da125c247049627944f5840727550b2e2a3874b01fa27f4ab2424f849e58fc02d426f8c7a544a127c6a70d421d4407386990e721f6c331820d00b61a9c00c801d049e46ca128c26f04a209bc163c9df130609ce2a3963884e318dc1ed9097082d09be02d801d0c864cac3028139213109862a386351edd094602d87db12c9093e099812b22fe41142c7914d2b9e13aa0f4c6430416196c02d8689222e04e44a1857f208907762788d4083371ccc7d241159a8613c4b11410f9cae0a246f640bb848e09147558e89050e34d2051c247048a3ab474582871a6d022639d8cdd1ce20a3c743407f8c421f7a03bc6350f8501b60788f7880bf102c1bb405b85d6004c00c805f18ca017c02d84272a2d017e02d800b00320f9c06e84270846246470a8d4b021e268202dc401123210443ef8c6f085226ec62a83831341015e1ae847480ab1f6c72e405387163d82027c6351f35011e2b985f70bb100d631083d4805f491c023859e804f281c8014025a24e3a7a00fc36506be0f52000c0271c46007c72a800108fa120c24a849d1c6238fc66580251c02401caf9894c804b007c72a80271c46000424e8ccb092a38fc2418e31004a376caf98e00804b0094709800108fa009c711801f1caa125471f84831c6200d424e8ccb00d212647258e01200e04ec6f5912d1b3a411c41d8845240e013a012c01f1caa009c7118001093a332c24a8e3f0932392c23e81f92bda3802000c0271c46007c72a807f199600ac0008e3f004a1fec7f18c33209213b439e8e5a804b007c013807f005e000426e84d71c7e388c665802b00ee3954b058d6b00de009402a8deb0df6014a012c01f005e009c03f800109ae137466580571c26388c72a8fbd1b66171401580771c7e582c6b5808f004a07240eb8d4913264aea02bc07f1996007c01780270002135c700805f1c7e39543ab8e5f1cca10a402b87f9108a016c1714057803e00bc013807f0002135c71f8e011c46332c0158077011a009479c8d4900de4772000ce01004e388c03f8ccb005601dc0008e3100ae022404681191cca470403f8ccb000238c403b80270112007c72a802f09b257c43d5824f1b390006700801f1caa130c0138e2300fe332c00f8e55000201b44234001805e12cc725801f1caa01dc03f8ccb0f52398c70080a31ad604cc03780890176352400081c903ba074c0ec8e131b66367402f83271fc237ac6398273055a0cec0888113205a001c11885cb2562429205dce0100fe332c00f8e55246643fcafa8dea8113009c711807f1996007c0448e54814700bc2598e4b003e39540138e2300fe332c607807f199601dc00f8e55004e388c02884511b3a1ea47318e0111061ffc8ac92411a9207740e980411c2636cc732923f1fc210a46ed89411bd5022603687fa80a7014c7fa85c51b6501fe700801f1caa01fc72d819b005e007c0448e5480ff00bc00f8e5500fe38fc044c4cd02764fc4725407fa6da376c03f8e5f231e37ac00f8e55004e388c03b802f0e32398c3d48c411c96367425d8e310a4e31346b5812f21c24e6203fc01f1caa00bc3ab8e3f099a12dc7258e3127f614b46b54077803e1c1472a4035803e395436e904e805f007c72a80271c4600bc665803500db3f8c6074035805e332c00f8e5518da211c7008035052e0a3c14a8e131bd6376c8038e3100da397c128805b001e0014965920f24860d32036cc6d0a5a) (ReplayFast.packedGroup 6 0x18941b281dd1079223e081934090f710fc21e820923a1079643d818d03ca12cc4ae48858c6a13ee1ee84fa83cb21ec0c688410c9a07944428439087e10f431a83dd23a213ec62b8c5f039a163c6214885831243844c845b18c6a50747e944fb887e10f44fc83bb23a10d561e880be83cb0f9c843818d0c9a10e421e81e525ea12cc4cb86470c663f6406085b109f507960ab8189031a103c3268355234224543238fa11fb2262c060888703ca221433841e59192208c0f28980910f10e421e86330aa213ee336963309f50d561aa806f087210ec70b858f1c5122164cb899125ea156448a487f8cc61afa43dc841087610fc32685b3115e23249f44879903246ca420c34913c120f61239124904318940ee4819820621ea35fc3e707fe0dda2d8c3490a7a267a259c18921c10d2625987f90c7e1afc21f843b087a196c6f191bf0fb21d0c3c386890d0e14ec2f083490412195c2d8852f12f2228431e87e48693378c3a186bf06922064504899b1f1603a442048198a7646fc3c38de30e8616c621f843b087a194c29793450b611ff621f843b0ff91fe63ec91170c8644f433a8643234649a41058de3235a453239dc55f21091b86320913c8d7f1af4259c4b313811a9e27281e88a8b10fc21d873a8967151425989d08a8b196c43c86410d4e17842f486850a76157c41e87f90a8a24a4489924b0c7a1b8448a45458cb6190435385e10d0a157c41e881910f217a42a2853b0ff20f747d786bf104221f643695d28d7f211435f895c9033196c43c8703069210e421d840d0ba6385c715845b11191fe643c85f30bc20d2440c892f12221afc42287f910da4d3434f894a907b1a9c43c85f3127e196c32086a70bc21a142af88790bd2551441e840d06a6325a41ec87d0a8b266c2a289288d4f196c1ee88870d4e221441e46a7910e261432d86a710fe0e5c1c58fa10c0a2512353c8850d4d221e43c87030cb60d2420685d3110d223695e870a908310ec21e8543108214cc7f4888e8ba746cc92b85d29113157c85d4887887210ec7148e171c564af483746a78bee1a9c31e86e0907b21e432083490d0a157c41e87f9922a1fe449b488590f21c0c320843b0c0a1a1471485931c8521fe1f9887910fe1df47d089b890ff0f7438187b9271e23e243ed165265521ee07f824720a521e61a489c890cf196c425c6412bf21a12423d4450a5d21167b58f85292a26343fb4841887210ec3818543094d011e32c8046907b0fcc21c843b0e06150c2539367112520ee124802108ba166a21ac19726ba10d42d945458a8a1afa410c6bf131d1fe60e487f8903b11cc80b8691000a11823fcc5f30ff11afe1f986be903317a42f989549007175c37b83388ff3046421c843b0106330c70d87f91c511afe07886be8d4f25e4353892e8ffb146492247f9807e01a405244b38a7e10e421e84b28d4f195435384350ee51f8e20684108dc30f741f98209087e10f432b886710e6105a356c3dd0a7e1ab21a4c65b1f1e0d22356c74b1bcd0d26370855b0a760d2421c843d0d5a2494259c3dd0c7212ca356c6e10ab627441a483dd0c721ab23efcf8527f11ab621c843d0aa612ce39992d686e30bdc1ce92a4869711541a58775261e5714393961520810d261a486ad06e210e421e84b30a76156c35b89248e77146445685b28d5b1584259c4b306921ab439d891486e31ab44c287df06920dc436c89128fbf0d24356891f13221b662b084b289f31dd43e08727261d0d261a486e0896719743a043498ab614ec35683491bc61d0c3ec855b0a761ab421d843d0966265c1b88f8b12ea03a4103863d0a66228428c86532506283a259c53b087210f4259863b019213ec44c890707c64ba2259cde30e861f6429d86ad09f2257488b8439087612fc2598f0e89f310e421d843d1f1603a431c87330a66424c27c43498cb610e421d843d1406264431c8733081a13e444a889d11323fa44178907292e25bc3219493236603a4299874b13d204247e9834913e51afe21d843d0cae403411546ad8fbe15842ad853b0d5a180c35f89250cae03c47bc8a03222e1b6235fc7df0a76195c35f47df8d5a180c3454619841210fc21e8619107208a2387c65701e239b2356c6570d591b6e32186848d5b1f6435687df0dc2082421f843d0a76156c2b089250e1e1b6a3efc7d90cb6180c37f86e10a761b6c07886b08edf18e43998f9a8db71afc50146b187e60f741158f65072e45b21bcc64106f11ab635886030d5a1b6a3b2c64121311b6e36d873b8ac21b8236dc6570db614fc2a589248db71afc50186db12a11afe1048439087e10f431c88a9112a4b4a358c65707ba1ac4301865b0dfe57fc2b086bf0c723e64492470f8c721ccc96e46ff8c824002374c0a103f91afe1ee8209087e10f4454886b11fe4da43d694628d731e5c2ed46b381420802358c6b10d66195c35c86bf0dc318fc30190988d7f08242ad85610d7e18e403689248d7f0f7421f843d10ce2424a318fd30eea4c04507938113ed1ae6104843f087610f432b86bf0a76156c2b086db1406247c31c86b88db7452c36cc6d90c7a18e44ba46d9841210fc21e88b90fe210ec21e92fb0a5d1afe31f913d2176281235ec7d925051ae6078926d11711ade39988688d671ac44aa8603087210ec7148e1b095642ea358c655041210fc21d843d0d62)) (q (ReplayFast.packedGroup 6 0x25e20f2c1e519111f860f287e084d30794134400383ca000a3f4c1e50fd11f760f287dc917b079445e48d583ca2352347c1e50d1d22ee0f288ba91a7079446947e783ca1f9a4b2c4590b3d25864ab8bd10c721ccc7cd83f11751255e556895712ca24ac4b789610dc3156c370496192fa295c6f1874316822f34078896093031c0c3db497d8c8219743ec86890ab62f34381955092f32d2c5b380f312c125d60419466822b04546a1496f94ae25b6581896ba30a2f424b3c63f0d1125862ab896092cb255c58e892b14ae461460d865b216a306404185570be6259c4b2946092cf02ac66049658d0202ac661495d8ab625724b0c0830e0651c24aec603069525667af8c8092af24ac3fc8bc692ab1b0444649519c4a253e3408e1a929718f491d492b929624ac3d08a569297252c5564387958a0e1c54e494d87de2fa24a5ca570ab2248c4958bc6927b09449d743bb8c9e17c41dd492b9256295c49e8adb0cc6252c35f8b24929709aca768c0c927b24ac33186bf14ae15643278077118e2c0caae8f85230a1454a828c81292a252c39387750182055c49e894129c5252ea4b8bd09273137c49c49458892020c38184a892873e147b58c81292a1fdc9c680c102ae1dd439394e32a52250622a860b2b3d1ec63d8875320b524fe9e98ea0927b295c5e88077118e3e146408939818254a249bd4ed181524c61f095e489f313e43df492fa07221cc44d807692572f5452b8b41155a194431a85590cde2de44658081287d249e4938ba8925318d494a93ea924b0bdc9a447bb9d2e4af438686c10d861b143638e991d363a5473487330efa1eea029c77d00a5010632192670836010448fc405017602d485f491b8cae1d2c07e903b1233402c9d44915872e27e2489c3f1206d24467ad89039f8e231a47dc3e505ee0e6cacb48b39f0a3dac45948dd87f2151c07e95d891b721ac46288ff082a4fa43d693f6919b196c3ec90ae9173044c6b648b383ca0f8c31e9495042e4c040a3802d241922c60b794ce913b0f746f348938e06150c7a848878aea53ba442c6f1226921ee3818f5090831bdc43d423b886608ea28cc64f2bc907960f288410c6e081c32785192bf51ace30386b290f73fd423d886380de464a410c3db29b51ff61ed81970caa4e220f2c1e510811e863ed82ba89f70ffc33084fb142118662ae95028bbf0f64ae941e583ca259a2bcc0d301b6008221fc4550aba571428d443d843a0f0c9a14439a3261a8403780bd058e04420f2c1e5087217c449f400d881a003221cc1e5087e1dd421e86350872087499583d701821efc4838899119910fe2f290b713b110f68a589c1043a0f5c0bb86350bc210fc21e8579041219441f9861911520624435956103fd15e610e83c30af24d0c4c24579843a0f0c99585792a8a034c2f2899b0cc60cac11b45798bca283a2a2c21d26560f141e180d5019e22e229cd05301b21924aa28167104110d633085730c8e082c11a8ffd22a6092a1dacfdb08a2468a1a4c6470ae610d20f2c34903ca0ed211dc65f0ae6103412593af047655242ef85f924ad13ee2288236886b17e42ce43b5876a27621ddc38507de27e21dac841086a0ed44c2891b21c206dc0d891b306ca03fc41e43b5908213ec1da855907763e844c543bb8c6a3f4ca6e8908876b18d41da8fd31212226c46c43b5881a197c1dd86350cbe082c21f843d13e615cc0c182210182193c3e191d1110e231c1da8a031ed65064a7b44fb8cbe210429c84fb06ea0dfc1cb85450f2e101c2bc922b13163dfc4a24579837206b449b45459f4227ba27dc64f110910eea0b8fda87770f9c1bb416d8af206c40b6919e8693224c1a4897d07762574328887a886b194444e43bb87760d242a3897c87770d244be8671118a3fa48d980e907750efe1ee95d2877710ec21e864f0a6107961a4843f087607943d0897d0c9a10d44ae866321c23dfc0c4896d0b6613ec45983bb077e218c3c583450706258221ac7a1086a25bc200820911b60d244be864d03ca10fc21e84fb0312065c4b6839f0ffa22a43c388ff24563f4c4b544fb8f42236c1a4897d0c9a151221ac7a1069225f432688b1086a25b446d840707e610fc21d8e790cda13ec0c488c506ea22aca19878711b922c63d0895d06921e844be864d087e10ec21e90e12366062407485b311621fc42a3853091bb48ac1c5896a91b71e84449c3490c6a25f23d0c1e51126452c42088db1382193421f843b27d213ec46288c711563daca1987a127ed236e1a486350c722852467c19f03520d9245cd35b115a0cac11948b7915a3fea410c21f078622b41198ffd0346208419548ad820603fc010489383ca21043268893113b082444e4893a2962104326889313220f744564893aa8a224c99548ad8c6a10fc21e91d107763fba21ac43f087610d244ec43d087e18d48e8489588120b1c119489381a612ce19590e083cb07941a489590c6a12ca29cc38b125512ce1a48959087610fc2598787286622bc464864d0a8e19a2259c5a50966252c44981890382103429c489386922564326843f087622542d98197112512ce1a489590c9a101c29c84b310f624da44ac43f087a22b43f282091127438449b453986922564326843f087610f42d98545116208243f889370cc64ebc7b9874301d214e20eec88f080a191c1198f73035e) (q (ReplayFast.packedGroup 6 0x39c86c8743118a3fa48d88d268293081c270864f0c66436446288c711523e147b58c81292a3f4c3fb80cb029205943bb88170ae122de125823689d319842b984352562040c096883c886b191c330843501aa3ff20b6c66102da13a406a80cf115a092c11a44e98cc205b40bf88b7049622b4274421981d2349a0bfc3e902fe08626acc459009913a67b983cd13d63ff2154c4e90551355e1f182169a933bcc7a04c5f98be10a46fa4d4587c657926a1c3fb2c4135062a389d88bb717e42ed4d378ad234d62a38df49a4f193c95642dba3720b6a685c6352b79341e7ef931699eb1334265959899db4f3405e8b4c99c31e5c12e4cdd9652502c5be4ccb8c36435a644c65f28bd320e26d84d50d8a41b263bcde52a123822639c6c521e931c61ff913f269a0ea421540a58ae64dc40528c6d80ca01a49594b079fa62c1a634c2830bad319667a8eae931752644c5828d28ed262e6ea82851bd1148e291898b1a0e0a3c74e4c5f9c6e38241468de4838b07146538cbb03b6330a62bc61b0c4a1482628ce0919820a2c6f24c4d894a12646854c4b83620c02607cc0f1cad310e07e8a388b4719840d385a293db27b47ad4c4181e203cc5a34c3d8cca151ca924c3982fa534261bc171299d27be3c189ee985b15cc2ea807321a130ae32784e10a7a14c260fcfdf1eb5306ea5f961929a130661ec8f98981f120c7194bfb8bb217540d5916297f346cc401c1a70cc2200c85c4be9875a38525cace271c6e120c2488e19007e33025c1c45909b12de601f90ce96cf2d9c5bc84831fcd2de6715849d197d2d9e70b8e1d092232f258ec03f009207f258cc3dd11b52af61f99510953b1f6c7264a958c9e4ea251cc6512ac5285638f8a09817a13aa502ca090a2314445024a098a222822507c7a51c6d28360dd81b30041282e3328d3e94130e5c1c58abc940f3ec44ff4a05958e0e445fd4a03870a2e32500ca01252d0f2630e920486934d5c1e4834894034b3485b49ff85ee0dca4c5c98b0a4527f62ca851a93634cc44d896351e0d168e20485a293ef19c499e812693e73b7c68384851dc127be22d8f3c93d7187c05f49e991a221d4a8849d1835627424f2c1ab0bae01a40fe49e38cc210247b9823703620b1a1a1c38306852786131834093bf4b2c98c869693b318d4327874b0cd256e47e049d18342008227ec0c109f92726037802093871c4c77149c18ab626fe22a860309a90e1e1cb83868fc301f43f048b18aee22c24ddc8d110ea54da4dcd0a51b21233632780f310f71d2c9d441f7aa56049a0a9c3df042d048e43d812302a623340fb49a98c0a4c324d3c6952305269632086790c5d268e340851c930b01940e341f783ee084c52b80e30e7a084c4c289791a8d267e393943092bb182437f41f79606048c43d81f702a5233632088cc90f7048c0a9895d10f52676302896b88ba167a4aeca5712d625745e3496ba53a2f1c4d18353133a25ac1ee91b301d2196c20b887110161814425946700f2196c42586ff0ba6117436f499d87ba0d4c94e865b133a551458c854b07de0dfc209887110de238c3f7860508ba05ec425859f0e061dd43b094450f65267694e899d1646305499083ef133e302a4ced29d133a268e1f78bbe933b0f7494e899d16324c041bf8850933b4c844cf8bb4931b1814aff496d8786505a43dc99d0246054c5e38a5710f6044c4c68f7c90f7295c32d896d10f618f432083dd253a10348d9889501d2105c7cd88710e4e202c4719417279a02f428f853b0ab604942e98ba90c0a3d444258491094a38a243dcb11207221c447186051096152c43d49a186fe41824cfd2c117a126760a981230cb6295c173821d26560f0ca0b8113131a3562091c99d081e048a4cecbd5133e048c4ce8a56933f0ba43ed951a933b2d044a6c5592c71249e22b851c912b0fc44a6480faa8a0d4a091c927178e2f5452b81230ab218d40a98a57101e1f0c58188c707c63e147b587bf0f823f4c64094950eea1c9c5da80c102ae0e847d5412394ae156444a8a57101e3f6c060864f0c6a2d0433788cb101603c4091489582a6295c44a8559101d266e3f388bc912b19247ed95452346034c0b3832b1129265e94a87c293271c14aa849918f863ffca5c49878c0e0d2a4bec90505de4c2a493c97d178e261c4938bd4906320c481d498f8e0a0e3c3dc492794ae249c5a0498d81e203cc5a5498b852e33b24c3ca5707fe262c1358bf9181a0f8433191b3279a505c2a5874b017a3f6c592863d130e3dba4c5c3ff0cc646cc9e69417017a3f6c31a8a570f86231c7b58b03130e4e324c1cd93130651f24c3c7272a5126165e880c916051fd632887f522e525f652b897d101f15a440749838d8e30c2407c73d12f238e2351c80f0d3a1a8c98f497d8ab2307a4bcc73317a125be32e90b492c302ac667415382a62ab24abc3f30edd054e4ab8a5702a625761ee8f971681054e495896102a6255c52b8397083221c4405865d26ee42d4074895c92c3255c1ee896126022f4245fc155004122ee45f88ba92c30e5c7c3495d92ea2f320a9c96112ae24ac0a98ba9081e0b9c52b811312de156c079854b1aed054e5d4895712c224ac52b903910e2202c0a980f312ea2c0c4ae8bcc82a7103432e820d236643849e69417017a4ac48cd90b5229a160c0a985d30dbe212a4b7c0190e96) (ReplayFast.packedGroup 6 0x194433788c71ed60ad455341db8a8e19440a486330cde231c7b5870117c506ce0ed81b30aa256fc46588e30e664ad459341db83661ccc07888208367151c0ed81b292a74e8471c488188063bba0edc1db08a7153c49141db88a6076c59d45898202041401041db8c6619442c481db118e3dac31982b483b7114c440865103b524564988bae83b723147b2903d177107561ed81db122a4da441381d522ed076e7aa83db122a076c9b448cda85a2c9a445c3ab28063852440c4531415205e01c80a8888311041c690a688a7114c0a487019f420b7c1fe86e5041615cc32395c70b0e24b406792ff020a210c16b458787ce571c84583648a5f17c42a7881688a7052416f8453118a231c7b28f6b262e589c56f8af90ca240f47b18afa88a717c42a78670843317b4334414982922e9c31a8218847f48ec5d9421982922aac10c8149047e27b42a386650ad2114c33086bf0a8e169452a80f30c9e19bc46588e31016231c7b588c51fd22734580874b12ea1d84a9785150fee4e5429b870108da1ca43bb888b1179114e0898d39147508fe0a48ba70c6a05245558219029227b429785f10a8e193c33688c51fd2284407486650e9614d429b84df09c64d34a268a110cc208342b9892d047e362c2fc81331c6908fe106856316b237948a6857d0b0e08fc3738d951c7a38643bb877b08a61fd644088bc8a5f151c2f889d9165d13f65ee923b161d05262a78148886f0304ae3414982922a8439995bf1196238c95a8b6c829308640a481b30c661fd421b84fd2b4e198435f44fd8ce223147f488cc886f10dc8c285f114d910de33888c711963e14471949706ef1ccc95a8af083671cf49d08c670c662884adf88c7112e3dacb139317145a29342b98647044213f44964149843205241f3843703662cd41ff866106ed05265078437029216944cc85f90be237da21bc219086e1cf40a495c70e6604e471c414984321cf40d98a0f02920ffc3308a11292603fc11b813321fe092c22c8114829314bc0a486708a5f231c4658f6b11c6367439992b4886f086429783e70416283c6c885e10ae6422c32395c70e7a1ccc06a83651c723b14237865f125a359c4f391ad086d14be0d98a0f043236442f081490be20ffc3308237142203fc12584590c66254c1ff8661046e284407f824b262e1cccb13905b14e21dd429745db8c9e44043a588c51fd22a52297c1850b3d05262d285f1029229aa0ddca85260106ce62186330ca219bc4638f6b036617c46938fa1037506ce621863303662e84ade8aa0836708640d98c430c66194433788c71ed6283c644879719c22c1c2fc8e350272571a0d9cc430c66194433788c51eca088c50782190366277c2978df719ea37d2297ccdd152506ee4988ab08367310c64487430f2e197c31986510cde231c7b588c51fd2082450784e1152a14bc07484630bb606ec0d991d10ada17546d08365027a13340a04da18f2e322410c8ce1160d176e3cb85da9b23283c6c5c5f91bed31a62f685f115112a161f18c68941f283c542499d933a13aa507c713043236443e28d8b085200046d08a0f1c113386200839b19c248ac37ac6f52829368633285629b3b589c56e4d918e26199439e85631c7638dc3a98e389b1719942b18df49ad71e0c0c294c898d30f845714be3ac4e29b2583c6332c4e2c1a5acc5631c692a1633285631c81279e63485d4933b1c8c1ea49718c9e440246bd56f1c9910c62188133142107360e688d68ffb0fdc3fe443f8c8a10fa48ac637209920862ac88208d3305ec4ce440587a2530a129c3fb0d3102ee20280ba805300a412944c180c61302229c6bb08a522ee1f18dc89043194479a481587e64e223c6c1e712e11d9e1c293ee8e6b0fcc398c63507ba27e2396c3dd0c6a17c448a472b8c6e0f6c4fc43bf86fa2082165c15f20ed08662a38218856b1cccaa140cb8c6e18cc58740c599024e3406580c50e5a1cd44cd42198e56086415a82cb07e635aa165c6510c6a19bc46888752b0a0e5454942b58e560b2c10cc72b04320ad44918a8a856b1cac10c82b512462a0219dc733009d0ad6395865f043216941df945f0c9e1d0c19d86330cde234443a88cb11c623147f4885307e21384963852f122650b438183b3225e0ad21dfc64f0c66248c33788d110ea0efc5424003902a000a395c21916b22fbc5a386510c6619bc4628fe90cbe2acc7b2903d17c6517c3a184e10a5e17c43cb88c90fde232c47185a50e862acc4f380010dc62dfc1cc87050f721d6c3b387310e5622ec3c64b598432362c5ac8b612c3e40ea5acc65f04322d64a2f86330c9e19bc46588e3118a3d943a1903b1b212d6610c864f1b162d645b08c11031640ec07e874b0bba20dc30892de96b3086432786330cde23147b28d8b16b2193c319866f118a3d9481e874b1196238c6c8c7610e0a2cb25acd03b16b1362e5678a87188718cc1fc8c428ae30bc41344219843215c46c58635156e193c33788d110ea3d3c9a68be69b1715c431a864f1aef0f7448942198ae2362c55086330c9e436446288d11fd221d410c8d769b1715c4319864f21b2234443a90389aef3d3c5d04d6b87ba17c41cb95b69a4f589c5374999829229ba40bc67107c63c222b8c6350c9e15c45f7866f1196238c4cc8b968ae318d42b842198cc2517c6738743043115c632786650fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56444ad8d0885af1bcc80382d68bb7137437684d480830104557456f8e665382020caab00821cf43ec93c4856b07044db4041954e010456c82b5121621d481c8abb0f42289c335963f151d01060208aaa83cb051c0f24041954e01044ab856f07ba4c044858875207250b4549456f87ba4a24980890b068f21d4a168a7c80832aac4ab834714420f74980890b10ea2424416944714da29fc20c804107160fa4551434793ce2a9215acfc915a508fea5488c480f703dc7d0866503aa018449580c5047e2ef431a84531192208c2f3807b14622d6457a407b818a08fc030866503aa24ac5de83850bce18d422988c91046063c0f188c71ed61fdc9c686b51f0a52540ac8c81005a1fbc462885d056a2d64061807b135a1fa4394878b0eee52c434786dd068d0ad6523878b1cfd02362ed82aa80c301847d080f680c318d411f80c503aa0ad42f380610cc613dc8d990e101d206240468385018a08fc2f3808d0c6a114c46487ef1046231442e81e30f160d1ca58828f1702151c3a594a8811b2f9c6a08b9080c318d40ea80c5047e0ad422988c90fde208c4638f6b1f0a2314455885d0bce193408c8937177a56f44ca8aeb07c652543df938d0f160e140ae87770ef60d1c2dc94b103c61b9c0308491051e02343fd872911a90ad660a85f12b7a2da433184f717ee151c4ec8b9c81ef031407b82b503aa048c11f864d12fe16c43968bfc856b15bc43f82b48adf031407b823f03aa1994495863508a6231c7c28a0b0c6a114c46487ef1046231c7b58f85118a22ac42e88530bce19342b78ff317fa27d40c783850f9e1e2c6cf8767271a32040f183470b7205640ae86b50eee030c08d807b0dce1f9c41588bd07ea1d1a395c3ef0e5513f643d860f2b7903de11f81d5056a03dc87093c909f923ce3c588f289fb46cc331840d047e07543238c17142a2f8c27540f7856a198c11f80c503aa18d4494864d0bce114c46288c711923fa442e88ab1f0a3dac41187ef0ade48ec5fe818f1b3e1e2c1c28767271a05740ac83470b6a1ad43bb84f70c2e13f42a3874b0a6a03dc3948268926f063c0c68b5a925324dc591423f847e3e84494417fa1c2223c8d981af06ca05fc45649758c6a550a494c975018a07544948123147625fe2d88c02925324a40ee823e92eb24a433186bf047d24a611f8fa10569245610583e9080b101467248fb8e7a391215ac1d5018a23ec31a8453118e3dac15a934f075e1f042d8897291f72da44948c0a856b16c45a9423f8c6a0754062823f17a2193415a8bc488d711a4235899a856b17c415a423f8c6a075406288fb047e2c0417b839b07ca565c229423f8c6a075406288fb08a6231c7c2823e91f718d459185f129da193c33688fb181521ee1fb878b1921211e1f296208adf16c4589424f940a0e9c6d241dd911e077407f824f107a091c1e280d506ca06d495f430f9fae0c3a297c37d068d114e326928e856b19b446888751929031622980c483b719340ed40c5856a0312277c663081a504221bc1d502450ad639e81190aa2199415a41bb8102527a08ac0c1107903160ea81bb022a10dc5e38fa10c6619342f3866d118e3dac7c288c511563fa44de8afd040e4e34a4a8c8126c213bc0ac91d10ade14bc06288470b7103162358469018914be0c485ad232603a46154115837610dc7d0852f0bce19340ea81150c6619b44638f6b2c4e28b208ac663041a0f94200963f23664384a4980ff022a437c6b493b90bb752d45f14115a36603fc39e90e12c7e198c10683e505ee0e6c9b28f63036a4eb49dc813321861c8c2c081148a5f075452b963f236603a47d085da886f06ec21b8fa119c214bc56f4437837607547d08b07168106ee0ea81bb086e2f1c3268914886f21ec319864d0bce19b446388970e6610da43dc1d50c9e44044638f6b165d06ee31981d50376295c32685e70cda231c7c28998837706ec31981d52c7e46cc07489750c9a179c43d866c92eb46cc074963f0bb7176c4ba41bb83aa25fc0dd8b078ca244044638f6b2c4e2c0a43dc8c5118e3fa47b5887b160d0e061fa83809887407c9d74be3a9a64eba4bfc6330c9a33745f145db9ed6176c62141bb95da2d544bf81ba97bb0e645ee4ce18c9a18cc66ed34f075e5792621d62716212f8e319864d0bce19b44638f6b03752f7646487ef1196238c3828fc11f5a52c24fcc6f1127d2206152888093c3179c4fc4381870227825acc18f0f9d005600a825d00e206fa597d31717692ac61fc934e83ab06cc0ea8aaa950b15cc49641d583aa28ee2a3892283ab05240d98bc4839b0f6c31b865107e6075433689f9039a39e2507c3db16011cb61f7872c829306cc0a48aaa8f9f02041c081e2829305240d98a0f0c6a1f3c9a68f5b1196232442788230fde2ef45bb83850be21c1404094b105320cfc0f147cf8f9e2952507c1b3167e06cc5078a550a8e56fc465880b01e20ac45bb4a0f8a8e05240d98b3f0ca228ec2f88671118a3d945074a3b8be219c44638f6b0c6a0b7c7b18fd31765283e59f903d1779282e518923b14c108fe11f8b008367151c0d949e787de1dba380d59b1eb506ce0d98700933328b491d8a4c836706cc33084f7029125d6463897083b70f74af241b383b606cc53f4437886e49820edc1db1043153c380c6650e7a0ad639995c883b706cc0ed85470c66) (ReplayFast.packedGroup 6 0x17bc19d807b1f4229ba2f7c33b0c6e13cc37c924b0bde234443a869f285a2df22f7d5af12e22fda279c07b15410cee19d840f077719944fa433babee0cec53785f1081e199431a83bb162256bc41888c716123dac4d6864512ea1c9c44783b30aba1f6c586860b202e119479643bb87ba18d449783bb16110cee51383db081e19943ed80df81ce439c37886630c6e083432280df24a646e487b833b0e3e4d7c4638f85042e03042798521051a15ec767433b8c6e286206fc0df0aba17bc19d8ab88bdf179c2f78bf481bf178406f8ab906960cee2f18ab481bf17842f385ef06962fd2027c2e1081e19944fa804f01be281a027d5f701be289c53695f7072e0cec20786650fb6439c3c383f107ba248c027875912910cee2f885e514f1037e4f0807b081e19943ed80e70e860cec44e864d01bd22760ea889d15ad0cee03d81d507e2179419d8ad681bf0fc406f49e1881e19943ed863707e2291c81f864f01be568429d89e0948f103c33287db21ce039c3789135144f103c33287db01ce198c206820d05b5281e0308fa114d927862f0834b22cd22762a7889c85b72d3427282da924f157408188ad06be249a4d6c1af235524be2068ce719121e5c0dc8a06846b3e0c98280d5019e08d2170c92f05c2292a497c2e100ee234443a942d16d90b86170892f1499240623284a691df151c48946a18bca048a231d4b7211d0b8649783dd0c6a103c1f88417279621ac43987751fd2226cad7812311de069c8c98371289a03a40be81a70ae617ec35091490b3e118c858924718560b8482b8a4691df18d4ad78123041a0754330840d19da46ca45fc66522ce182c72640df8c6e037a41dc549120120c632683ef07ba18d41be89e0811b08348dd808d07a90d3e1ff820d069e0d7421283d5296a4eba018c20d081a039c87391b3006243823d0c77d0f6a23bc47888ab1ed645ea3a8c3f9256d052e995817702951c1e322883a850b17ec8864243813607cc45f4013976e090c20082df00264bd4383866300b60a3414291b329262dec0748bab160a18f43a58fd30efa1c141c788ff120a241c42987ef11c60adc3dc87b31f82098c2f087870a862f049d787a1179e46dc641470784860b7c00992f517562c145a188311f651a9e87b86911fa113de1478d6e8487090c5e4443f833e547a14fc455053e4102121c243176d0a7e272851d20d610fa121c02909ee1a9c3ed829f207e2d0c1ec841710de1fbc4358f650cae08a45bd8bd50efa1c1412146a787e62d0a34ac229045603d402c88b289ef304c3ed954c886b206421a44f38a3a3cdc22d86a68847124c56c4259878a46a200ec009000a071a009c4230026016c870963f0e7a54e48d98b7b003a49ac8879066803b0d3400e94150d220962211c013050a26b2146c13323650a16870840d041a10a421191b321ce039c018d4b5221100a633184f705c5004e4d682df0e7a54e40098b7b005247b409a812f02760a341429147006254e439e8d4d1ba239f42798bd2851b47b48c793c1191200c46aa42858d2a0a3414982851d490a36741828d1cdd1a5677c8e7b05123a62014c9ad0d2a49ac009873d2a720b7c83386ef282a1c4c876847d0d8600a234ac013135a54e439e82df16f6007412c82570d22001413f834d965e08f611e828d052e33a211ecea5051634ba00ec01d047a0a441498d2e847b341414a8ef8803b39ec741829719b1004e4d695390e7a0b7c018801324d6375a009c9ad05be10a40188b7b084654e439e801323da04bc09d8d55207e0072018cb7b047a2d0c5e98bab144e00c200ec3a901422e6c727401398ce100400e834d0026096412b86910d26001c3a882ab06ae1c1a1a6d15f069a1c1c3908f04803b319ca37801d265a096412b86950d26001c00494f88927124c62686e68927124c24f84a11a1d2d6e035902f188d2cbe77c8d05051e3a62589cd971b1a074c6534b079a4655cc2468d1695b334346904ad380921182014ce0f198e36bc72c80291bad2a4e03981be813b001c9c84097813a025c0104a27968603f45d54a0b830a00324cdc12b23651e763ce80009303437c852461b800a061a196c751188508d6195861d0c3608dc11a83cb020622b41968154914f51d40fd42d785ae405217ec10126a905ae17e816b257d0ece1af83b2912f0284303820490b31c1477c483987360bdcac5870d21da1bac12e47e58bd24a323b4c55d0c0e4c3a35dc54326b11ace2f489808a530e9435943b38a3a147c22e82a189ce008214fc38b273d099e1ea82cd06e509960b481fa845b1c1495a85290eb9052e46781fa80631d2c29f84e10e6618e4104865707f24ea493f88a1114e0ecc14f82a1112e3dac3f2883910b24bc496a92c3045a0adc01886bb0ed2052c1328267133527d63ed899893cf18e47ce49b7812a00824d6d5390e7a01524ccc663081a3fe237ac4071dd648ac37a87d6844b03a411281fc932b0e2c830416982d205e4010497f86fe1ff2121c7b90b561eca120c2410486219249bc3e512530ea405648c181e603c454048bd87c20f8c53848b78c7249d2123c5730bee18fc32e88c126ee04244f18247288220f23f4ca15275d1d6e2a687030eb51f9e33088b68b3b18fc2ce47cf87c63e8a3d1d5572b991e8667381b92a391cb60008fbf1c921e8c72946e79e263cc424d8d228dbb)) (q (ReplayFast.packedGroup 6 0x3d42f285ed0ca22e8c1ee95e517522e9461c8ba681eb194431a866d118e3dac40486650fb62c2cb13938d0fee2fbc39387750ed2264c5bf40c582d20812046c0f5030501865cf800d00c22a84046807b166a4bd4062418382b2057407bc7dd2415037e1cd865f0f2e1bd2062c5f10ca218d433688c72b7a0f94062408d89e602341f28b35154217c431a93eb2b7a231c062cba105ee0e6c7ea8af6811b2a8459a86650be2060c046892b018a2e8477687750c6a1944336934f118e0ebc95c40c5831a17c427e408d8be22cd40468d0b174102361058253191247147ed4061801a0ba404681d5018a018455c81db156d0236afb8ba3166a2a840e68af6809f18d4404400d811a037c87091b301fe0cac027800d01ee2f6489f8bdf28262f5c3c5818901d2179432785470c6a19a446288c7119222aca548f6b0fde1f943d88bdb0eea05ec303896481ef0eec1ff8fc504ca068c0ce83a1227e1be48d9899b00b60a3444287e701fe22b40b482051272491c26b854713622e9206fc04f001a02345cf82e517450236006804f01ee2e7c27980df154243840c491b301fe0ffc331949307ca57dc57b863716da17c41f1864f0a8e3d6c1cc9505118e07843ba8f8502ae0ec47768217011a030432291b301fe198c1f283ff041a2d3412584e525d61174475906b062e1474146842a8293193c3f640dfabee2c2c33287db07c60834206866301ce0b6c06f40f7801a2e7c07b800d154201ec1f2814910621994495863515ee114c4a188c68293087c2f88a4b0ab219c446388cb1f0a3dac4488af7190252549c687f70182055c39387751836538c4a28ba481ef00340278ba2818b2acc0628bee801b003407b8149236603a492585470c9e18d45d982f51769052607b8301001a198c206949324962214870819d236603fc195809b029214e40c480e928262be431b874b0a8e2ed45d68bb10bca1e2c11f82188293198c20691b30aba249c22b937f09ad03de00691b301d205240ea863501ee193c5628ac30a8e0bd63a58a950bca58c20a4c14906024bd48d980ff01d24384006866515f20d0c322832d036a035c22e86370c9e151c17a851509be5772196c64521c2198c2068981182e05bc272832d08771a74a7a4343801a0c040a48663236603a497a8af90c6e08345a684df05eb193c3a585471eb6227c29a416f8cc61034322889d182d023e0ee881902de08cca39813e80fb18dc32685590cde232c471952f0bca202c4628fe9113603cc3a589350a823f043b0875f0a6a1aec06180c700fa023c3f086af0c2e138c3fd88d50eee1e2417a876a84db09b415b4301801a29341a1800d009e0c045d7913f2826438409181890c9a156457c86370cde2eb4462874b0bca1e2c2f743018cc610341a1800d009e08347bf90e1033a2ebc1f3883b07aa1a8c1804343801a29340068aa3068601ec0068665087624ac32685e715f247341f18559118a231c61486450a3e3fa4393874b0a7a15ac27780c108aa533221dcaf90be218dc60d8bb1010615021a1c04f001a198c1a186bf157d0d0e331840d001a03dc21d8149801a013c5d7404b888a47b466f400d881a198c00681490df24d0c8d990e1292603a407f832b02d2026c1dd83a11f8a08144cd828d0bc2221449c82550096248c61884d70c6a151c4d88bcd0c9a19a45dd878b068524e619a858d2761248e12a804b1862135c2a389b116e9221642091b7275d20ee8d98663081a4ee4a5a8f57275d0d0e13183f5118a214c42e941b06850526006814905cb10341728fc48293003402782e72496048c33287db21ce21042f28ec31d9e11943038bc2801b013c00681488fcf198c20690fd10764eba006d1b301fe4384331820d110a1f9c49c83e5001a0bdc1cd82531ec620e40da90c30dea0aac391805b051a2104491858109b626bc5544939910a2a9a3f3c885236603fc20686632926438410681d503621f9c1af8941154d22168d9840d041a24e403d888507ca003417b82531ec64bac146871d13363cda006d1b301fe1034331949321c2437c046800d1b865302442c93900f643848d986650fb6039c44286a7035e249c45f4939a36603fc20686632926438410681d503621f9c1af893912830f943228b4d0ae6061422e92eb0b420c6418b804d00b610aa49cc92f03aa19943ed88858cc6103410680e721ce0b6c442451f8c8a3e147b5949519021fdc9c6815701821dd4393851f113b18a444e424b8496464c8d588ac8fbf18d42ac85150cde1c9c46387df2861248e2be914d1dd923be640938d0182267a0a4c14905d1227632289410b4113be2a480f30a690526331840d041a46cc87084ef279a094c05e93c9169a0522447c9390a6920ee95e912290630f94331840d041a46cc27d90e1292613bca968253038517be07994a885d31994174426587fe3f141d091a101fe040c09782648a83152407992a1107514f62a480f3267d13ee0a4821f8c92468c27d821e8433193c2a0821887633dac7c283e3190252543e080c102ae1c9c7d542e19dda305a027c04f173e103c33289f5009e0b8407b86ad15850b86065804f05c221e451d8a708677117422d823a8197193c1ed863711dd013e170804f067617bc41882350df2032c5878b0907de0dfc92590e11622062432685e50f1614f433488c511a2217443a83b09063) (ReplayFast.packedGroup 6 0x1f6c12d8c31052610a401b80ab2b2900de1f2857313de079432f840b060611f417294bf08aa1e0418386970f2610cc5c393a718aa318c62c8c4f18da4e8c01b42938cca1f6c118830300fa199483f85e502460c9c28c42318cca1f6c14981230c9a3e84083830300fa19941f2854108520be427182f710720eec29e8231274a3084630860b18d613349cb453d837e09dc032947c877718d41dd906289c70704271853d0a6a0e6417a453589c614f40c685348b8b4f4439c4541820e0a4c7b181c10246138c29e8535031a368a29ecc9b118a3d9453f935d154914d632686350cda23244118b3916b228d2149c30300fa102c32286650ae6197c3ed8535085215044f795751c1630c46e9853d1c860a4c23e8455006e386a2a0c5f90a7b1c4c05586650ad6151c7048e3719820a5cae08b748a6b0c0c03e907f0a6a0c9ea5f832729a114d633285198ad634d227ed07327e513ce2fc8c3c89df0c1c34b44e38c9a18d433688c51eca138c593935d09de063454b44ef8ca25392271ca1f148240f451944df8c6e18cc53b44bfa48e163c19a448ba9e2231a236d5910dba256c487874488af583c2d0443788ba06149e794e28857404c8a8441f89163c9a1e0c2bd1cd50da630e92da85f72a649f142d985260a5c6ee8ccd026a3fc2167cfd514d90a9e76394d71afd094e15382d884630bdc1f2901906d106ce204820d0366039a083c1070606546c03e41b3a1ce0b3c3a7893e821b0c1c2ba82fa820f46cc181807d03660b0c08681070cca15a403d854705d610a45488c5f18ee47f462841b38cca0434181807d2366041c69b416fa1be4382086c6650fb643840d985a5060601f4204820d021a46cc084810b057e05ba086c30300fa46cc083810c82df0f946b4825321bd0436181807d2366042c7d0823102120f940d985a508120834332842b1ec60dd481690df021a0f040b78d690eea1e0c1678c31083e5664aae8af1080b1e1c97e42fb8f8a0bec18343bb9faa2bc21bbc6650a92292452241b3860601f4b1f8437024606cc181807d080a0ddc2a38e410212042c1dd892f0676174c0558713078226c462f8b74867715cc1068645125a139419d4405860601f433283770212042c2b583bb8bf253440f283ba87830b44a2993d8877705c40104377942206ca1a1c455208214747fa84e50d221ce218dc07311090c5e1529186836706cc181963f00f906ce181807d024619940ea89e30046102427685470fb639040d985e103c906ce330823711ae393400085c51c661b8c0d941e58ae653a20d9c56b099612fc23e84cd1cae38946668c3321ba11b20bac8c1144501f6065863500fa3ffcad7407d83b6032c0ba81b300fa003418d903b062e079218dc39b05ee0f9464d88c706860c6c7ea8a6a86870e6c1f2820b08090c6e4628f65283e288203ec07d0366032c0ed800d068618d40f283f91f420c6c0cb940e83cb193454595e507c607921a1c1b302ea032c0ed800d25ea0c5c1fc831b065b4d740cb8f65118a4a6cad7860f0cce21ea18dc94714e6179431a824a862f4bd42d286650c6a29ac2f295af118e147c29d89d914f901f60d980cb03b6003403e83171eca231464d407d9f4224cc50e807d14d50c5e9ae9173144908861f28d428367032c0ba81db001a06cc2f3863508a60c5c17b83e5118e0e6c7ea807b15be0884afb80c10a7a28d218bc5a503822ce40c78301870a0bd66da8da50852368a0f2cfa114d505d6065864d03b600347d08175154e0fc41ee841710d63d9453f820926d608a41f883dd082e21b47c286350782016453641758c6a2ac40ba41b38c6a2ac20bac45311a221d481c8b3a819700340ed80cb11ba2d02065c1e5019605d4328854f2202231c4658f6b11c6589c1bb40cb81960794006817505ea13b40d983a10802197c1b88fc529e61cf4399854f1c7204ec4c18b2685eb2b7c8c28a3482eb032c0f284ed03660e840ba84ed104105d66438175260a033c06a836513a202540fd42db80b208a20f2c1e505b50b96a68831b297d0b6e00682e505b50ba604d89b685cb2cfc8ef82e90bc218d42a3864f0cde15cc32282e5118d0ba68ef86350a8e19c446385730c8a17ec172c7cf15bd0b6e06581db001a0b6c31a82e50e96151c7ad88cb11c63f0453e42e585ca075432f8c1b18d2151c338840117ba2c9a172c1d525ea29ac2f8854713b22b7216dc1d51f4218d453f8adf146a17c41f185592b7e191460d88c711962cf47c28f6b11221c0c04182150fee12a40ab8775089223aa132c07b15ad092e1f18651267239e433688a500b108fe0a2814100c602a210fd3a12955086603d8ad08197032c0f2c8dd03b5032e00681db1f42079457680cb16c5079600681db1f42079432785470c6a35da0f2c6650fb62b9c1f181e5043217842f6817d0ae62d7ca67851916c108662a389d91659079681f888a83c3136c63984d483b701845cf41938f9e17b483141838e06240207ac3f70ca218d43368e792672231c0c98f85116602bc640406180c203d40068b350ca2060c8a58af707c60e840be88970c6a2e94af285550bda2e9c3379505118e07363ba83b08307003403080f5166a19441d083e50c6a07248a58af71366292c1f185590cde23144638f651f0a3f5417b8ba107ee1774115805980b2079410a40f5801a018464582e9166a))) (q (q (ReplayFast.packedGroup 6 0x92ca4b87f707ee2f143ba8bb9073a0ec2087c3a107ca0bdc087947484f31fdc56f403d9f42041c015803d0bc20a0413c86a1190e05f42b9829f03ca30e4053865f13c90a7e1f986510bc20f7420b85ed10d621b47b2822b01d228b407185730c6a294c22182a5017e187c3e7428187ba3e5c13cc03d0bc2103c011802b0d4205f4a2d9403083221cc44d827884031dd4a02403d87ba00f431a90a9004628cc1ca947f083100f602782010246103c083802b007a192c14085fb0ae631b43228c3926e2029a140c0230cca038c0d987db1a950806326804f007b103c08380230c6a19b446388d11ed621d420c8375280625d49fb87270eea156401582f725da01e401189f7272a030407481b3062e05a419a803d248e0084a1895a48367560459f4107840217840158107073a0e841ba81b30ca205f40fe81890502294431a829793222ee2140c3dd102906ce01581070742008c59d82010bc200ac0118107074205f40fe8189073a06cc13cc07714690806100802b020e0e8433285fb153909de9ae8835115e3d1a100c02b020e0e841ce837500461a84091864d040209dc13c86350cda23147b2935d177109e6326873484ef18d433688d110ea50b459d42558a9203c451c422f808a4b32100c6350246193c33688c511a23d9443a8419171a4d7459641ef8f9e231a0d9c8d110ea23147b2958c821f0bdc976810f02d1041e01585bb03661784011802b02fa17ec30381fb02461c4c083864d0c6a19b44628f65164e4d745b841b380560bdc976840303660f947e28839021e0dc40b481fb0666473c36892470c0e1e04988830716ce2dd4a3e83672032189c23a41b38cca4efa087c2111101041e856947d00e2071c8748009240500be2c684be804758fc8d9866500465084015802f021a4f1c33184092ab204240b481b3034e043c083803f24fa526a0d9c023005e4f1c015810902d21994a108663081255640d993d124be0cd433e876d045d06cea09802a821b07bc870402f804600ac332802f07d2492c8d987db036500be8d9802b04ee19940119421040209542048109021643ec0b4942f058e00bc13c810d0ae6038c6ac880284f3198c9e8884104f24af47e7901f12c909e60918279170619941bb8b750bc611b4ab9845d0ac900be192802e84f3179466a4277805608048d981090216031212ac2f7034a0e749769193040a04240b442018056322c01594130cca008ca10802b2366042c08481690cc61024a1e8201066a19f43b685fb045f1e6c1759454840319940119421045e4f4412d94d3005646cc9ed8663081250f43ed8739036608041948436845f00ac33280232842043c3c78255060e354a100c73d0cca151c2b482eb1e76353c9d041d1854a05a2087cc870b450436a1785fb03ca168a083c601013e080206bcb7316e21a7c5784023881200ac1d08fc5124a00ac979913f0812048c1f28fc5041a0ab433183532366438407482c9057e0b0c18d93af127e4f44a6986eb0dae1ce410e80230c9a00ac1d081c90cca035c2a385690c6a38245ca8e391bca4e8447a939481af0024003802b262a0e84332854701ae2bc462f8983088615aa06bc6370c9a19bc46383e31ed607343df408b81922ef202ac37f1c11014613c89fe8057041c015807b0c6a0144ad788d110ea29fc02a866b154d0156015807b0c6a041c02895af118a3d9453f935d154a0e6c48a802b00f61cf43328aab0e660154015807b0c6a041c02895af118e29fc4628f6526ba2a9417b83e507360b3a028c07b03aa2ab201bc873113656ba015c30300fa043401588bf05ca1c4c72b80370bc255c432281e50ae6022caba8ccd1bba46940874037821a00ac01b830300fa0b943898e5705be22fc6378e4d0c8a15cc028808b199a04ec09a82d91fe238546ee83ab021e0bdc4b1822f20320c842d0408b98de0a5c14782951c2a37b46ee82c1078101463818b7480570c0c03e803701a200ac2f080510776025a028c0370aba00ac2f082e500a204ac14f4051821a333401585e1006e0c0c03e855d08fa034408c84ed1ada04fc02880d708aa0eec71284dd09aa00841b193dd00ea1a32015c2e5021a00dc2ae8e411c9a00ac09784bb1ada149c719402b821a393417280370aba3904083830300fa11542fc8e250056041409582c9068639842928e3280573334015847d09da113444187ff05be157408c8d6d027e014406b83630116074413b8e5727ba12e43468e33058a14b473041d18756070470a81d11b6909de63782d9051e0a5470a8ded1bba09dc14043bb8aee30da172c10d1c050a4e2ed84dd0e1a1b0c360930e821b00dc181807d0cca0b9433287db060601f401b80d1020e199416f8293038246ac17d91670c161c4c0868e430f064f443ce8e4881a30a9408084e701a202fa086c2df081607048d5810d05fa0bec3058df685f7157404b8143028a04141af42938ae6191401b830300fa19943ed82df20fe0a4c193878308b61c4c475818502e20c8c36a8c53125a139c2848501004204140a0429384620a4cabb84ee85cb13d43ed429388161f143c782fa84631d3c3c98696806f0c0c03e840b006e08c42f085e50246440c2b9874d13de12d2118c0371c9a13cc70182eb060601f42058107108e048c0e085351b6900de181807d0816199411885e10d4215cc32f81e513de) (ReplayFast.packedGroup 6 0x17740c48528834b09cc1388637009e008c5d783df1eb6231c7c28217042a03040ab81a50bda2f0a139c2710c6e0954328866d118e3dac02780231f662eba07dc0fb032a4cda138c04f15f90956027803116750806108827682f718dc0118bb51eb615cc0f7404f84e6013c0d3817b0401042e0858f5a840300c4011827107de2d3c7d785e516a9069e0188ade82f70e2c12a404f809e151c0bd41a58c0e18620bdc6710217234443a8419071600c4011810a82a3101c1b9410b91a221d420c83951655040e22c859f24f60132018c0310206042c89f81230cca15a42a381a5041a040c331810b236610340a893cd017a19942b4854721c20034a1e81eb0afa38f46ca830b1c11054601890e1033a040c89f810b2296038ca09840d0cc6008c33283530ad2151c0bd8151040233bc0869559013e069c4e142018e7a254a0a8d1b3081a0834a8b842700870b2415f908d275d00c62068663020600c464b81510063010c33180230cca00c421e864702ee3dfc1a9932b008a167c2cd85752a1650820d3d41306a64f4401f909d0b3d06962f28e348087040c08586070cc61034a1e810d236619942b28663041a008c2a3873d0fb6069479d80e702124e844b9950f142a353c2be80e100860c22085c10b21c20674331840d292646cca09913f02060a0410680230cca0c6c0d382770c5208041a9909f2a521a9c9d78f570b8908062ba862902f611742cf94ef077250c414b94a0834f4384322840d0cc6040c10686650c0e07ac0d393ff282e18bc2be857b0ad646520d3c10b21c207ac331840d287a181c086913f0636040c09191b328261914011866506a615ac22e81a71eae4f4484e873908ad069e332856b0a8e008c9d782d10592319438989b1171e08045c4410b8206198c20682810046199408581a723650a06995880f282d0696173856b0fb63b1a085c5470215068ea188ff68217042c0a8c28100460fac08190e1081a08340a8945c82170a0401183eb081a042c870820d034a068c0a893d107aa4274152824912d60caa085c0230206048c14086350c9a17848d986690212042c4628249115643843c386450312069419585b527a211742b6909d0b410a5e01c93ba8063008c1f586650fb600c2140d07121cd09de322862f09ce1c1a0d3c2770bf615cc33081a70bae200c0378111297e139c05a83b92a5109de2fd85730cc2069c2eb84092086200c037810904ed09e61bd878b0d6509de12494ce849b15dc8a441038496504c0818bbf049658fc00690e1031246cc07481030a8a0bbc126837b04ee0fd4581820707be4c5c47f8fe910ba21941a082af152a2f42126d63f001a092c87091b301fe0cac04d840d0cc6524c1248103033a15141af845d009a09341bd8b0307be1df44be931684ef092c081963f1751095631b8700849758fc2d8800c82074d1c08180ff0492069c2fd86e90ae62fe2115c38f254d08062f2837b11e505e60be889681a30074900900f01c9032e0bc809f040901863b69530807b034417d402380c20c0c011800d007a18d40658adf2b5e231c7b582790eea00f41818023001a032cad788c71ed64e3439383e31f0a085c06088cb11221794015817d2c4e2cfc9d994e3167a11242aa8182807b0c0c01180cb0bca00f2030cc8b005500f631a8303004601841fc80fd267100de31692ea804700dc0158023191600f456f408b8e0a2b7201ec03d0c6e00ac01b817d004608041b8808a8403193c1ed86372abe2ce410094db09e217ec2b988730eea452444d9101167d08065a0955f16721794326872a807b00dc0158023007a4bcc59d41cd95be452c59d40d791fe24247b2882d045501667c28058806f00ac06b839d04aa322c0e6863504022c0c57880372859080631a83dd07e61944181802b02fa0724125866d0bc250143ba87bf04020a0447f424b8c6a0f7446288c71eca3e1414b8f5281af0954181802b007a322c1ee83f3039a4bcc32881c90c6a092c06b82771ea6178410082972b5e2c0a14bc3f30ca2016446d42778ca2035c336863715f609dc58140d791a221d4a1680d684ab00ac01e92f304aa0e7420186650fb600ac0be8b730e0a536472b4255839a00ac01e92f304a90736015837104e60732140c05922ed0806015817d1f0a20bc436890b2b0a4fdc1ba8200839b00ac01e8c8b25e604640be81cc845708a402ccf65041208ac1208058839b19445dc8afd137a0f8c07a95e50bda073212acbb9065a2f1a125cf65163107365e194d11789043e52886351c3d022e5a095af11a221d4466403d9f4200ac0be808b0c6a07342f0803d14a228b41f183a10bca17b4a02812314a61dd461c87bf14aa041e484889b12e1022e7d0802b02fa073401e810f04960e84083863504aa1f0c1fb808b118d092e2f0802b0c6a1794091945b052d043e01e8023005618d459d8adf07420a7c46387c2820f00ac0878106839b3e840e6803d020e008c51a8a51060600ac0be83e5074251d417b81c90c6a28b4527891707ee092a0e6cfa1007a041c01182810582194431a866d118e23147b2802b02fa0f941d0947505ee022c1fb935d1cf2048c0c4948281173dac7c28afb19021fdc0e6808a8583008c31a802b007a0a041d08adf123a0a7e7c28f6b190209e40e681b2850318d459d86510cda231c7b58f85060600ac0e489bd15fa)) (q (ReplayFast.packedGroup 6 0x2e8c07a87f9167603d43fc80fb01de03d432183030cb605dc302932b21320b9c0a490b51096143c089859f1af235d47e684991af50526173873d212235f4087c733178903ee07a87f914a103d600680f50576452c3ed40f5801a452c53340a38caa5122047c3c3046d023643683be80fb10d40474023941a1762006c023001900c65b08ae7230a28da006c03102f6003451d8148801b05ec0068bae80f728a40798ae080ef16b4298402b88161e5c1338c88803719144bb400d8a8e01dc018802b001a006c0a4802325ea18d4276963f02322be403d83e30046003403b963f005604642f895bf118e3e147b58c81042a1f043df80c102ae26d459b8bb50e4e1dd4a7180f5046248b422d8bad03d20bfc223407b87c6008c2f38453118a231c10b89b51eca3e1408780fb24ba0234640401b8a8e006c03b800d2c7e01f203bc1db0062008c03b800d0cca069403d80a30a8e18d457c95bf07c617c432788c7185254147c287270eea320410a922d0182055ca71952908ba116c273823b1139076e03b81a503b615640118b3727d603c4465880b05622dba0edc02314990696018814980462a8a051d1b30c920ed487040778146052403b40a3834a00c42d8812304e218d4488823280ef028c03b41a5814601dc2ac807d80fa1944147407d8c6a069203bc0311441003603b81c900fa092c00681db0c6a17c44f68d411655092e05180768293156400d40a38c6a17c40a493168037006c98b407785b2198c35f82d100620b6400680770056092c5368aad1836028c55440778062008c45e8a6d006228848c28aab0ab21994327807701e61d2c13088c512b21c9c7f4888e85b30a3c46e82d180622a82147c03114fd09960ba88b8846718d44cb8a1a843733542d58cab1b720a3c6db421980ca06fa0f7d0ab24e2086a0eaca150c5d067e80b926500de08ca0c9d18b202e058e037813c8297067c804408f98f60f0c82980d9011d00ae018807b03aa052c328816304ca00ac4988ac482c700c4015807b0b622a8a0a5c031029601ec0ea8a8d0c9a2a2c01589311505052eb1f814b10fe00c403d82d10c9e064c4988264829700c401581d500f6058cb1f807b00620b4410c803100f60b441ec814b0c9e07bc48982d882c72a2c546816315050866567816304310b664988ab6832700c403d81ef0c9e064c3e442d180fa003454142cf874a0812161c7c50bb1016602c886c85831f145fd42af80f24b420bdc63502f50a7e7b58fc88403080438342818a720a0210cc1d504310a5e32283b28527194c35d427787ca20e2139c3ff086109960ea826484e30f9c27d42578bc2124a12ac3d9132907be2a38040832701ec26f418387ce4c1a0a5c6350081041e0ed8be080fb0c0c03e407b839201ea027c647069100c60838651009e452c01180311a8a24c457c4031809e452c018814b00462ecc0bdcc1f1fa5041e0188106829718dc3198b00806305ec0a58123032600c40c182730c6e3ebc60d89911775052e018865104e618dc322814b03dd054e30384552b5a054c0ab80c104ae4ecc36481a283df060c0118292832700c4328818302f609cc31b864514a6052e4c384550c0e14ec33788c71f0a3dac0a54031830605ec13986370c8a00c451a8b3d183611544c38607024614ec326866f0fbe07ba0c1c17b04e618dc32280310306048c2b985fb04e219440c9418384e605ec0188023042e0c7c4658891118e3e142f1847d0cca15542b583e32bae320439380c10306147210bc5b1166d05ee10b82730c6e191413b817b179a3d6c2b985fb03dd05ee13b82550ca209cc31b85550cde231c7b58fd30c8a09cc011817b0bf62ed213bc023042e09dc149c5b1176109de13983e304aa194431b85550bc60c7c28a9505021e231c46587270eea055c7c2889119020304a7181838892060a12ac0310046085c12a8b3c84e7013c8a5840f0062008c0e68af90ca218d498b8909113619b42f68aff042e01dc51642578c0e4ecca6785750f09085e05086070aba1154149414b91de1f3a081c257215649c4081410f8ca2122c336404f8062008c087814b178a2cec5d786330ca2013c52885510349013e0a5804f042e17942f68bc704e62f0a10bc14b00462ebc98b8909113600c459d8651021e2f1431992e482970a5c13b814b12e20fcc4f4414b8c66052c10b8276852f052c13b83f3021e008c52a8bb3286a544210bc0232baa29320a5c277009e50ac01183dd07e6194446d8f6502ee44947a98189042e2ed419685e5175a1cc4085837506ca02540a54277821e041e0188023167e2cdc083931684e705dc94b8217224a116406789d084e3008c12ac0a3166d085e0bb85fb0ae6087489281ff03fa0f1406780950485058e32686330a9e1f22087c21702c600c459d865100462ebc683810e82c7058c4a68163009e05dc10b803100462cdc1c582550ab22364ad885ed0246534459e4255804626ec59b4163842e00c40118a3528562932001c00302c5085e6e7804e834f181c081404f809e193c138863700462ebc2a389030cdd05ae3038202809b117402692f724f6538a085c19f02d5013e02781a7066e18dc08541a78046069c3288a2d18322be20d2cd070cdd013e13982710c6e0954328804f004606945e28baf0a9e44041ef88c71f0a08540ab85e50bda2f1c5e18faf1772) (q (ReplayFast.packedGroup 6 0xf747ce42ff893221dc45a82fe852f390c2d48e2a80a3100c3cc80508027157c14b400d801a004a020c00d00810cde0068b9a866b00345ae4333801a554a196c00d2a710ca60068aca864b0034a004321801a502218fc00d151d0c5e00689dc861f0034557430b801a2eaa184c00d15750c160068a6685ff00342fa42fb801a3002172c00d17a90b660068aee85ab00345ab42d1801a2eda167c00d18090b0e0068ada8577003453d42b1801a2962157c00d17810aa60068bd2854700345e4428f801a2a7a145c00d17150a060068b7a84f300345994271801a2e4a136c00d173109ae0068bce84cf4cac0bb810b0c0a033c46782e903f9019e0338fc884c34a649e88fcf1e461a0479342598c06167a05dc1090175095e0da8fb88497196c4b3423b8c863e0c02741d58b661e1c2b681d5275d08ce6d495e91c4d08c679092651b81008e3cb8022845f1e4ca2c41618bfa196437f415b817e025a07cc65d217e4ac420840ed9d2633ec1458eb281d7102c92c40cd8c864042058c63d07ba417c8ae89cf1f4a21ac43687790efe1ca4399885304823e14a4a815b02c20c1443280b1019a20043ee82a311a603e43a4826c81af190439d4053801a035c1c580eb00a62c947d981db12162dac43a905e80a7035c07580ed25124a7444a865d29fa014a076c38b0efa08bc7d98905120e242c3f788e310ea095482f8b4b0816196c07686052bfe1c0c2af87b316d21e1c39987d70e861d6a117caed0cb60fcc029c0530c7205ec591421d9b4e16bc00041ef81421c4a075c0d701d6076c006838b039a3ecc485887520be2d0a0e6c00d160903ae06b877d0716196c0758fb311fe2414485885d0fde21d412a81a501da4a7494490e10312230c5f28561131903b632d838b1f66242c43a905f120a216c3be83d90c0a2634425853b0ac22d9439984e129fa50b443483b7061d03ae32d80d701da03aa0d4c6090fce136a076d2890efa0e2c31f898d1312157c10e83f103dd03ae3be838b07b207342af856101d603b457481a9120903ae3be838b07e603ac2f487030f7223c447c8f6b10ea548c3548af481d703ac58f421d961a2c3c2f4870324f23f220f7c2551dea21c439988e311262c7a0edd63f13e9035e00681db162a303431e865b01ae2d5494e928921c246cc5ff889517be0674456837f0d5a3d8460587750d31035e0068c0d0c7a0f740e483f3131a157c605865701ad076e0068bb715f2076c0f7929d089e18148d980ff0262092416741f7a57a42ca0f7c65d1319076e0e6855f0c7a0f740e48b3717660fcc32a80d781ae589a0e6c65b131905ee2af898c80b30fcc31e83db20be205402c886a81db4b1457540038006048c9a3817b2685013e02780ed277e000c09186430bfe15cc995937122ca2802093c7c5055210ca076c00302464efc076865912ba049a076d3bf01da013e9df8003024617fc32c8643009e4c720c8c1910399013e0bb8573252e013c25585d4839b35247798efd0f4e3d2a0c8c7750f3e3bcc7a187ad1dfd049e0bb90b7265617ec94b822f2a8a07f48cd80d313a1038605c80e0820f108c12b81070dce125c78b410789463c4207dc00d01f503d60068b428147197c1614033801a0aea001cfa101ea1fe401981070146203c0018127166e1954036412780062932083c003175d00ce01980f501db190c2b386052131019e7b693ec8067000c39e8973175e00cc99580c1169242040338b3701e2359a033ca61116e3f22019c0f50c12028c94e835302e6027c167400380061fe407a4003800603d4321865b02ee181410e932b21320f5c060853b00ce03b41c5877d020e00cc59c83ef0bbe3d8443786390fde2cfc13c884a80670e2c32a8032820f28d43be838b0caa293c3c5819714b61e8442f85e91ed6212c9d0905081db03d432186052132019c0018213039a29445dc82ef06f64b3a033c0f5265618140bb80a30b4a203c9bb917906a6159c8648885008a2e0c2cf8887264900ce9b4881510e2062440581f6800703d494e86430146084c0e4810700ce05dc302911705d607bc019800281d718e47c9400387160f840018b3f2a9e2c9a033c0f500ce181488b4067820e03d41f080a30c0a0bac0198b732a9e2f12019c21d078e4cac08584032a8a019c3e282d48007082432a83f31ed24da440a8dcb1b1e03b4075886b032209040198002820f03d494e8a3501ea29441f9838b0efa28f435487051dea21bc9d087ef0c0a4aac03340f5a2964efa051c0f5020e028c9908b9e8147041c3fc8107024e041c99080f503b608c41ee80a3166d08c6083932101ea2eba0edc107264203d45264107801a03d40ed8107042e29720edc1db236608c48ef8463260908c600680f5176d085e006826a83b7452c07a8fa1001a301400683dd14c6028c5ab417b87864f5a0a4c6430cba41144b6841a81eb03d48d98663081a4cac1408462824f103432e8c9681eb052430280f5024e196c59a838b0efa0f84830817b10de212c0d4c7ef034b17a4a2b417b87e2014c31c8b3e824f05ec07a83f30caa052432183e102ee18149959099018214ec20b886b10e23d944058229055e049a0bdca350292196c07a8605081e0b9c1f98ef52742212c2f48df6829303d4006840f0fb603ee15d8a5880cf4cac10e8177021615e40d481fd00ce096207ac0f50ff2) (ReplayFast.packedGroup 6 0x9ce24784911d910986135812d17860984135865d081a524c8708273155206740b98365208909ce135928904e6513413091b301fe4384096865d076a0104925819d05d2014c302898d0b760a34ab5871319a22dd21dac3dd04e60984135817b07e243840c491b301d204b432e855f01ae263485d85e115922b3456a8a7513421e2c3a5863d10d621bc7ce94a90fde1d643db427384c209ac94e8aa884c309cc0ee826b04e643840d7817b07e21974206949300860f6c20b886d1ed61ab49c68261179509ce5dd83dd04d605ec8d980e9134221b47b583b504e63f2440c8bca876b09ac0bd91b301d20fc4435885d10a621b43a582b9077a21147338bcc84e726844368f6b10d6217442983f11f921d2c58f82b90abe0ef485d8e67164105ce227865d0c86131c0b988ad1ff90986393801283ab4d8c494412d9f16574494487d9237e04b44cc85c7269a4224099893704e504b63ec812d051a092a0bdc0670fb2019c31f8f8b0cba4a0c3448133025b4a24b148de3226246fa033c17b251219748d990e106360624033812d17e218fc36c8bed0bd61c0c2a1846503aa098406b41d58ca603a41068bef09c214c445188af03aa16e2130c6d90cba43848d9840d041a157c130406782f6438418d91b3081a019c944865d041a010455c855f01ae42d455a87030a861194130cf23257a41bc7bb870b0d821474b07845129ed04b6944812d0db22e92096c17b072e197431f90e1063646cc2069289041a04b43ea90e7276a1a2434392530de21e6c9af813106ba15ec4f9412d82f646cc07f865d081a524c870831b251209842a183b50abe1a04096813117ee20f42708b110d6e112436f43b58a861c0c36c95b284c305ec38186d921c20c6c130854308ca06a2130c7030be619748d9840d0d0204c436f81f71c8507363408e2883531c4c791417b80ce05ec0d491b301fe083432e9289269a18fc85d85730bee13a42b0855f051a24b42e9914f108613ac2ea86931f9e3b2c1cb85f317e63e040cd8b0c835346cc07f820d0cba4a24033817b0c7e42ec2b985f70ac2157c146892d0ba6453c5f6884309d617542f98ecb0d263f3a0bdc889008101b69d4829f1141019e94e9289249646cc870831b01fe0674174806d2512019c5d2406d8ac206a2033d24b0cba019c036817b251211945fb406d8cba4a1c033847d2496438418d929d251219744c686050a76157c5f38bf70e061e2c2f482611e55019e2a684ed21c206748d980ff05d24a24925831b081a4a7432e8733133201b403384651751019e792868100cd01b620691c721ee4ebc7ab93d10e6d019e7928d1d1e52129424d8f2f03ee3c32021c1cd00862b7c32e80670fb201b40d2c63f0b8101b60218adf039a019c3ec840d00da0dd421783e515f2010c56f81cd07220dec536929d15f501b60e680670fb2010c56f806d219629b2036caff00ce17cc03683b7145901b657f81cd00ce46fc3c38de30e861c0c3db88f711c65202033c04315be2bf40368a6d00ce28b41cb841910e221bc47187ef034a2bfc38194810be61d0ca2187b6834b2bf40368a6d072e10644368f6b039a3f24580804312de2b7a033c04315be073457e928915ee01b45368397034a019c83086ad10e22c0447180d71126180c57f41a580862b7c0e6928915ee2bf49bc86ad160101b60218adf081a07349a18b03253a2bec3c5837f07de0f743028413039a010c56f865d10da21bc7b587ef1f921acc4258b00808707340368043145a1f640338f9715f9019e0e687d907ba2bf2021c1cd0cb6010c7c78afe8087073432d804314da263403681cd0fb22bf42af8b010e66019a036c04314da07340368659250e0732036c1cd160601b4516865b1dce15bc580406d8caa06940368afc834b010c53681cd034a2c0432d8de326361d0c57c8733039a548c48388e30eb62bfc3039284834b010c53681cd0c8226a2021c1cd00862bf46f18743034a2bfc38185f3076e28b42ab83b511ee238c8fa43b5839a46fc3c383b50f6d0ede57f8703039a1f6432d8ee716021cf439987131e9106960218afd039a378c3a187d9034a0edc581903f15f60fdc8668a2d0d06156c580865701e224649db43b780862bf40e691bf0fb2072411185a5031a17ac6e381c106ba3bdc1dac39915e1069630181cc808745bc58181cd0cb60e5c1f9958510d621b42fb8f651ed63f2458095ff039a157c9db8a2c80773844a838e0c803f0c2c1db828100760c3c1e0914b07fa0b7c00f83b50066109c01d830f00860734168918511760aa44788faf02460b4431e838f0efa3ecc0d2890904d620b40a94043839a0b44157804301ea22eca7d4043841a0d4c8d9800900850f0610b83b680770ed400f82df078202040e483990e0a32ec706803b23d24e142a58c768783085c16894ed03990d8610789d706c210fa1dfc383055d0ede1db830a877354341ea43b585be075a00fc2df003e075e21480fa803f0ed400f95470659007e1db8033076a4bdc213927123da075c97b8c6723da49c49358281061e0d340fd9423057a007a1dbc2df05610ed616f83b3842e0ac21d8c20d057e51e416343779f4e4e321b9d16b06c71a44a5d43498e662e9a1a1c733167d075e0eb84291bf500ee01d80392bc5075e7078cc703ae366a184c30901fa0c7a182c2170609090e0f682428683))))) (q (q (q (ReplayFast.packedGroup 6 0x31c35a857082931814135401984d6052400c8a13265245fa00cc40f04d608ec00c8b3d072e10644358f652076065200cc01903290526207826b0476065402a834f02920064207826b00aa0d3c0a48397083221ac7b282a1167905260a482e704290d3e207826b047606541f8805500820e5c1a7838f019a0b9c7ba434f80820e5c20c886b1eca09ac150c7730bee048a10ac6811c05065602a8ba48293082c32d8641081a05249ff941713f9013620b886b040e090431e8fb510da3e147b2916f009a4ff208ac20d0cb617dc5a681b1036e0794150405580aa2cf40ca826b0cd621ac4368f6b1f920d3a02ac26b2512294c135854b022a010c204865d230a2f2c10a8aa9253a219c5dd951b0d0250f402a4215822a010c8c28bcb138a325431e854b04d64a241ed886d1f0a3dac4228d57042a4e343fb8123018e030c0ac87290e5e1ddc235826b0ba6546c2958e26822b09ac944840f04762aa48bc9377019a03a40848bb10a960e2408a880c876b1df456041b3836628d21d8cceb0b5632b21c9c1cf00810e363128686859f0ec41c9838d059d0ec6136838905150e3e3b78b6487030ec415f936521bd0dae3ec92c8869f3d9457f8bcb069e50e4529434f87ba157c82995f7176205dc85d8aa90e222f320cac3f307ba105c0ca8119138a08a61f9886b10da3d9432b8694832b0fcc1ee943714a502be32a83f304120f749fe841710d621b47b282411f0a08a46408195015e03c44594331967a2aa41ee839713b62f3217fc6410abe44f2176c5f71095094e275871f04a50b66af3846085ab102c97742458d9e09142c084e508c1043616a810d05b10aee382838f1d610ade0e48d5b1ac635746b281f305fe3542155c3dd05450a4e870806b23650a36a1c8278812f038c69e809705510a0e07a887f0085084e0e4821302be26e2137c0bd2299090e7b2886b157908f604a8242846b10dc20f836b087e34620f8c7d903a9076e2af851d0b1e0cc20ead2c9015905b68099014815b0ff416f81d500770b7c01d87d91c0500ee27a803b073e05b405641b9aa0e37fa0bfc7030e0a2e220b6c30f29da0b42056c04325ea0cb416882a907c218e498089072b8e2264b0b403b89ea02b414087050efa0e3c01d40ad85be02b43ec84f505a10436a76831e82071ccc5bb40ed8372312a04bc0c90085016e01b82a301da46cc0748097089a00dc0ed86ad05521d2c172903910d621b47f4829300b609aa04bc097089a0fc408683dd00860abc11a95f702060cb4154837d13cd043604b817f0085040e08682ba81db025c0b680430c7a58fc18583f120723e6c4368871065a3e14471949502ae53444498260812f00dcb1f80ed02060c3c18582a305a20fc48ba8043086a0cb439e80968207492c076c0ed006e21e416882a300a6010c137830e81db00dc196873d001a01fa04bc00d1bf5016e2ae851e809715741964037850246cc870866307fe00dc1b38fb10fad00de081805b006e00348d980ff21c2012c38981f1035e249c04b832d01d907c60818037001a1134a4582ae820708f401b800d21c246ccb1f8425069e4e4c63883a90fce00bc05081f10206334211ec037001a58a41da892880b758fc02d86a701cd016e01b800d21c258fc33183ff134e0d8c35392f7282a4ebc02d937f0889016e8d990e1084a0d3c638879a806f11348d980e921c206241ff86632c7e21fc02d944d07ca0abc1df804304c61c143a587bb056e0e8442a885710a60c3c7b5884d10c2237cb13938d05320e043b082a90e4e021c176853b006e4ef4135405b87ca46cc07f90e12c7e198c7b19365073609dc146899b00b60aaca5a871d0dea1c8c22382831e6e0cb411e444dac7e0c2a223cee9088e3c0c3ac8efa888f3ba422387571df1111e3aa8ee8803300645444295852a32946b982871ae10a5614a8ca30512328214ac29509ed10fe20f84891a5110f66e887252a96338a20fc43706d6127c2438d1a86d7128c250841e84a309441b54437960e55cc252848f1e4510ce890906c886318f47cd41d39c8e33240e98db0885f18748fd4423872e280a209c573229d0fd62af8764853f36bc66381cb1b35076614f886c839f2c4c0e781cb03b236aa0e7ccc3039e32a2112c3f32b2608540608157044a04fa1bbc73306ed0f9e2e191810f990f7e19b955087ab10ec80a43c981fa4a7c3a843c18b3e176c81884dc87730d7439642738e2609ca1afc61f23210b6e1e4931c84e71f6c19b8e56848f0e443b841eb8ae619642068247217e524c9588110833b4c84086d5f7008103361f49267019a46cc22890e0818b0fcca7e404d8caa0b6a017c0c504c209cc331840d236643842e9810d292603fc0ce81eb096600bc00683b906be01321dcc5630a860cb439e81451e4a349402284851e2900beb1f827313ea0314331840d287a043492594130ba658fc1308fc50fce0a3401783b78a8626c2062c27304c2198c20691b321c2524c07f819d05d2076c1db83a101890ede2e990e1033a46cc07f82e9096658fca09924b076e081402487e708d90ede00685d303b60ed4870819d236603fc17484b32496504cb1f840d0cc6083421287e708da01140a2856309fe142c317883b07710ed6b1f899886cb51d4102427384c246cc07f90e1033a0ba42e9865d0c0a263414687132a8209cc75f84a51d81) (ReplayFast.packedGroup 6 0x19541048a652c4e23fc399863b09c214fc4348449217a22a203bc1b903f2196c37f80a1071a048c32a823d06ea01e403b83cb230a03c42a58c8d024a3044403839d1ed63ecc60143cb86ea07e40dc823d01420e3409180af00ef01e4387865b0dfe2c6c31c85530caa082407884e127ea20147b28fe9115201dc113438d813202840dc81ed03f207cc1c643c59462255c517438d8c7e4d5c32c91f1096210bc2eb4305807e0bf631f9604852f1964217897b05b50a3630f838c85171624262427b837207e41fa40478cb2011c95942799d763b0422b8ec884db3ae42348eb6847b06e411d81f30c86106c1e2904503f204dc067842f0479090e0f981f903da06e40aa865d046e1024a5b918c82ab197411b83cb231a026c09888ad085e05520dcc1b9073a0e7c12680a103f207b4121809903e63ebc091826d0f2a1e447fa8279099253bc2cf42798e0a09ce14b8dac84db08748f28ff508761cb2121c2b1051609b4870827904860a32126c1b9073e09ca0dcc1b905620c141d0800d01420a04248824d0e26124a126c1f303f2167c04a809b014209ec4768ecd07fa1a4417e8461049a0ba2249d1ed001a415a248c281060a0e848f681b9056210ec766800d01423f3482b430583720ac40508272837306e408c8491060a06e41d2430582320c12186c2d11f66452c02141b982320e848f682b1050207cc019842905a21c142498d8f1bf20c340dc44938e0a39d49c2854b1ba1124620782b1042e0e9200cc4a90031123e2538018891b126c00c448b893a0062244c499003102160428018890f150c00c44858aae0062241c4970031120624a801888ff128400c447d8bd20062236c491003111ae247801888d3123400c446789120062232c4850031118e241801888af120400c445388fe0062227c4670031113625280188897128c00c4447893e0062220c70900310efe2fd83be8483404c12042db8bfe0b6a128c40704a10f2632b83c8887f21fca1d40f9830203e2011c65f004505ce0e4844082cf059c0b94053881e014a05dc0bb26ed01f66e7807c80cf019c02d4437823208ea1c4c119009d04b6096805a82f705ec02d422f8cbe08ba0a9c30302a50df61c4837d170910d6301842f299d1096008861a848b077c85240478c7e196402385731ee21bdc2cd9015000a0912211c5370c2a14ca20fd53305610efe2b98c2d21a20684100421d843a30d21dbc55d0ab60ac21dac60500810e4e4ce862e81e703c40798b288107020c00c438fa6de00621c1c503169906ce39e81b30686351a1c0c5cb0ba2144a03ac6fb00ea19647fa436980321c0c72b41c5840a0714020435780321c4c236434f83fa0e4a198ce8d09d602f409e42ed81421c4c170d60100310b4e3818018856b17ac1cb81e2820f041c26e80188567153400c42a19bf637e43ac8df484d715dc2d042618032303c7124241a1424544169423588ca0062115c21705a1081e1f9882483e307c41cc839507062b1a0f8c42319a5021e04380188377136c11a8018832b135c1db801882ff11b400c40c78b72184c2db40ad817a272200dc5f30033006c00c4055a73653da00dc26b00360154063833121750156135863f00363e2cae8865d07fe02b41208195008607c4425949502ae06ec02a83e502fe4ffc1c087d926c505fe1ff820d0afa0b8202ac207037609045608a5f0e262e240bf8054840f065402180ad292a09ac00d865d03e2212c2f0824102be1df47d989050fde263c54d41f184d60d3c00d41bb84c2006e11580ad032a010c4a58207167a09ac00d8a5f03e22f6c17f891b180d006e13587d9040e09ac00d85e10bee30241158b3d031a081ca8c8835104606ec5c4401b840e065402180ad292e301c08c949502ae09041158b3d04d603c48df82a10ae6006c7b842a1981206342f58d8709fa371a115c24104d6081c5608195008646fc3c383b51f6624143f7822b1535081e150820704410a8613582a10fb22eec59e824125060ad409142a18fb2075494940ad84d61f641768b3d04d6196c31f8689105e242c0ca80430fee0d5c3bd8777271a09ac8df87871bc60acc41388ab1eca090432b903d17761e4415080ad060e159c091845b09da17ac0c6951912a216e4490844b08d21ca43fa42a18566209c7b28657207a2eec81d82a104422f6a1abd28304d50bb6413826b05da0d3e3ec824b066309842b342ed9bc61d0c8df87871f1603a4ae881890cba190442582ff227a17842e3853b2952048a159c24115510a86417890b032a3ecc021424186d60f7c103c7d904d5065600c87f904d5052688f801e80ab02ac0408cc480332f0c02a8ba500320f7413083f1082e21ac7b2903b1679031e32d82ec803306541f8801907ba105c436804304d62114063833100aa06541f8801907ba105c43888e310da3dac02187f71f0a3204060949502ae4e34393826b02921dd4016886b040e0904150820d0e521c9c35a87750eee538c8a4845d06d214ec295952f21ce039c9da868f0e861c84a6987eb1f821d8482a87a90f563a0477b920f06ad0a86206820d0c82196ca7191412a7d05260ca83f10ede2f2a063c19507e2006402183dd082e21b47c2876f1ed621ac42e885304d6196c0a48f9f081a4a749a18867046e42fc5dd812314d20624074837f0f1632043fb938d0eee1d1c1a282b30186)) (q (ReplayFast.packedGroup 6 0x6248c980e90a961fca026c02d072e00bc3878a54805b0aa40178a55081e010421b8a0f008600b41bf838b177a2ecc94e8371167e048c1f9804c805b00bc52a802d0e1e2cfa016c041081e00bc52a82a9086e010c033886d1f0a21ac42e865b139a0834206929d249643845de812303120fbc3c588c300020d147ab93d105e60bc47d289cf292a32043ba877b02ae00b431f86052b3e059419e88110dae1ca44694067855200bc52a840f08320e5c1bf8041177a10dc94e8a0f2af22cfa017c02f03e60102017c067005e2e9a033c0af00ce2ef2057d63f167e07ec0e482a9015e067402181d50ffa07e443640af8552196c0e481fb2c7e2cfc1f980af1766082408c877d0162010c0f682d30ac2182436d41ed8552190c205865b0f661ee43c3878b0bc21f4c3eb8bd1213215842b982c0815f23e443a81ec80cf0aa40f98041005e07ec2078067167e0fcc1048119015e2ecc0588267008502be02082a9033a0dc402180af17a107ee1ca8b76805f07cc02082a903f62cfc36c802e83f73d9c1f881f3055209545d9819d141e105a0f9c1fb072e07ca0fdc397141e010c0ea886d03f60e5c0ea887111c6283c1548201167e088636c821d85a6121c7a8420187e20e5c9c541fb8552103c0338b3f280e07e64228bd083ab010c507840f20c2417c0ea41f38552196c20783dd1f423e3c5d982d300361df43dc88f910ea41840338abd167d07b60f682a9033a2ecc3548b7683db283c20a41d580ce2cfa04ec1f903da04b40ea82df001a1c140f98b3f01fa1f646f1843322423624097809d1f62096c04441f3801a1fe439981f90e0a003403b9301120e238c0f941f9801a1f640f6810329c107ce6f187430eb907b617f800c83ab00343ec800d05be0bfc1a494e0837330b480a4199a48e46bc2868fe482f31844306951482b7156c34441478e26121c11a82d31e45037e15982d30ec5005615182af05ca03d43fe8042801b003402d8015003e037c0a3817d008e1f6c1ef81310c0e11542ae83c0828f1f6c1ef8131064e038e15582a305ca0c3ca0380f481bf005400f87db01be0c9470a40df801a005400f817905021f6c38983371e020e541514015801a0ab417183e5002a0e840be88970e26037c17b828507f6498c95480e328ea1b441b288a7295e4c440ca8281028e0d9ca0a86f506c6315c2b1414785ee0f9412e8c2504a21f1c67287230af9037e15682e3001a00541d0817d112e1c4c1f282f92aaa0a0406f85730bf6197c2dd8c6d06ca04bc09a809b05d208041e889eb2b0d037e4c5800d05f205f402d924701be07ec00e81c726065304039834d0632065419681392862586a06fc2f902fa04ec097813524be0ba47f894750f06560c1aa4015855a0b8c02d800d002a037c1ba8429083a051c19a81c105e9051e15685730502051c0ad8645064e0cdc64c892d0cbe4c2427291b90fa5056e196873d2c39051e389832702630cb4a7040df855a0054171805b01be0a040a392810e2604c422a9247228e0cb439e9066828f016c15682e3002a037c14089df0652262ca3e813b026a4db47f8832d10b104c62b9800d05c60f9417c801525021c4c2fc84010cbe30c43c1958b0d8e27bc36095c507a20a041969067025e04d40ad40df866a070406f832905e9037e0e0833504e20c041474015801a0b8c1f2805b05ee09dc1cd83fb05f2038c06f8015028e4c4c0ef8a93043206fca608195001e04c20aac4d90719051e006805b05c60f941cd82f901c6037c00a83fb04ee0bdc90a946d06ce0db40ca800f000a5304098c2210f8e04c426c83371c86307423e82c28263182c2bf85910b1615749f0832d18ce0e4a06fc2e301be0032071c2f7248e472c8e7407787c6010a02ecd93250242b2023c1b9008e01743ec821c80bb011c0dc81ed03f201746f19089188a3a3c30e8bea80bb011c0dc81f900ba1904622405d8372011c02e8077073e436c6f187d903aa494a03bc1b9237e011a02ec04703721f640fc92a30371011e0dc81ed03f207cc0718047231a05541219424808f038c0988077037207b40fc81f306ea072403c82d318c636647218dad008e11f45988b63028e50b4438886f1bf2213c3f782e305360a64156805d033201740a3881b103e204c4248c750f660cfc13a40e383da43840508077047a06e40fc865b0dfe038a12cc211041e110a10ec65b034906ce4fc87d481c7038c0d94131837207b40fc81f30e26028425e84c9099e10bc5f58123043a447412c407780ee1c4c16c8077037207e40f98131085e0c1432086850cb606e2098c13100ee0b6401f89ab01e608f40dc81f903e6025413d81370276118481182fd0d221b3c314857705d20a2c05f827f27aa415c0298b72826301dc16c803f233a0dd4923813085b30b6403b871285b303cc03b81f923160e32079c077037219640f681f903e60a5c07982d904f60ade63691f082630bac82b8b730e1e28f2079c1f903da06e403b82970e260e340349163200e11dc34880f3013604c409d82d7291e096c1e240f380ee07e4389838d08ee401c03491630b4a088c1ba8fbb1d460adc11780f2871b0e347158e4308ae3872079c2e3291e415c0798a3e878b415c5b642d9807e0b621c6c38d08d2122470b438d9c52118c70d407781420e34091823d037207e40f9865b0dfe01dc1e280af0dfe) (ReplayFast.packedGroup 6 0xd9c0fe41858e2605da00ec15b0e7a04ec04e83a50e260074081838d121a499466b8cb482ef0b4c6978f3f08d63cba0adc15b0019057e006856102b718fc84c800c803b00746958d11091234ba00ec01d1e32113478e401d8916123479f400b8082002c00e800d0c0a028404a813b202e0bb209cc04101a31814006401d801a01043028041001a080c0058029038a05340e3807300d600740ad80d1027204fc9e8856108c2078a0adc04102ee071209cc00d040600a40e2814d038e01cc03580d1027e158438981e302b60712005c00d008200a404e86590bfe0b8c0b78561027604e409982030342002c00382a502be0a2a005c5ff038a06ac005416fa17600320afc629051a0094160840b05b9056e2cb8190829302741714029813a00a2090c09d021d045e0d987d2822b0484660410d998611a465f40ed998a07b466140e79c4a39342468ccc80a3014408b40bb8176039c70e84531c55039e24084671c2d02be9df82a3015e003469f8053073a1f6c1a88280815f0c9405787db17d1035e0af822a815f0ecc006946480ab02740a440398562085c086403380b603d40c582ae802f0ac400b8663081a524c8d980af00720114a0b822f21c2114405a843f041a15cc02a94d10ba63ddc0634017856250ec92582b121c2198c2069493041a0ecc00b8645169a139c19d80d7266615ac677912b014a23ac8e18719275d005e87081b1269a492c8d982b10066083400f8427055a005c35180ec81af4efc1118c1b0505018618d88631109004e020830f0cc642d4389830f0082190400986630d0a083403084ff0b021c54331830f00821904009868500c213fc206820d00ce160460b83b921c10186331830f008242d42e9838d0027198c1878041216a174c8d98013041a01848a0868101ce099416480ab1d7a3b0c2328cfc80c30c3c2fb80eb0026198c02090b5090e174c8d990e100c2190410680d7032a11742bd862f09ce095c50283a705a63b9206bc66300820c3c85a80aa802701841878663081a0104a4380d70db257a4a498013022a035cb1f82ff0abe198c10681950af6441c1718144822b46cc09780fb85a637e2009c64112aa4af47e6906f00260534135406180820c3c3208663081a018406b86d92926282c07d8955257a41bc0098f7704d503ee18780610db20b4c030830f00821b642af80dd890e38da05dce271c32118c71b4061817608343318041061e19040308115081a438437f86850ba6305c0ea845b08ba07dc2c0859507724d4a05dc20d0cc60104187864100c218bc2bb8575022a1034301857d229a15eca4990e12366174c60b80bb0d02439c073826506ba0c1c6b582c68177465407d91ae80c301041878641081a18a4273816f00c2116c3c184110b410186020830f02b604540b784e50e72139c7c8840d0cc6180c44680cd01ba083405d842100c2538c8a08175890e0b4c71b40618b1a268c030416f89ca139c31481150c8211740c285a10f061e047c88307127a05ba0adc62929d218a44f784e7022a1904331840d21c20c6c0da815b02e232141dd84ff296622340dd415b8526070a08ac663041a17dc5a6811501ae07948d58438825b016c15840fb92aa52240ca405f81d6287409682d3090a017c3a18a870ec20d1c473405f825a03ec02f8174825b0c7c32d831f216a010207dc041063e03ec32d90b481f7287409182d3090a04b402f874301f61d8202fca1d090a048c23e831f0cb6017c23a9299046a073416981a8825b28740918a81090a3d443a580fb91be3fa41c740eb861e010417f830f01f61f64ae880ea81f70c3c07d804105fe048a07dc0fb0fb20c3a07dc231008203ec0e0812d00660ac404e803b16b60c246bf412d84621b8402040fb825a03ec320865d02b508c623e8235031209d413c82310fb2182a118c12d090e08c213cc275046a49940e0827900762d6c3ec83090c16360a13cc275046a499424384fd0fb20c7c2b58d81056108c611887d90ad509d611a92651c6509a62d48e3484cb196c320820d081a4de407390e70de254d431790f70af6505c29040eb8082190432d86890ab6099402086410cb61a1c07585c30d1238cc637826904db08d409142698b7e24b427f825d8156078a12dc4ff0b29095625d84b9199d094613c826d08c6122475f42439bee169c6f9423d859e3dd2104c21707110806a9e94de83f732742238c9e83f334cc2448d1483db122465e41e38e26031a0eac7130719063e6968d3308d2347a0b2c00126fa1e9c3d28e42816302e405841219c6e122c70c40c7818e32f46628463197d0186075806100bd02b631f8573256602b4317411b846a108a063c0c71c3a119471540c788da122c70b40b18a0613aa057c0b52102278c08840678cb22d32026c7db1ced00be8c58f59028500b601682a9005e019c436804d167e02bc5de80c302461e2c2f580b0818707ac4228042816302bc5de83ef055200bc52a806710da3dac016839710de1fbc4118f8510d622ac42e88530f6a1dec3bb877d17663e84021949519024e34422815d02b2030c0918e67031e2d641de82b50a5e031c08d882b05721c5c13440af815e1c145bb40af855200bc52a806710da3e1443787ef005a0e5c0268b3f269a048c2f5840d104621c4471865b0f721edc3be878717661f5c7d0874300861d84640812103c6))) (q (q (ReplayFast.packedGroup 6 0xe001805b026a000e001887f00ba018c8ef804e80c7000c3248063083620a493380d30fc5018e001805d00c6197432483c3078e08e4a49823700ca15e406d952d0362053c2838079048206544df871280cb19741e1823900060174324820b233603e4032855b00f201f400380bd016a04bc5a683632236048203ec0030cba01741e1919b01f201942ad9493078e08e4088865d292605b412e406587d2000c8cd83c301f208e41e3805d00c6192443f8065269a05841d181f101cd01762af807c8007017407f865d0c86000c0b3904508360354067832b011d03fe02e887f04121514158405d80ba03fc02d83b281ff033402e407990fe0baa02ec04100ba01e408c8063027501e621f805d81fe010443f8139001608f485580d52c7e002c43f8133123e01e41d1805d1bdd04e643f813e826742ac06a963f10fe190c48f8133074632ec02ec05d06fa144207fc13901fe010443f873d27420eb40b98e0e827f0bac10f4139827203fc0318041027721fc175873d197237ec0408102827303fc09ac43f056104ce2608137047246343c6841a81ff46cc07f82931079036e321865d01b615e4281891f029a06c43e88c16825f499c1e1865d0c863ff4822820d04de1042090c19f04a103e62c180f880cb147428d84e512d24ffc0ca82eb0855018e031806511ca523482240638cba463411b80630786524206bc0d70085046e235846908ae32e46fc91471be103ce23b869124bd02d605e80b50a41027604e846b091a3c3a04ecd1f08ae3452029c4651e59012666084651c4d00a60168bc4804b02ec340838c801b00343fc865b001600942af8c7b01b2414cafb92e307ae05140ab85e103ea01e45e383871682081c556402592f21cf40058dfa801b151406687f9178e0e1c0bd83dd20c221c4471822080170274029809d001a0f74005804900522d049b4804313aa0464114400d813a002c024802916820fcc3b78bd1001a196c7c7820b0c7e002c2af8c7b01b2414c1fa89fd0786076c2c7807709ca009204ec049001602745e340b785a6390a005c00d0c7e003432c80b70d0a00342b0800b00360b4c0798e428217046c08584830902340a08dcedb1a02122c77240e79976039c704410b99fe112c76e40e78906381206fc4831c3902de2fb800c80a70e5c005404980a602dc02980e7001600a41cb80490686271c02140498216003400583970bd61064436887110de3e147b588910fde012430182d30f721dd4a4a8c81271a055c0608727090e08d4a718449091d014e005916f00a6052202bc4870235014e005810b031a19542f5805300160274006873d02424e3447f89071eca238c113903d00ae08b45cb40578cb64e3448388e301be2ee40ad8b730c061d0c1cc8dc500ae3bc2085c0e70085014e006855f0816003432d85a51f1e014a073c10b1f42002c04e80e722de2eba073c10b00160e4400685eb013a45bc3be83e10cb63e3c16987b911e23daca9187bd01ce2f12085cfa1001a002c2f58029016e0e5c32d8b370efa3e3c16987b911e23daca91905d03e6039e39380e6816f02740148b3a804b25a405d400b801a002c302802480a701dc0a3400b813a2a9c1ee8053023224ec0058043045255e2005c0b70e4e002c00680e7a0a603640ed40b780a60fcc0068ef515460674218804280a700a453f404987ea003201ad26503f9009600683f50017027400680410016009409c80e7006a02dc2b0813b02660b8c7d78053009204840959007021504ae0bf90cf02ed042e94c918124ca3f0a024c005202e05fc12f8b1d009207141ac8bc716e611f466a410198c2316424680ec816f003485d810101ce00d409a8107008a039405b81bb240204ac0a48403236e428416e4101813a0b8c006835f01ce0274080813f008e0fac0a54101806a04bc08381bb020a0404097800d2176042c124881d034e16220a5c403027e13141b082e8806b039c0a58035240204d4095809d001a1a2c17184030e26057c9a581ad19121f1416d415f8e2612bc3628045190643b49ef80e4806b02740a582e30e26028409f81010592041464480350216008201ac09d02960b8c0738713014204fc08282bf08064d2c02481bd013a0fac01a80f2829749bc00640f3801a49bc84c40e784ce003205fcdb919660a1c6dd40258016003402080250c0a02fa068c713017502fe04a813b026a04bc006842f06be02fc1748169029502fe1ce82f7017e13141e683c728ea079ca4e40258082002c1ce81390b750076932835680170104068800b001a00740ce802480ef460494c87d6804b02741d2401d80160034020809d003a1964012856101424c74310807705c60e94205847503c211bc23d81fd03a20c5203bc00d0ac24c74073863106ea00a404e874301e601dc3e0890711c6056e1978b7281e70d041f783f31671009600e802502dd039e006931d0c620dd4014809d02420d0c02183dd083221ac4368f651f0a03cc1124025813a0034099813b003a0b8c32c804101ce19fc0ad85730049056e20580410ae60b0426182dd078e0f4c152839281cf1c4c39e92af0c3a00940738cb502063972073d24701cd009632c9127004a2faa00ec00b001a010404e815f02b604ec171873d003a491c40e83a50e2606140819383196a0b1415e81911c9a063c2358e32832319e420587d7062a) (ReplayFast.packedGroup 6 0xa02007c00f002e0ac4005944e807b0c2c18b8015054600dc07a801700220ac448d903b01fa1d2c1548833106e4bd47c28f6b0fe2010c4a58c81271a1fdca4a82d101821c9c3ba815702b2057477694e3055e11542438079084602cc22780f6802b103c02a4011861e004400b82b11b9e025c00b801105624bd48a5804080230c3c00b82b1001601548638043006e0ccc02a80170562002c008803b07fa03d431e82af05a20f8c186877d07ee0bbc1bd88ff062221947b2885d02ae0a7452d82e50cae17ec02d8189264e32da008c011002e0c2c00782b100160abc14082d104c61c143be8e911da210ec13e401180aa0e7c00780170562002c14082bb05a1003e04086ef009643a403880050022003ca7f928112be015400b840101261c4c00a82b100160134166803d027a010419680e518a60a7c9088182809b005c15880810dde1c4c025928121d201c4008912729fe257c0498015001600f40a18041065a132c7168d670a5a074a025c01700960204377870d00aa005401b82b1001600ecad595c3282a03d4187912119120b9405790d30285012e04086ef01261c4c00b82b100163b5419683b71d8e1d5476b8fb1054e449c81f90a0802b0204377801705620054389804b007640c4049801705621f6c0058ed50ed20cb2025c0bd002a0204377804b073e50540b5404b802e0ac43ed8081242602f400a81c90dde002c90a94150e1a36fc362804d19fa3b0c75e82810522272c75a835b1db1005600a80170562002c040895f0dde53fc8748713028604f400780050aba452c07240158102257c00b82b100164a04a7f912700fe00549918713297a1f6c3008c8300963b5203fc0170562002c09e80d9065a1cf403f401585460c8401b80148103020438984d10992133ca5e80a3017a005c158800b011e030c2008713199630c4361930e8187005c158800b0fb60c941d58eb48147020405e80a30e2612f426880c280ab1f6c02a40c3806e005c158800b01ea0c3c05786b905c902be0c685eb1b79028e00b82b101461f6c01d8081006e1c4c13b84c909a2541c05790950b3d02be2198c888147062404080bd015e34fc05140bd802e07bc15840af806e005c158800b00760fec2168f5d1fda0c2c021903f01ea03ac32b83f905960b42051c03701c502060408280812f1f6c0984081802e0ac400587131bbe32e41438dcb0d8e1c3404091c7011f0cb46fd4081801615749ee814480c7002c0a1405b802e0ac40ff806303f9015600b82b10016380a01cc00b007e016a01bc0170259007e2268ec0802f007c00b830e803f50ec02a943b003e010c11583030232025c31e830d0a9624246fa882d02a615aa00fd14b2875005ea1d801f0102035c10b8017039204640478d8f007200dc4c090e0811f007c10b80810456010c00b81c90232075c01c803721c202bc86f8212803f072404081190446005c091818d042e08ac06b808f003e0fe4123408f9b4609146c74081842e005c040887f03920cd40e080af07523692040c0bd0101005e00b80a301e9005e01b943b10fe08ac18180af01ae198408c80c3018a075c00b808e818b072443f83ff236608dc6c794b72149030ea1d8119055a007ca138119002d028ea1d80a30446046464480c3003e075c9cc822b01de0e446ad40c38146030c040c0812851030e32f8119042e088c0e480c2814704640e48223042e197c05180c38086035c078854b0186031460d856a818b31746ca8d61169a10947ee40c38ad2107c6ca955720e6061a051c1c9042e028ca1d40bd8ff2015205ac1e7040102be1c8838505f5028e1d487f900aa1004372409d86ba3c2a040c28100aa134c1878705010237e438984cf1971023ea2882b0811b11342468f1e80db07e4696405b808a051202cc05b14a20ac40368a2104760f74021805914ae0ac47d78a4f108a21f2036c06d00b6294402c8a57072e15cc15885f707ba023451a958510d63d94a068657149e205464481890145023615881eb269a030c021808d149d01b602c8a5725060ac202dc2b100b21af452b405980b2294404e8a4d07ca1694158865b08021f646f1805b041a3e2ca5a811680b7016452882b1013a293498d8a210c7e0f9451a818d237e1f64622805b223236d202cc2b1081e01b40478a350caa45bc510823b008601641ca8a3c811f01b4526808f056203340218a210bd6196c2d290e1031202bc9c693a1216a0b4c2e98235090e38ac7148e3321a608ca057c90b10ea50b451e408f87ba0ac494e8a4f07de0dfc42882b10cb626340368a4d02fa18140668043081a1fdc9c687752742167c4ae81f708fa0b4c2e9806480db0f6404e8a5107160ac43be808f0476196c51085eb13b628d4870840d03123dcca4980af01d2293c0d7806d11e223e47b588752602418452a8a4b0af2042441e406d8562196c3dc87b505a61e1c85a87d714aa1d0c329806c815f0fbc3c5876729964f0a047c2b10cb602745288043011e3ecc52788ff12fe217451a88c3081a51aa04ec2b1013a0dac510409d872217ac3be82b10ff246fc2028042811f010c04794ed1441023e158929d018a28d203ec01b2ab501e60c583c8806f01e401b887f00864d34a0980eb056253b41154079815e077409a4065846a3c9a029c09d1e36014c69640638142093202eceb9103a3afa02dc7d92521)) (q (ReplayFast.packedGroup 6 0x1400381548013014c05e80c3001600440c98c490d36282402e400780da001600a80c30016001434886c50d96004404680a10161001600a8053001604f405e80c315a611840038009000a314c05c805d007620743898090817328244e9932f0d3602e40508713016302c476a40b9ab3e3ddc0464091817a0d3c00a80cf0186002c02481bf019a02b4007808d830e04b40bb403b819e036483a401580a6002c09e80bd0186005450a87131f6200ec05c809118a6408c067807d0c5e15ec0468176817302f450a80cf08be44842c4807d041e444201dc01501861c4c01d8154812302f404840b19da61d4c76b409b803601c2046ccb50205005602980c30029007e046846b003d0236679846919f101ce630846918b5004602980c3002101b6029800b0186012c0c9803b814200ea02ec0e3019e409a029c0c300e6036402e813701c601b4ada809700a501b6039809701b201b203fc0ed00fe122c2268e1a80e701cc061871301360274036c05d026e030c036808d1e8a122c78d40738186062c03980a10e26017409b80c31cae05a46664073826e01740618357029202c434d8693017a02e406189d308e601cc99d8fcf018604dc02e8120831706440c5862b00ba04dc06181990142031c91e81448333017409b80c30016020201dce330076118c2368d148323030c389418b8c5e062c02e813701861c4c080418b8c5e028406187131932030c16941698916389202ec0bd018623a40228693019e02c402e80d90af618bc1059201270d017691c80c3017a002c474869301621a4409b805c82b33314721846b1c550176067805d18fe33e4764846b02b23b0202ec0cf0892017467b8c2708d233cc0acd015103a01cc07185cf21a10176067844d08da31f402e8ebf01c6173c0dc412d8e863b2c3a98ec108d633e2024c0bd0186035c0b4403b9a66119478f400f8092003c050803b025a471c3898479017500ee024800f2bd2003c050803b01ae02ac7138cc108da56ca024c1910076062c00780a11b5201245bc80d0809301246608e190b1e36540e5815883231c4c0c5800f014204b405d418b8316471c239418b8096003e007813a810f3b2467b846d1d7d01fe0c580ec801f028404b87130322021c2b3800b238e05a4629807f08e615cc007408181023aec764848d19f1021e0c880a1010e0664043820d0322028404b9273219e07141a78009000a159c00591c72c7e01fc87b800f0ae6539c0e141998e2605548e3833908e640540db9192810f159c02081910e26028404b87270016471c03f808718a6003c23985c903710646050871316f2471c0c7c47707190486076818b089a122c090418b9c86123470e410d821a11342368e28830f3944723844d199104b601c90ce81ab038c06780a4816b038c4e885cd0305029e07780f50ae6159c27f812c811f061c07180d5011e033c077857318da4dc40af80b5014d061e07180d5011e0adc0774185807e01a425880a68307025410887ca82ff14fc2a58a5482e7038c0b9417b8ae6057a0b9c0cf082505be00582ea82db01f43eb416b818a045e03e811682d3058c39e81770206002c2208df882cf11f411a84411e4d058e03e808e801f27ec007400d801a003a012c025001d05860cc800e82bf46d4007406780ce003a0aecc45001d01d603a800e82b710d40074159876a003a0a9c161001d053e14b800e829b3f94007414b8b3a003a0a4c28d001d051e1bc800e828b0f9c007413f885e003a09dd09b001d04e61af800e826b06940074133a55e003a098c24b001d04be971800e825b2694007412b92ba003a090c94f001d046e37f800e823337340074117a50e003a088d381001d04268df800e820b34ec00740ff8b32003a07ecfa9001d03ee98e800e81f34c6c00740f7a27a003a07ad283001d03ce84c800e81df42ec00740eba16a003a074d0a3001d039e3a0800e81cb3fac00740e38cb2003a06dc677001d036633a800e81af181400740d58bfe003a069c5fd001d033e31f800e819b197400740c58fb2003a061c561001d02f62af800e8167156c00740af8d12003a056c687001d028e342800e81431a04007409d8cfe003a04dc67b001d025e33c800e812b1904007408f811e002c6fb408f801e023c971800b1be60284005811a811f479400780a1013602544c6800b13563a3c80382d701e6523c1e24087801e157c2b0800b02aa04ac93985170012073c0e2813d03be0274a56408181023ae42458cf6810311342448cf080ff1c6c198407180fe01c400580fa80ff003c020805507e901f632d800e80f30b540074071801e01041fa805b8e260156301800e809b003c00d82d3042a390a025c5f7001d00f67058da50b52381a01dc4850566295201bc9c1001d00ce00786590bee02b200bc7f9001d00563798011a02a002c0348162801f015401e8017056200ec0198043002a4e3447f8f65001e004401b8657207a09c201bc03701e900ce00b82b1002a00f400881c9006e015401d92f50e7a00cc19a81c11b5d00ce00b82b100aa4bd401e83fd0016314c01980cf0b0e191c542810504a500ceae38054802b005400b82b1065a00cc97a82a28067004401b80f50cae010c01e801705620054151803b055e0cb481e88331ed61fdc3ba803307ee41dc0ab87271f0a320406094e308aa20d4411807d010e) (q (ReplayFast.packedGroup 6 0x4bc0a98373199500ae0058027002200ac06280d321420222015c0270022002c082811b00ea333c2148cd0804f002c376870d097212bc05986c11996046a008c011001612b4058401180160044348802b0166009c9bd402ba49e03a2008c00b012a02cc0158011004e07a436680e91996028c06991511fea12ec8cc90350646018c84395a2804f0254013402b8166025437684af0d8e07a4013c4e50ce614340a64011801602cc008813902c10046008800b0976034c850816f19bd004600580b30131002e0058095011a0572005c04500161c4c01d90071d46004401380d70b8657a41b781f102160284291402780761c4c0058ea300fd00460058ea30e2600ec00892992302003c03c80488023002c75187130076004406b807e8023002c751871300760044af4807e8023002c1d6831d06260eac751871300760044080802b009100461d683130756401c2e1815080171c4c01d9007004e016c06b85c32bd2025c005808112c20eac00882e319a1002e2de95e901ae038c803800b088a0eac1d6934d0306021c19c806f00a1025e02d808d8b86042202dc03b0e26009c00f805b0103023c055405b80761c4c013810701c6025409080ac80233ebc201801080930b8c0404027a00e462c94c9265001e007c091805b19aa009c2d58489089a344a01dd0b100760116007801e807f10a4057403b807e401c0229247184600ec66a8049253249940918027089a0ec4144821b19b50126803803f184613fc0334045808a0124369924f001e0462024d007007e32d2022c00f007e401c47e843d0e4e0f3c28b8cd5012e01147ac9299011a012452b4045807e025c28280950b9e011204bc38124c9011602480ef024500fe0348185096200fc02280a880e7195407895191abe20dc30b92de80e301f400281350acd01b61218000804b079c012404581ae007a013ccd5017e16ac6988ea7050e3a12012c025004e00f603e812a804f023c05a80d7004a027c022806d008e1c540b2802727a2002484e4027822e02d401280d7008e027c022806d0e2a07fc12c81650b2e023c03e876d0b0a1f14091879500e2027425b862f007a09cc01387af28f501c601280d722d501b626791e7027e36a450b80710245011605a817e804b0094047918a804b045c06b80b500da025c2b3808f024602f4139802500e6096c02240bda70a01b606b814f0e2601b205cc095018d02d606b81628133025407b406da3160b8201ac17f012a028a010c07d0269002607c80d7019e00240108034808b011c0ff402182fa007405c80d7019e038c099811101f615cc0bd8c8713ca1e0c22c84ab00421a941088173024d00d6022803505d637ba01ac04502fa007405c803514aa05fc645839d00da02640ec8418813328bc382837680db29045158a4307de066a022c0d7019e01f4051801d06ea16ec26782eb008900d606b80cf00fa028c00e8035073a16ec267816f2c0501160368df6806b035c067807d014600740be80350b7607fc065809923e2133c022898506a60b8cb01406d8f5e37e201ac01d019e035c03e80ad024605f405c8c8b06ea011c0fe803500021f1403690fd0f36471c1758dfc806b00d43c58b91230a2bca01ac787031201f40bf87050f1600d420c886b10e23d9447187610e864ebc3eb847507da0b8c08992f926a2523c5a24035962e4614608401d803a035c0be8035008e026a01ac17d01ae07f401a8713017a007422e80cf01e6025c06680b5077d033693280c3821a056201ac71301ae05f406781330186011c01a8e4d1cae11a471940c780fa02b2061c01d02fa035c04d401d8e2605f406b817b003a462c067815f0c460094056401d81ae05f40bd801d03f902f606b801f0ace02ee06780d701e502e6059815a801b003409140b180fa046a052c04b01a90136389804c80b7335402d844d017d012623f8049088e16ac659408d887a023414a409b803e081401f92e68123063c03f408d823a047c0fd407184d2389a036c5750eda052a02dccb1195e1224659404d8096041c059810102aa05ec0268573019e038c317850300b601bc2128c2d2b8e012c08380b302aa401c00280f529aa0f0c1e387c505ba0b9c040405b809603fc1ea8154809b03fc3c085730096033c0b8817d13de07940718005016602943898155009a0404317404d89ca139c0f48471004101160678171190900be3f491b2801f016c025800f005e035c02a80ab018e0b4c662804501420512022c0df022900e6067820b224a18bc02280e0805f0154169802f00aa1c4c05080dc805f04c402a80d9005e450438982d318c500be00780550acd003e026800f000a01540058039028201b488a802f000a034201cc00b18a6003c0028055005e035c389808d00e200e405d408d809a00140949115032900be00280550016012c0174087800a002c0a1814100d2205a007c055000a04c402d800f000a002c1504071800a002c11f404d800a0132036c00b18a5014e0028566807713fc01d404d81b604c2024c44708fe34c200fc0050275005604a80f280230eb44ff83aa801300140794007803e021a002c053017a030c0058005000e479400881931d1e023c8e3804b01363b2a003c007018602f40029147009201c4005804c800f030c00381910049001e061871301860982002c0c30e26014c005813d0012) (ReplayFast.packedGroup 6 0x80052496000a000c005001e008405e840d23660a4c000878702da46dc03682c905c500060008067004e00249e890f5000a0084001800700c2018c04440078012000c0338005000e534c9e8873700161f14067802f016a1bac6fe400b8012001487394d32a364ed2004c00328260012001c0050006004a003c20d000b0084001800d000a0024003840b150e035c01e82d30e26005c63180248013000c010800d000a0022003c00300420034002800700132a1c0248030800f000c010800d000a2d1c543804915ce035c01e803505a602fc3a5876111be23847f48f6b00ae3ecc3fb80bd00ee2d42002c003001a00140248a7e800b003400283dd000e022c0514007800600340028aeb012a29ac06b80090816001c473887501e6000c006800514d6035c0598017003a3ebc57185df15c9001e001800d0012102c002808d14d6035c00580b305a6005c3b0874300f22b743c780068017000c0068005001629aa004c003001a001453580d715c201ec00480b104390026001800d000a023453588df11c23fa47b581791fa600245714005801a004400280ad1f6a00245a94011800a00f400280d70099001600680030082017c0a982d300fe1c4c53e8005010a3312001c0210022000c00c80428023003459d800d00320e5c20c801510da3dac00880811f922baa008cfa1002202f42f5800d002a015400d80b3068623ea00dc03b002900460068397002a015420c887111c600443cb8c890e8602743af876106861bf405980231dc50046006820b00ba0e5c00a81c9074e03bc05980110686383a00cc019015a2f14037801480330f8c1cb841910da3e14054887111223dac31e949519024e34a31802d02ae03043938775008e538c24382d30036020c00c401580361c4c03e400d811a00340e480970446005400f8029011a00340e480970446006c041809f008900a605981531ac202f4064963a803f0054062801e804f014c03f401f805600a200ac08d1c8201c4046800d0392025c32b8223002a089c6da88371016026404180b3004e03246c24015801a063404380bc801b003404b865701a200ac0198015003e00ac019805105a6025406b822301e600dc01f840b002e1c4c047822f00ea20fc0614037812e5212019c01f012e088c01982d300fe028401b803f290900de1698223012e102c00b8713045e3594048883f018e030a019c00d00de010200fc08d003e010472080b30071007e015801f00a100ae0068093017602ac40383af00e5007e06b80b8802f019405e4015807a0142006c043003e00340248017080e00ac00a80408057003402482230bd600cc064802b090e033402d8a93043200da015c097005601166b180a11ac100ce006818d0bd636d40468dab014236a200bc01f001a005c0248223038200cc0248fa1049d00ce0c6819700b22b1a00fc0490ae6012c02080450066007c0274033841601a402e8017012e0604019810f1acd00ce11180af013601ac019404b82a6012c1058024802b020400a8064813f031c04f4045812e195c358402ba07e03f4015800d0f0e1d0c2f58044813f33040508cc280fb0b4c72b82d31c8602840ba4021818a008401c40238ae6034c02494bf29a201f40c080230d550276069803480ff1c4c0ba40678102003c026c713013a02da012c09501e6032c03380a70a02068c03f80250099027604a80f308fa02f4052807f0186143c27f8067013a027c61040a5811e0292068c3db1ed101ce7c280a880b33dec02c404580e6016200fc045003d01f603e8182814b011405240a7808a029a066c04502fd017e022805e8063011401840cb80fa0e0a064c04509f9021604280588107020c02c40c7808a1e8a03dc04500f502fe6208058817b011409140bb93e2016205ac07d067902be0229072815b461402c40ab9f2a0162054cc7900b1028e99a8058813f30ec02c409d808a30fa04dc0451fb902660928058812f03c402c409381920162046c54b00b102261a982e2806b011403e853b0069018e04f8062805f01f48d9840d005e3d5c504407f86ae164c03f40778eea044202cc04500b10136022804c8033112400c406580fa0b4c389847d00ee019200ac07d00aa0b4c3898077046a121c00a8c8f22823c8a037c05500dd021e0138038809b0294026408180fa03aa03ac121020d011e059804680df02cc1a54069809605ca031c0551705016e02a88b080a305ac5e2404f809605ea024c045191605ac027404780aa13e201fc045022500ee03e80e680731c4c1b4402b80fa1cfa013c0e301a6051a00fc07d224a082c8838038802b003c1c640118a021cf2005c0d70029001e00887130016001c00781bb02aa13fc00f8441004e00ac0338c8f08d6324a015c01f02ce048a013cc2f1a36019c1364011800e002c01b4007800e00140078014800b001405980aa800f02ec00380b30e25001e01e800b000e009402380d701360e32003c16b01ae06ec059816f01ae001a005c00b0166004425680148023002c01380e50c4a00ac00880b3012a012401d84bb04aa014401f8cd08093054c850403b816604e4072402b8dda12bc04980e8804f00ac0138011001605bc024803b01a64284668403b8016009c008802b007501460b78cd0809312ec01dc16f023601d482b402b804e002c059816b005601a425884bb291a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33009 : (runProg 6 (evenMask 217) (s33009,get4 s33009 0) p33009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z615,Z4516,Z615,Z615⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5593,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2277,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z158,Z3639,Z158,Z158⟩,⟨(R Z986 u84 84),Z4923,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1820,Z6494,Z1820,Z1820⟩,⟨Z2478,(R Z7551 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z329,Z3874,Z329,Z329⟩,⟨Z1304,(R (R Z5093 u22 22) u86 86),Z1304,Z1304⟩,⟨Z1953,Z6831,Z1953,Z1953⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7722 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4191 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1421,(R Z5331 u84 84),Z1421,Z1421⟩,⟨(R u106 Z2170 106),Z7137,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u106 Z2982 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,(R (R Z4736 u22 22) u86 86),Z722,Z722⟩,⟨Z1641,(R (R Z5970 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u109 Z2317 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3682,Z185,Z185⟩,⟨(R u29 Z1057 29),(R (R Z4952 u22 22) u86 86),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1836,Z6734,Z1836,Z1836⟩,⟨(R u113 Z2514 113),(R Z7611 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z366,Z4009,Z366,Z366⟩,⟨Z1346,Z5151,Z1346,Z1346⟩,⟨Z1975,Z6856,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z7769,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z542,(R (R (R Z4254 u22 22) u84 84) u86 86),Z542,Z542⟩,⟨Z1451,(R (R Z5419 u22 22) u86 86),Z1451,Z1451⟩,⟨(R u106 Z2187 106),(R (R Z7294 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4787 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1179,Z4981,Z1179,Z1179⟩,⟨Z1856,(R (R Z6785 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7654 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4064 u22 22) u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1381,(R (R Z5216 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u39 Z2035 39),(R (R Z6936 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7820,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z561,(R (R Z4327 u22 22) u86 86),Z561,Z561⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5449 u22 22) u86 86),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2220,Z7370,Z2220,Z2220⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,Z4829,Z936,Z936⟩,⟨Z1761,(R (R Z6322 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u109 Z2421 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z296 u86 86),Z3827,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1248 u84 84) u86 86),Z5059,(R (R Z1248 u84 84) u86 86),(R (R Z1248 u84 84) u86 86)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6807,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2588 49),(R Z7704 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z476,(R Z4127 u84 84),Z476,Z476⟩,⟨Z1401,Z5259,Z1401,Z1401⟩,⟨Z2074,(R (R Z7074 u16 16) u80 80),Z2074,Z2074⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z4351 u22 22) u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5516,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2242,(R (R Z7412 u16 16) u80 80),Z2242,Z2242⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4567,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z5611,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2286,(R (R Z7436 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z162,Z3647,Z162,Z162⟩,⟨Z993,Z4927,Z993,Z993⟩,⟨Z1824,Z6518,Z1824,Z1824⟩,⟨(R Z2485 u80 80),(R Z7560 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z340,Z3878,Z340,Z340⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨Z1960,Z6839,Z1960,Z1960⟩,⟨(R u60 Z2648 60),Z7734,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨Z1425,(R Z5342 u84 84),Z1425,Z1425⟩,⟨(R u106 Z2174 106),(R Z7162 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4751,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1650,Z5986,Z1650,Z1650⟩,⟨(R u109 Z2322 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3706,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1088 93),(R (R Z4956 u22 22) u86 86),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1844,(R (R Z6764 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u113 Z2518 113),(R Z7622 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z380,Z4027,Z380,Z380⟩,⟨Z1351,(R Z5194 u84 84),Z1351,Z1351⟩,⟨(R u39 Z1987 39),Z6863,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7777,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z546,(R Z4275 u84 84),Z546,Z546⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5425 u22 22) u86 86),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2198,(R (R Z7299 u16 16) u80 80),Z2198,Z2198⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4794 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z6234 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u109 Z2364 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z262,Z3760,Z262,Z262⟩,⟨Z1184,Z4992,Z1184,Z1184⟩,⟨Z1860,(R (R Z6789 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2553 113),(R Z7667 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4074,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1385,Z5225,Z1385,Z1385⟩,⟨(R u39 Z2039 39),(R (R Z6944 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u56 Z2794 56),(R Z7836 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z565,(R (R Z4331 u22 22) u86 86),Z565,Z565⟩,⟨(R u93 Z1487 93),(R (R Z5459 u22 22) u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2229,(R (R Z7398 u16 16) u80 80),Z2229,Z2229⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z953,Z4859,Z953,Z953⟩,⟨(R u39 Z1782 39),(R (R Z6334 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2456 u64 64),Z7490,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z300,Z3840,Z300,Z300⟩,⟨(R (R Z1252 u84 84) u120 120),Z5063,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z1917 109),Z6813,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),Z7708,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,(R (R Z4132 u22 22) u86 86),Z488,Z488⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7078 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u49 Z2901 49)⟩,⟨⟨Z594,Z4379,Z594,Z594⟩,⟨(R u93 Z1532 93),Z5526,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2250 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5654,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2299 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z166,Z3656,Z166,Z166⟩,⟨Z1003,(R (R (R Z4937 u22 22) u84 84) u86 86),Z1003,Z1003⟩,⟨Z1828,Z6606,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R Z7572 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3975,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨Z1966,Z6843,Z1966,Z1966⟩,⟨(R (R Z2678 u84 84) u124 124),Z7741,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z525,Z4211,Z525,Z525⟩,⟨(R u60 Z1429 60),(R Z5354 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2178 106),(R (R Z7191 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z768,Z4759,Z768,Z768⟩,⟨(R Z1656 u80 80),Z6014,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2329,(R (R Z7459 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3721,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z4966,Z1167,Z1167⟩,⟨Z1848,Z6772,Z1848,Z1848⟩,⟨(R u49 Z2525 49),(R Z7637 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,⟨Z1355,(R Z5202 u84 84),Z1355,Z1355⟩,⟨(R u39 Z1999 39),Z6872,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2746 56),Z7797,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z551,(R Z4296 u84 84),Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R Z5433 u22 22) u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2210,(R (R Z7303 u16 16) u80 80),Z2210,Z2210⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R (R Z4802 u22 22) u86 86),Z907,Z907⟩,⟨(R Z1736 u42 42),(R (R Z6298 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2386 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1193,Z5006,Z1193,Z1193⟩,⟨Z1864,(R Z6794 u24 24),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R Z7675 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5236,Z1390,Z1390⟩,⟨Z2045,(R (R Z7038 u16 16) u80 80),Z2045,Z2045⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z573,(R (R Z4335 u22 22) u86 86),Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R Z5475 u22 22) u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2233,(R (R Z7403 u16 16) u80 80),Z2233,Z2233⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z959,Z4908,Z959,Z959⟩,⟨Z1811,Z6350,Z1811,Z1811⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7500 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u39 Z309 39),Z3859,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1266 29),(R (R (R Z5073 u22 22) u84 84) u86 86),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1936,(R Z6819 u24 24),Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z7713,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4148,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1411,(R (R (R Z5315 u22 22) u84 84) u86 86),Z1411,Z1411⟩,⟨(R Z2107 u42 42),Z7089,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u113 Z2934 113)⟩,⟨⟨Z601,Z4426,Z601,Z601⟩,⟨(R u29 Z1555 29),Z5536,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2261 60),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4676,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5711,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7445 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z176,Z3675,Z176,Z176⟩,⟨(R Z1014 u24 24),(R Z4941 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1832,(R Z6670 u64 64),Z1832,Z1832⟩,⟨(R u113 Z2510 113),Z7583,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,(R (R Z3990 u22 22) u86 86),Z353,Z353⟩,⟨Z1342,Z5132,Z1342,Z1342⟩,⟨Z1971,Z6849,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z7749,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z534,Z4220,Z534,Z534⟩,⟨(R u60 Z1433 60),(R Z5368 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2183 106),(R (R Z7196 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4774,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6078,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7463 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),Z4973,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1852,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1852,Z1852⟩,⟨(R u49 Z2529 49),(R Z7645 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,⟨Z1359,(R (R Z5210 u22 22) u86 86),Z1359,Z1359⟩,⟨(R u39 Z2003 39),(R (R Z6932 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7809,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z557,(R (R Z4319 u22 22) u86 86),Z557,Z557⟩,⟨(R u29 Z1474 29),(R (R Z5443 u22 22) u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2214,Z7314,Z2214,Z2214⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z4808 u22 22) u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u106 Z1753 106),(R (R Z6310 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u109 Z2409 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z288,Z3773,Z288,Z288⟩,⟨Z1198,Z5024,Z1198,Z1198⟩,⟨Z1868,Z6801,Z1868,Z1868⟩,⟨(R u49 Z2576 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨(R u56 Z2050 56),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u56 Z2852 56)⟩,⟨⟨Z580,(R (R Z4347 u22 22) u86 86),Z580,Z580⟩,⟨(R u29 Z1501 29),Z5510,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2238,(R (R Z7407 u16 16) u80 80),Z2238,Z2238⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z980,Z4915,Z980,Z980⟩,⟨Z1815,Z6406,Z1815,Z1815⟩,⟨Z2469,Z7516,Z2469,Z2469⟩⟩,⟨⟨Z317,Z3864,Z317,Z317⟩,⟨(R u93 Z1286 93),(R (R Z5089 u22 22) u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,(R Z6823 u24 24),Z1945,Z1945⟩,⟨(R u113 Z2616 113),Z7718,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,Z4167,Z499,Z499⟩,⟨Z1416,(R (R (R Z5321 u22 22) u84 84) u86 86),Z1416,Z1416⟩,⟨(R u109 Z2122 109),(R Z7111 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u62 Z2953 62)⟩,⟨⟨Z611,Z4446,Z611,Z611⟩,⟨(R u29 Z1567 29),Z5572,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u106 Z2270 106),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4519,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),Z5599,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u106 Z2279 106),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z159,Z3641,Z159,Z159⟩,⟨Z988,Z4924,Z988,Z988⟩,⟨Z1821,Z6502,Z1821,Z1821⟩,⟨Z2482,Z7552,Z2482,Z2482⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨Z1307,(R (R Z5096 u22 22) u86 86),Z1307,Z1307⟩,⟨Z1954,Z6833,Z1954,Z1954⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7723,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4194 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1422 60),(R Z5335 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2171 106),Z7138,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨Z724,Z4737,Z724,Z724⟩,⟨Z1643,Z5974,Z1643,Z1643⟩,⟨(R u109 Z2318 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3683,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1065 u22 22),(R (R Z4953 u22 22) u86 86),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1837,Z6735,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z7612,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4012,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1347,Z5159,Z1347,Z1347⟩,⟨Z1976,Z6857,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z7770,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z543,(R (R (R Z4256 u22 22) u84 84) u86 86),Z543,Z543⟩,⟨(R Z1460 u84 84),(R (R Z5420 u22 22) u86 86),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u106 Z2188 106),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4788 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6173 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2359 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z249,Z3756,Z249,Z249⟩,⟨Z1180,Z4982,Z1180,Z1180⟩,⟨Z1857,(R (R Z6786 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4070,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1382,(R (R Z5217 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6938 u16 16) u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2787,Z7821,Z2787,Z2787⟩⟩,⟨⟨Z562,(R (R Z4328 u22 22) u86 86),Z562,Z562⟩,⟨(R u93 Z1484 93),(R (R Z5454 u22 22) u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,Z7372,Z2223,Z2223⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z4833,Z941,Z941⟩,⟨Z1765,(R (R Z6326 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7486 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3829,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),Z5060,(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6810,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2589 49),Z7705,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4128 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1402,Z5262,Z1402,Z1402⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7075 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z4352 u22 22) u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5521,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2247,(R (R Z7414 u16 16) u80 80),Z2247,Z2247⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4568,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5619,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2293 u124 124),(R (R Z7437 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z163,Z3649,Z163,Z163⟩,⟨Z997,Z4928,Z997,Z997⟩,⟨Z1825,Z6542,Z1825,Z1825⟩,⟨(R Z2486 u80 80),(R Z7563 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨Z1323,Z5104,Z1323,Z1323⟩,⟨Z1961,Z6840,Z1961,Z1961⟩,⟨(R (R Z2675 u120 120) u124 124),Z7735,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4203,Z518,Z518⟩,⟨(R u60 Z1426 60),(R Z5347 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2175 106),(R Z7166 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R Z4752 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1653 u80 80),Z5998,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2324 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3716,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1091 u86 86),(R (R Z4957 u22 22) u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1845,Z6765,Z1845,Z1845⟩,⟨(R u113 Z2519 113),(R Z7626 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z382,Z4028,Z382,Z382⟩,⟨Z1352,(R Z5195 u84 84),Z1352,Z1352⟩,⟨(R u39 Z1989 39),Z6864,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2737 56),Z7780,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z547,(R Z4276 u84 84),Z547,Z547⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5426 u22 22) u86 86),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2199,(R (R Z7300 u16 16) u80 80),Z2199,Z2199⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4799 u22 22) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u42 42),Z6238,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2382,(R (R Z7472 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z265,Z3761,Z265,Z265⟩,⟨Z1186,Z4997,Z1186,Z1186⟩,⟨Z1861,(R (R Z6791 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R Z7668 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4075,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1386,Z5229,Z1386,Z1386⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7840,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z567,(R (R Z4332 u22 22) u86 86),Z567,Z567⟩,⟨(R u93 Z1489 93),(R (R Z5464 u22 22) u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2230,Z2230⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z954,Z4904,Z954,Z954⟩,⟨(R u39 Z1783 39),(R (R Z6338 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2457 u16 16),Z7494,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z302,Z3854,Z302,Z302⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),Z5064,(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨(R Z1920 u103 103),Z6816,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z7710,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4139,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7080 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z2916 u61 61)⟩,⟨⟨Z595,Z4398,Z595,Z595⟩,⟨(R (R Z1552 u86 86) u126 126),Z5527,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u60 Z2252 60),(R (R Z7421 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z671,Z4602,Z671,Z671⟩,⟨(R (R Z1628 u24 24) u64 64),Z5658,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2302 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z167,Z3660,Z167,Z167⟩,⟨Z1004,(R Z4938 u84 84),Z1004,Z1004⟩,⟨Z1829,Z6630,Z1829,Z1829⟩,⟨(R u113 Z2507 113),(R Z7573 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3979,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,Z5118,Z1335,Z1335⟩,⟨Z1967,Z6846,Z1967,Z1967⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7742,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z529,Z4216,Z529,Z529⟩,⟨Z1430,(R Z5358 u84 84),Z1430,Z1430⟩,⟨(R u106 Z2179 106),(R (R Z7192 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R Z4768 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1657 u80 80),Z6018,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2331 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3724,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1169 u24 24),Z4968,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1849,Z6773,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z7638 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z4053,Z389,Z389⟩,⟨Z1356,(R Z5203 u84 84),Z1356,Z1356⟩,⟨(R u39 Z2000 39),(R Z6873 u64 64),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7801,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z554,(R (R Z4313 u22 22) u86 86),Z554,Z554⟩,⟨(R u29 Z1470 29),(R (R Z5434 u22 22) u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2211,(R (R Z7305 u16 16) u80 80),Z2211,Z2211⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z908 u22 22),(R (R Z4803 u22 22) u86 86),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1737 u42 42),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7476 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z282,Z3765,Z282,Z282⟩,⟨Z1195,Z5007,Z1195,Z1195⟩,⟨Z1865,Z6795,Z1865,Z1865⟩,⟨(R u113 Z2558 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,Z5238,Z1391,Z1391⟩,⟨(R u56 Z2046 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u56 Z2841 56)⟩,⟨⟨Z574,(R (R Z4336 u22 22) u86 86),Z574,Z574⟩,⟨(R u93 Z1496 93),(R (R Z5476 u22 22) u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2235,(R (R Z7404 u16 16) u80 80),Z2235,Z2235⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z960,Z4909,Z960,Z960⟩,⟨(R Z1812 u103 103),Z6358,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7501 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u39 Z310 39),Z3860,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1267 29),(R Z5076 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1937,(R Z6820 u24 24),Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z7715,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,⟨Z1412,(R (R (R Z5316 u22 22) u84 84) u86 86),Z1412,Z1412⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7101,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z605,Z4427,Z605,Z605⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2262 60),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4733,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5719,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3677,Z178,Z178⟩,⟨(R Z1015 u24 24),(R Z4942 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1833,(R (R Z6716 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z7585,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,(R (R Z3991 u22 22) u86 86),Z354,Z354⟩,⟨Z1343,Z5139,Z1343,Z1343⟩,⟨Z1972,Z6850,Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7753 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,Z4231,Z536,Z536⟩,⟨Z1440,(R Z5377 u84 84),Z1440,Z1440⟩,⟨(R u106 Z2184 106),(R (R Z7197 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z776,Z4775,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2338 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1173 u24 24),Z4974,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1853,(R (R Z6782 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z7646 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,(R (R Z4061 u22 22) u86 86),Z398,Z398⟩,⟨Z1360,(R (R Z5211 u22 22) u86 86),Z1360,Z1360⟩,⟨Z2030,(R (R Z6933 u16 16) u80 80),Z2030,Z2030⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7811 u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z558,(R (R Z4322 u22 22) u86 86),Z558,Z558⟩,⟨(R u29 Z1475 29),(R (R Z5444 u22 22) u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2215,Z7326,Z2215,Z2215⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4816,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u106 Z1755 106),(R (R Z6314 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z291,Z3774,Z291,Z291⟩,⟨Z1199,Z5042,Z1199,Z1199⟩,⟨Z1869,Z6804,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z7689,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z465,Z4104,Z465,Z465⟩,⟨Z1395,Z5249,Z1395,Z1395⟩,⟨Z2067,(R (R Z7071 u16 16) u80 80),Z2067,Z2067⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z581,(R (R Z4348 u22 22) u86 86),Z581,Z581⟩,⟨(R u29 Z1503 29),Z5511,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2239,(R (R Z7409 u16 16) u80 80),Z2239,Z2239⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨Z146,Z3633,Z146,Z146⟩,⟨(R Z983 u84 84),Z4916,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),Z6426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2472,Z7517,Z2472,Z2472⟩⟩,⟨⟨(R u39 Z318 39),Z3866,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1287 93),(R (R Z5090 u22 22) u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,(R Z6824 u24 24),Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z7719,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4168,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1417 60),(R (R (R Z5322 u22 22) u84 84) u86 86),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2164 106),(R Z7112 u24 24),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R Z612 u80 80),Z4452,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u106 Z2272 106),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4531,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1591 93),Z5603,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u106 Z2281 106),(R (R Z7434 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z160,Z3642,Z160,Z160⟩,⟨Z991,Z4925,Z991,Z991⟩,⟨Z1822,Z6506,Z1822,Z1822⟩,⟨(R Z2483 u80 80),Z7555,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z332,Z3876,Z332,Z332⟩,⟨Z1317,(R (R Z5097 u22 22) u86 86),Z1317,Z1317⟩,⟨Z1956,Z6834,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7730,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4195 u22 22) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1423 60),(R Z5340 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2172 106),(R Z7151 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4739,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1645,Z5978,Z1645,Z1645⟩,⟨(R u109 Z2319 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z189,Z3684,Z189,Z189⟩,⟨(R u93 Z1082 93),(R (R Z4954 u22 22) u86 86),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z6742,Z1838,Z1838⟩,⟨(R u113 Z2516 113),Z7618,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4015,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨(R u39 Z1983 39),Z6858,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2731 u125 125),Z7771,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z544,(R Z4260 u84 84),Z544,Z544⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5421 u22 22) u86 86),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2189,(R (R Z7296 u16 16) u80 80),Z2189,Z2189⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4789 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6190,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7469 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z256,Z3758,Z256,Z256⟩,⟨Z1181,Z4985,Z1181,Z1181⟩,⟨Z1858,(R (R Z6787 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z7662 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4071,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1383,Z5223,Z1383,Z1383⟩,⟨(R u39 Z2037 39),(R (R Z6940 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7822 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z563,(R (R Z4329 u22 22) u86 86),Z563,Z563⟩,⟨(R u93 Z1485 93),(R (R Z5455 u22 22) u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,Z7378,Z2224,Z2224⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z942,Z4850,Z942,Z942⟩,⟨(R u39 Z1770 39),(R (R Z6329 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2435,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z298 u86 86),Z3830,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z5061,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨(R u109 Z1905 109),Z6811,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z7706,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4130 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1403,Z5268,Z1403,Z1403⟩,⟨(R Z2078 u103 103),(R (R Z7076 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2893⟩,⟨⟨(R Z591 u16 16),Z4374,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),Z5522,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2248 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4572,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5638,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2297 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z164,Z3651,Z164,Z164⟩,⟨Z998,Z4931,Z998,Z998⟩,⟨Z1826,Z6546,Z1826,Z1826⟩,⟨(R Z2487 u80 80),(R Z7567 u24 24),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨Z1327,Z5105,Z1327,Z1327⟩,⟨Z1962,Z6841,Z1962,Z1962⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7736,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z519,Z4206,Z519,Z519⟩,⟨Z1427,(R Z5352 u84 84),Z1427,Z1427⟩,⟨(R u106 Z2176 106),(R (R Z7173 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,(R (R Z4753 u22 22) u86 86),Z750,Z750⟩,⟨Z1654,Z6002,Z1654,Z1654⟩,⟨(R u109 Z2326 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3718,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1148,(R (R Z4960 u22 22) u86 86),Z1148,Z1148⟩,⟨Z1846,Z6766,Z1846,Z1846⟩,⟨(R u113 Z2521 113),(R Z7629 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,Z4032,Z383,Z383⟩,⟨Z1353,(R Z5197 u84 84),Z1353,Z1353⟩,⟨(R u39 Z1996 39),(R Z6868 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2742 62),(R Z7781 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z548,(R Z4277 u84 84),Z548,Z548⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5431 u22 22) u86 86),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2204,(R (R Z7301 u16 16) u80 80),Z2204,Z2204⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨Z87,Z3510,Z87,Z87⟩,⟨Z883,(R (R Z4800 u22 22) u86 86),Z883,Z883⟩,⟨(R Z1734 u42 42),Z6270,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2383 45),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z270 u22 22),Z3762,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1187,Z5002,Z1187,Z1187⟩,⟨Z1862,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z7669 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5230,Z1388,Z1388⟩,⟨(R u56 Z2042 56),Z6954,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z2828 127),(R Z7845 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z568,(R (R Z4333 u22 22) u86 86),Z568,Z568⟩,⟨(R u93 Z1490 93),(R (R Z5467 u22 22) u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,(R (R Z7400 u16 16) u80 80),Z2231,Z2231⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z955,(R (R Z4906 u22 22) u86 86),Z955,Z955⟩,⟨Z1789,(R (R Z6342 u16 16) u80 80),Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),Z7495,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z305,Z3855,Z305,Z305⟩,⟨Z1254,Z5067,Z1254,Z1254⟩,⟨Z1924,(R Z6817 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R Z7711 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,Z4143,Z491,Z491⟩,⟨Z1409,(R (R (R Z5313 u22 22) u84 84) u86 86),Z1409,Z1409⟩,⟨Z2083,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R u60 Z2259 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z4603,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5674,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2303 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z172,Z3671,Z172,Z172⟩,⟨Z1005,(R Z4939 u84 84),Z1005,Z1005⟩,⟨Z1830,Z6658,Z1830,Z1830⟩,⟨(R u113 Z2508 113),Z7578,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3983,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1336,Z5121,Z1336,Z1336⟩,⟨Z1968,(R Z6847 u64 64),Z1968,Z1968⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7743,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z530,Z4217,Z530,Z530⟩,⟨(R u60 Z1431 60),(R Z5363 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2180 106),(R (R Z7194 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R (R Z4769 u22 22) u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1658 u80 80),(R (R Z6042 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7461 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1170 u24 24),Z4969,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1850,(R (R Z6779 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R (R Z7642 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z391,Z4054,Z391,Z391⟩,⟨Z1357,(R (R Z5208 u22 22) u86 86),Z1357,Z1357⟩,⟨(R u39 Z2001 39),(R Z6877 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u62 Z2751 62),Z7803,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z555,(R (R Z4317 u22 22) u86 86),Z555,Z555⟩,⟨(R u29 Z1471 29),(R (R Z5437 u22 22) u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2212,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2212,Z2212⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R (R Z4804 u22 22) u86 86),Z929,Z929⟩,⟨(R u106 Z1749 106),(R (R Z6306 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2395 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z284,Z3767,Z284,Z284⟩,⟨Z1196,Z5015,Z1196,Z1196⟩,⟨Z1866,Z6799,Z1866,Z1866⟩,⟨Z2574,(R (R Z7681 u24 24) u64 64),Z2574,Z2574⟩⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,⟨Z1392,Z5241,Z1392,Z1392⟩,⟨(R u56 Z2047 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 Z2843 56)⟩,⟨⟨Z575,(R (R Z4345 u22 22) u86 86),Z575,Z575⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5494 u22 22) u86 86),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2236,(R (R Z7405 u16 16) u80 80),Z2236,Z2236⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R Z1813 u103 103),Z6378,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2466,(R Z7506 u24 24),Z2466,Z2466⟩⟩,⟨⟨(R u39 Z315 39),Z3861,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1273 29),(R Z5079 u84 84),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1940,(R Z6821 u24 24),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z7716,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,⟨Z1413,(R (R (R Z5317 u22 22) u84 84) u86 86),Z1413,Z1413⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7108 u24 24),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2946⟩,⟨⟨Z606,Z4433,Z606,Z606⟩,⟨(R u29 Z1564 29),Z5545,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2264 u42 42),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4734,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1637,Z5774,Z1637,Z1637⟩,⟨(R u109 Z2314 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z180,Z3679,Z180,Z180⟩,⟨Z1042,(R Z4946 u84 84),Z1042,Z1042⟩,⟨Z1834,Z6724,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R Z7587 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,(R (R Z3992 u22 22) u86 86),Z357,Z357⟩,⟨Z1344,Z5142,Z1344,Z1344⟩,⟨Z1973,Z6851,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z7754,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z539,Z4232,Z539,Z539⟩,⟨Z1442,(R Z5384 u84 84),Z1442,Z1442⟩,⟨(R u106 Z2185 106),(R (R Z7200 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4784 u22 22) u84 84) u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7465 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,Z4979,Z1175,Z1175⟩,⟨Z1854,(R (R Z6783 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u49 Z2531 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4062 u22 22) u86 86),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1368,(R (R Z5212 u22 22) u86 86),Z1368,Z1368⟩,⟨(R u39 Z2032 39),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7816 u64 64),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z559,(R (R Z4325 u22 22) u86 86),Z559,Z559⟩,⟨(R u29 Z1477 29),(R (R Z5445 u22 22) u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2217,(R Z7336 u24 24),Z2217,Z2217⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),Z4821,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1756 106),(R (R Z6318 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 Z2412 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z294 u86 86),Z3823,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1200,(R Z5057 u84 84),Z1200,Z1200⟩,⟨Z1870,(R Z6805 u64 64),Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z7691,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z470,Z4123,Z470,Z470⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨Z2069,(R (R Z7072 u16 16) u80 80),Z2069,Z2069⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z585,(R (R Z4349 u22 22) u86 86),Z585,Z585⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5512,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2240,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3317⟩⟩,⟨⟨⟨Z147,Z3635,Z147,Z147⟩,⟨(R Z984 u84 84),(R Z4921 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,(R Z6466 u24 24),Z1818,Z1818⟩,⟨Z2473,Z7526,Z2473,Z2473⟩⟩,⟨⟨(R u39 Z320 39),Z3868,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1292 93),(R (R Z5091 u22 22) u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1948,(R (R Z6828 u24 24) u64 64),Z1948,Z1948⟩,⟨Z2628,Z7720,Z2628,Z2628⟩⟩,⟨⟨(R u106 Z501 106),Z4171,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1419,(R Z5328 u84 84),Z1419,Z1419⟩,⟨(R u106 Z2165 106),(R Z7113 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z613 u80 80),Z4470,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),Z5589,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2273,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2273,Z2273⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4556,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5608,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u106 Z2283 106),(R (R Z7435 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z161,Z3644,Z161,Z161⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨Z1823,Z6510,Z1823,Z1823⟩,⟨(R Z2484 u80 80),(R Z7556 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨Z1321,Z5102,Z1321,Z1321⟩,⟨Z1957,(R Z6838 u64 64),Z1957,Z1957⟩,⟨(R u56 Z2647 56),Z7733,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z506,(R (R Z4196 u22 22) u86 86),Z506,Z506⟩,⟨Z1424,(R Z5341 u84 84),Z1424,Z1424⟩,⟨(R u106 Z2173 106),(R Z7157 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4746,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1647,(R Z5982 u24 24),Z1647,Z1647⟩,⟨(R u109 Z2321 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3688,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1083 93),(R (R Z4955 u22 22) u86 86),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1839,(R (R Z6749 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u113 Z2517 113),Z7621,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4016,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1349,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1349,Z1349⟩,⟨(R u39 Z1984 39),(R Z6862 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2734,Z7776,Z2734,Z2734⟩⟩,⟨⟨Z545,(R Z4274 u84 84),Z545,Z545⟩,⟨(R Z1462 u124 124),(R (R Z5422 u22 22) u86 86),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2197,(R (R Z7298 u16 16) u80 80),Z2197,Z2197⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4790 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6210,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7470 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z258,Z3759,Z258,Z258⟩,⟨Z1182,Z4991,Z1182,Z1182⟩,⟨Z1859,(R (R Z6788 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4073,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,Z5224,Z1384,Z1384⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6941 u16 16) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2791 56),Z7830,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z564,(R (R Z4330 u22 22) u86 86),Z564,Z564⟩,⟨(R u93 Z1486 93),(R (R Z5458 u22 22) u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2225,(R Z7382 u64 64),Z2225,Z2225⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z943,Z4854,Z943,Z943⟩,⟨(R u39 Z1772 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨Z2446,(R Z7489 u24 24),Z2446,Z2446⟩⟩,⟨⟨(R Z299 u86 86),Z3832,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5062,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u109 Z1906 109),Z6812,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z7707,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z486,(R (R Z4131 u22 22) u86 86),Z486,Z486⟩,⟨Z1406,Z5271,Z1406,Z1406⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7077 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z593,Z4377,Z593,Z593⟩,⟨(R u93 Z1529 93),Z5523,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2249,(R (R Z7416 u16 16) u80 80),Z2249,Z2249⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4599,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u45 Z2298 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z165,Z3652,Z165,Z165⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨Z1827,Z6578,Z1827,Z1827⟩,⟨(R u49 Z2505 49),(R Z7570 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3902,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,Z5106,Z1329,Z1329⟩,⟨Z1963,Z6842,Z1963,Z1963⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7740 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z522,Z4207,Z522,Z522⟩,⟨(R u60 Z1428 60),(R Z5353 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2177 106),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z767,Z4757,Z767,Z767⟩,⟨(R Z1655 u80 80),Z6006,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7458 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z4961 u22 22) u86 86),Z1161,Z1161⟩,⟨Z1847,Z6769,Z1847,Z1847⟩,⟨(R u49 Z2523 49),(R Z7635 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z385,Z4051,Z385,Z385⟩,⟨Z1354,(R Z5199 u84 84),Z1354,Z1354⟩,⟨(R u39 Z1998 39),Z6869,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7782,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z550,(R Z4280 u84 84),Z550,Z550⟩,⟨(R u29 Z1468 29),(R (R Z5432 u22 22) u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,(R (R Z7302 u16 16) u80 80),Z2209,Z2209⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨(R Z906 u22 22),(R (R Z4801 u22 22) u86 86),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1735,(R (R Z6294 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7474 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨Z1190,Z5003,Z1190,Z1190⟩,⟨Z1863,Z6793,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R (R Z7672 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5235,Z1389,Z1389⟩,⟨(R u56 Z2044 56),(R (R Z6981 u24 24) u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z2831 127)⟩,⟨⟨Z569,(R (R Z4334 u22 22) u86 86),Z569,Z569⟩,⟨(R u93 Z1491 93),(R (R Z5468 u22 22) u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2232,(R (R Z7402 u16 16) u80 80),Z2232,Z2232⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z957,Z4907,Z957,Z957⟩,⟨Z1800,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1800,Z1800⟩,⟨(R (R Z2459 u16 16) u64 64),Z7496,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z308,Z3858,Z308,Z308⟩,⟨(R u29 Z1255 29),Z5068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1934,(R Z6818 u24 24),Z1934,Z1934⟩,⟨(R u113 Z2605 113),Z7712,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4147,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1410,(R (R (R Z5314 u22 22) u84 84) u86 86),Z1410,Z1410⟩,⟨(R u45 Z2095 45),Z7082,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z600,Z4423,Z600,Z600⟩,⟨(R u29 Z1554 29),Z5533,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2260,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2260,Z2260⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z4604,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5693,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2306 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z174,Z3672,Z174,Z174⟩,⟨Z1009,(R Z4940 u84 84),Z1009,Z1009⟩,⟨Z1831,Z6666,Z1831,Z1831⟩,⟨(R u113 Z2509 113),Z7582,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3989 u22 22) u86 86),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨Z1969,Z6848,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z4219,Z531,Z531⟩,⟨(R u60 Z1432 60),(R Z5364 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2182 106),(R (R Z7195 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4773,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u45 Z2333 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1171 u24 24),Z4970,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1851,(R (R Z6780 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u49 Z2528 49),(R Z7643 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z4055,Z392,Z392⟩,⟨Z1358,(R (R Z5209 u22 22) u86 86),Z1358,Z1358⟩,⟨(R u39 Z2002 39),(R Z6880 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7806,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z556,(R (R Z4318 u22 22) u86 86),Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z5438 u22 22) u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2213,Z7307,Z2213,Z2213⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4807 u22 22) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1751,(R (R Z6309 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z286,Z3771,Z286,Z286⟩,⟨Z1197,Z5023,Z1197,Z1197⟩,⟨Z1867,Z6800,Z1867,Z1867⟩,⟨Z2575,(R (R Z7684 u24 24) u64 64),Z2575,Z2575⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨Z1393,Z5242,Z1393,Z1393⟩,⟨(R u56 Z2049 56),(R (R Z7069 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u56 Z2846 56)⟩,⟨⟨Z579,(R (R Z4346 u22 22) u86 86),Z579,Z579⟩,⟨Z1500,Z5509,Z1500,Z1500⟩,⟨Z2237,(R (R Z7406 u16 16) u80 80),Z2237,Z2237⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z979,Z4912,Z979,Z979⟩,⟨(R Z1814 u103 103),Z6386,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2467,(R (R Z7511 u24 24) u64 64),Z2467,Z2467⟩⟩,⟨⟨(R u39 Z316 39),Z3862,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1281 93),(R (R Z5088 u22 22) u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,(R Z6822 u24 24),Z1943,Z1943⟩,⟨(R u113 Z2615 113),(R Z7717 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4156,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1414,(R (R (R Z5318 u22 22) u84 84) u86 86),Z1414,Z1414⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7110 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z607,Z4435,Z607,Z607⟩,⟨(R u29 Z1565 29),Z5553,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u106 Z2269 106),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),(R Z4735 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1639,Z5802,Z1639,Z1639⟩,⟨(R u109 Z2315 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3680,Z182,Z182⟩,⟨(R u29 Z1056 29),(R Z4947 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,Z6725,Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z7606,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z4007,Z360,Z360⟩,⟨Z1345,Z5148,Z1345,Z1345⟩,⟨Z1974,(R Z6855 u64 64),Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z7758 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z541,Z4235,Z541,Z541⟩,⟨Z1445,(R (R Z5418 u22 22) u86 86),Z1445,Z1445⟩,⟨(R u106 Z2186 106),Z7254,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4785 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6126,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7466 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨Z1177,Z4980,Z1177,Z1177⟩,⟨Z1855,(R (R Z6784 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u49 Z2532 49),(R Z7653 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4063 u22 22) u86 86),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1380,(R (R Z5213 u22 22) u86 86),Z1380,Z1380⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6935 u16 16) u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2785 u86 86) u126 126),Z7818,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z560,(R (R Z4326 u22 22) u86 86),Z560,Z560⟩,⟨(R u29 Z1478 29),(R (R Z5448 u22 22) u86 86),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2218,(R (R Z7342 u24 24) u64 64),Z2218,Z2218⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z934 u86 86),Z4828,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u106 Z1758 106),(R (R Z6321 u16 16) u80 80),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7484 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z295,Z3826,Z295,Z295⟩,⟨Z1235,(R (R Z5058 u22 22) u86 86),Z1235,Z1235⟩,⟨Z1871,(R Z6806 u24 24),Z1871,Z1871⟩,⟨(R u49 Z2587 49),(R Z7696 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,⟨Z1400,Z5258,Z1400,Z1400⟩,⟨Z2071,(R (R Z7073 u16 16) u80 80),Z2071,Z2071⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z4350 u22 22) u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1506 29),Z5515,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2241,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2241,Z2241⟩,Z3318⟩⟩,⟨⟨⟨Z148,Z3637,Z148,Z148⟩,⟨(R Z985 u84 84),(R (R Z4922 u22 22) u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,(R Z6470 u24 24),Z1819,Z1819⟩,⟨Z2475,Z7546,Z2475,Z2475⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨(R u93 Z1293 93),(R (R Z5092 u22 22) u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,Z6829,Z1951,Z1951⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7721,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z502,Z4172,Z502,Z502⟩,⟨(R u60 Z1420 60),(R Z5329 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2166 106),(R (R Z7117 u24 24) u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z614 u80 80),Z4476,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),Z5592,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2275,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2275,Z2275⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33009 ok33009)
