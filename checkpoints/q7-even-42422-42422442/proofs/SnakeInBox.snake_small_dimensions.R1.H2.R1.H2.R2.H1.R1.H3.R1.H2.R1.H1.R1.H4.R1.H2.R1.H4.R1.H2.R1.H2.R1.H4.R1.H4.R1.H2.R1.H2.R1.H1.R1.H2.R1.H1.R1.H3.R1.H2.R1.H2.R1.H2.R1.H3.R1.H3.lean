import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s30580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756691608480759824) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 1130533257969762312) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 1130533263338471512) (lf 57730333745221) (lf 57730333745221)) (node (lf 1112522164304265398) (lf 8781623046772594769956) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1188989885118226436) (lf 123156577894430) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 35737416622125) (lf 1107970730014720014) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540295949653041174) (lf 891787498379329544) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 3359007) (lf 1153056756886061112) (lf 3359007) (lf 3359007))) (node (node (lf 44531361898509) (lf 16913170600) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543159) (lf 16510050422) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 129751902421006) (lf 1892515) (lf 1892515)) (lf 3342691)) (node (node (lf 118759605059720) (lf 1008911881861595190) (lf 118759605059720) (lf 118759605059720)) (node (lf 12819226783) (lf 138005084799024) (lf 12819226783) (lf 12819226783)) (node (lf 16980484331) (lf 15972810800) (lf 16980484331) (lf 16980484331)) (lf 900814494413422636))) (node (node (node (lf 7158066364012550996100) (lf 123156577779728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 747682759690207244) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 1099009161364930670) (lf 128107668906121) (lf 128107668906121)) (node (lf 141304224719085) (lf 9076770953051996094502) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13490266249) (lf 1008911880250982430) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 1130533258775068692) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1153040260990173192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326247) (lf 8781623064364780814404) (lf 3326247) (lf 3326247))) (node (node (lf 1234013787166769171) (lf 954868685662060588) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 417835) (lf 1130531060825522212) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 972855590743834638) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 8191210140077751713934) (lf 123158994092096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 140754334187576) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 118760409858116) (lf 1957999) (lf 1957999)) (lf 123158389964846))) (node (node (node (lf 10000375941) (lf 1008901983706660880) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 1071941932861472780) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 8707538817509052563464) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141304157438144) (lf 118753162035248) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 95117487743109) (lf 900814494748966956) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322458773) (lf 85222218137622) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 118756651761676) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3408183) (lf 8781695123058330501190) (lf 3408183) (lf 3408183))) (node (node (lf 30238650327047) (lf 1135006073821233198) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056347) (lf 1130512369261789222) (lf 2056347) (lf 2056347)) (node (lf 7986864231) (lf 135249997512726) (lf 7986864231) (lf 7986864231)) (lf 112163273441296)) (node (node (lf 99517413499013) (lf 16913170636) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1130538759554515012) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443662547) (lf 16509747280) (lf 16443662547) (lf 16443662547)) (lf 900825483422752832))) (node (node (node (lf 9597689991) (lf 1135017066924408848) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 137998239137806) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 882780298319101960) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 891813886658396216) (lf 3244301) (lf 3244301))) (node (node (lf 87420906365067) (lf 900819992307105846) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855654) (lf 16845832248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101313240) (lf 1062926485121794060) (lf 15101313240) (lf 15101313240)) (node (lf 3227973) (lf 140753998102608) (lf 3227973) (lf 3227973))) (node (node (lf 118209782210711) (lf 138553498910766) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 138001057775664) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 134151425392676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 95668787241006)) (node (node (lf 100616656707719) (lf 747682759421771784) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 118757658394704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1103514964915290292) (lf 7305658340891777351716) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 138551888470088)))) (node (node (node (node (lf 1138821) (lf 918821195066097680) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1130537656016338952) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 1130538760896692312) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815065) (lf 9076843009546522525732) (lf 7986815065) (lf 7986815065))) (node (node (lf 11342520455) (lf 7379472335485979164702) (lf 11342520455) (lf 11342520455)) (node (lf 1369121227842879504) (lf 738675560972320788) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804250415315) (lf 9076689871766028861448) (lf 135804250415315) (lf 135804250415315)) (node (lf 3490079) (lf 9002902928456405270596) (lf 3490079) (lf 3490079))) (node (node (lf 26939175837705) (lf 7379481350381815316524) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 747687708499165220) (lf 12416639157) (lf 12416639157)) (node (lf 8929278100447367282850) (lf 8781388847497343172622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309929)) (node (node (lf 1269899) (lf 116561924243510) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 1130511270958104632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104127639725) (lf 107764488110136) (lf 139104127639725) (lf 139104127639725)) (lf 123156846370860))) (node (node (node (lf 2483101701) (lf 6715389541134645952528) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1130504670935449612) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296258696) (lf 140753461534830) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9445872513900345131196) (lf 1071957873766367280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9597722763) (lf 116561924046878) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 1130538756333289492) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 8781713103371979554824) (lf 1777753) (lf 1777753)) (node (lf 3506477) (lf 9076843027138708570180) (lf 3506477) (lf 3506477))) (node (node (lf 1220629) (lf 1008916279237083180) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 1130534359360454692) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 9932505108) (lf 16443613413) (lf 16443613413)) (lf 3408255)) (node (node (lf 1368227) (lf 1008923977160769600) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 138001863278660) (lf 1663171) (lf 1663171)) (node (lf 131407344877742) (lf 13288210502) (lf 131407344877742) (lf 131407344877742)) (lf 112162266964020))) (node (node (node (lf 13221666949) (lf 1008905282241593360) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1107970729880502284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747471) (lf 108860778528776) (lf 7449747471) (lf 7449747471)) (node (lf 3219847) (lf 17180524592) (lf 3219847) (lf 3219847))) (node (node (lf 774698310208405636) (lf 123156846411820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002839869819446395028) (lf 1130531059885998102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 17181016076) (lf 1826971) (lf 1826971)) (node (lf 3391803) (lf 1153055658313941062) (lf 3391803) (lf 3391803))) (node (node (lf 12282159251) (lf 1008911881324724270) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 1130522264866586662) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 8560181045397803286550) (lf 7986798631) (lf 7986798631)) (lf 92369916772382)) (node (node (lf 8412490009117514285188) (lf 138552828133462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 138001997496390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224480056519836713138) (lf 134154915053656) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123158187761728))) (node (node (node (lf 10134610055) (lf 138552156487696) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 1130512367651176462) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 140746615554056) (lf 134704470204565) (lf 134704470204565)) (node (lf 3490065) (lf 972878680488017976) (lf 3490065) (lf 3490065))) (node (node (lf 96217938927759) (lf 116561118822464) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 16845946950) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 1153056753933271052) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 9076843038133824847960) (lf 3162439) (lf 3162439))) (node (node (lf 14563860629) (lf 1135012671293751348) (lf 14563860629) (lf 14563860629)) (node (lf 532543) (lf 138001997414448) (lf 532543) (lf 532543)) (node (lf 15638257833) (lf 101166210285606) (lf 15638257833) (lf 15638257833)) (lf 105564391891008)) (node (node (lf 127005875364007) (lf 828747552714588168) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 129752774836304) (lf 48933166964805) (lf 48933166964805)) (node (lf 974951) (lf 7305739405685070168100) (lf 974951) (lf 974951)) (lf 15034056899)))) (node (node (node (node (lf 1204359) (lf 774711504548495376) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 698136016963354636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 1130534363923857512) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597305) (lf 7305739406784581795878) (lf 7852597305) (lf 7852597305))) (node (node (lf 92918464454789) (lf 7379481342685233922078) (lf 92918464454789) (lf 92918464454789)) (node (lf 3691421747) (lf 1130504671472320532) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1062924286098538504) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260709) (lf 1044942872669454404) (lf 3260709) (lf 3260709))) (node (node (lf 10035244958226898321416) (lf 918833291573231660) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106115288703145) (lf 1130504672546062372) (lf 106115288703145) (lf 106115288703145)) (node (lf 7047258181) (lf 972855590743572494) (lf 7047258181) (lf 7047258181)) (lf 3342701)) (node (node (lf 157234323775502) (lf 123159530881078) (lf 157234323775502) (lf 157234323775502)) (node (lf 1441187618913452080) (lf 1130522266074546232) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676909) (lf 127555697705016) (lf 15906676909) (lf 15906676909)) (lf 819750800632234030))) (node (node (node (lf 4630618117) (lf 954857688666570768) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1130512367516958732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 8707493781512778776584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 210014640652350) (lf 107757508788272) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 13624270987) (lf 138552693473310) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 1130493676490096662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 7231790286609372577804) (lf 14564384981) (lf 14564384981)) (node (lf 3506479) (lf 1071965570347958342) (lf 3506479) (lf 3506479))) (node (node (lf 117110136283283) (lf 123158993928236) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 1130538757407031332) (lf 1564843) (lf 1564843)) (node (lf 16443547813) (lf 135249863294996) (lf 16443547813) (lf 16443547813)) (lf 3539327)) (node (node (lf 10773132750418740527108) (lf 123158994157640) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459205866317692932) (lf 1130531062973005892) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 17248919785) (lf 130855172161606) (lf 17248919785) (lf 17248919785)) (lf 864791194952532022))) (node (node (node (lf 1543577607) (lf 918839886764048400) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 1130485979371716622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 129751499767816) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 1108013059601662000) (lf 3514795) (lf 3514795))) (node (node (lf 918828891447050372) (lf 900815594260594734) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 1130538756467507222) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 828739301008605196) (lf 2056395) (lf 2056395)) (node (lf 3375425) (lf 1108004263508508752) (lf 3375425) (lf 3375425))) (node (node (lf 14429708439) (lf 1008916279371300910) (lf 14429708439) (lf 14429708439)) (node (lf 499757) (lf 1130533259983028262) (lf 499757) (lf 499757)) (node (lf 15638257863) (lf 9076843001849941131286) (lf 15638257863) (lf 15638257863)) (lf 864777994370547742)) (node (node (lf 10846928735012479320070) (lf 1130480481410842632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655336967) (lf 1130531063107223622) (lf 47833655336967) (lf 47833655336967)) (node (lf 134706483601589) (lf 135255500439656) (lf 134706483601589) (lf 134706483601589)) (lf 112163609141320))) (node (node (node (lf 13355901063) (lf 1135024763505917968) (lf 13355901063) (lf 13355901063)) (node (lf 131404458746023) (lf 1130522263255973902) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098995421161226388) (lf 7305793433487435923464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 140749837041720) (lf 3162391) (lf 3162391))) (node (node (lf 711647915559436422) (lf 112163609182280) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925158) (lf 16846094424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 12416360585) (lf 963882482523619380) (lf 12416360585) (lf 12416360585)) (node (lf 4228243487) (lf 138003205521456) (lf 4228243487) (lf 4228243487)) (node (lf 1049465172316979368) (lf 17181229094) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 15033761955)) (node (node (lf 8486285992611741450374) (lf 891797947497889800) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 134150821412944) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986667575) (lf 7969876235535350530084) (lf 7986667575) (lf 7986667575)) (lf 15034122307)))) (node (node (node (node (lf 1335435) (lf 900812294115098640) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 10403020812) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1130538761970434152) (lf 128106595147913) (lf 128106595147913)) (node (lf 1693417238545760312) (lf 891803991053746214) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 110512261111941) (lf 1135006072747491358) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282388627) (lf 85222083919892) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 140746615816200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211559) (lf 1107993268392165444) (lf 3211559) (lf 3211559))) (node (node (lf 9731948684) (lf 918834391084875820) (lf 9731948684) (lf 9731948684)) (node (lf 864792845495992488) (lf 1130512369127571492) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7315693605) (lf 882783597659455502) (lf 7315693605) (lf 7315693605)) (lf 3375481)) (node (node (lf 855771350710796430) (lf 138553498976310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 1130534360702631992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127590573) (lf 135252279214136) (lf 139104127590573) (lf 139104127590573)) (lf 112161864310830))) (node (node (node (lf 9463472261) (lf 6641611572038928285712) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 1044920335097200652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 6789041405042750504968) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249050849) (lf 108857020432432) (lf 17249050849) (lf 17249050849))) (node (node (lf 9887652990688889487364) (lf 783720904437121068) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973625493) (lf 882790749182656534) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493385) (lf 101164465455116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309873) (lf 8560262136579375169606) (lf 3309873) (lf 3309873))) (node (node (lf 117110136283269) (lf 1008923975818592300) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 1130504672680280102) (lf 1466523) (lf 1466523)) (node (lf 7449944167) (lf 108861718052886) (lf 7449944167) (lf 7449944167)) (lf 810737552788455440)) (node (node (lf 99517413531813) (lf 1008923977697640520) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 1130534361507938372) (lf 117111747322053) (lf 117111747322053)) (node (lf 17181802728) (lf 14496235600) (lf 17181802728) (lf 17181802728)) (lf 963877534855512118))) (node (node (node (lf 2617368583) (lf 1135012668877832208) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 1130493675953225742) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 8707601867903835865096) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 7305793459875714990136) (lf 3227913) (lf 3227913))) (node (node (lf 2080514063) (lf 138550143418414) (lf 2080514063) (lf 2080514063)) (node (lf 65424767508503) (lf 16845684774) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321375) (lf 140746883989516) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 1099005860212703312) (lf 3522881) (lf 3522881))) (node (node (lf 100615985488019) (lf 123159530815534) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 1130537658029604902) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 11006509092) (lf 16040911015) (lf 16040911015)) (lf 138549405138974)) (node (node (lf 88859811120685952352403462) (lf 1130485978969063432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 1130534361642156102) (lf 127008023044231) (lf 127008023044231)) (node (lf 134705544077493) (lf 135255903092846) (lf 134705544077493) (lf 134705544077493)) (lf 963880282359513160))) (node (node (node (lf 9740205138888510980100) (lf 819747501761806366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071952929991475342) (lf 1130533258372415502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 8707745983091911983112) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 9003056044246666379320) (lf 3375389) (lf 3375389))) (node (node (lf 783713206178758790) (lf 14228750504) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 16846258284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 108861181181966) (lf 1876131) (lf 1876131)) (lf 3162467)) (node (node (lf 101165137297544) (lf 1008923976355463220) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575599) (lf 138004547862576) (lf 12953575599) (lf 12953575599)) (node (lf 16040943819) (lf 655408) (lf 16040943819) (lf 16040943819)) (lf 783720904101576748)) (node (node (lf 92919941079177) (lf 1130522262853320712) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 17181139024) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805928259766) (lf 9002902910864219226148) (lf 135805928259766) (lf 135805928259766)) (lf 138552827101251))))) (node (node (node (node (node (lf 90119) (lf 6346391609265000529936) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 1071941932593037320) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 1071975468972752984) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913385) (lf 9002983975657512042532) (lf 7986913385) (lf 7986913385))) (node (node (lf 9731907719) (lf 138549740683294) (lf 9731907719) (lf 9731907719)) (node (lf 26941189365777) (lf 1130538755930636302) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104419557713690646) (lf 7969885227341442498568) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3408159) (lf 891820483728162884) (lf 3408159) (lf 3408159))) (node (node (lf 26939175854089) (lf 123159664984150) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543157) (lf 16846340214) (lf 4362543157) (lf 4362543157)) (node (lf 1990891) (lf 130851414065166) (lf 1990891) (lf 1990891)) (lf 3178857)) (node (node (lf 118759605043336) (lf 918844287360761910) (lf 118759605043336) (lf 118759605043336)) (node (lf 864796144030826654) (lf 135250333057072) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906726093) (lf 16375513136) (lf 15906726093) (lf 15906726093)) (lf 112161730093100))) (node (node (node (lf 1089541) (lf 138549740568592) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 1130494775330652172) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 1130537662861443182) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 141304224719037) (lf 101160438923312) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7379454313395251101828) (lf 1135012669817356318) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339638579237) (lf 1071941933398343700) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 8707908112678497615880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375405) (lf 1153040265016705092) (lf 3375405) (lf 3375405))) (node (node (lf 10134659219) (lf 1008911881190506540) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371881738282) (lf 1062939682415673380) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443580645) (lf 1044913185855504398) (lf 16443580645) (lf 16443580645)) (lf 3416479)) (node (node (lf 303139) (lf 138552156880960) (lf 303139) (lf 303139)) (node (lf 581699) (lf 891820488761327684) (lf 581699) (lf 581699)) (node (lf 909359) (lf 127556503011396) (lf 909359) (lf 909359)) (lf 138550143377454))) (node (node (node (lf 11074117765) (lf 1135002773273034768) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1130534357749841932) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 9127198728) (lf 129756131000460) (lf 129756131000460)) (node (lf 3162371) (lf 127550328799280) (lf 3162371) (lf 3162371))) (node (node (lf 112709673787525) (lf 112161730134060) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936804533563976614036) (lf 137998776270870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 129751768203276) (lf 1827027) (lf 1827027)) (node (lf 3424567) (lf 9003056051943247773766) (lf 3424567) (lf 3424567))) (node (node (lf 47832447049751) (lf 7896026214343152943150) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 91269867634726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927751) (lf 17181098006) (lf 7449927751) (lf 7449927751)) (lf 123154966536208)) (node (node (lf 125906229502117) (lf 123159665279062) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 140750642962500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443662515) (lf 2097232) (lf 16443662515) (lf 16443662515)) (lf 963875884313002048))) (node (node (node (lf 10134560903) (lf 116561923932176) (lf 10134560903) (lf 10134560903)) (node (lf 91276186993368266130636814) (lf 1130504671069667342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771141) (lf 891787497708060680) (lf 134704738771141) (lf 134704738771141)) (node (lf 3162383) (lf 8560181064089500958776) (lf 3162383) (lf 3162383))) (node (node (lf 96216999387275) (lf 963870387090407478) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 13154607172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668568) (lf 140746884251660) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260741) (lf 8707908156658962727000) (lf 3260741) (lf 3260741))) (node (node (lf 7896026205551422750854) (lf 1008906384169156660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 107762541953072) (lf 4362592311) (lf 4362592311)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841)) (lf 107214062026798)) (node (node (lf 127005875314855) (lf 1130494775062216712) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 138003205521488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135041811574325428) (lf 7969741127546529169444) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 117661435084867)))) (node (node (node (node (lf 1335429) (lf 954849992085061648) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 1107970729612066824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 1062977065811017832) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815033) (lf 9076870031144286797860) (lf 7986815033) (lf 7986815033))) (node (node (lf 13490004103) (lf 918828892587130910) (lf 13490004103) (lf 13490004103)) (node (lf 1369129474381430800) (lf 1130493676355878932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 135804653084887) (lf 1153030365385375752) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178789) (lf 9076689904751377694788) (lf 3178789) (lf 3178789))) (node (node (lf 44531361882121) (lf 918829993038299180) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115288719529) (lf 1130494776941264932) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876069) (lf 828740400520232974) (lf 1876069) (lf 1876069)) (lf 3342697)) (node (node (lf 156134677839884) (lf 123158994010166) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 1130512370469748792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307900154029) (lf 108863999754296) (lf 130307900154029) (lf 130307900154029)) (lf 123158389948460))) (node (node (node (lf 4630585349) (lf 7084324422609508073488) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 882790748511567884) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296242312) (lf 1130538762775740532) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1153060609606975676) (lf 1107986671322202160) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11476770955) (lf 123158993813534) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 140747891441684) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 9003074032256896827400) (lf 5973401673) (lf 5973401673)) (node (lf 3359023) (lf 1153055658179723332) (lf 3359023) (lf 3359023))) (node (node (lf 1243022085866012676) (lf 1135017068803457068) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548443) (lf 1098968479434702884) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933)) (lf 3441023)) (node (node (lf 1400995) (lf 1135024766727143488) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 972885282054144068) (lf 1728707) (lf 1728707)) (node (lf 16040960233) (lf 118760544075846) (lf 16040960233) (lf 16040960233)) (lf 963869287243235380))) (node (node (node (lf 13221798021) (lf 918834389205827600) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 1130538755796418572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449665551) (lf 9127460872) (lf 7449665551) (lf 7449665551)) (node (lf 3350935) (lf 1044953867785797680) (lf 3350935) (lf 3350935))) (node (node (lf 918813498284261508) (lf 138550009200684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 1130533258909286422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 7305649320498383061004) (lf 1728715) (lf 1728715)) (node (lf 3506491) (lf 1044953867785797712) (lf 3506491) (lf 3506491))) (node (node (lf 14429642899) (lf 1135012670891098158) (lf 14429642899) (lf 14429642899)) (node (lf 532541) (lf 1044926383417786406) (lf 532541) (lf 532541)) (node (lf 6912794663) (lf 972859988790345750) (lf 6912794663) (lf 6912794663)) (lf 774708756708950046)) (node (node (lf 8412526037914533249156) (lf 16913268948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 972886381565771846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007157) (lf 135254426697816) (lf 2007157) (lf 2007157)) (lf 123158390112320))) (node (node (node (lf 11208351879) (lf 123159530569744) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 85221681266702) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070630109380) (lf 7305739390291907379208) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3490067) (lf 1044936275599687736) (lf 3490067) (lf 3490067))) (node (node (lf 96217938911371) (lf 963875884648546368) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 1269840) (lf 135802102669463) (lf 135802102669463)) (node (lf 876647) (lf 82472901722126) (lf 876647) (lf 876647)) (node (lf 3293511) (lf 9076897081329353392216) (lf 3293511) (lf 3293511))) (node (node (lf 12416376969) (lf 954873084245508148) (lf 12416376969) (lf 12416376969)) (node (lf 4228309039) (lf 10402529328) (lf 4228309039) (lf 4228309039)) (node (lf 15638241481) (lf 11140726822) (lf 15638241481) (lf 15638241481)) (lf 13691805864)) (node (node (lf 127005338427527) (lf 1130504670667014152) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 138004547862608) (lf 57729259987013) (lf 57729259987013)) (node (lf 974935) (lf 7969822192339821985828) (lf 974935) (lf 974935)) (lf 16913105059)))) (node (node (node (node (lf 1335431) (lf 783718703803252752) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 698139315498287116) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 1099005862830047336) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852466233) (lf 7969822193439333613606) (lf 7852466233) (lf 7852466233))) (node (node (lf 110510650499205) (lf 1008901984646184990) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282405043) (lf 882790749048438804) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 1071931485487497224) (lf 135804116164807) (lf 135804116164807)) (node (lf 3309861) (lf 1062957271447371844) (lf 3309861) (lf 3309861))) (node (node (lf 79724190736521) (lf 954862088592195628) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526453) (lf 882795697320525860) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 1107963581577953294) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 1288063580368977934) (lf 138552693669942) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 141300197744825) (lf 1130531062167699512) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980484301) (lf 129754720993336) (lf 16980484301) (lf 16980484301)) (lf 864786796906020910))) (node (node (node (lf 2483200005) (lf 7895981161854204739600) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 85221547048972) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 9076428662987640897544) (lf 130305886871749) (lf 130305886871749)) (node (lf 25636552766) (lf 972885277557686320) (lf 25636552766) (lf 25636552766))) (node (node (lf 7453250302387237781643) (lf 1008923974879068190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 85222217875478) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 90169349013516) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178801) (lf 1098987168514834502) (lf 3178801) (lf 3178801))) (node (node (lf 12147925125) (lf 138552156717100) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 140748495478820) (lf 1564827) (lf 1564827)) (node (lf 15369543845) (lf 828743700665794580) (lf 15369543845) (lf 15369543845)) (lf 92369916657680)) (node (node (lf 10773348923200854310916) (lf 138552156946504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 1062957274601717828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15973843176) (lf 134153707094086) (lf 15973843176) (lf 15973843176)) (lf 900819985864613942))) (node (node (node (lf 2617319431) (lf 954868683783012368) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 10403037198) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 134149546344456) (lf 16309199059) (lf 16309199059)) (node (lf 3547567) (lf 1108016358136594480) (lf 3547567) (lf 3547567))) (node (node (lf 918828891648401540) (lf 112161864351790) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930791) (lf 11007123492) (lf 34638441930791) (lf 34638441930791)) (node (lf 1663131) (lf 891789696731316236) (lf 1663131) (lf 1663131)) (node (lf 3408193) (lf 140751984590928) (lf 3408193) (lf 3408193))) (node (node (lf 12282159239) (lf 1135017068937674798) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 1071947981182058534) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 11006246948) (lf 15638257831) (lf 15638257831)) (lf 900827138461597726)) (node (node (lf 10847144912193109418018) (lf 698136016694919176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 1062958374113345606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104664461525) (lf 17181769832) (lf 139104664461525) (lf 139104664461525)) (lf 112163608395843))) (node (node (node (lf 13356032135) (lf 138553498664976) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 1044920335231418382) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070629994644) (lf 882780299124572168) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211543) (lf 8560262128882793775160) (lf 3211543) (lf 3211543))) (node (node (lf 783705509597364358) (lf 963880282695057480) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 15570526312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 9529851918) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 14563844233) (lf 123158993993780) (lf 14563844233) (lf 14563844233)) (node (lf 516143) (lf 127553751547952) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 12348489776) (lf 7449976939) (lf 7449976939)) (lf 15033761859)) (node (node (lf 8486322021408760414342) (lf 1130512367248523272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 138005084799056) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805995245751) (lf 7969885242734605287460) (lf 135805995245751) (lf 135805995245751)) (lf 16913170499)))) (node (node (node (node (lf 1597579) (lf 112161461501968) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 16845471756) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 140753058881640) (lf 128107668906181) (lf 128107668906181)) (node (lf 2072827) (lf 8560181054193896308774) (lf 2072827) (lf 2072827))) (node (node (lf 11342585993) (lf 1008906382692761630) (lf 11342585993) (lf 11342585993)) (node (lf 16308953267) (lf 137998642053140) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227943) (lf 140750642348100) (lf 3227943) (lf 3227943))) (node (node (lf 9731948680) (lf 7896026213243641315372) (lf 9731948680) (lf 9731948680)) (node (lf 516157) (lf 972867689868099620) (lf 516157) (lf 516157)) (node (lf 7852564549) (lf 891790796914212878) (lf 7852564549) (lf 7852564549)) (lf 3424633)) (node (node (lf 999886538786652302) (lf 954873085050814528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 1098979474550980664) (lf 140750441922748) (lf 140750441922748)) (node (lf 130307497500845) (lf 17181376568) (lf 130307497500845) (lf 130307497500845)) (lf 112163273687086))) (node (node (node (lf 10000343173) (lf 7379481334988652527632) (lf 10000343173) (lf 10000343173)) (node (lf 90673421184014633310388236) (lf 1130531059214909452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 129756131049668) (lf 7305550239107557474312) (lf 129756131049668) (lf 129756131049668)) (node (lf 17249050817) (lf 972886377069330480) (lf 17249050817) (lf 17249050817))) (node (node (lf 95117487743115) (lf 810742502201393196) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 1130511268676403222) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272277) (lf 107761535320076) (lf 15101272277) (lf 15101272277)) (node (lf 3375413) (lf 8781623065464292442182) (lf 3375413) (lf 3375413))) (node (node (lf 954862087049461892) (lf 1135024765384966188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 882796796832153638) (lf 2056371) (lf 2056371)) (node (lf 7986815079) (lf 10066984982) (lf 7986815079) (lf 7986815079)) (lf 819744752043212816)) (node (node (lf 95119098552453) (lf 1135024767264014408) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 1098986071620747332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990771) (lf 15570108496) (lf 1990771) (lf 1990771)) (lf 123157517459510))) (node (node (node (lf 2617434119) (lf 918844284810625040) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060967) (lf 747682759824424974) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309182611) (lf 747672310303211528) (lf 16309182611) (lf 16309182611)) (node (lf 3293449) (lf 882806687403638840) (lf 3293449) (lf 3293449))) (node (node (lf 3154255887) (lf 900818892795478068) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 1269808) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038111) (lf 8560117989505461846028) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 1108013059601662032) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 138552693604398) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 1107976778201088038) (lf 16980091061) (lf 16980091061)) (node (lf 16577781959) (lf 118758262374436) (lf 16577781959) (lf 16577781959)) (lf 138549068849182)) (node (node (lf 100617059377319) (lf 10402988040) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575462789314) (lf 1130537660177088582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135041812513980628) (lf 135256305746036) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 963880277192015939))) (node (node (node (lf 9740205138888510980100) (lf 864783498035593246) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 1071941932995690510) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 9002893888271801679880) (lf 65426915254295) (lf 65426915254295)) (node (lf 3391773) (lf 9076843020541638803512) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 117661435756630) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 15973179502) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 9530114062) (lf 1925351) (lf 1925351)) (lf 3195235)) (node (node (lf 118757323341960) (lf 1135024765921837108) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953575583) (lf 130852286480432) (lf 12953575583) (lf 12953575583)) (node (lf 9224444023324234301610) (lf 14496235568) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810742501865848876)) (node (node (lf 128104447402149) (lf 1044920334828765192) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 17181925456) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805928128694) (lf 9076689887159191650340) (lf 135805928128694) (lf 135805928128694)) (lf 16913268899))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6420178585559972954128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1130534357481406472) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1130534362850115672) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986913369) (lf 9076770951952484466724) (lf 7986913369) (lf 7986913369))) (node (node (lf 92918464454791) (lf 6420241643651337650206) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622097) (lf 140747891392526) (lf 35737416622097) (lf 35737416622097)) (node (lf 1540295949585793046) (lf 8560181037701221892104) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3440927) (lf 7969885260326791331908) (lf 3440927) (lf 3440927))) (node (node (lf 44531361898505) (lf 138552827773014) (lf 44531361898505) (lf 44531361898505)) (node (lf 1405158271937331252) (lf 2097307) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1925283) (lf 134149948997646) (lf 1925283) (lf 1925283)) (lf 3211625)) (node (node (lf 1302683) (lf 7896107283534492270646) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 138005219033136) (lf 1581121) (lf 1581121)) (node (lf 15906726061) (lf 16509747248) (lf 15906726061) (lf 15906726061)) (lf 112163273670700))) (node (node (node (lf 872488965) (lf 6420241635954756255760) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 85221546786828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 1108016360619688046) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104664527037) (lf 972878680487821360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1138699) (lf 1008916278297559070) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 1130534358286712852) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 9003056017858387312648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391789) (lf 8707908145663846449220) (lf 3391789) (lf 3391789))) (node (node (lf 12013707411) (lf 918844286689673260) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 1130533259848810532) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 1107963581578215438) (lf 15638241477) (lf 15638241477)) (lf 3359103)) (node (node (lf 319523) (lf 123159530963008) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1130512371275055172) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 135253084520516) (lf 16040943791) (lf 16040943791)) (lf 864790095440904244))) (node (node (node (lf 13221601413) (lf 918833289694183440) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 1098963530625744908) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 101164197019656) (lf 7449747527) (lf 7449747527)) (node (lf 3187075) (lf 129749620490288) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 116559776645164) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 1130522263792844822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 134149814779916) (lf 1827019) (lf 1827019)) (node (lf 3277113) (lf 9076843028238220197958) (lf 3277113) (lf 3277113))) (node (node (lf 10256777044238822162438) (lf 1008906383766503470) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 137999850012710) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 7969732112650693017622) (lf 7449927719) (lf 7449927719)) (lf 138549405024272)) (node (node (lf 6641602578041397330052) (lf 16913268940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 140754334285892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577880275) (lf 127557845188696) (lf 16577880275) (lf 16577880275)) (lf 963875879145463872))) (node (node (node (lf 11208302727) (lf 963882480107700240) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 882790748645785614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307415701) (lf 74772159791112) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375377) (lf 9076689898154307928120) (lf 3375377) (lf 3375377))) (node (node (lf 87420906365063) (lf 123157517500470) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957927) (lf 16845930564) (lf 101717107957927) (lf 101717107957927)) (node (lf 17181712606) (lf 8707836057283482812428) (lf 17181712606) (lf 17181712606)) (node (lf 3293509) (lf 8781695132953935151192) (lf 3293509) (lf 3293509))) (node (node (lf 10134659209) (lf 1135007173735530548) (lf 10134659209) (lf 10134659209)) (node (lf 4362592303) (lf 138001863180336) (lf 4362592303) (lf 4362592303)) (node (lf 1621353597059760200) (lf 17181212708) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 98967322124340)) (node (node (lf 127004935774343) (lf 85221278351368) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 127553751547984) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 891802890870849572) (lf 2023543) (lf 2023543)) (lf 15034056867)))) (node (node (node (node (lf 1597573) (lf 7895918111459421437968) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 1130538755527983112) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 1130533264412213352) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986683961) (lf 1153056755543883812) (lf 7986683961) (lf 7986683961))) (node (node (lf 110512261111943) (lf 954857689606094878) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369129474381414416) (lf 747682760227078164) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 135804250415303) (lf 972852292208951304) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195173) (lf 1153030369411907652) (lf 3195173) (lf 3195173))) (node (node (lf 44533509398541) (lf 954858790057263148) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526455) (lf 90170355744804) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 891790796242944014) (lf 7315726437) (lf 7315726437)) (lf 3195245)) (node (node (lf 1288063580368977934) (lf 138552156799030) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702576) (lf 101165472284728) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980484325) (lf 12348686392) (lf 16980484325) (lf 16980484325)) (lf 138550009159724))) (node (node (node (lf 1409392645) (lf 7379472327789397770256) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 1130511268005314572) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 140754334695542) (lf 15772262603) (lf 15772262603)) (node (lf 1153060609606910140) (lf 140749836845104) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13624254603) (lf 963886879093735454) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 16845553686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509781) (lf 78074720927756) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408175) (lf 972886377069412422) (lf 3408175) (lf 3408175))) (node (node (lf 12147925139) (lf 116561924161580) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 1130537657895387172) (lf 2056381) (lf 2056381)) (node (lf 15906676901) (lf 108861583835156) (lf 15906676901) (lf 15906676901)) (lf 3473791)) (node (node (lf 1466531) (lf 138553499058240) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1130522266879852612) (lf 1613893) (lf 1613893)) (node (lf 17248936173) (lf 127556637229126) (lf 17248936173) (lf 17248936173)) (lf 123157382455348))) (node (node (node (lf 1105927) (lf 7896026197850478526480) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 140747891376140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1504262754050555918) (lf 118756383326216) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 3449251) (lf 1062968266563715120) (lf 3449251) (lf 3449251))) (node (node (lf 7527046280383705464964) (lf 819750800967778350) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 1130534358420930582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 738667310071709708) (lf 2056403) (lf 2056403)) (node (lf 3522875) (lf 1071975465952673872) (lf 3522875) (lf 3522875))) (node (node (lf 10671546503) (lf 918844286823890990) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 1107967979624726550) (lf 16040927463) (lf 16040927463)) (lf 810737553727979550)) (node (node (lf 8412526040113556504708) (lf 138553499238486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1130522267014070342) (lf 1630279) (lf 1630279)) (node (lf 139104664576213) (lf 17181638744) (lf 139104664576213) (lf 139104664576213)) (lf 138551351337024))) (node (node (node (lf 13355835527) (lf 138552693358608) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 137998239399950) (lf 131403384971431) (lf 131403384971431)) (node (lf 972894631594852500) (lf 828737103596027912) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195157) (lf 1098979471933440056) (lf 3195157) (lf 3195157))) (node (node (lf 96217938911367) (lf 123158188589120) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 2056272) (lf 135801968320663) (lf 135801968320663)) (node (lf 843843) (lf 675618014800035854) (lf 843843) (lf 843843)) (node (lf 3342663) (lf 9076897090125446414440) (lf 3342663) (lf 3342663))) (node (node (lf 14563860617) (lf 1008916279773954100) (lf 14563860617) (lf 14563860617)) (node (lf 4228309023) (lf 16844980272) (lf 4228309023) (lf 4228309023)) (node (lf 15638241449) (lf 130853024677926) (lf 15638241449) (lf 15638241449)) (lf 14228455587)) (node (node (lf 6715398561535624495238) (lf 882790748243132424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 130852286480464) (lf 40136939708425) (lf 40136939708425)) (node (lf 974903) (lf 9076626836764408348708) (lf 974903) (lf 974903)) (lf 16913104963)))) (node (node (node (node (lf 1597575) (lf 819747500822282256) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 1130484879725854732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906183) (lf 1130537662458789992) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047159865) (lf 9076626837863919976486) (lf 7047159865) (lf 7047159865))) (node (node (lf 11342520453) (lf 954862087652671518) (lf 11342520453) (lf 11342520453)) (node (lf 12148170899) (lf 1130511268542185492) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1098953083654373384) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326245) (lf 1071964470836330564) (lf 3326245) (lf 3326245))) (node (node (lf 79724123619464) (lf 1008905284120641580) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416622761) (lf 1130511269615927332) (lf 12416622761) (lf 12416622761)) (node (lf 7852630117) (lf 7231952417295469838350) (lf 7852630117) (lf 7852630117)) (lf 3482023)) (node (node (lf 105014031999119) (lf 1008923976489680950) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 1130533261190987832) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980484269) (lf 130854232637496) (lf 16980484269) (lf 16980484269)) (lf 900815593925050414))) (node (node (node (lf 4630683653) (lf 1008900884195016720) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 137998105182220) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1152998479547695112) (lf 112713566560397) (lf 112713566560397)) (node (lf 25636487230) (lf 1044942872669356080) (lf 25636487230) (lf 25636487230))) (node (node (lf 1155085) (lf 1135024764445442078) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 137998776008726) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272279) (lf 91268860657676) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 1107994367903793222) (lf 3211569) (lf 3211569))) (node (node (lf 14295408773) (lf 963886880033259564) (lf 14295408773) (lf 14295408773)) (node (lf 2056383) (lf 91269867372582) (lf 2056383) (lf 2056383)) (node (lf 9003074085041038983332) (lf 1098959680724140052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 774708755769425936)) (node (node (lf 10773348927598900822020) (lf 123159531028552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940559313576148996) (lf 1130533261996294212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17181819116) (lf 135253218738246) (lf 17181819116) (lf 17181819116)) (lf 900827140072210486))) (node (node (node (lf 4764803079) (lf 7896071233846752313360) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 16845488142) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 135249057988616) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 1108019656671526960) (lf 3178761) (lf 3178761))) (node (node (lf 1171471) (lf 963865989043896366) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 16845668388) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021966727823514) (lf 76971183046668) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3440961) (lf 1062977062656868432) (lf 3440961) (lf 3440961))) (node (node (lf 14429642887) (lf 123158993944622) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 1130534359494672422) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527)) (lf 112160789782558)) (node (node (lf 10847144907794593103878) (lf 1130481580922486792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 1130533262130511942) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104664461493) (lf 135255768875116) (lf 139104664461493) (lf 139104664461493)) (lf 112163609403464))) (node (node (node (lf 1122313) (lf 774711505488019486) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1130531059349127182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 7969876220142187741192) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 9002983986652628320312) (lf 3277079) (lf 3277079))) (node (node (lf 783713206245908618) (lf 123158725460040) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076626847213796245654) (lf 16846225512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990885) (lf 101164599672846) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 14564139157) (lf 138552156782644) (lf 14564139157) (lf 14564139157)) (node (lf 516127) (lf 138004279394352) (lf 516127) (lf 516127)) (node (lf 16040960235) (lf 13153894448) (lf 16040960235) (lf 16040960235)) (lf 16912810147)) (node (node (lf 8486322024707295297670) (lf 85221278613512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 135250333057104) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189939383) (lf 8560181053094384680996) (lf 135805189939383) (lf 135805189939383)) (lf 123159664312387)))) (node (node (node (node (lf 1335443) (lf 116559508013072) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 738675560435449868) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1130534364192292972) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056435) (lf 9076689888258703278118) (lf 2056435) (lf 2056435))) (node (node (lf 13490069641) (lf 918839887703572510) (lf 13490069641) (lf 13490069641)) (node (lf 16308920467) (lf 1044920335634071572) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 8707836055084459556872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260711) (lf 8560262135479863541828) (lf 3260711) (lf 3260711))) (node (node (lf 9731932296) (lf 1008906383632285740) (lf 9731932296) (lf 9731932296)) (node (lf 499763) (lf 1130522264732368932) (lf 499763) (lf 499763)) (node (lf 7852564517) (lf 7969885230639977381902) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 999903581552459926) (lf 1008916280579260480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 1130537659237564472) (lf 140750441922744) (lf 140750441922744)) (node (lf 139104127393965) (lf 108864805060676) (lf 139104127393965) (lf 139104127393965)) (lf 123156980588590))) (node (node (node (lf 11074084997) (lf 918829991159250960) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 1062934733606715404) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713499443340) (lf 7969633025762309292040) (lf 112713499443340) (lf 112713499443340)) (node (lf 141304224555201) (lf 1044943972181000240) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 112709673787531) (lf 819749701456150572) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 891797948437413910) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368585) (lf 108861046964236) (lf 14564368585) (lf 14564368585)) (node (lf 3391797) (lf 9076770970644182138950) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 138553498894380) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 1130511269750145062) (lf 1400987) (lf 1400987)) (node (lf 7047274567) (lf 118757322850326) (lf 7047274567) (lf 7047274567)) (lf 864780748316999696)) (node (node (lf 125905692598437) (lf 138553499123784) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 1130537660042870852) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986913395) (lf 15838576720) (lf 7986913395) (lf 7986913395)) (lf 123157516673078))) (node (node (node (lf 4764917767) (lf 7896107262643771342864) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 1130494775464869902) (lf 61026184060943) (lf 61026184060943)) (node (lf 8929188018558074372242) (lf 8560036922513145774088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3326217) (lf 8560172056890246201400) (lf 3326217) (lf 3326217))) (node (node (lf 3154370575) (lf 123157383282740) (lf 3154370575) (lf 3154370575)) (node (lf 65424633258023) (lf 2056240) (lf 65424633258023) (lf 65424633258023)) (node (lf 141302345490649) (lf 9076626823570268815372) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178821) (lf 140753058463824) (lf 3178821) (lf 3178821))) (node (node (lf 118209782145171) (lf 1008923975952810030) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 1130538757541249062) (lf 16980091053) (lf 16980091053)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927)) (lf 94569275613228)) (node (node (lf 96218610196615) (lf 738675560167014408) (lf 96218610196615) (lf 96218610196615)) (node (lf 963880284776317062) (lf 1130538759688732742) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135041812513980596) (lf 17181884534) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 963880284506996808))) (node (node (node (lf 1188989884648439812) (lf 900812295054622750) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664227982) (lf 1130534357884059662) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 9076680864566774104072) (lf 65426780905495) (lf 65426780905495)) (node (lf 3473693) (lf 1153049060304551992) (lf 3473693) (lf 3473693))) (node (node (lf 9346855575561) (lf 15034056872) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 16846274670) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 118756785979406) (lf 1990887) (lf 1990887)) (lf 3228003)) (node (node (lf 118759605059732) (lf 138553498959924) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819292335) (lf 138004682096688) (lf 12819292335) (lf 12819292335)) (node (lf 1941613) (lf 15570108464) (lf 1941613) (lf 1941613)) (lf 819749701120606252)) (node (node (lf 101716168335497) (lf 1130531058946473992) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 1044953871208480856) (lf 57729796874309) (lf 57729796874309)) (node (lf 1112522164304265398) (lf 8560262117887677497380) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 16913268803))))) (node (node (node (node (node (lf 1106053) (lf 7379409277394614468624) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 1098963530357309448) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 1130537661385048152) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986913337) (lf 8781695104366632828964) (lf 7986913337) (lf 7986913337))) (node (node (lf 110510650499207) (lf 7084324430306089467934) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416605713) (lf 16845537300) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748167) (lf 9002902895471056437256) (lf 119311441748167) (lf 119311441748167)) (node (lf 3473695) (lf 8560181070686570725444) (lf 3473695) (lf 3473695))) (node (node (lf 44533509398543) (lf 16913268904) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107974313) (lf 2097403) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819)) (lf 3228009)) (node (node (lf 1269907) (lf 1008916279908171830) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 882806692436803640) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104127639757) (lf 2097200) (lf 139104127639757) (lf 139104127639757)) (lf 963864889196724268))) (node (node (node (lf 1409359877) (lf 6641602564839673528336) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 137998104920076) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1130538762373087342) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1153060609606975724) (lf 1044936275599491120) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1006739467) (lf 1135017067863932958) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1130537656821645332) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 9076842994153359736840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457325) (lf 9003056050843736145988) (lf 3457325) (lf 3457325))) (node (node (lf 7748434236364146507923) (lf 954873083708637228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1071946881670430756) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 8560262105793049591822) (lf 15638241445) (lf 15638241445)) (lf 3383707)) (node (node (lf 1351843) (lf 138552693751872) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 107762542051396) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 17181474884) (lf 16040911023) (lf 16040911023)) (lf 900818886352986164))) (node (node (node (lf 11074183301) (lf 7896017190651223769104) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1130537656284774412) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 107761266884616) (lf 5436399631) (lf 5436399631)) (node (lf 3195139) (lf 135247849717808) (lf 3195139) (lf 3195139))) (node (node (lf 112711552835717) (lf 963864889532268588) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 1044920335768289302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 135249326424076) (lf 2056415) (lf 2056415)) (node (lf 3359035) (lf 1153049061244076102) (lf 3359035) (lf 3359035))) (node (node (lf 10671546515) (lf 954868685796278318) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 972868789379727398) (lf 4362575925) (lf 4362575925)) (node (lf 7986798663) (lf 891795194960723990) (lf 7986798663) (lf 7986798663)) (lf 138548129325072)) (node (node (lf 8412526040113757855906) (lf 123159665344598) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 108862053679174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577880243) (lf 130856380121176) (lf 16577880243) (lf 16577880243)) (lf 123158188548160))) (node (node (node (lf 13355786375) (lf 123158993698832) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 891797947900542990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 972852292208689160) (lf 134704738771093) (lf 134704738771093)) (node (lf 3457297) (lf 1153030368606601272) (lf 3457297) (lf 3457297))) (node (node (lf 96216999387271) (lf 112163072311360) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 13288824902) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181712600) (lf 9076842996352382992396) (lf 17181712600) (lf 17181712600)) (node (lf 3342661) (lf 9003056061838852423768) (lf 3342661) (lf 3342661))) (node (node (lf 12416376981) (lf 1008911881727377460) (lf 12416376981) (lf 12416376981)) (node (lf 4362592287) (lf 108862053597232) (lf 4362592287) (lf 4362592287)) (node (lf 15638257865) (lf 11140464678) (lf 15638257865) (lf 15638257865)) (lf 100066833752118)) (node (node (lf 100617059360903) (lf 137997836484616) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 138004279394384) (lf 44535120453701) (lf 44535120453701)) (node (lf 974963) (lf 972867685371478052) (lf 974963) (lf 974963)) (lf 15034056771)))) (node (node (node (node (lf 1138823) (lf 1008893187613507600) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 140747891343368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125765) (lf 1071984265065775208) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597337) (lf 1107976775717486630) (lf 7852597337) (lf 7852597337))) (node (node (lf 9731907717) (lf 1008900885134540830) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 1130494775867523092) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1044909887320621064) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227941) (lf 972885277557784644) (lf 3227941) (lf 3227941))) (node (node (lf 44533509398537) (lf 1008901985585709100) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639145) (lf 137999715532836) (lf 12416639145) (lf 12416639145)) (node (lf 7852597349) (lf 78070694674446) (lf 7852597349) (lf 7852597349)) (lf 3244397)) (node (node (lf 157234323775510) (lf 963886880704348214) (lf 157234323775510) (lf 157234323775510)) (node (lf 1441187619047669808) (lf 138001057972280) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676941) (lf 118759604551736) (lf 15906676941) (lf 15906676941)) (lf 810743601377476654))) (node (node (node (lf 2483134469) (lf 918828891647606800) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 891797947766325260) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 76974940848136) (lf 13758980235) (lf 13758980235)) (node (lf 1139548161054703804) (lf 891820483057057840) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476787339) (lf 123159530684446) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 738675561106538518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764553) (lf 81373255860236) (lf 119311441764553) (lf 119311441764553)) (node (lf 3457327) (lf 1044943972181082182) (lf 3457327) (lf 3457327))) (node (node (lf 14295408787) (lf 963882481986748460) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 1107975678689460260) (lf 1564851) (lf 1564851)) (node (lf 16443547845) (lf 9932767252) (lf 16443547845) (lf 16443547845)) (lf 3506559)) (node (node (lf 1351717) (lf 116561924390984) (lf 1351717) (lf 1351717)) (node (lf 1459221259681833026) (lf 1044942876092203076) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 17248936169) (lf 129755660517446) (lf 17248936169) (lf 17248936169)) (lf 138550546030644))) (node (node (node (lf 1006706695) (lf 1008906381753237520) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 698140415144149006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 127552476479496) (lf 5436416017) (lf 5436416017)) (node (lf 3482023) (lf 1108004263508508720) (lf 3482023) (lf 3482023))) (node (node (lf 918828891648401546) (lf 864786797241565230) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 1130537656955863062) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 7969732107153134878732) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1098997064119550032) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 954873083842854958) (lf 12282224791) (lf 12282224791)) (node (lf 499765) (lf 1062940781927301158) (lf 499765) (lf 499765)) (node (lf 16577798375) (lf 8560262110191096102934) (lf 16577798375) (lf 16577798375)) (lf 864780749256523806)) (node (node (lf 1368103) (lf 698134917183275016) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 1044943975603830854) (lf 5839069255) (lf 5839069255)) (node (lf 139104664576181) (lf 134155988795496) (lf 139104664576181) (lf 139104664576181)) (lf 138551350550592))) (node (node (node (lf 11208417415) (lf 1008923973939544080) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 972862741193359374) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098997070630109332) (lf 8560117987306438590472) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277077) (lf 1107986671322398776) (lf 3277077) (lf 3277077))) (node (node (lf 6420178585566483398790) (lf 138551351377984) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010591510958326464662) (lf 14496784472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359)) (node (node (lf 14564139159) (lf 1135017069340327988) (lf 14564139159) (lf 14564139159)) (node (lf 516151) (lf 118757658394672) (lf 516151) (lf 516151)) (node (lf 15638012073) (lf 135251071254566) (lf 15638012073) (lf 15638012073)) (lf 117659019796566)) (node (node (lf 8486322024707362447522) (lf 1130511267736879112) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 138004682096720) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986667575) (lf 7305793448880598712356) (lf 7986667575) (lf 7986667575)) (lf 117661971955779)))) (node (node (node (node (lf 1204363) (lf 864783497096069136) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 698140415009931276) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1108013062084804712) (lf 119310502125705) (lf 119310502125705)) (node (lf 1693418338862694456) (lf 882796791798988838) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 13490004101) (lf 1008905283181117470) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 1130512368053829652) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 1107960283043332104) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162407) (lf 1098986069003206724) (lf 3162407) (lf 3162407))) (node (node (lf 79724123619464) (lf 1135006073687015468) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526441) (lf 891802896575283236) (lf 12953526441) (lf 12953526441)) (node (lf 7315693637) (lf 7305739393590442262542) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 122606218043535) (lf 1135024766056054838) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151800) (lf 1071957876786708536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906480301) (lf 134152767569976) (lf 15906480301) (lf 15906480301)) (lf 900827139535339566))) (node (node (node (lf 4630814725) (lf 1135001673761390608) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 972862741059141644) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 78074452492296) (lf 130305886871693) (lf 130305886871693)) (node (lf 210014640652350) (lf 1107993268392067120) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3020038157) (lf 138553498779678) (lf 3020038157) (lf 3020038157)) (node (lf 103916265447589) (lf 1130504671606538262) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 9395634188) (lf 14564384969) (lf 14564384969)) (node (lf 3244337) (lf 140750776565830) (lf 3244337) (lf 3244337))) (node (node (lf 14295670933) (lf 123159530799148) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 137999849750566) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 101165136543766) (lf 1892455) (lf 1892455)) (lf 783715955024183312)) (node (node (lf 88255274414894044026257412) (lf 138552693817416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 1071964473856475204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17181819112) (lf 17181491270) (lf 17181819112) (lf 17181819112)) (lf 963870386754863158))) (node (node (node (lf 1543626759) (lf 1008911879311458320) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349415) (lf 738675560569667598) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 17180983304) (lf 16309215443) (lf 16309215443)) (node (lf 3211529) (lf 140753998102576) (lf 3211529) (lf 3211529))) (node (node (lf 25840603766799) (lf 123156980629550) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 11141341222) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321431) (lf 972854491231944716) (lf 15101321431) (lf 15101321431)) (node (lf 3506497) (lf 1071984262045827152) (lf 3506497) (lf 3506497))) (node (node (lf 14429905047) (lf 963886880167477294) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1098969578946330662) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 108862657576996) (lf 16040911047) (lf 16040911047)) (lf 123155906060318)) (node (node (lf 10847144912192639614982) (lf 1130484879457419272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497927) (lf 1071965573368102982) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104664330421) (lf 17181802604) (lf 139104664330421) (lf 139104664330421)) (lf 116561654906947))) (node (node (node (lf 1188959098322862084) (lf 783718704742776862) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 1062934733740933134) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 8560172030501967134728) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293463) (lf 9076770962947600744504) (lf 3293463) (lf 3293463))) (node (node (lf 783713206245908614) (lf 138551888248904) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651826838) (lf 15838961772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 107761669537806) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 14564139145) (lf 123159530864692) (lf 14564139145) (lf 14564139145)) (node (lf 12953575607) (lf 129752774836272) (lf 12953575607) (lf 12953575607)) (node (lf 15906726091) (lf 13288128560) (lf 15906726091) (lf 15906726091)) (lf 16913031336)) (node (node (lf 101716168335525) (lf 137997836746760) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 138005219033168) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805928259798) (lf 8707755005684329529380) (lf 135805928259798) (lf 135805928259798)) (lf 138552827732054)))) (node (node (node (node (lf 1597587) (lf 963862688898400272) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 1130493675819008012) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1130537662727225452) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056427) (lf 972868784883367974) (lf 2056427) (lf 2056427))) (node (node (lf 110512261177481) (lf 954868684722536478) (lf 110512261177481) (lf 110512261177481)) (node (lf 8929043885775664726162) (lf 1130531059751780372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 8781623031379431981064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309863) (lf 8707836088069808390212) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 918839888643096620) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1044925283906158628) (lf 499755) (lf 499755)) (node (lf 6778560549) (lf 8560181040999756775438) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 999903581552459918) (lf 1135017070145634368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 1130538758749208632) (lf 140750441906360) (lf 140750441906360)) (node (lf 9298226494919463764140) (lf 13153992772) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 123156979802158))) (node (node (node (lf 13221568645) (lf 7895990169053459496976) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1130533258238197772) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049612) (lf 8707502788712033533960) (lf 129756131049612) (lf 129756131049612)) (node (lf 17248821441) (lf 1062958370958917680) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552835723) (lf 864785697729937452) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 1130512368188047382) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272265) (lf 9395896332) (lf 15101272265) (lf 15101272265)) (node (lf 3359031) (lf 1153040265150922822) (lf 3359031) (lf 3359031))) (node (node (lf 30238650327059) (lf 1008905284254859310) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 891803996086911014) (lf 2056363) (lf 2056363)) (node (lf 7047274535) (lf 127553416003606) (lf 7047274535) (lf 7047274535)) (lf 112161125957648)) (node (node (lf 99517145063557) (lf 15034122444) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 1107993270875504708) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577896691) (lf 15972810832) (lf 16577896691) (lf 16577896691)) (lf 138550680248374))) (node (node (node (lf 4765048839) (lf 1008916277358034960) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 85221681004558) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319301) (lf 8707610875103090622472) (lf 134704470319301) (lf 134704470319301)) (node (lf 3195149) (lf 1153029269094957112) (lf 3195149) (lf 3195149))) (node (node (lf 81604190059559036492267526) (lf 138550546071604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 12349300792) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589668568) (lf 8707754992490189996044) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195205) (lf 140753863868496) (lf 3195205) (lf 3195205))) (node (node (lf 100615985488007) (lf 1135024765519183918) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 140748629696550) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959)) (lf 107213927809068)) (node (node (lf 127005338443943) (lf 1130493675550572552) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035937878814244998) (lf 140754334302278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1135041812513849524) (lf 7231871364596804927524) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 138551887462467))) (node (node (node (lf 1188989885118226438) (lf 116559508127774) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8781505959233624260750) (lf 1098963530759962638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1540295949653041222) (lf 1153029265873731592) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 3490077) (lf 9076897063737167347768) (lf 3490077) (lf 3490077))) (node (node (lf 26939175854093) (lf 15034122408) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 16846323828) (lf 3825655861) (lf 3825655861)) (node (lf 1892547) (lf 127552879132686) (lf 1892547) (lf 1892547)) (lf 3309923)) (node (node (lf 972878684649324680) (lf 7896071254737473241142) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819292319) (lf 134150821412912) (lf 12819292319) (lf 12819292319)) (node (lf 1639370194860933164) (lf 15838576688) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 864785697394393132)) (node (node (lf 128105521160359) (lf 1062934733338279944) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 1130531064315183192) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805122822326) (lf 8707836070477622345764) (lf 135805122822326) (lf 135805122822326)) (lf 16913268931))))))
set_option maxRecDepth 524288 in
private def p30580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40248018081834a0202814c5730afd3f9e2a883a7082a3f9a813c4ff0a020082812c25501e5408e1d182df1fe24044801d0030dd5408621c83c6886b10d426a44938926135237dc7210df613ba80fc1a903e540762a88411203714942b84fb7834a014c040c5491f6d01fe03f80010101406617481f2a02f0e8401583b4a01f0e9480747178b7e18842ed46df8e2e1b7a80ac1a50a920b7c0eb50138b7e17da807c049201d40460d2854b03ad3de62a98f78a01f106c1e44fb1834a0b547d8807ea01b09640ea500b84aa03e2804c3a30a8e11dc1e9500788ea17ea802c007002a14bc23183c8a0071bd434f5001898a10ea7ffc5550c023ff628185a89ff7096c0ea4f978742146c1da44a5874e104c7cb44a38946130c2524f5580e63d527fcc4b108a212827fbc5bf0a5e14227fac52f08c63e62785c3a51e153fce16f8712999b00a40128ccc9fe3151c23e83d29fdf1c247f6c07d0cb71bd432d42f78ab6019c1f042f585ea0cbc17b40cd8072044c0664feb8a4615c27f4c5db052e177a389c1a50e253f9e24783e09fcb06940ea8fe39f5e01f2389c53f00b6075a1edc3a707b519d60d2811f05aa075c0a2869d0e2619d2166c06d07bd0b26166832705913f863198efb031d3f7e26b84e08ddf01cc3774fdd82a2136c2504fdb891a0f6a4b4c969068e0d2448b4fd9834e010c0e245e3897213822efc5e309ea177a7ebc63909c91a9e38a86a69fab08641334fd38a6607327e8c0a901913f3e2df852f0bb907d61bf838103e93f361be82ee8e171b3c3854ecf9d9e3b6476586131cd506ce0d1802f046e06ca767cfcd1d9e18447344fcd8c2a183c7364fcb815203ca7e4c0a901dd033605480cc8bff186c32045fb8bf613f42ff4fc783521b6e2ae81f48d9b1cc419186db0d991c76171872b0d871c743614fc58496094c10e80ca9f8717e42fb82ed093d3f0626c84e09f7f02a40654fbd8312032a7ddc4530b91389e05480f09c4b38947134fb9835608740104fb785ae075a7dac37907293bae00985089cef3bac308860f1ced3bae73f86151dd53ece1d1805f07a539ce30386051ce5386e0d485590a11317670d8c8500be317270dc05300aa386a7d8c1d71f5f1be432a4f9387e63e4a7d6c1fd0ab201940f84c33821a043c6194fab80f61a3634687178e42195a35bc7170d6d3ea62b281d51f4b1be438146b38e3e1aca7c9cf931f4a01ea7d3c07b0dd31ba47d2c71f0ca93e8e008801701e13e865f98f9f8c062fda7cec40b07e227ca7cdcb9d054a2a9a7ccc3a5083a3e5e01f83c89f2b142430e85c509a93e4e1d181a50d2e1ba40eb85ef07a51c6e1b283888c9b193438d43b387420eca658c02f006e32c27c8c71f0dd13e3e269843c9f1b0b5c4704f8b834606ca2e0c61d0b813e261d0851107fa0eca7c3c6610d1d17062e084d49f0b086c05780ee9f073e0c08680ff19f53e0e6568107197d034e2eb862a819f033c00480d29e1b0dfc7864f81877210f27bfc37101ba06427bec5d30b9a14220cec1850339120624086f10d090e7e0d3803d0a620aec10181ca873b0e7c192839c9ef701241e24e4f802e004426d80f08c93195c323c0050c92191a1f1c071074e126c2ad83e29c4f392c713860d1ca138967bd8e250c16393a7bdc6150c1238aa7bcc1a905ce07fc0f94f778a2606ca7bac109021635e27b9c5bf05d617f270ac29b0685384e70986091c293dc630a860b1c413dbe14982f09cdf3dbc7348e6b0c1239ba7b7cf6f1d96183476d4f6f8c2a182c76846c58e261b127b6c3a5034e012c0104f6b88223d7a336c7210cd93da653e8a7b09a93d9e7b187049ecb14cc02583c68dcb1bd43724f638e421a327b0c5bf0bf93d7e2a88f5c8d2b12342fe464b8c961a52059c18901650f761d383dc9ebb0e9c1ef4f55874e3d527adc72514bd3d660dd80209eaf168413d4f558abe0f7a7a9c1a903e93d46097813500413d3e10d827a9e9b0e9c1f14f4b874e157c1f14f498352157c0fa46618e2e19827a3c35707351b8e371866f8e2619ba387c7170e1d3d162df85da9e87164c2cb893c8c5b186c3164f418e421b7a377c55f03e5193e32786ee8d4b1c8c35246f38dee1bca378c64d0de13cfe37286f50d253cf60a881809e771b7c39087048e4b06140c480f08d771c9439386ba9e73086c13b4dcf9b9e183c3088d8e9b9f36443098dc49b93365c6e486151b9d3cde2aa85f89e6b0d541ca4f33862e0e5277ac3131de93cc617c833704fd3cbe0d581ad06853ca6794838a9e5b086c1274f2b82ae05ea794c3910c693c9e30d835d0b3a18ba792c061014600240784f2380d203c233dc6d30cd31c8c33d46518ca219a2790c1b906b2092278fc34912553c7636986bd8e461af278dc3a90756135278cc2931e2f086c1ac83429e2b03744034f1386b2093a788c30f03013c3e09b81829e1b06140a7819c9e1714bc1e44f098d161be638f869681ef035c67940f581ea003c07b46d98e620e24329c6530db1191632286f909dd3c1e187808902a60602782c6351e07099c39686af8e2a1aba355c7270d553c060918020833f06140cf4eff8da21a0639386809dfb064477dc72f0d131bdc3444ef98e4e1c9277bc3111deb0d4c1ca4ef386b2092a33fc38d07231c9439386d0871f194433f431b87220c6c1c74ef18142060a777c42d0875) (ReplayFast.packedGroup 6 0x147c85fcf8b21733cfc1d950ad8aa6149c84ed01f03e2072c13681c8a13314cc0e550898a66072282fcf6305fe06d27f8c0670832028a7d2c06720551a4633786909e970bec17a82d511c5382e01b85131c0f42142b24e058a7e3e92701c035076138062a5805f0df240940ea4dfd8b2e16ca6fac2731be715647a94df184e63e4a6f7d089217537ae1bf82f29bd3116c2e381269bc71c147a08f889bc3017482f4d459a8a33ba6efc30d072918962df86250bb9358614982c29abb15740f84d5b844614226a2cd59088e35126abc469079535166ab8d4500ca3d2a6a2ccef213a35646a28d5b0832111c6f04d5b9ab2111c6a2909d1bc2378c2098d5d1bbd351684e8d4508323fc26a2cd59088e35140bb8d5b1a8a05dc6ac909d218e35842114d45a13a351421084191bd135166ac844700b235641f28df11bde38046a283ad082e37948568df5218640326a2cdeb1a8937c66ac8df11ac3019c6b04df1a13237d26f5cdfd1bd60b548604de39bc2105c6f14def9be2105c6f74df19be6104c6f84e0187ca05b40b58dfd1bc637ac308853f00b2182c7018e052172380422582611be6075420986f9217e37c26b0c4491c0e3d34304855b1c15357684e84a9075a108c6ae860f0c12358c8628d609c17155c70550c7a13a104c6ab502d80b640b26fdc379073137e62ab8f4c9bd335646f484471be537a66ac84471bd2184c3068df9214a37ea6f7c41d1bdd43162ad90129bf7111c6fd4fa59f4a416a861c6f90e06111c81b8deea18314fc7d281d6a17f1c0c81b50bd8aea1c02703c4491e9a155c70341318262049a85dc0311f1142e62df90709e773cec1d750b783ae400c1e950b588ca0f22859c32505f142c601f90af8a4a0f1a856c53f0a9637d2855c54f0ae142a61bd8198a067153c81950a78402019405150a58a9e404a851c299024d428626284e0a13b4274677509f878e0f14297846ea13b42547f8509b89b2066a7f8cff11ab1191e08f802d014e191a84cc6151bd1425e2348f0aa12b019c1ee509380ce3dc2848c54d2035423e21780b2a11b2c5c58c84d49e630df4798508b866e0be2844cf3b206d3e967d29036a10f40dc2888035210b1c14841cf410765416e02c905aa0ef14fc0ea50378a221592811c55707c13fde80190109fe3111c6ab4fe58a560f1a7e1c63f07393ea626c819e9a13111c2228d089f2715640f84f778abe0f827b8c55107c115262a48f929ce715747e14e1380c23d726e7c0531fc9372629f8fa88e4f14342b247239ee2384a390cdcf1b911c7e027905a8e2b014c8064701874a3fda37fc05f20451bf61d18ff08def017c81b46f58c0639ca375c1a31eed034e30d80d2836f068c0db41b1834606c20dac1a303690ebe1d083ae87630e841d843b787420eda0ecc1a503b107460d281d087a70e8c1e941d5834a07520e9c1a503a51b3e200907682431bdc090465d8d9e1972365c6f50dd519de37a86768ccf1c5433346438e46190a35fc7270d7d197e390865e800b1c7c00244ef8e0213ba364c6ff09dd19ae37e84ee86471b2c19146438d920c8a090c66b024100163218004a103155c1ed507f895a3f7a808c05f20210bde1d382f6859b0e9c16641f5835207d27e9c1a71fa53eee30e8fba836714640d94cb1806632c27bdc3a51ef53cd61bc8f34824f061c09345c98c3a1722112c1ab044907c60d481f083df06a40f74431875210c20e6c1a70399072e0d381ca838f069c0e341c9834e07220f6c1a903d90f161d283c487970e941e5457b8c3e15ea315c61b0c5518a630d86288c4f186c31343e1874e0f8214fc1ad053d11761d5845c838b069c0e2419b830a066a0d0c185034106660c281988c5f186c31743c7874a0f1a1e1c3a50785411e2ad90469ef301bc7bc4f4980e63d227b2c3a51ec941f619b833105e1094e0a38020849b09341948252a0f7104c7ae507980ce3d3283bc035076940862ab8f5c9f5b105c1d3848d05ed3c66295902084db0df478c41f383fa01940d48fad0ab209b413881f2a0eb01940fe90188d431b3c35042e5885e10fa0f9c1f305ca0d0a839c5070a0217da838c5550bed3ea60d2825b1f5141be7d28564a0db005c0795019835240627edc55b1fb541ae3108fcf20d30a8409543b5874214441da505f8746417a7b0c55d05d23d82833c0731e95075e0d281d6a05b069429f902ca0cb0d6c1a1506381fa01ea36dc06f03520bb436d47178a521c5a830c02700f9417e23c83d29ff706947fd505d8abe416282dc53f201941660368f4ca0af144482ac5390ac9414e084807aa033157480c50518aba17da385c65d0e161592827c70b0cb9413636f807c892f3ebc03b4493892e124a825c6a109de1b3c38050498aa20f947ae4fe780e23f9a823c3a700e2126c1f0467580b619d2822c55107bf0e9c03383de8e1b1c8438646638e3e198a821c2350a2e40a2820c697051140fe07c8255051140f600b80f885170694145500f8a4a119480746c78e4e1b1c191500d834a403281dc2e90bf540e6154812aa06f0b5480850358b7e17e2815c3a70aa210641ef46ef83521bba359c05f20550f261d283c88517075414586978d661a5a819c57109ea17da818c37705de0c9c1ca502f8aa6080480dc41f203519c601a811f076a051436e871f0ce140b616a81d6a0430e940229020a057)) (q (ReplayFast.packedGroup 6 0xcf412784d314ee11045a74bd38392069c27b802097670d9c1c54b4f830e06243c18785004129de195833d049e134c0c38189074a29dc01049ff830e062451e89ff0042069c591823106560cf412784d314ef10fc3c149ff86560cf41279229169e28f40c48185074a0e9c5d98bd30062152c02f89ff164608c428f8f8b14ee1a2a4ffcb4f074e2f4c02f854b074a2ecc01884f7031206140e48be91816081c4ff810907da01ec32a8a778df240340ea900b14ed2fa65a783a717a60e945d9803107d614445f486e507652fa62a5870921da2fa2914c4d3030e06240d48021074a0e9c27b8441245228f45d98bd3006248bc59181c903f207ec4ff8c0b02121014919c0550a7a48c6288870aa45f08c43c2522b80aa01ea914c4d3074a11049159228a45b4344375522b89a60e9422082330f0948a627b83a7074a48a411a8784a45328ac5178a1d0a2e07240fc81fb139e28e4015840500aa14f47f78564a44f08cc50e522581f61c9216ec189030a01fc8a680fb01e22842132c63705ba0992069c35b01a544a62af80732251488e0ed9221861e084a90fc137062a05fa2c7c5a71eb9160e2c1858f0a114876295852908d51b5636186d4a437187c2bc84d49ddf06ac0d48274847b164c22884af077208f42358eef1ef9486616091fe8b1b088413d45818b1a160428452178b9e1754284520f8432036c907416186fe136c0b0819ca42b13f427885e0a4270dfc0a781988337136c0a8819aa423136c0a8819ca41f0a0c782c3730b463c121eac37f02be066218fc593088108f62b383d5084508ee11e831f047548362d68276a417076c13c52098aee10c2903c085023548167d781d6a3af0dd48eb520383b6082a900c09b023947fe29881cc84fb0c3c0f0820a84f309f41988278a3fb164c21d51fb83b60bd28fcd07d04ed47de29381cc84cf168c13351f5871247ce1c88632a3e3135c25a84e09e07168c7818636a3df058c0c051ed88b2049a8f5c03b01451a1e1ab863d0d0d47a61ab862ca3cf0d5c31e839aa3b30dd42f891d8a3cb0d4c1898398a3c701ac0f651e1a08e3ddc178463586ea18d28efc52d039147761bc8ef4a3b70af42ee46cd8bda0a443668632855b08a415651d9828618dc8ebcefb03253d5e06a8f56a3ab01bc0f641c78a5a071a8e9c6890d6147460ed8276a39f18ec1ce51cd86260e728e5c32104520aba8e4c09b062a060a8e3c1e71f9916162c885850a114716047811ca38717ac8e0c3690c65377e1bb8ddea37f0c2c1ca51bd86ea46728d0c35d234146ee0388180a36f03048db51b99be20bd28dbc0bb004146d6262843ea36710f48d8c52b079146be2f2813d05e946b6265843ea357031408e51a9839e0b82342c36d028617bc0c982e30d861a128d3c52f078d469622a8126a347079c0738274a34318e48c2519f8c72139a8cec5eb0c65466e0dc91990c42092a8ccc1b90589465e228849ea32b0b84361872b22e526162f585ed1309464e26b84b509c5464604180f8a31f428421f518d826e0b1a8c5c06b004146260448214a30f095c17051858b2a18b28c1c597018a093a8c0c4d91e1945b61c0916ca2ff0dd477e8632a2fb156c1ed517b8b4618d28bcc6170c9a1caa8bbc4ab1d79120e1e78482a2eb17c4319517386de45c62f68632a2df130c235516989ae45a28b6c0e91f5145ae18b839ca2d312b4271516781d209ea8b2c09b02291bce379872ea2c7156c1ef51618a62071a8afc0470389457609e85e505e5456e0ed8274a2b301c41ee468786ee0c341cc46678cce1a1a8abc05307ee152c374c07d0dd20f4a8aac51f21d1454e2939151807a07228a7c15721271064849514d809e040c03b514ba1ce1a3403f5105806e441479f8f969e0301a47805149821e01fa8a3c54b03a941962f085db052641928a2d0e902123eaa8a1c65b00fd0a7e092829ea28301ac6fa503d80d240f40b1513f805204247d59120a27b136c0ce513b9eea01fa89cc53f226f144c2b2513580da4082899c02b209a3e5a85bc475059e42da6f8c06b1be144c602181c8a25f0a940d851118a664442896c51d055601dc34681b4a217011c885512b844e046c06751298a66012c84e5127808e14c416081caa24b01141e250b5881e42d2891c4991e99448628990e8a23f14cc02583caa23b0ddc77a511b8a7a0fe401491198a261c2a88bc02b00f94456289853921a243a2831c025009e418a889c48f081e3dda888c04b07911c2e385807a8d231a440da510f809642b284bc049212d42b60fd90ac9ff715147fd510d846202e2885c2050a4e442615c81caa20f01cc7b55105854e14740da51038a3e0eca880c42d0af543fe14982f2a1fb154416646918d2204aa337c66f0d3943ee292841b0ae143e62a28053020a098487bc07b21eb3ebc0ea50f38aa615c2878c06f215943be2af81f0836f0a840db4243856e090a876c3f10ac943ae030811301523802874c02f04623e2a873c035054a06d2872c05b05aa075a871c48f2129438629881caa1bf0a4c1be82f2a1bb13c47ae50db86b23cb286cc0c50885435e0a58126a1ab081c01e80652159434e29381c8a1a33d8c3828564a19f157c83d50cd88da432e26184e0a19300dc28f83b3054a431e373864b0369431602f854b1ff5430620090c0a187016412c853f0515090e12181c4a183) (ReplayFast.packedGroup 6 0x2e8c7b08b128e2f00948358563030e06240c28f6d0e2e2e8c5d38445088e2edc532922524811c5e0128a0724662f1a0b1c9db0e1a2b6c0b382dd030e06240b18be10e2e2c6c7b68bab140f42ec373865d22751c5e89f911500a6013c6018b47246a29ba0b1c70d15b6059c4ed82dd140e2b4c2b1870d15b6276c0b382dd146e16dc8358025030e06247b68a0b176e14e491385650a1e2eec0b18ab900a2244c32a86f91ff61c5c59d4a458a06167a38bc70d0c4206240c38f6d15b6276c8358717177e182c5c381f70576177c08e84bd10311c5e2468717097a3dda0b1c18706660ce40c2816f091e058c5c391e10c1612f438b8bbe9417489c82b90370a6e14ec5058c24946f281c1d38025030e06242ba85ad0aae44ec32b865b1e821c2459981a70a5a3db42848bc3217640dc7cb853b17e216fc5fa42dda0d628dc7b98a45143a144c01482dd0cae196c7a087091492159451585390a76103c5208aaf091a408a524ca1d0052144c1d94a459ee60e9c0c38189034e14b47b680211456008c16e86570cb63d043848f9720ae40dc5228a410a7614fc2ba8a49144216fc70d4f73830e06245178f730a7a01547b68a2b005648c2835c10f021228ca7b9ca1d145e3d8602a911a973701ec02a8ae696bf04743924b2f80be3722505c48d1e9927a62468f6082cf2b6c38681870312059c4f489cf13da3db44ee9115140616b450749e995b612a4386818703121854307860913d23db45578a0b148a2e6c595913f222a014c0278c2116ae29fc1748df4955f2924597913f222a014c0278c2516b648d45404a0b8312061c7b683a514161c5c5268b33227e44540298b5e941706240c38f6d141629345038b32941711a42df8189030e3db4295832b067218842ee82c30b5a282c5578c2980fe44ec0878a32955f14e426984c9099e195c32d866d0e1215942898a1d1ab22a24012844520d6423408f855b155e126c7b94a0b94822c9c503d23d224127a62678b8717762f0c6148bbe82cf12a438683ad0c2a183c3048167099e27a45038a0f141630a629487170b7e18848ed846c942f285c2ac855516b5285e612855d16a5059e3868615249a059c7a0870520ae182430783ad0952133c925846b243a11b450b8c2518522e5c2df862123b5492e386924b142f16b450b524d80561444841d0830cad492e6128c290e2e3082924c05507a5285e89d8a4c82cf00ac3678adf2276284c0b3807d00a2285a5afc5290b7e1c5c6148b5f248f15d470d524585d217e2921c5110a262d8c0258b0ca477015403e5027830e062481350f38a4a106c87940778d1a01da386c70d15b520be086882e8e1b1c3457b491380a201da3c2c0a701fe02e2386c32b067a093c3c2870d2476276c48984d3007e110411a8a3d91860244417810d15d5244e01184d3139e00fc01e803b088228ac51e8a1d248628e42a68913248a108404a8feaa48b133c236892c9227284c50e832b0672133c52282cb08e2244a921c6eb0d261b947c48a32a47748ec50c470b80aa14341fc853d0e1549065d79241167548ee269843f021208d403a832b067a093c91d524180a614fc605523f87ca102c89a8bcea47b1a4c32d913aa4770474417400380ee000c05c52398dbe01ea91ac189030a489613980f8964711146ac49138556244a386c33d06662c8c13d82550f0a0cac1278189030a489491d8023246a1c344e7803f007a28ac51e8a1d0a2e0a247c590439ec61ad2386c23505121ad43868f63208606cc91c804b007e277291cc9ed007a2c4a91ac4d31482280c11a803f0882230c048882ea44b0cf41998b2304ee09ec12a8785004648e451e92350a323e2c34786b705120cf4199922504f548e619e8333164609dc13d87850312061491c923b81f603c291cc189030e3db412a8023247248ec91e823505121ae432d8076a47b28ac1f6923ca47706240c38f6d247601ea91cc189030e3db491c807f2477195c32c8f410d6e0a2411a8a2b0a2e0eca91cc05507ca48f491d923917ad48f61f29239145d48ee11a82890d6a1c348218ba32473157c16652358046134c26484cf147a2874084923905121ae432d913b00ee0f9402a923a96472c8c91a8ad2a4770b3484652398a6e157c2a98b17163e015428683f90e1548d691a8b2315f628f40d9868f0d6e48bc0c4818501f2294a91ac78516462bec51e9234a46f014c7fd52358ae6287428c80231f161a3c387857ea45f097407f8288a45703e47b44b2396462bea914c55303e12c8e2698189030e3db4220832b067a093c59182350b46242a34bc25b0a8a014c144869703a9489e827913aa01b102c5d34b778dca0eda591c189030a03e45088449146528f6591922714792c8e1188235164527fe4ff825d04b22d4a4ffc4d30992133c52d825b1ed127960c4818501f11e16195833d049e134c4ff8b77144a1e1421f8b0d046e2d3a3c2ca2516ee0cac19e824f09a6061c0c481a71eda29dc010844116c60e9c28b803116ce1e1405b8741201a1f541d9809f0dce279432e922aa01b0fac1f68b73040e27925e9cb3b04b2299253bc18703122f4a4ffc9ff06560cf412784d3030e062453b8233046a28740d38f6d0042110451583a709ee28bc0e48a33088e0f9c50887d50e4a027c2b78426981706240c280f90e4a095407d90f697d33ebc03d4a778656))) (q (q (ReplayFast.packedGroup 6 0x2a76195833907ca0fc41f791b1163e2ff423184650462304c54e82cb05561dea501c33d06662e1a35cc75f15d61c341d286b91456288450e83e70a9600dc2228a410b5628e43cdcde3206d1ae63cd832b067a1d7c12484d3074a10f40068aeb02c62b6c0c4818501e22d3c35c89f584622c4a35cc3e70d711e6e19e870d09a60e9421e8aeb15b60ccc13a87d50f3627fc2d589f516962cec4fdc53d07e237ba4fac54b04b229941f38def14e527862238a648fab111c508475f95d606240c38f6d09a610f40d38163007a008435a8adb143206240c381a7007a00847b68ae3021a0f9c3a086b98faa027c3b546b5874e2b9a1ddc18703121d743af802082cf16b45fc4163867a0ccc0c4818502ce0eec5e386b517da058c13b80f9089629aa0b1c3bb13ea059c5e380550d722b6c8358a3302c627ec19e8187065606240d489e1049235641188aab03fe2e3455e8a0300420e945d383ed1571280e02a8a0300920fb45d34abd971a2a6403b912e955735641188bc70aa606a40c384c9099e06243af802115563de480c84a715822fd423e88c6955735641188bc700aa0cac19c8b8d14060f947f58bf1058a293615388ba940708c403d91450cae147c7b18ba7225e2eaa4f0cadb02c6059c4fd85530d6a0cf419981fb03e22d7c13d49cf93c228ba35cc187031227c47b68b4687770eec35c4927862a082a35ccadb02ce058c4e789fa8d6b2b6c386816302ce16ac4fd43bb8e1a2b6c0b1816713f6134c0c384c9099e062483583bb07e60ffc5178ba31eda423411886b50d7216ac5eb46b98312061491782892016299a35ac0250d6a1ae432f80038cb6000a1ddcadb02c6059c4fd83bb124e28ba4f0c4451481249e38684451ee50eee56d816302ce27ec3868025140627841dd8ba30b562a321ddca4d14060cac19e81af04920eec5a78925077a24b21ddc3a506560cf40d7824915b641ac0c381890776008408e873487770cac19e81af04920eec1e0892694072b6c0b1816713f61c3426984c9099e2aac846844514052aae526802515b641ac386816302ce27ec269818703123db421e8abd166607ec59f805300f6195c32a865f0df21e147fd8aaa966706240c38f6d11e2109425e88f8957b01540c481871eda29340128adb20d6058c0b389fb0e1a01ec22286570cb2197c35b8785157a2aae0fd8aaa957b134c21e8adb0312061440d903f022d2aae2d584d3067a132419984cf0312061413b922a951b11145db4a4d949a195c56d8231004a1c340b1816713f62aac2228a03088a00940c381891eda16ac5468bb6955708c40c38189162e3db45468ba2949b30a456d4a038b562c9a4fdc187031228e44fd8be5179e009483583f300aa280c1188a4c951b3d041d84a03947227ec5f28bcf20d601541f98025030e06245018a4d963e3db45d78079141f1b7c1d84a0380aa0fcc0128189030a111403d9145181e195c274865f0f0a29cc60580f904e62d2a0b3c16302ce2bca4f0c3ff1999059e8248f6b0312061c1d381670352008456d870d139e16c45268c290cae2af47a08bc31666011c7018aaa939f273c38649dd82ae05fa4e7c5b1141d059e0b3904902ce1c342d58a8d13c2273c0b38adb067a061c1958333031209dc501825b1bea3db4208824913ba08c44844df589a610f4469856f12992a3656d906b02ce1c345468a2100a63c246fa8b4700f6195437c8ffb1ee716ac5204df59e122a34510805315b641ac0c381891eda37d44f88a4100f63ebc7fd4f09951a28845198adb20d6061c0c483ff14563db46fa89f1092e2902546c16720922a326fac167180716ac3864bab80922a6224bc053092e3fea546cadb20d6059c3868bab0b5600941d381870312300c0d38021008e2a34029807b0cae19547a086f91ff62edc7018aa2951b300c0c48187074e069c010804716762a3403f86571e82380a601c02518062cec5848ccda2aa3cfc8814c03804a014c03d86570caa3d8c37c8ffb164e45545db4bab9ed6059e1e6816315b60cf40c3832b031228e44fd8be51696009408480531756303c0b38baf1eda092458f820f0462204408b923f228a13a4605416780a6042401283ff00f6195c32a8f410df20ecc274871503aa059c5394bab80a6042401281870312096c7fd869b0d3e1adc32d828900f608c41ff8b1f1eda2eba5c3c27713c92d1e012802b14552af632b8f6322aa2f0a55cc51f22892abe7c380b894933c247fd49f18052009450e49d3808e48620b1ca4902c60f9456d8187031227b47b68aaf139e27744fa8231005e44841f8868f13e2198489a878513a52abe0c4818702c627b47b68a4907ca2b6c20583f9146633346ac8bc7224244d43498a6b0cb64532524c163030e06245248f6d13db27b4202900c93db27d41fe89ec9493058c56d8189030a29244e78a0313ba27d41189121021a1a3c35b922f0512274c12a811d01dd2926206840508160fe48358ba717c228cc6668bed1ab22f1c11891210d1e1a4c35b865b0512096c5a1911312262b0251bcc0320ae2eaa38bc6f90e3d0b767d3924882cf09544f2416395b6276c0b3870d0312061483582dd004a058c38b8a370a7a01547b08d59088a111c5938a57181603e41398b08946f158c26984c9099e423489f911500a6013c0288bd7167e299c55e8df11bea282e1738214940f) (ReplayFast.packedGroup 6 0x2d4c82b8b3a81bf0244039806d00e201340b18a250e2e037c539840b14d5037e53d840b158228cc5a18025014e096406f4a7b94722b1c5a589e1004a029c06fc0df0caa244a38bc06d00e201cc026871714722b1c5398b4b13c22f4a38bc04d00e601c40368b8316fe1c5c52d8a7b1422009424b4717966a112432a871716a52e0e5358ac114662d0c59a8025014e09645e14b7f80262bdc2ba852d002a155c284806d00e201cc0268b7f14b6293c508853f004a01ec32a865b0df21c247f98565150229fe28785bf14fd2dfe0398b350caa1be482d8ad6966b418c50c4a25812201b4039807100262bdc59a8a5f16e628945598b6b0a7e009420590f920c62dec32b86550cb615d42ab8f410df21c2485d8ff316c62e0c3808b7f1f4f143c2b24f8f822e216c7c3c9cf15ed3dce5a1825914d53c265b38a5f088e2daa6f1c0431bc5380e234860f165537d60ab817c9bc714b412381c89a13153c80d4ccd8e4a30a6089809097fb06245fe80909807001c01c809097fb3ef45fcc59701911a4628e82ab0d212f4e0129063014e2f0e06f86549757096416a914d1f5e07425c3c03901452d7e0c38189035201cc0104b4f8a3e00dc331cfab1f1513b62698189019e0324022843a827f0ae423740df834a198c37c81d503a2037c276813f00092d1e25f84b507b52cce205853f22312af68138f5c9573111c5734a9d81f603d24f2c06d13c929de53b8b7a951b01ac07c4a7796d611145b34a419efe28f677f838a945f061408e80f49457234406e887c944311242238bd6943b01cc8774a138da60e1a501c4d30992133c5358f69088a299a4e7c5ad1609216e0c2880109a60cf42648333099e09ec40980dd14be29ac7b489ff088a01cc533482f88162f1a40dd1210fab410c144475fa09e1c9a3a0c25911711c3659f8b53088a2d0a2c7c25b20823fea0b3c47922ad058e0488adb143203fc0848a5300c2276a049c03719990246048809302ce1c3204cc53d206d02460b180910352216c56d81870312286404c820103f2163c1d380950041163e2c78baf163e2f3c01882310a3e3e2c1f390b88b1f134c26484cf0d72163c85d8def0dce14f432591212119163e5d18b130a7a0eee890851321a102660b180910352216c04c83bb0b1e1ae61f883fd1745163e0c48187012206a42c7802115b6024c6f88a19021a134c0b1885b087a04643a0458f87762b6c04c809109a6058c0d4885b087a024c6f88a19021a0cf4195803d0492163c85d86e70c96448452b8447162d0eee56d80990122134c0b181a910b610f4049855903e22864086833d030e0cac0c483a7004200f412483bb0b1e42ec373864b22422b4a2c7c03d0ebe206c46043bb87ca163a04cc70d0122134c0b181a910b610f404985ab1be22b6c50c833d030e0cac0c48099074e008401e8249163e08c451e409994e6111c5e7409382c602440d4885b15b60eec04981fd03f21ae404c8a1d147229045158799806e144c1fe908520ad026656d8163012206a442d83bb012607f40fc86b901321e643ea87848f33134c56d8163012206a442d843d0776024c195833d03f209240fe86b90132273c5a740998352061c0c483a70abe008404c8f5c8d7328cc5d38bed17ca2e346ac911508020fac5f08bc71f5a182c5fa409395d6058c04881a9030e0624049803d00420e9c35c409395b6058c04883bb0f32134c0d4885b087a0cf41958249169e00ec509855f140620bc0498f5c940728e451583fd1405284e269843d139f273c4fa882f012624941f383fd179d27d65468ba28f33089c50989f50f31284e01e8a7693eb06a442d875f13ea0ff451c8231163d27d60d4885b0ebe061c0c489f50f0a0e9c010803b140608c458f8b270a7237ba501ca391482284c29c908693eb0f344e787d5846211145934799946608c46ac475f93ea28aa1ddc33d066602442a98163040207c413d83bb0d732bac573844515f50eee20c8e128123024450180910d72058c1dd8ae70d6b104c89a43bb95b6058c575875f06560cf412486b91806134c21e86b514322b8c57983fd07751e1626984c9099e28bc118908c81231ae43af8aeb02c62b6c38687d5012227fc2d58799005e08c44f091210d1e1a4c33086e50f0a42ec5e947858f0a299c01f902720f52786539825916951e66584825914ad024656d87d506660cf413a86b906561d7c1248163012214043bc8231162e1e6483d8f8e81232bac56d87d5021a0ccc19e82750d72058c0c381890d6a0244010485b830e06241d2803f00411f56199833d04ea1ae4575816315b628bc5108a11020e09641d381870312024481380211eba1d8404f87368123134c01f843d107a024446946b995d6216c3ea8333067a216c13a84d30d720cac3af824915d6058c56d870d13c22a7421e8ab9155608c44928093105d2ae655c8b4e953b0ccc19e827513c204340c38189007e409c0108505153a16a44ff4ab984622aae2238a56953b1cdc3ca809f0ec127860c3818907ce278401f8021153a16ac4ff87790462342242dc6b906560cf43af824915d6058c56d870d09a628645018c03155610f41dd83f107ce2eba1ddc10d0776206c42d809111e1206e04c809310350eee086818703120eec0104aab821a061c0c4803f00422a741ddcaab15a608c41dd809f0e692aae3c0823115a5)) (q (ReplayFast.packedGroup 6 0x32a011c0230e4b2bdc2d88b048e3f0054775470d81be3fb434946cf8a3e452a06fc51f21cd008e03a8af701be008c1f28f1913da2bca1dac1a700860082011caf301be2bdc0c486cf076a008c015802914050ed6367870d01be0ed438f8725074e2d7c0228ba68e3f0134039871e876b1b3c38683b50f36013438fc06d16d61c7c5a1479b876a1b3c392cb4300a62dac29f8c0b0e3f29ac0818be90e3d1c5e081807a876b1b3c38683b5139e03ec039879b0e12196c03e87250e2d273e039923516d6040c53543b58e1a0e9c5af80df0086288403986cf00ea2bdc4e786571e823d8c1da879b246a356489586ea939f2884039807b0e2e48d43cdd05717d91c5e0278a6a8d9f1c3406f879b139e001c022804100861c5c5038a11246a28e42888a2120ae40dc5938aa30a76452c6128b97142e415c7cb86cf184227a451b4a399626144c5db8539145f28842b24a11800e0114503804300820e9c57b8a2f16262a4c5328513009e01ec32b865b1ec61c240da8565055614ec29c8bbb177e28445db4a2f800e281c7c48a178dce197403f4a118aea16fc2948e1a940f061407d810f020a389c52f4717939e001c38b80fb021e04147ad471780fe037c4e78043008a002c3cd870d0cb61c24503871700a62cca38bc65b0e12195c7a083a715ee2cec38b85750aae3e5c81b8b570a7614a45ad85bf0a11281e5898b0913e314444f2c53f0ac9273e3cd870d074e037c57b818703122d7c4e7843914222794503807b0cae19547a086f914723e245898b3b034e1c7c010806d13e1281e0c38189009a014c01081a71611279606f879b139e284438683a716be281c4f24a1195ee062407d810f019228bc79f8a38940f2bdc21c86570cb63d043848f8922722cea4e7c70d074e2d7c3cd80df031203447de822701f6273c37586930cb6279603d805315ad273e7de80fb15ee06240688247074e2d7c5868b0900a614fc03d86550cb61be4384871f20ee40dc4e7479b8e1a0e9c06f807515ee0624011802b0052009c5af879b0a5610e478c83cb01a2103c1238b1b1c062a224e7c9f104aa27923cdcb13152614b46f18247039a0ae4109470d81be01d457b870d0f36273c011802b0052009c503843915c5281e0c480d1048e2c4c544852b1e320f2c23284289407284450b49cf95ee06244e78a07149e03ec06580c9076a089c12386e714063562527ca07139e2bdc5e3805500f6195c7a08a4f076b0ed45084a4f80aa01ec32b8f6315ee06240688227048e1bac6ac4a07939e043c50386571735281e7a08f63140e3e245714a07821e01d457b84d30992133c0c4852b08723c641e580d10852118c11382470dd6423459580550a7a143c03d904f21d9273e57b8007008a010c52789cf0186281c7a083b5174628445898a57821e3d82527c043000e089c0608a071ec61bac5694a07940e195c03e4a078312061402a8053009e2cfc533827301dd273e0218045019e03ec4e7865700fd273e4178a068f372bdc0c48b6700aa14f43cd89cf00f6195c32d8f411ec61c245178a3901a2490c2b24a3988722dac7c48b62945f2bdc11382470dd62c324e7c189139d1e6e57b818901f61e6c011802b019610e45b1479b81f62bdc0c4879b0196032421c8b6b044e091c5b18f89161a1b9c501c64b0dd51e6e0228b630a7a1e6c5b5470d81be1c345018a76944b06245fc80ca940703ec0878bc717da14f457b8a0314223ef40678023008a010c1138b130a2648b2501c02b20ae27d6382882f9e820ed2386c0df0e1a06a450189f517ae14e441790571443450c384482f95ee061c0c48ba3074a0114010882f009a44624facaf70312015403d86570cb63d047b18709144228941da8bb713ea10e4375822701a128960228043176e440c5934a2195ee111482b8f61144201140218a06944328440c48a1781a2091c6ac4a1188722e9a501c1a915ee061c0c48023005600a44fa882f089627c40358021074a11145d3482f89a613242678189211a20bc5d149f583122edc4178b2693e30624532882f14ad273e01189ce8e1b1c3453b49cf805600a45b18b0d105f10e412380d08e1b1c3406f8afb00a62bdc0c48ffb1b92163c34f8511044e196c03d802301a210e44fa8ba681bf037c7c38091067a0ccc035827700ea28ba06fc0df105e3e1c5338a21178d20be41780df012201340b189cf07f227c4508802500f6195432d8f910e122894501804d00de293c37e8a810a7a2bdc29680150b4215d450b8e1b14fe43b2512c09100de111c2258ac1142f14f402683d308ea004c37e8099039e285c57b8ba717da2fd42ba870117e2184481d8b8c93e327c40128a119422111c51949f181220fe4026816315ee134c26484cf00f6195437c89f114be296c7fd8f690b5a2a124f8c3f9012201340b1807b0caa1be42238b6b088e416c5a147158a961c524e7caf714e6112c60785ad183520be06f8091009a058c4f8882f00f6195c7b189cf179e2d9c3c286eb162d273e4e78163144a3d845558d58944b024403a820f03ca01bc0b1804d13e22bdc06f882f00f619547c886571ec6004c5b98b1f147229cc5639155228a112c37e8baf0a3a303c60b90bd182520be41783f907e62f92417c82f179d273e03a81631f1e024206fc163012201d457b807300da037c107811710b7273c42d47179696) (ReplayFast.packedGroup 6 0xd6c48780b70316256409485d716bf18bc164857d16bd4036180898aa017076c51c4fed830a053c51c837f06860bcc2ae821f0e3e07c27edc0fb050a2e9c5f2896106b23e5c7e9c35b037216547e2cfc5146e3ec609982c29f570d2c1c34f978b2618b27c7d17b12893e1e3208d869f0701142364f7780c201a40bd416f82de06727b9ca7322ba063a7b4c1af05913d6e0d68bf89eaf18d47ab819095b72b7456d4f47960e09b256dcadb04d93cfe30f821f06852fd634086ab17ea1b1a78bc5a10b65094e0a682529e2b01840514f099852366a775c12900ea05e273bc35906860b0c0e08fb89ceb051c8d24e0581ea33ca701c18302fa018c051425f8642097c1704def830e0a5478b4c0381da300a6adc1c102660b226abc1af05851a9e06b8371032119f6353867c9757067c0548baa999b176c1634b578ade2d5a614c30111c9309619b8276984319ec1c64c1b9dfe0e325c1c56f1705305e1dc844298272f4c4474c0f86ca0d9c4494c0b8602366a601c0eb00412ff6096802097f30a540104bf584c60b6c0c642258686089426a4bf1850e23225e7c277179e09ea112c42d085e08925f6cf2f1ab60d0a5f4c36706c6226a5f2c285050e243a5f0c04321a52f5e0218fd097a70d9c5b94bcf80d6407a5e5cf83196e35e40808cf2978f3e147e48f209787042c65b4bbf852e0d0a211c3a5074e108a5ddc0d7032117f627a84f10bf92ede46b8f7f11012ebe06d80d911252eae0ce819f00d203ca1e5c04507952e9e14288d68b8b17142844ba3885641e42114b9b80ca07b25cbc3b908752e36582826c9707076c050821296ff087c8804b7b86ce06425b9c0d903212dbe0dc8a3705852dae10f857a96cf132c21d4b638442293a5afc1af04752d6e1498dea96af028450841c386b2070c5a9c21b04952d2e2d285a70a112d0e019912c967f014c5d54b3b8a7e1c9a59ac05300f92cce1fb923a96570d348e54b27806e430258fc53d21d92c6e0fd90f0962f0ff46f74b1387fa3812586c0531f6107d603981f48d73147435c427d811209f2584c0e7240d244e013891295f70d648cc4af3806644ba577c02f22052b5e1b7917495a7017c8a34ac7806a3e5a560c55722452af602490b48487010c1214ab980e2444a559c3a71fb51bf602e86fc955739dc301860b0c1239d2501c52d1405273e29789ce95470e9c5af4a9980964222549c20722a52a2620f90b0950b01cc7bb4a8180963f4a53fc37b242129ee26c84bb09c529de7b28f19049129ce1ba863294df0d6c09b85d7058d29ae0ed8fcc94cf077c2d38f38890312040c74a65864a092a52fc63b1e8d296e26c863f09c9293e1be915a9473053c1bf82ee946f0cdc19381b9049528ce13b827b0152462a515c597049d28962ce862c942306e410a4a0786c60a0410c838706460b441314a038086091c0e649ff886613524f6c529248d07d62af8f4d09b607d40ce49e180a641da4edc52d048a07224e7c0491aad217620f904490b700dc88143b5830e06241da4785891a17ea35cc2ab0369133e83781d4866701a407c40878a2210046e440238046021c4ed4163862e082a043c163010e0184614408795ee021c35c878500ce0ccc5e58a6f088e2f82199caf7010e058c35c878500ca021403180670992133c043849f06660cf413a885b178e28dc560847911a9216e57b83ef080e299c5e785ab08922f5a3c2c3e5180602448138f191eba1d8e5718aef07d22b9a35cc1631806061c0c480830d72294c575876300420e9c55c476395b6294c19981a91dde1e5412c8ad68d73300c0c38189013e1ae401083a714211ae619981a91dde1d8456b8a5304b22b6a0b1caf718062ff40458087067a132419984cf0d7202440b1806700ca01840318275093e1d8c3c289cf16e62d9c5598b6f10b611e442e49cf810e1ae404881630666019419e806104ea1e143b1806713c2216c044881890b728dc1f8840717951e1604488128ec71ae404880670992133c0438063093e0ccc032833d00c209d40b18af70b561e144ff8763040e204a3c2c067139d1d8e048806700c20ccc032833d04ea058c4ff8a03107620fc1e787848e4b147c3b146b995ee300c512408d8a3e00dc046408793da021c033841718062af2323c0a302ee0832043c02313b6021c5738aeb088e3334529408798061c940438af7067a0cac1998339030a01940308275140e191c59f8bc714ce416c12c81070d3628e435b86b9051214ac7fa8f991e32089c3c284650392073410182c68c8f018452980870e4a281c1998065067a018413a8063009a300c57b8189030a191c5158a39010a058c0838f190192216c5d382271ab214443b1464787462bdc1f583f1174e2d0c560852b1f323c640d2905b08ca28cc34c8647153128e65158085142f3c5441d4a0780c23c22392c72515e5216e0c4824701911d8e01b90be811b3e5c15590c6810f008c4ed8a1707ca1c9457b841d010e00e43b18a25179e2d9c59f8ba302263814533408795ee02440b18087011a018442d476395ee0cf41998039144a027c089808704ea1d8c5038a379ee62daa50bcaf713da01940488039144a30a4508caeb15ce281e2238a529407058c19e832b104a204c103824893db008c4ed49e9806e147c7c549cf96ce2dec030844b14bd1d8e0c381890ec21d8c010479b8b2e)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc5d78b8d06ee3f141418219116e3f2c5dd81cf0cf53f16112893c971b26645d78b8d116d19f633e82389def0dec77a4ba78be2331a3e5cef705e519ee8e982628c63133423644d38cf60e2a112cba7176e03ec18a82251e4e3f4a112cbb70b2a2e9c0dc83591f8a2d4c112817f0f8e1f2c5d3831503722edc1ac86311bd60b0c12580c7025a0cc410f8fb909a6079490b4fc5974e03ec18a81b906b23f1280dcbed11414066622810f1b194036030806504e93f860a991c6856b0cdc15a824a974f08940bf88ec8f432e9c47642258f423f6c5db8331072616541ac82250c510e661bd83989fb7473c5db4fcb86ea0a4c1788adb1f8f179409e8fe09f7b1a045b94fab8b46340a7c2c5eb22fd3d0e6b981071b193cd62f58994960b0dd458247a186263cd43d04adb85260bba3d0cadb0f420c4c6c0c31511d91e6e3cd82489acf359c67982611b013cfe12d8dd89e133f2c0cc4df38bb60b1267fc5690a112f1e7c28fc9049d2e362f6917e94a70cdc12447a195b60d6407d83950f961f1c4a484d31e1206e43d0829303c2078c57d82c319fe08542918b8d11422f1c06b8c3714a633cc52a81091e7e0d0c6568509008216fc7dc812305e533fe56d8f0906b21e8426981e1072a252407d8201171a22845e380d719fe33d4305917e971b06e41ac829305862b6c1ca87cb030a0a4c0968f0d098e37ca3d0cf090372134c1ac839512921e8410a85531ea601ac03781991142035c61b8cf316bf043c67d47a189a601945c68f0904023d241ac83951302252407d80a1133a1e844508bc701ae33e46838cff19ea0b641fa8ceb02da33f23d0cb5f171a26044a49211135217c42d18dd889a70d641ca87c70f963c240dc820b041a1e844c0829305e20bbc57d82c30a9e134c03185bf0a4600ec010850903123cfa3d0c359072a252478481b9041a082c3e580fb012a0224050899d1e8622845e380d719e633c467a825b05aa340c67585ab09a61e827a1d2111352424c22783cf1b513c261ac839511d93bde2ae806b03e139de2a785f888bb117426a4e2d86e64672159c2b30685381601c82489be70d641a18e7702663ee25dbcbb7120d2c1610d82751e7203542d08b050321355e1bd8394984309ec13a85591827019480f4bb795b626b488e8bb7116e26645f6c5ed01b245fa5dbcadb135a0dec77b4b8d80ca3f1a5afc0651be52c1677d863495b70e140bf41c38b22070a3d0cfb904951e2e094908889a70a5409182c289170d2c1c6431f8c82366a112c2bb049505fe58287a102fe0a1c5f28bf112620c543c4878b06b63d0c31785d70b9e17545a5822505260df453581db2416053c17880d5111e17948bf422586960da448e83011c5a0e2a0bfc36902fe0bec1848fab0da23be4112917113150896582817f05f60c241b48fab0da23be41ad85930c5e175c702417f8f422c140bf831f06960da41c682250da50c7e1a5835b06d2164c31785d7071a1b4477c8e0506fa0a4c1b4835b071a1b4477c85930c5e175c18f8a6b03b6053c17888af09131794539431f86b60a4c1c686d30cd2406c161837d0da21a042c9862f0baa173c30d81c915320034021831f09a60d0c5f6821703d2355c51c8c1282ff1e841a58b0506d20e34369817f044b19a41a5901b16bd05fe3d0834b06d20e34582835b0b2618bc2eb85cf15b62e3414986d30d4a19a4368868106b6186c80d901905862eec457814f14720dfc0f181f905e605fc2fb8489091606141124b8d86b6164c31785d706960da4716838c95b71e841a58b0515b60a4c1b4838d0da619a41ad85930c5e175480d82c303922a64021844295b70da482086d11df22eda3d0cb0506b62b6c3d08315174e086c2ca824b05763c9c47e47a195b62c141ad861b01f61e845128fdb1fa62e3478447a181f61e847e988fc8f431654142835b1e4e30840dc86311bd6092c161903f018e02fc0d5821f025a1e8490b80210ad24622610cf270bae23fa56dcadb18420c5447e4c21960a2b6c1848f270bae0bec8064bb7a2e2239256dcadb02662c141ad861b01f616545db821b1ae6092c86d82c103723c9c6148fbd04d92ede582859515b604a41b48c21176e23f27f6d2170c5d2ede5828adb210a0a4c1ad861b06d23c9c2e785d51fda0d2c1c686d10d022eda844c0b5031542162ca812906d24214610cdeb016a0d2c610818aa10b30a409b900d86d20c6c716c6d11df238168b8899095b738b456d8b0506b638b414982c303720b1c2ea85cf0c363fb407d8baf1c0938b6842821b160a0d6c84481b90592092c310859d201a38b2844cc291ae54216582835b210a06e416186318b2a28da12fc25f0c6142166148f8f86361b4477c83691f1e41e618d86d11df241de1b49170a0df04dc1644d57816e1b4436986c70cd21a94147901b1aae08e27a3c5e50b4218da6f5c1b904992c161a58369160a24f4143838d0da21b4c77c8669233a406c4e689cb0c6612c42f68999061237d2582c641160a0d2c6f5896120d63d1c4cc506b86d20c04831c5ed209347cc1c54deb86960da4142838d0da21a0477c8bbb233a22dc4e681510c6617942f6899905260c246f550438b2e0932820c31b071a0c041a4891ca07f086c1ad919aa07702dc65b5027837e0b225afc6a506b626fc49885d7016e2d7a80dc129026e062c05b8936a033) (ReplayFast.packedGroup 6 0x13d4522445d86760a5c22e523f862a04dc91f526d834e49b239bd27b0e6e0a0439a527b850e0a143bc5279844a034293bc0c3004104c614a8130a4eb0c2478752738a5a454286bc29521ad3eee88d8103020e312a2e8c5d11f7549c61ac82c6966b1b7c59a526f8ba211ba5fec04117f949b60d4820aa4d73ab476583f91919499e29583c2879714ac1e5525ba4b621ea65fccf51b1a040465c40fda4ce49ac65f80fd189549ae0808105185d49a6033803d0145499e67d8cad021630da88dccf3223635e2932c03d1e29498e0bd82b9030149869308cbf0212312a930c10d021e30ba165c33706520b2a92fca37062a2bea5e1cd791786310a92ec295025a049a45fc06900d62b6a43ac28710e9204e40988be97f33cbc5fc83429adb097412c8d6c919f040c0838c8c917f233c92f88be902749744094df389fa13c42ed4de7834e06b46f349278372249a6f3c50709f237ca66bccd7046e379a92fc283102d496e43b828110e933366ab8ccc9027496c409525d850e0a1445c525b850220427abcef90d02086c1be8f56a4b30044003813a8db30da436c919c9fb3026c08d41c79532071c7ec8442a4af078c10952558a621772386c02b0e191a3603e868d1f153b7647288dd05fa23b26c0c6111db900260048d80a4a705ac0ce52518012001c07845c59e36171426a524f862a06fc04a820a854742941514b9b83da2e6c0378178a49b17b447251478292451a8ccc30d073945860a1871ca2bf0d3c8cc4bbb86de2eea7b9c37d1ee511068b081c71fb22a048af8440a4970d1c1a48914a097069482581d2856304a41584f958ab63e52921c317239d490610c834d0c853ff627e8ffc85631af41584fc786fa076c1ba8a6b1f8e0bc2512c35d14491b56148836322061b541704eef8032004c777523f897a3bc291ec35d068548ee0ed830f147148d60de824ca46706f41064cff8ada33fa918c019002603ba915c963069642fa8b8d22b22e2259a915c30305fe2602913c29b05e13ca60ed837d16090abe14882ae9c93076c1be8f3899c70da47944cd988b61722634ccb91b1a04346b94c35986a31a466c810b1c9130d6671810d021e30d2671cce302123262912c61d053a0d0a90ec34723a546fe1bb91be84bf0a4412f5219815e093a903c14f030a136c2288ff90bea13542168f7ca3f306ec04a8214a3e7069c0d4820ca3c30dec79951db85320bca12fc5ed04bd44ae89586d0a3a70da48a551cb8b26189a8e3c6d11df246728ccc5ed233146a626d8ff8a3370fdc2a58dcea1e30ca487842a3841a0a8c109519986de0bfc1488a7322fe1b3439580d5042e1b0c8d48274a31703548bf439786ee0c2c1cb51898aa214228bdc56f077212f421551238b96448a8bac32705e545c61808962a2bb16fc90a85f8a2b70df40ed830b22b61a243978a730c6a17942d091f8a2b70c2c1ba90d1031e035409e9153a2a6293a8aac277061e454e19b8a6aa2970c0c1c55147853229aa151c03d23fd08e619082a3047145160a790308e3b0dbc2f8871d15ad1f2e909814f0f9628e2898c1e704e944be14c8342a25b149c0e5512b8d0243427b9c6811df23dcc19b8f56a24706bc15751138bca3fe2881c36307153d5e1ba8f56a13313c42ee4fdb809642625dbc5230bb92e9e127824b0086438233dc4c5087908960218041058505fe33d8bb722320894149817f061229bc4d242259fb6440c33d911307020894908817f135217ec4c09123174d3cd62f68f34a24702dc491511b820a310a820d0410da144661bc8a5ea227440c7ed817f114226042f6917f01aa2f2a881c22501f6033c7ed817f176e0d6c35185d71349337618a8cdca1e309ec13b806b1c4d43be2fd8e809f6306fc7d850ed86ea063a873c35b0bae18ba868c3750321110622084cb08e1431e844803d05853f6e1898fda86a70d4c7da50c18a4e148c16450bf86d2418a85ec39122e542ee2d080d504f142e62578451216b0ee4236501ba0362602858c1ab035209da846c6351dfb0dd477e4eef81e23bba844c2c31aae0722842c0611c4d402e0ef8278977717c431b415f977609e20acc15f02b20082673d03f00de09d266ec2932015336e66d8cdd0c22339a66dc6070c06336a5dfc61d177d40fe13d8275203f156480f4d81800e03ca33dd03f0cf605fc6c0503f862619ea3f4c5ed1b311bce379847e84c70d241c6418d8d021aac0c68263027a073c17747e58fca1fa401050279aae44c41614f7386ea1a0477c8f729aaf0b0c29882c697cb2f9484289488d7f035c8bf467d86ea2dca333c667022119ee8138d570cf61afc112908506b619f481f5085850a0a0c49146bfa04e05fc4a446a38b2618ba33ec351016e086435186bf0cf9410677c8a72a04f355c33d835b0c5718ec31543998c760e627e2c133204d19ee33d8961044a2f941b2834b1ed33da47e286d09ed30da41c646a386a219e4351818b1ed208e233ec351058a0b1c0d781290cf91afe14783730d8d0dae1b9917a84bf0dac77c86bf04be1b1a33ec67d03153da60948f689f9701147e8467b8cf626b26abcfcb1aae175c0bf89a4a07f08940bf89229fa73f240038fd09f97355c0bf89ac84cf0dcc06d82669f8b3be48bd4d578cf6175c1a9863b1f2e26fa5ddc55d0bf119ee1a98d570cf52e361c7872e8c93192403e467b92c2)) (q (ReplayFast.packedGroup 6 0x4b1e9638b9f0c2230aa963c60b258d4b163088bdaa58710042038ba895e32bc42038aeca1cb2fdc816c60b171d3ffe5e08ff38c162e22562c1d104062b843058b0287c702041f283e3158a2f16247915895934b243914ac5840602041f283e3208e074439183e301020f941019047259207421f1c08103a205b41f18ae8951f2a3c1f883fd17492a3e5e483eb17511c8e9628b908937126c1f583f51759126e5e6840117490f8e1fa8af083a3081c57a4081840e0f8c040849b17a102061f1820725ae1be41018b9303f22d345ba81d115923e4402f8ad320223ecc7fd8255059e020423a8fff1821126e10381f904060f8c5ba83a725ae1be45c98b4d03a22b2430f84d10682131c0d392e31822151412d81d309360b5c7ca8c18893714b42d941d18c3e016c87282d51ff614dc0e892c118210f8e96b8f910df2080c0fc861f066a0cec8168bc50e0a3d041f182ef151e14fc82d87230936187426384cd156e29440308ac515a23fcc55f849f00be18047fd855515993fce30f84d10682131c0d383a70ab63e54966852d0a622aec56592c3159d2b1656284c7099a179416b86b30942074c55f825b1bf22b32391d05b0a7e1c8c55b8a511fe62b4416b901103a62afc12d8417226a2b327f9cfad157e017c5698fb31ff6095423a8fff15991c8e29f861f0937016c8728ff303aa3fec5cc8b9f04aa4b4a1f1c1f904062f143828f4107c614dc29f8723259d0f8e0fc820325ae40b437c861d07c62a3c0eb82cf01024b6c2ad849b0c014b6e7c886f91ff6075c16781d504aa17ec30f847507a64b7a040d2d70df23fec7c8820301022e7c5cc92e317162b1e2f88fb281034b5c37c808116052a3e0fc8ad88e4707e41d3861f0c3a069c9668509167a14c45ac8ac702ca2a3a1f1c72307c64b6a96fd2d317b14b6e0fc92de8e4707e4101872325b64b2c02f92e58c162f7296fcae900be2b6296dcb8b00be2ce2871cb4500be2f22391c1f904064b6c87192df0e454b8e19a820321c60e9c103861f0c3a0cb426381a70aae142429685b9072a4b8627085fea5bf438c96f92d9173d4b7e87182d70c2a302296dc1f925ae1be496d81d315b14b6e0fc820325ae40b430f825525b62d7412d8c2725bb155c2d452db8406438c96cc60b0c122e42816c6f9205a2cda871c41721c540b65b0902d156a182c5c2861516e23eb42488b69255a17ea96bc20703f2080c3818bc515e94b5627885f6a5a715542d452cd8c3e18740d383a50a661422961c515075d4b0612a85a8a097096c2b9904a978b187c2688341098e069c5e283a713e214cc7ca92c293e34b0459c89f117114b061d3861f09a218741a084c7034e4b047ca85090aae4b34968c60b17814b3682b860b184d4b062968531258214fc3088b58a5831c9c3088c1e978b4b049668bc5259f14f429f8b40978b1c9c81b8bb50b5a2f12966c61f0c3a069c1d285330a12155496152cb8c162d72961d2c3259318543048b9ea5874b0c5c88b9f1fea4b1e3018b9ca587184496192c58c163022961cff50c1630aa960d2c117162f6482b86110c2a2e945ed8ff517994b069608b990c22308c9618bb91fea185460252c38a222c7c5f752c18a7a415c2b2850f257e11145d452bf888a2e3c30a8be31fea2fca95ecad915ba416c52a52bb96922dc482d8a70a57314442878bbca56f01940fe80a2a56b017c26752b384663e2a02cc05904b2133a667c233199d4ac6032803d03f2028a267c53f099d440e1809102a55f13641bd819c8d1b08cc3464fef805614f47f79036a55b0b3c80852a5a54a4ab475f83f31da54ab61fb84091d6d4a966508c9907de322a751cea31d6e3a341fd8ebe9d474a9475183e71da54a961e683ef25494aae16786f92021414e0129052a55300a403d52a780a601ea7d9c54b1f654a9674d83e91d6d39b66ac8e6d1a670aac6994b87987a2e1a895d12b06354636149830923194a8e1aa8ddea5430d5c31d8f96a53f17ac768529d8aa20f6a880c3030db1161e2c39100a2970d1c8a5514786ea064a8a2c30d22892e0e1878b82966700a45994fc5861e451a73ac3151f8933660978e748d7300cc35c429d853a3362560c07115814a6e19e80230afa0cac1274a0780523562358c6b1140d28ce8588a328d9b0dbc3664f4b827a3d2a338c3a10ce1152602f8548877b0ef40988020a44b061c9124fbb891e3eea941c3a703524a0a63acc7507fa326a94cc2c5212e0b0a94bc32505e54a56007800701a1435e09690d6a527119421d529188c60b1a88dd26d0ae10e0e1c183429f7701c41f04c3d801e001c0644c378abe14221e5c43907952d7e88d8fbb16be30da467c8cf2522043c61e5291919e348243dc87518ea21ec64d528f865e0c94162528b834e4a2a88ac4bd0851115620591148263115409845d1852e1742946c4051d1d356e2ca90e68517096c14542b586b207046ad82b5058521d643a8e9d07da3ae2945c1ab049521ee1f58c8290eb0fe42028e84900321ec43a8800a51314b42cf5287a222110a942c57d0045435e22c90d6a507157c2c15281a3c6357487f4ce1846608c4670527f88b633327bdcf6507863dec29782c89ea715a47a9527d8a46149c162428b8a8a0a2a93dc52507913bfe77f8262856b0d6415a52618eba0a1c3b44fed86b63fb25e1d2611785117614a845c948b) (ReplayFast.packedGroup 6 0x1804966855d0d96184430a860b18124b6c61546cb87a61804966855d03ee445c5cf460187f214f41e981f70c022e2481b802b13e918067f791d7177a0fe429e80550d96180492446cb8dda1b2c32e870900fa44ec3938027145a2ed454a82c11405180623a83d307f21bf455d92d10c3a157417686008dfb11d430e86fd20a22f028ebc3d303ee3fbc3088b889fdf0fe402a8feea18b187482847b98f722d248018b59154a180c5ae4aa58c3a3e9a3dcc3a70c3e13441a084c7034e18245ae8f950a621ee24f2c4c7074a069c299861f09a20d047ca8b5d2006180c5ac47b98c1e2d621e9c3d315b11e165a2900316b2143c1fc8b1f021e2882389ca0302390f4e55287030df202041e989e513ce1ee48018a090c06183c50689f90f0a0b3c175871313b11e1630e87851e6e27cc8628a04954b02041e989e50f7214fc30f84d10682131c0d38aa513de0e9429990031412143c3018565141a3e5485bcf9d13ed414e4fb840713f12a9604089e50f7214fc5528a090c1e27e430e8603141a40dc1f589f31f4f156c24685f6954b400c1e949e587a6400c3dc8aa50df21c0c4f283f925d61ee44f283f9154a1be4381853f07a6400c8298fa71701414e1e987b9154a1a7c32d86f90e0627941fc90030d963ecc23a805320a62cec3dc90b70f720f4c18392ef0bf6143c3018b1f17ed42de85b8b1f0a1e291c5018c1ea16f2fac5018a3493cb2a9437c87030f7214fc1e9861d0c3627948eb90b725e314cc1d2861f09a20d0426381a71f3e143c5ed8c071f2a182461551d7a00614fc8eb8405206d475e5de860f1759279655286f90e061a7c32d87b90a7e0f4c0d3900313ca0e9429991d71f3d4ae63018dd4a3af014c286850f23ae2e045ed8c1f0816414c2078f19148d3e7e7cf840b0ac93e7e30f84d10682131c5e48bf31f2a3e7a4f2c3d320062a9437c87030f724ae44f2840b080a2ea2552c0530f722a941f2840b07f24bb65b6905b1ff62fbc5e4913514d9475e2878bf2954b0f4c30e861b216e2a9457f4aa78c3e4b72552c7b9154a2b7402992eb0e12196c7fd853f03ae0b3c3018aa723ad4bae95c89e4a3af18745e08f371771400e30e861b216d2a9656e80530f7214fc1e98ffb23ae2fbc087900305760ae46118aa50a1e009c827c565209e4a9a801c0531ff614cc1d2853f03ae0b3c30f84d10682131c0d39003184e3e545ec807f200f19547c890071f65400e0298ffb0c3a186c3019002a3af1ee4966853f00a6075c1e9861d0c3615548eb92e920a64bac9768b3b0c064bbc9788a0324aa291a978c61d0c36495460f52ef8a66187c30d82bb0372307c52384390b3d4bb63dc83d30a7e014c0eb92cd0aaa475c97492eb0e063e4456352eba2922fda974c53f0c3a186c32a865b1f221c247d985650bde143c85b8c2aa3af4b342aa85570c3a186c5ee860317b642de15d9254a00749546114ff78c3e0cfc19a827514ea16a42238fb78aae2f4273bc61f067e0cd42ab913504ea16a23dcc3d3040a2bd23dac227259a014c5ba855718222f9c3cbc10f0b1d0f4e1e9808104250f4e2b481a70a4e462473b87970f72020430f861d259a14241e98ba500561ed46e7c3ff17911ed65b4861d1fee1ed2616d1d714e51ed65a0805317ba3edc34f865b00f6043c5e443d387a600ac1f69003185a0cec19a82f10ade17b43da4c2d970a2d742a58dcf185a096c2d78c26a00718747fbc5f702ae17e2248cff71f650f4e30e8b3d0a960f4c5e085f70bf211d424882cf07c64044801924887a72cf42a58fb70d3e1b2c02a85eb07a60fcc5d44e779cee1e5c3dc8081034e27f42938569259a27bc1d6918913e6278c30f861d0a124ba450690b707c612442fb50b78a96017c30e85f7216e17e2974c9e3066a0cec2f282d705e24ba42b787b4a5d327cc1f389f6a313187c30e83a723114b9e30a8611180d4b8e012802714294b7e3088bf2a5b714cc30e861b156d4b663058a0ca59f118c2079110a58b18542fd849117994a462a88212a22f186c30192d9173a118c6f947978f2e2e249668e770ad22e4a5d0c025021601ea3cbc081042602044f5911717160fb40d385270ad22d8459c861f067e187419a8509174209dc5cc825b0ade1e5a5d0c5af1741445e30f861d034e0e9c73b8b930a4e462273bc0810ac6084a568d29122212b16303860d182a2ffc55bc4630bb52a9e20291168f73020410985690f711f762f589428f73069c19d833505de0204109852703a2187c30e92cd0a12084c26384cd074e129c19d833505de15bc3ee8aa70f7228345ee83ed17811ee63dc82d705be2ada553c9e316820fb459e47b98bd61ee23eec4c7099a0e9c253833b066a0bbc3da87dd0be22e7c5ae82d515a10f8e1f189f9179a0fb45d643e387c627bc1fb8ba487c70fa420189f283a3187473b408183f2080c04083e503a20f8c5629163154d4b0e9618bad07fa2f8a553caa706760cd417784c7099a127c2fd4acf97220fd45c54aa787ca3eb496d91111fea2a9c9628b8a954f3eb496d84651fea4b3c19d833505de0fc42fd8475171e18445ac8aa70cea2b3a96dd2cf06760cd417792db07d62aec59e8b890c3a186c30885f90bf62ef427884750bb619d42338a94a5b74b3c19d833505de187430d8b8b16822afc2fd84750cea2a5c30885f917b613c496bc4670bb5))) (q (q (ReplayFast.packedGroup 6 0x291c60c85ab088a309a523c61d214a17dc2aa89fb888a3042393cc0d214a37521d7c53d210d02664fa813f010213343939127142a11ac5768099006223c43b583b1095e1b7447d86f90bd6291c4fd83ae948f187c30e81a70a4e2fea1d7cc19218a17ec9568b4c81332bb40408727224e133450a846b13ea04fc30e8d57182a291c2be88f1075e12bc7a088fb0e0a17ac04c8c1920e216ca523c081224e355c60a813f148e2b0c2968c0d1e762c7a523c081224e291c6ab8dcf1bc62a6a6e7cb950c223032523c081183e378c5234c158a22146c60a4d578102011c09b912c986f405c0879238984723c43b58bfb8ace14225e6c03107652eb62d88bfa9553111460e4a9f888a290a54dca29148e184451d4a1593ea23e604088f88e4f27d404088f9153627d409f8081099a11c43188a150e4e2a7a50ac8f1095e23ec85285eb15511c9e29e8727162e2852393c511027e02046f18aa11e761c9a5cec53108e223e257fc05520c12b3e30e855d24890976298825c958b0bc47c64ac3808e4422538c6051701298e60f8c010c0a375212ec0810c3a186c893825c8937096c468425d8c62176a09fc3e5027e09747b2849b09df13bc1f983ed175113be4fb83e713dd126e09f83e504ba3d9427789f31b9e2e9212ec25d027e13bc040833f065a131c19a89f515324b342a9854d0936460c13b8bab01ea2ba451589f7088e2752515c3f315d927d604084d113b310f46f1843a928720544f98bc908122f3240ac81513ee0fbc4fc481587e60fdc5f1449b8102134424d8a990879126e19f832d1455097657a84ef027e07167ce89f707f22f2209fc4ef010200f409f912d1fb607145478bd0838b020409f8fdb007a44b42778a8f13e904fe277813f151e2e7419a81c500c2005430e832d0c360cec57a817702e6149c1ca82c70bb612ec2ff8bdf14c6295209fc3e5065a0cec8888137027e09745b683ef16e205dc24d425d838a01941d6808107ca14cc966813f128644440308063102a09724a1cb4507de2d240bb89d884bb0f9419a833f04ea0cec5288a6d07de0fc45388af502ee42ac258854d05de097240ac13f01020f940e28a99259a3d9456283ad066a018403284c700c60cec2238ac308962fbc2a68af5102a250a09fc4ef038a4b340308bc914d204fc5e8854d08922f62562c33f065a460a531c61f0c3a069c57a85270a1215342258afc827f071403184ef157e01945a0806114d2020c04084c7066a0cec40a8b8b02ee04fa40ac1a105f60b54177881510f3036443c49d9865a0cec5a48b3d02e6126a4a1c32d067604fc0bb81731712126e7fa82c6827f13bc1f284cd09362b3c888839f027d097612e8a5d14c62764541425d958a2ce45ae8b5508fa0b6412e8942958b112c5cc8c2713b311f47a541c5807a13bc04081c5074a13dc27f81cb07ca0cb419d8b9d151e27647f58abb97a227d65d883e717cd0716040832d0676071457f8ac51fb5071604083e5007a028c4fa801709de0cb419d81a7173a05cc0bb8abb236e409c0e24abb810200f41f284ef09a20cfc05189f5173a05dc0b9816d151e03ec30f861d065a0cd419d81a70166038c55d9281218e355c1138509175a2b941f38ae8975b2f9c5b68b4521c615342c78bee93eb00f419d84cd034e00844fa8aff87ca020401e80a309de0cfc1968aff173b2e745d68bcd07ce2f8a5d6c3fb07d22f225cecba517520fbc5d64abb81020cfc19681c5039614b412749f582da05cc09344ef89de2aec4fa89d7173a4b0c0bb8fad1ffd2e761f28abb13ea0204934833f065a2bfe54c91831ec92b167fa89d8957713bc37e8abb17621ed637e81a70a66151c5a680810f6a2a6255dc4ef0816103455d92cd158a182c301911720062fca562c4c7074e069c30f84d1068214cc7ca8bf6957718745d68a951f4e2f0254ac60b0c062e248018bbc945b0e9c30f84d10682131c0d38bb90a6644447ca8463141f309c3018c2293eb069c27789ef0a66131c1d3861f09a20d047ca8a0d0dfa27f44fb83e52222101c4fc84630ceb180c50444ef93ae101427783e508020ff433a89f68d2b28144f1833f066a09dc34a89e68ceb069c30e861f074e142429b854717c605b40b98177212a2d145618a9b171e11d433a49d982e61a860bb82c689df275c200840507ca14c429684f10a220e8416690dd009a01c4039806713b2278c4fc8a011412275429f8e77140a15cc13081d9154a28320ecc1a50b7a0b7c27786a103b1275e57a86fd834e149c8c4469584b623321e9c61d0ab61a52040c08107a607dc0fd81a70a8e14c457a8aff0c222b82376d2e7173a183c5c846cb8aba2e2c9728bd081030204574460180563e222a3c61f0c3a0e9c61b42c197122ec43088bbc8103151c04086cb13de18041e981fb13fa14f40fb89eb0c3a186c3088a0924aa0b0484389d68dd3156430f84470b5209cc4ea46cb87a607ec040854713fa07dc4f592cd0aba4b62300c3d303f602042a389fd079a42da2a3c3d303f618042a383f317cd151e1e981fb0c02187c30e86cb0a6e151c2a18c19182217e40ed85a88d970f4c0fd81f70c022e4c02a86cb0a6214cc60a8bb10c0e00ac37446cb87a607ec30080550d961bb45d846e99832431423a86e88ddb00ac507807c8d970f4c0fd81f71726187430d92cd0aba2b1460c460187a6) (ReplayFast.packedGroup 6 0x20437f854d0aaa30345a68c191bc60ba42a446ff858219d413f8099259a02042228c1d1822378c2a78a9f184e00942a4465993fa15343dc428d851a1ee42b183cd01324b342b0827f010204fc02a82c10cb219d403d8025153e378c554467584fe0204087810b16f2378c51346598caa4aac80342c1888a2d52146c099259a1554160828d166e2d743c2860b16710a3604c92cd0aaa09fc1d78add027e043c14692a6875f158c04c85330102009c1748de31baa2a843058ac317290a3604c92cd0aaa020454c8227027e195432c86f91f221adc8088fb3051a0c042f792e9173d0ba604c8533010200949718ac30f2d0b0604c92cd0aaa02047ed8a0d0c1627ac15d867484ff0264966857d058209fc37f82e913e6026409f92cd058209fc37f89fd0a1a14dc1e688fb13c620ec2aa8565141a0ebc38148fb84fe02642be8533074a187c30e8e1b0b651bfe13f808101322a642be833f065a093c966813f129a260c2ac88fb0dfe29a45e88b691682143402c46ff9306020404c8a990afa0cfc196824f11f64b342aa855904fe14dc09f844714ba2a0c53a805f0a1a159437f870314a21be47c8816d20124aea4c1c57d04fe16ca47dc08101323f6c02583a5067613340d388fa929b020404c8a99082649a40628f6491f7018408980a91c4e3db41298bfd024d09fe0408099153215f419f832d049e0b0496686fd0a9a20ec20f8a89018a499413f8447088a29f241dc9f30f73111450244af898e4b82160c57d058212ba3cbca3b1496182c51444af81324b34257808101322a6419f832d049e4b3409f87970a9a154c2b38f65018a0cfc19a82771032234408785a316f91e5e0408075027e186c21488f68ddf014c3cb46e1958611ba160c099259a1bbc2ac82c1083615f429b8081153204fc26884c7066a169c37084b9223e10fc0628bab01ea3fdc28685650e061be495e46e181320b0420d857d01023f6c19a861b0dc216e2377c0990582106c2be85b2858315f404c92cd058212be37e82e98aae16ca160c2c115fa111457442c181324444268857d1eca4a4c966813f0a9a156457a8ad9150e2b7428680270db909760348e2681332fec37e8af5034e2fec12e85470a62020437e809900ea2a544fa813f05820ba45c088f10c0610ac5528b8485d31804373865d22910b060d38bfb04ba151c29886fd05822fec12e80810dde0ba4257425d84ba2fec37e8099152a04fc47d850d0f722d9459e80531076372412a8aa717711ee654a825d027e02645fd86fd11f618047a0870516761ee44f848fb97622dd45a6802b0a2e043c469cbad07651b7629f810f209d09765fd89f501020cfc19a81a704ba2ed44a6852d0b42151c5b28277167a096c469425d84ba2fec37e83a7013227d409f861d034e00ac36e8c0d0a5a2a6c2c288fb0a8e2dd429b8557169a30443b5c25b17391b7604c802b00ea2fec37e8a9504ba10ac09f85111f121b747a086f90e0a1dac82a89828ed72fec04c876b16a214fc02981d7059e17b41e98dd48ed72fec0d385470a622b1a12ec9f5027e0204478410d9eaa2d4204cca9513ea026419f832d021a1bf44f98a93142a093c5628bd90ed60972562c5af17bd285604c86fd0b622f7a086c10d17f509762248a68821b2a540408a15021a097450089ef1bc6260c4e88539162d260e1d38a950102187c30e81a71bc614b428485370aae2c5c521494d874e187c30e81a7176a2ee429685570a1109764a683a713ea18740d3825d1306183c3048c1f18562a6c2ad858493070e9c30f84d10682131c0d38c01180e14b43018f95181125364fa813f01020cd419d84171f5a355c0b686ef155a260c56c883d85be2c0a086ca15074e2a544fa813f0102187c19f861d066a069c60689fd1bc614b451d85470a122dd45a68557021a304413b825b129a027441e4a15958a2bd45728081066a0cec5ac86ef142a355e7d6816d02ee0bca50ac1a716b2151c29884cd08d628525acca950afa0e9c4fa813f0c3e18740d385b30aae14242988d5716b2373c3078b489b9f133420b817308e226ba6abc53f0aae143430f85650e0a3d047c480012582133a562cac5074e187c30e81a713fa28142ab85090a622824611c6030c1e283455289f8958b15f478b427f84fe2f62448cb8b066a0cec2a7855317ba2b145a0483b80a6133a13fc03d0b4204fc040833f098e0cd49588f1501462d04534827f00c6098441d81a101b2224260ac25b13c12fee04c8ae8975b1b7c9534b9d8212014c87b4ac7983e180c5528dd4952b02645e486fd17ce2a5404c8bc90dfa2f9c1d3861f09a20d0426381a70a623e5480190e49537187c30d9288952b2fcc523c6030c1e2fdc5528be291f316b4583476b807a044c7df46e19dea1902318c4451771026604c8ae4895f2a545e043af9f221be45639010813327d409f80810c3e18740d380990a4e308a04cc099025227d404084cd173a026409f83af095e145c2be8099006a27d41e6813f0102187c19f861d065a2f9c478876b0766109c36e86e1007a1c3c0e482272052304470d824f1fee43ac5a644af813204fc2578beb175a0ebc5f344af813204a42578631142912be4fa84af11f123ee040861f0c3a069c6f1852d17f628ea257c099025227d409f8081099a11c41d788fb095e23c247dc081148e17ac47d4a478e4e)) (q (ReplayFast.packedGroup 6 0x1f862a48b6889ff02046ac823316d9108e19f87fe87570c347e143a781b23e12006c00d084620ec0068423097e0e9c31c83ab0fc10e9e0068423097e13941d383ab09fe36da53ed2d7058529461aa91e08e4b08cc3924a4b806e381a524c0d5211928de1b2838c8fff020412543a581020cfc196824a803f027408d401b8102427200ac35d230900363ff83a5001a007c00d80150fc928b62ca8b52941b0da45064a2985be3992513cd8b188a0fe46c84a1587da313a507cc451b120fb46c54a0d868e471c8e9477785220bfc8b04629946e2bea27bc3cf1b6d0ea61ae85950c510e961d483a523f9108e27b84230ade139c31c877689ef13dc27386390fc127c610381ca8847139c31c842309ee1f824ebc6a11a79260e14891608f6b38fc6f2823719a513de4c189f107de1ed427b89d693e30e943da83a71b39275e1d383a513ae3a1c2038e8293af0fd41f78e9093070e9c1d289f1141a3a8c74789d70b5e11144c14a0d93e20f9c6dc49e9846627a24fac381242127c61d38daa93cb08c467249d793ae3a3c1f58eca93af0fc41f38e9c93073b341f38ea090eb21d41fb840d08063a1a3cbc3e907ea31da3b1c40119091d4e6d08dab07da313227fc4d90ea6111c222908c87570e9c1d284ff0f2e0eac3b18ae707ce20ea3cbc3a715d20fac1f384f715e90eae3cb84ff07520eac3da84dd09a91ed61d389d709ee0b9a3cbc4ff074e36dc4c183e91076373227fc7b5074e0e945728da71b3a2b8c1f787971b4113de1d38da91b861ed41f683e509fe13dc2b885af0b6236fc6258d791b7a081c10085171ab235ac01b805f14924aca4ebc3fb07ce36aa4c1c3a7074a369c1f38db6929b253463883ef18e525361fd83e9190123ee77c836a90772bac57687971b851ed61d28d9e8f2f137478d478586d20e2a3b5c40907ee3a0a346c5190d191c9e02887268cc7015401486628e4f00a403e472388a211b2383c4d909c51bfe4678d7a8dfb175c8c646cb8a2e2f32173c2e71b8a36e41f88daa851b044c0b58177013a3d5483a84a3051a1ace47986a18d4234e423d8db48d4311e423b8d408d2b111c683467588da469c237458f8a324aca1d7ce630c1a3b121a0cf65018a2a62173c2e71b760fd46d442e7880e0fbc6d6428d9b5633f42238db884ff144c58f413f8a960fcc0878b0c8133012c0408aa32251020609f827f17c6026496680811fb60b9c5c782bb17e6183c302828c85cf183430a828d97ee153c5f3413f827e09fc1468be6827f04fc04080991fb60cb419d841b201e2b42146c13f04fe2e3c96f92db013104fe13f8099259a02047ed82bb027e15747d08099259a04fc2a9827f17cd04fe13f8099259a020409f833f066a2db45a2828d17ce153420d8bef04ee126a146c28d04fe020404c8bf71fb60aec3018bf2851b020404c8fdb0576026496685550a9e156c13f813f16da2f245f98b4517ce2fbc2878b2e84ff02640408fdb065a0cec146827f05ce3fd423286a085cf0ebc1a085fb01324b341d7855505ce158c0408fdb0b6e4474257434181324b341d785550ab60d04173828d098e133424f85f50b1d196660086151729163e2c78b8b088a2e622c7c6150c224b1495f8c04875f0b9c1a092c905ce1c8c1a0c27f051a02642998081099a0e7c37042e997b2309c23b8c0484ff026488f8533051a3e6413f808115320ba42cb8c0085d30264299911f05ce09fc0408a990c3a186c2ed860f0b2e307a173c28d01320b9c20f8af485cf0a344eb827f01324b340408fdb153204fc7b2911105ce0ba42cb8bd485d304dc19684c7067613341638ff505d2153c24e85970e4e2e543068c0085d32e4c5ff82e9169a15743068c1885d31acc2228c190aaa3042173c09922220a340408533099a0e7c561817708dd0a3613f80990a66020414682e91586196417387b501324b3429b813f01022f545e88a971bc615342a9802714622da45ec876b16810b9e32c8081013214cc1748ac31fb60aec146827f259a14dc54c8227074a04fc30f861d034e0d045ea8bdb152e378c2878027146219d45b486dd1f3e2d0438387091c361adc32d8bd9051248bc489825514d22afc17391e28683069c04c85330a8e0ba44f28099259a155c0408fdb0cb2069c2998675098e0e9430f84d106823e5417482bb051a09fc29b8a99044e0eb409f8053075e01ec32d870925e21594207850f145a163c5c04659810202647ed82e905760a344f98a090dfa308c4fe42e9851a02649668533074a020430f84d10682131c19a833b034e0ba44f989eb0a8e3e542ab89e305e2283416b869485d30a3404c92cd05d2154c2af86ca85d319d4146808101322a6411392cd05d21ed45e88b6916821534029858f17b10ba633a828d04fe02649668537027e020432c8de305d228c45b48b8b168200945ce860b04b62f742aa8bd885d3158c33a8099259a14dc0408a99044e14cc1d2813f0c3e13441a084c7034e3e542ab879705d21bfc5b08b990ed62ce237fd2cb00a6182c5c2858f184d196604080991532089c9668bd516f22d442ab80530b1e3072146c099259a0a342ae861f074a18742998e1b0aa619644fd8445184e182c5cc4659810202647ed82bb051a4b342a98af501324b34146855d0c3e0e9430e85331c3611145074549888a2df2146c099259a0a3432c867504fe) (q (ReplayFast.packedGroup 6 0x20429a8549164914d61198231147d142e34586f90a162d140d485470a5e1912285c05325d9115621180810c3e187430d852b1e32167c2d69283041e142c22a8d5913ee28d45f78b450212096c40d4455867e0cd413b85350102278c5858b5508aa288a29ac0810a7e186429a89df1652287c205825b004a2e7229ac513046214d44e84619918222e4205825b1409142e0408b2117ce27f451d8c11169a043c11886968847020419f832d04923c6421141ef83b22bd40f78b07010218646ac8ba90b5a2fbc29c8e0b0a162ea2322cbf30c061b2230cc1ef160e2b942d68afd0f3214ee0408ad48a6b102c01486dc89df494c7e441ef95ca134421d81d9010207bc27785350a7618643228d5917e6126c5238a8e8c8b003430c80810c3e18741fe849b0fa216cc59685090aaa180c5984619801a020419f832d0496187c30e8b2117ce08cc492878307ce16cc7db85088a770034268843b01020cfc196824b0c3e187429b85090a762c8411987828a7714ec32287d089df07640f784d10876020419f832d04961864277853b0a7e1914492823316622b3c58546c997ee2b3c5a2464587fa2a3c9618aa517ed18662e58081067e0cb412581d905f6131c19a8b2117ce08cc49283e707f616cc30c8bd10b4244d438c819f1df218d444544ef89de0ff4285d2c3080a05dc4fb44ef8a2e3cec2b2449b8a2e00dc119922c83df02045f58b25181a147c1fe8a4b0a7614fc6ea8acf16a107660068b070102187c19f861d065a07640d4855303fe2b3c28485b11fd6142c29285af049607bc24d84ef15f2020456a85e784662302277c4d1087619145da85e709de3d545d24645801a134421d861d0c3e06a4284850b159e1b245f58bf317ee16f45f780811ab2068c1d085730a82191434589e88d930f9c1ff86c91402384c5ea46c98bce3d544f945e7810213340b880cd08e224b41198549846a287a24dc081161e2df45bc8b6517022e140d180370ae60e842a085bd16ee1b220f7cb0703b216bc7aa81ef05d31f845b641ef83b2154c0ff8b07067e16bc19a827b03de48a40328081065a16c4125811b1bbe204a16fc87d157e23420eccb0705d216bc2a884d1099a076416f901d0b623fac235843b09362dc45b68b6507f626ba24dd01d208a0bae19f833504ee0204196824b0a920bac24d85e717c60ffc4fc45e788060fec4fb449b9182179c119849b16a1179e266846b01022c2c12d894e85d7020419f832d049628146028bef165e102446042df83b2020419f832d066a08242d8827704960b7c1758a05180a2fbc59784090f021ee2175c0810f22179c58e8b4913f20bac6004791810235645a2879117d5179e04085e713c6277c500879184b608cc3bc87b88bcf0204204810f0bce2d4459286fb84b6151402990f52551179e3dc80810f021e54119825b16150b7e104808116e22cdc5b68b0f16fa279c5bc854500a6102401485730a3243e4530806d1ee20b7c8238b850f2217b40d281d70f661a642f386fa8f23187430d8307176e29c216fc081161e00a402984c7099a12840e882cf240a01f20ecc33f066a2a940ec827715ba0cec19a8fe705f22b643c882df16051e467f38aac85bf2bf412d82df0f221ee62b6918883b32a9419d83351fce0be42a88081067e0cb480e85b11fd615c45e7824b0a161bbc2488b2916162c945988ab1162a2cb412d85450ae6016c1d081d88923134421d833b066a0be42488b5d16a208cc2f6891889231ee441e8acd09222b2a3dcc8cd117a096c59746ef89a210ec19d833505f2186c59b8b85156a0b7c4c6454981022ea459e8bb513de2c545dc82eb84661bba174cb0715d20ba42a485af0b6205dc175449d81022c8c59442eb81020cfc196824b066a09dc1758a2b11a212744604549801a2ba4040861f067e18741968335041216bc2d885690ada09dc125850905d628ac3c08795093b168c5978b7c85d71ee44fb42e9960e16bc58382eb15d20b04104833f066a09dc00684cd098e127430f861d0ad215b440a85090fb21e542d182e885831334263849d01020cfc19683350b5e16c413b824b0a92231c1608b448a9315245b648c7918e2cbc12d88d1079e2352597c081165208cc60e48c791820f3c46346319682020458c833f065a0cd45b485af0b6209dc5ec824b17aa124612d823311710bae26384cd03a22cbc175849f15d20034597847503a20b3c2a7861f0c3a12445ba90110d323d8c3188209061613bc2ff8525095a142400583c88c6316c487d85af16762d6431883e713d22faa318c63117512dd65a283f307ce278c59e82091a112d660408d5907ce2c5259dcb6507ce2db2248c49115b12cbe30e8b0d8a9e17da575c0ff103529f6040861d065a186c19d852314fa2eda45fc61b136d0896006824f049602a47ac4189801a0df410d829304da37bc0c4929b044a008445f913095cf0cdc19482c2903708c440d4ae3801a02f493b452d801a14b492343b5801a0ed40484ad1934225cc50689c2958f16fc9134ac5863a0e2a55fc36b1df63dfa554c30921bd2a9e23e8daa95430d2c8814a9f86fe053c18490fe953703a4909444b9b7e112c6d44a978702459a3c2c34b0f092a1e06a8a86952b0de479c42619a26383c1308e52950f35b46b34a8382ee05ac251444b889633ea41dd1751bbd1ffe11b82311c89) (ReplayFast.packedGroup 6 0x28ca24dc00d248d124600689ec88ab00342c24423801a2d2a1e9c00d1ea10cfe0068580847b003411e433b801a160a19ac00d242d0bae00691b685d300347dc42c1801a3df2154c00d0a110086006802083b30ffc42d41d78a7e014c01481d903ae01f4289905f0cad076602980291fc50746033907a838b011c856410d807a27c2043c94d08061daa02fcb0700be074404382a9058204345e2810d066a0cec17783d3038a07641748bf707fa2f02174c2e907fa40b2174c1d91fe50716086833506760bbc1e992c6821b0cec19681c50ac604347fa861d066a0e540b685ff05de4b1c2fc85fb09e241fc7cc42c1855207442b1805f0102083424842a9960e017c04381d1065a0cd415483950bfe12ec45f42a99eaa2ba41f88aec83db00fc1e241a19aba0bcc0f64087810e074402f81a10c3a131c2668e73159106867aa808783a20aa40d081d100be0204154861b160e0cb419d8ac90dda021c84b82c31f9d021e04080870c2a27e45b88b1d1692144c01486dd17c5021e0408b9116222d844f58b39171214fc029808709362e642d6865885530744578833500be02040e88563041a0cec154816505de23845568ad905aa2b82154c05f01020cb419d82c311b60aa430e861b099a17742ef852f08d90aae2ef8fcf08d9074657a805f160e020430f833f09a21874196861b03a2108c5db82c10b62092c1f182ab05d20bac154900f087611546ac8b8f054e2fca22ac45509220ffc5c482a71779124630d88f688ab020458a83ff11e10bae040833f065a092c46d88bb09fe0ffc1f982eb04662c5480e8b1885d72ed480e8bd485570aac4f382eb16d90f8e006926d19fd0bae46d83ff07e62d9480e8b6885d302044f589df0a8e293450442c1960e017c160856d099a186c30e8423176e0b04292846b0a4216bc1748b7116da0aac4f3840912d50ba61748f5505d50ba6040833f065a092c30e84c7099a0f8c22a8e7305d212445c58b19174a44145ed44918102298c2f389df165a2c5402a913288ab0bac17442c1801a187c30e82c088470034040861f0c3a0cb419d82c524fa29f4160c423231214242a9854f128615a416088908847140488d41d195ea017c5838081065a0cd419d839503a20b1453e84ae83a32c1c02f8af503a205b421141d1960e017c19a832d072a12bc19a861b160e017c19683950c820744292803f09760f220e8cb0700be115482281d10a9e154c24841d1960e017c22a8335065a0e54822861b0c3a190419d81d105e612d42fb41d1801a187430f85b109a210ec3d485090ada07446098491801a0cfc19a85af04ee16c4268843b01020cb4125861d0c3e1ea424e85090ad2124224ec5af067e0cd413b8081065a16c4125856d09231bbc31884910939115630e861b05422edc154817308470cd41968395095d0aae0408b61161e0a9c5c042a981020aac5888b2d05522a2a155cf9b054e0aac54842df8aa60804609428d95de1b7c5d041ef80a64aa20ecc61d0c3614bc55b41a1a0a6102c2068be280bf017c56e410d951e2aea02fcb070c3a131c19a861b099a07bc086803f00be14ac8d8817102ee138423785dd1dea17fa042d1211ece44e202fc1ef021a00fc2688549010a017c0fe92b702e205dc146843f0a150216263833524a5017e2a481d903de14ec211833f066a017c12a827704ea168406a9135010a08cc6068bd516a2144c95a4085a11a222202fc1d903de043429d80850a92108c0d0805f0bd213bc16f8259088e24241198bd485bf111c5a0405f89de017a0d0c4d108aa10fc29a892480bf29d452e8a7914d2144c119805f099e2afc44440858a920764086853b067e131c19a806500c601840d0827505be021452a85e9020e285a2f4cbe7168a144c02c454983b207bc086853b08460cfc26383350a920194033806300c217a40d082750106191412c869709fe08cc2238bd48d2f209406c88848c8b191453a454983b204340bb85488c8b29b41f88a688bd32d345a083f11689152627782e68a17133484f44efa04216ca22ac4c7066a044c277410d83de108c0ec8b070102043428585490bd2356459089df1632102c46085b3041e111c22a8a588bd3020432281c51182083c2f487051ec61bac01489f713e611143748a048bd317a45e486638a7a44da2f4c27f226e17a45678bdc8c8b2f9c60689fd17a2043c28c861987e6198a2a4c50b0846187c30d852b1e32167c2d6854917ce27ec5e84549801a1524040861d038a1e044608583041e14dc0ef913712121c142d18f632242290a2a4c0810c31142e040850b1e3216b42a486199ab22c642228b288a9308c451d8a3513a2295c518450b810213fc2a3810f0a162c946068f6117a9142e2a3810f010208cc5908b19081614345108b1e88ab187c2ac82730b5104360f781d9160e020422a850b0a8e043459082331819151e04089df04662802086cb0703b207bc22a850b09fe02042058547164a144c01486dd0219151e27f840b010214341198f55161601642d9913514b113fe27f8bea8a170f3404085470a9235644fb80290a161baa2a4c4550a9244d42d945498a8e108c22a85491eaa2754040833f066a083c13a874113c51526205810f105a16cc89a811a8a8f1154040861f16422f9c60689fd0a32043c0148f8b0d1e1c3c35b828904aa40a496e8c108a6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ba1c8c3010db109462ca928a81e7199439b80f3034e08dc07d800b003203243e38789050e40ea11bc35d145903ce07d800b0032167433280f301b61e72079c25101f6004c00c8237072203cc656423784a203ec28285010026069c00c859301e634046778cad046e16a47d5877884a306ac0d3835d0b2a094239dc3790c491ce66788d0304b633ca38cc3010ecd199631c871901f6004c00c84e509b2199239bc7190356069c1ab824901dd1c6607d86e5801600642cec0c90b3a032a362c2c30ff51a0e85e8aa0858747c41614391816e1e0a196c3070e310b0e19683690a0e14042fb81a9035a0e4417d830305ea0bc409e832506fe0b0c3a687ab233a3bec87642c3835a069c161439186d20e443fb462b86d20e42196c3690c561e143688ef9065918ae18087be89f312ec7e0432da33a45cc3db42c58da21a0477c816285870b0c09b8de6851745bc27042618f22330c0d9c781036632ca0c8c231164d058e86890bb0c6905060d481ab0702199a07bc34706921dea077c0ef0626069c196832501de06b416182c509f2141c8e781370bb503be196837b01de1d64921874881df058c0c8832d06f2004c00c837b01de0ddc0a0877d0e760a0c07b41418a0e0cb41bb85010bf2058c0c88379002600641bd80ef06c20e140d4862b0e721cd42f682ff0522490439486c10c6e0b8c17085a102820a2c130462b8a0e0cb41bb85010bf2058c0c88379002600641bd80ef0c56035c34186c50506490c3ae46c58bda344a341c4f90a0e1e342ee85ed050639520c8c32d06f21e8c1bc92430ec1058e19683790322058c3b0419182c6064419683770d061d9a0b1c09b02c51a0e19683610d8a1d920c8c32d06c21a0c0c883790a0a14040d485a9150d1b1614892410eb918ae2e5832d064a18ac196837906ee1e343d787bf0f461a761a6839b84321b32196c69d065a186c3fd432d8d3a0cb431f839a8d3b002c0d58013035a006434e83570686024495080d08d3b1a7418b87748d3b3f0c3fd466781d209d20b1c1a9034e058a332c0f1179518960d581ad06aa4a2c94283428b3b16741ae928a8a3b0d5400581ab034e00643cd928a810f021c3a94371827a1c72182c09b24d9074e3218a12831b06a40d681a70c4a0c142e581d30cce0bbc0c68165059106ce1198cb6831b189428e8667035a06a417881b303a601d43bd818d02c241ca0c6c18d01f63bba0c6c74d035a1e3c3a5821906e20a0c088818d0cc9199e28e81d300ea0c142e586250366069c1bb837f06fa4a3c3d2874d0e961e3c3bd82870cce1a9a28ec3050c4a06cc07d800b034e00640648cb3054e32e20e9c1d30c4a49b2182c1b3060a0ddc1bf837d01f648c40d4800b0032032465a8cad0e6e32da182c7870c4a06cc07d84f90352002c0d58507035a069c00c82cf05e20bbc0648a1b196632d450c8cb920ca0c142338463195e32ec658851f01be1a2c34986f90dca40441d98cbd07ca411a182c1b301f6002c00c8787019228640d5850709f2286c16781d30c4a06b40d482f105de419465c8cb5034e32cc6608795195e0a940ab8ef103060bdc65e90110d321a747b186c515e61474182479588d232ec0b280370a3e30bc2018b35202d1e1e0d980fb001600640648cc48e971d3406b878e8e6f1cdc12c87928d7f3d742514625861e074e3ae81b3035606b40e98a1b143218943b4837706860d5c3ba46258366074c28ec287196d074e07d800b003203220d9c0b70d7e03ec3ae81b3060e0c2c3bd877f03a614743128eee8a3b1afc3ae81b306161dfc183877b068e03ec3bc873706ca0e1c36886810a3a18960b08a0d0f0d14763bf877906ca2dcc3a541d381f60dfc1be874b0ef21cdc06b912a83671afc07d81d30ef206cc1bf874b2462035c67a41b383521afc6b481a71aaa2b7c570875d09f206b416782f105de3cbc0d9868b1ec61be438290111b16411c1f2856f227236420d9c02f036606c47c58d93054214743128d9683a7069c35f8d55035235a43ae81ad059e09541be8a6b05e2074c34c8f6303661e546c941d3a022074c6c5853f1eea411c6c8841918891e560d481ab23e616ac13b46bf816e0bec07d81a9035a28e43a586bf05e20ddc1be877f0ef248c439b80f68d7f02dc17d85010a0e17dc2f281a9035a28e43a581571f9a1afc3bc47918f02357c1188d7e8f0308dc11a8d528ed70c941774741812a06ec105471b8aa2416238cc1db1edd1c5e2f6884e8ddf05fc42f46ed8f2e31c2374c27b216212ba007c00f000e032a36fc37b23cd1b2651e818e8d2f0a4c18482c68cb30f3c8bb46099b32363c3048d908c8b0d9c1428c1b0d4d161e1c08fa8889b113c1e7844c8447088c2c341eb83d609e2318c38101d206622ffc347220117a6140871a8bcf148c7a24391a33a0e443c2452d84363d3c13a8f2d0a5a092216ec0d92255090612082450685025e014810f07e60b72045c097011600822cfc02b07fe234a020c0a9008200322c2c40300fd160e54c92730885160610d8a651e71124624885750b9a167a2bbc04f0e2d152603683dc8a8f416c7d7914c8a773704683810518a914d60a4815315c5142e2bb80ad086114261f99148801b003478043bd801a0ef227fc00d1fd913be0068f5a89a300345fc4159801a0562266c00d240d094e0068252895f0034601449d801a) (ReplayFast.packedGroup 6 0x7bc0b341959eaa36d2098cd31032a009c0984195832a04c662a813f00063744299804b094a104c7b281311b3206c43be8413178906c66cc80031ba218446ed8ff502f904c6033820302d607240e5926902620ba415b9182832b000c6e88b010a8e35bc0ca804d1b6a1cec20781f7032f1c346e541958a8e059e6b78f55027f36d4026c4471b81000e69880031a0e36140268db510ba31540138103220e35bc0f78d6300963dac0388d41023e2cfc4898d990cae08143369069225901366e08695000734c4001806900c201b40358d4118aa36d46b782891ac63614013811f009a001c0b38dcb027e366410290fb225a15341508dd9025619bc7fd413f827e3702001cd311602000c6b187391ade36140ca820718aa009c6e0810f092e1e2a0cac1951b963dac6da81970c8e37020cbc54d21f506567b58db51b0a000c6b181b118aa2c0439c8d6f1a62009c02984a91606059c8ab83f71a8211d403e86550df248dc6ec805300fa195437c9011059e2b4c12a903d032e06542d5804b047e08140c1423f8df22b4c12a90d3225a0d6411f8e011756486211fc359023a038411f84d08363081c42e8db50f0e42446ec40039b8234c41448d6f1b0a00cc29284111b96106c8178c55021e43cc0ff8d99054a167c23183c9008a331c11881b10d1e1a4c33080028b3f34c462a8ddb168601540bc8fe71b69104669882891ade167c6c284110c323154100803f014518662548075021e102440c81ff030510466988d85006610422cfcd850066167c208c3e5083e104462a8db500aa1114346879c8b3f167c6e58d850c323154100885d1be236d4323c4451bb1186607d803300ea102408e807f1e32195c6ea8f630b1d167e07d8d85083640bc62a811d1e32441c6ea8db50a3208cc30c428983de361212dc6111bb5096620984b10a9107be0f78db50b3e31543488da510ba374412c8d070d6a376412d828901f6044c40d8cc685131a446d2859f18aa07bc6da82591a0e1ad46ec8dc110ba374401f841300ce06bc0e786470f06101c6e542598b3e31540f78db50d22369442e8dd11b82104c12c905b15d6041c34d8cc70d6e3c6414482331ba91a466e086911a0e167c62a81ef1b6a1bdc6ec913507ca10646e8853f1c151bde3488d070b3e31540f78db50a8a1bec0498cc70072044c7058dd108321bda37dc1ef1b6a167c62a806707ca0ff47af8dd08d23167c62a81ef1b6a019c6e08b13205637422cfc6911b4a147c6e0810f0b3d1a46014805303de36d43488dd10a2614fc37d8ffb20b63764683913507ca1e6a37dc0290d321be47b187952242163c1f28cc71e323752348c02900a607bc6da84110d221bec68382590aee195c32a8f630df2163c0ea8dd509d23c648748cc68df707bc6da91351b821bec6ec469183de36d420885250aa2014c3488d07226a37046ec810f08123fec6e5869f157a3eec32d8d3112263502348c6911b9610246e04691820607bc6da84110a4a15440148abd1f7634c46a089130cae125c7b187891bb1152e1ff8dc083df07bc2a58c5507e637022a5c1ef0a9636941f38dc08a971e5c0f78dc107de372c0b68ff5201e35046ed8d310066047c34841ef83de152c62a41ef83de37023cecdd50f3316ac6ec41ef80521e5c222810f1bb207bc32b8f630f111e5e6e885130f2e1e6462a80290f371b746e047998f2e152e2a58dc08f2f37441f88dc08f2b144c38185648f1f1be4875905b1a0d152e2a584471a0e1e346e88513163e0eec38190eb198d1e36222878b9bb216bc6ee47898b1e16ac6ea4787888a370237bd0450dee018c051820902ca1e1c6cc46f79b6a1bdc10481771b961ace25186b28def35046cc86f70d323d0442d4787a19234c23c1c067035e073c42e84131ba2028c2898dc9041a05ac02d8d408df7043c37d47818a72043c2058a2e8eff18446cc477d8c2a372a386c6151b310a36146870d198e0104698477b898a130c7c0878b21691de600383dc8a43148c29086268ecf0c342fd476588ca0f2a370c39f04061b820c3c18705d64a6a128c25117651d667ed84428ea712d40b98de90bed14b61be821b04ea079c30d835d0a5a0bac0c3912e8a5b0d7430d837d04364a6c70a852c8e9b1ffc66a46d5868e1b52120c0810481071604081c4876f00d41db474b87ee1e5a39dc08122511ce6040910e8e6f020458d46fd810242b2293c35b0df9142e04090d4886f10dc285410d8a4e043236bc58b16fd1ac636b86b0899b186c26646d585fa1b5222ec1cf1e950ad609982b486730ce422e431d860241e211cc31d04711b161b98f028b930c547d8451d86ee297a283c29b0b9109467b986d084930a640a48fcc83570d7412840f7818a410a009c0f700260d5494585950a3a06ac0d38355049203143f540138a0e03dc0d386c5251609341ae87cd05861e8c1428745018a004a362c0f70b2a165c3f545f98c3648f2283c0f70a0e17e407b81a9152a1cec47c83a48bf31f340d382368a0f141c07b401d868e0b12009c00b0026007400c87e48a0f069c11b86c481ef03dc3ae42c5858a2eca280c1a9035609dc13a85a1149103de39b850101de1dfc18783150efa03dc83545018a02141c1828735031a17e43f4877c8e6f03bc3bf82fb06021df40c683050e6919960178aaf1f15189625f8fc08b3b2a1c39c45058c4a)) (q (ReplayFast.packedGroup 6 0x2c0403781c51ac63de46cc80031b4a37041ff807503520f3402a828d1a0e01340b48424804b00940168dc100063694012910b1ac6147c01b8f791a8201441ff8c371b09025e841807a812704146c28b4f046637542248798809b370408280d5000636941ff8075012d00960018da5004a315402680931b8214ec1ff809782362062049c04d1b8201fe6f88dd9088a0652026c0250352000c6d28b0107ca01346da841500e6372c0e28d6300fe36140498cc70082060203fc0031b4a31546e0853b0b0a195c7a081d880fb37542d88ddc809b009462a8055160201340358df1038a36146ec8d630a86025c6e0402582ca0194914855318260df4580850b1ac600ec0d480031b4a0bcc14c8021004a0f9420c8dc11b6a111c68380a91b0a013e0498cc6804b05cc6e580031b4a06541e683e9094623ca001c02518aa01f46e88003205e35ba001cd85009e000c03e8dd1201e372c0128c5500fe059435084a31a8207bc6b1910b08ba366203fc07d1ba2009462a8207032d01f603e8d63004a31540958dc1083a372c1f2804f1b6a14f4001807f0e063e446f084471a82341c1448d6f035201046c283bb198d01fe03e8d631b82013c13f8db480fb04ac0128c55000601f46ed80a1224d01f6095802518aa1074066404f804a315442e841302563742012c07f1ba201f46a080251b6a01c47b54025800601fc6e8804f1ac6442c6cc8b01009201f46a087371ade014c0d2900f1b96069c09483a307ee04246838041001a331c0528025227619248cd86570caa197c37c901105a60b440908dc1021602e41a88219064504260278d6300fe37445808003009201f46a087371ade403c6e583f71b0a1c5408191430d3d01f6001807f1ba2403c0278d63221601d409e8180809f01fc6e8807d1b6a441c027407d800601fc6e8900f1b960fdc02a80290212350403e86570caa3d8c7c88de10a8637643c48d8482130a246b781a9000601fc6e8900f1b9600a403a8049024601bc0108b33014a195c32f8dc10d2a06a40208d85198e30cc886407f826235bc6e08109026235bc03f8db514ae3612098c12b03620ee40b386550df2278412a813100ea000c02482891ac60ae45408d852356416c09d925920da341a0d8c003139e376c3078dcb08ca447c0cbc2891ac5059e09583e51b0a45246e041098212358a098c12b07ca000c0b3807f0261059e2b180751b3235bc10981d71ac6449c12d4131821236d43c38dd90ac601d410a8df1009b013468341099b0a01fc6da80030a6604c46cc8167198e0094084870b1baa18446ed8197139d059e6da877d0a7a04ac1f280030eca37046ea875f0a1104c60fb8ac280ff36140958dc10262376429c840f1b960f94001810f00fe1854307865b1b32376c6ee8709057a11a42ef85650c4214346ea41318256103c6e5813f02ce36646c2812b1b820f940018b010a5e273c0988dd5093610e421985c1198e2b046a08051227e358c0cbc59713a504c6087850d032e07dc6b180290261065e8938a1d1ac6095401481b082cf125c095c003212e376c308812b1b3104c62c782330d1e3d8c38787050afe13ac2b2412b8006425c6ed8175019b183c6e5404f851235ba016c17118a9000e0018d84804f3d546b74003826236d40018dd11b820fc40018dd1004e059c7fa8ddb0a1e04c46da853d0aca03346b18533004e059c20e804f1a0e01840258d310e0a19b40cb81cb014605b415081131a82331c08f802d0255065e0018dd1004e059c7fa8ddb019a358c101877e82cf000c6e880271b9603346b18167073e04fa0b3c1971ba104fe3078dda8263009c0668d630a66013c68380031ba2104c2528131212a372c22886e10e1904c629982590949009e0018dd11a6231540138131027e36d40b3840b1b81059e62a8d6f00a637446e086dd021e143403d8dd50caa1be460a89e11bb209542ab823e827f31540988d6f00063744698802707f2370422286dd1bb2143415b8dd48263000c6e88d31004e059c6ea81311b6a1c2c0878dc08263000c6e884911bb214e40b38dd50a1a013c683855f027e15946e087090cb604c2248c1671baa000c6e880cd1ac6013c6838d311be207dc6cc84911b6a44d424bc40f0ef912461fc853d0ebe2bfa0b3c1670823376415bc5ad1bb9059e0018dd1019a358c580853902ce196c3848dc1081611142b28db50a1e1cec6ed81f71b3218549678dca82cf000c6e88dc10263102c8a440cd809e341c0018dd11a6200cc0f785131ade033462a81671baa14ac09887051ec6448437586b9198e089c6ed8439079612446e087811bb104c662a8dd1056e04c46da42b783de35bc6e8855f027e0adc2af8273047f15d42d4416798aa07bc6b78dd1006606bc2c786931ec6196c38281311b6a157c09f91370e4e14e46a08dd91be2282c8a0413f87ca0b32098c3f90cc503360f78d6f1ba203347b18705026236d413f8dc0826301ac86740cda2421bac2c78cc7044e375421c80cc809f059c0278c55082604fa027c16707ca04c46b181ef1ade000c6e88d310066013c0818577227e08fc32b865b198e37547b187090a5610e41e586eb0d72089c6ed8491056f376429c9136847f000c6e881311ac634c4019858f0d26196c0f78d6f0aee244c7b0840d1a8236d455c8dca82cf04c40b38d628363163c11987d482cf) (ReplayFast.packedGroup 6 0x362a0c6c06d1ee10626670874c830f053c909817901c2039404b41678dde25b20acc2210165002e005852c8283002c0c3404180160102045c00b011504fe00585348263002c0c4412b80160892091c00b15c50036005800c8243002c1de410b801613fa084c00b0b890416005815881e7002c26640ef8016094a066c00b095d02e60058454814f002c211409780160f4a049c00b067d0236005823c80ff002c19d407980160cd203ac00b05d50186005870080b7002c160405980160aa2010c00b0041006602d901480272e5c26590b4801701640d481a7001603bc1aa82272516004c56e8d870a0a0e4c2d8820c8017006403082c30c72002a030c01900b201e43e640198f8e01d402c81a9034e01fc106830500321d140308f868033069c07981ab0dca1cd40d9800b003216c4661407f869601fc17d906280ff0c3c3dd401981e6069c05a87910b26480439f400b8356002c0d380191b0e35940098231046633246eb859301a101f62f7800080f306ac07780f30e7a0c1418787b1062a1e94148809b05f6046c8f880d50f861a1403d874e80eb01e403e836901de01d203ec0ef031a0da439e837506e61d3c0a0879280f301640d6836900f20dbc3d8837506e61d3c91d879280f30d841aa8f3280eb0dbc3d8405980b21ccc079877480b301e43b4807502821d841b2877503561d7402c82630da23be43b8876d20fe46743b7407b89b23f5a03cc0ef00ea0dec282822700262b7203ac77500ea1da40d580ee80eb1d240d4834b00ea004c1408761058a14041be871880eb1d241a5836703520e3436886811df2058c55f876080c30a1c00940598eba1da493082810e6605043b0405791f61b42028cef90d0201440c740558bda0002029c5eb000101468d78a72809b114425684a080630e042fc402b837a2d4a013ca99008e11ca012c5b70aea16e200dc4b31fbd000e0e084ee800300946e880031b4a00041fe8dc08003361400d8d6f000231540018da5005600c4384865b0aee341c0358027004a3704213842b021e157c02640318062372c00d8d6f004a37440018da520ae37642ac800118aa00ac28885650a7a36d40398dc10c02043c373865d009b01ec0288f4d091e3502018c0250006000401384a90855006e0008c550006369401580251ba214443cd40019b8200046ea8d85003635bc0f78d63007a00946e8853f0006369458b8b13198e341c08982471fa100060128dd1003635bc29f8d8500063694288856500b21c146838f4100c21b2c6638113015237047c48001204a133a00dcd85004e00946e880031b4a2c0403280310a6e14f46da84171b96014c0268dd50e4a358c0fc801b0a6204fa026c0251ba200c429c8410806300c40018da5004a37442888e06806300946e880031b4a00c401a8037198e34c46b181f9224e376c3bf839f1bb6009c0128dd116022c0c12181f31bb21e1c6da84170199009e0138c55000636940128dd1005620bc6c287050cae000c6d2802718aa00ac0128dd10a22415c2bb8dd91a0e44d402a8db4804f000c6d280251ba214440138db5009a1c1402acb1f1b8101360018da5009a05cc6988035004a20bc6e8404d804a37440268d6f1b9601540fe870c80ab372c0128dd1004e1acc0b5870c80a700946e880031b4a00e401e8cc70322358a013c04d004d013e14c91ec809b36140268db51b8200946e8853f000636942888b1f0e062c5c3c78cc6809b3614027804d1a0d013e0018da5004a37445898dc0809b36140128dd10a7e000c6d28511226a37646e480011c0d00960128c551b823e943c68db4804b00946b7805300063694015804f1fc60132027c0030a963692026c0251ade014c0018da5005641340128d6f00a6000c6d2802b009e13a428b804d03a9013e00183b31b4901366ea80251ade16ac79f8d84804b000c6d28025040231542a580031b4a00941008c55005636140fd8d63009a195c7b1858f00f901360268d3100063694012820118aa00ac6c281fb1ac606a42bb87271a0e3504020804e809b000c6d28025040231540ff8d9903f6358c6e0805507fe1b3a016c0730df9009601680251b82015402680571be2376403f84451b6a10540c140579b8200b402a804d18aa00940018da507fe341c08d8819030610542238db480ab370462a810f1b0901360168c551ef2350402880031b4a0ffc0128d31006a01e432b8f4100060ec46d2402d9602142c6b1802d009a36146838cc71b8204040018da5014e147c1188664809b01946f88dd91b82111402b402d80063694580850b1ac6147c03292290aa6304c1be82cf004a34c401c802d1be209ac089849d1fe2429c6da83e5084205246e58d4100ba0152016cd0700ca3704026802d00af40ac6da402d9a82015c0018da51602142c6b1851f0aa6304c16780251a620f341f380551b9605dc01640558d4219c2016cb010a16358c0128d310aa605f401684211fd6376a026c0031b4a2c042858d630aa6304c0128d311ef236648a78db507ce4322016c0031b4a0f9c0464025804a11d40168c5502e6424c6e581650d4100b66e080031b4a2c0403a802b07fe00b46a08051009a358c0e2912700d6376c29d851b012d01360128dc1005a35040288475009a341c6f88dd9088a419c6da404d800636941ff8092805b009423a855300de00b47a68db4805b))) (q (q (ReplayFast.packedGroup 6 0xa9c69942eb83ce0bac1da83428a0f07a428342eb853607a41754511812e060a287c337024e0ba2286c45713fd142e12785b3043e4b4a284c0f516bd141e2fa82f48a0b01b47a48f5f042514067f290970c5d00ee01f803b08d913fe0318067232d0c1e183862f0af6016a275c5f300b1138e22b84e289d33d548b182f4809f057402744e38be6141a269c5af04251346174812a820734146c1810318a500f610d900d014600f470244cf8b6e00942d44439a44a10e2266c56d246512ce206840118e512be07a83d8894b0d645b7449d850a28da11fc15109b608fc7ee4031843600c224dc56d0b65125e01f8fe48923124424b83eb1429125e6d68405189112466ce8da307f2311a245c6071dc111ce22b843888cb289c01f818e87b30f6405f802088bb0c545ab44559c3e0b54734444786ce452a218c0b1086110e62cd858b00b10f661ec8020884717d42f9871e8567020415943d985d2423a0f2c3d903ca15820aac1571551052e0aa814a88431654796419f853217e20adc4db0702067c0ce815b0199106652f85950c760ea4198824b22d60e7415d8ba68297052c010439f80aa18ec0f9c05503e60e7c20c91a10b2618e431381ef09ce139426291b5087630f47fa8e2716bd106602a807b03e50e7e0f981ef00aa46841cf80cf0c72332220ac1e71e6107ce4d4805503de05fc4bc89c3082a07cc459441582fe25e41a3841512ba104449c82870606487418e8ce30da226542d08ef9138e053c11191c10bca106402d81e905ea0c3c48144198d460c9c91d8902882b05fc4bc8347038506c660b8b97002630f40d844119e4e08dc298835d0b263cb4021821b030a031c1c090e10bf2299c2e180a707ab1b5c02c43078b32162402c405580aa241418b8fc31399015618381ef13560a1c142893b12be24144e6805523020df40ed8b0511690f4e8208aa0878b0c5c7e143c38bda25fa1dec001077717b44714307939a0c1c7e1830d00a907ce33e868103e50c1e4e681ef13560c1c8c080548767003c7134135826a05f21d8c56d0552488a19ac33520510e8e2f6891a874317b43ee439f816e24ba183c8b506d20c1c245439389b2178a19fc61d1c290cee0dc8ef2866b1c3c19a4005800a1a2a03ec07d2095001603e8004866b01f433541c386ca0a147b440c7870206142cb83590436070c86d8bbf074a031c0538def0dd10c8e2d08ce280ab01544cb43079f7a1b42182c3810b0e06740a380cc85d702e40ca41ef83de203443788710dbe215426c863905d620fc1c091810e0e05bc605884c85d721c443791a1106607bc40686df10aa0b4e1b4834906d60a0433f42d186ce0a0477f8f7e8587172c23741ef83de2afc41f42c18bda1b5215bc293060e3f1a136c21b06fa09b45828bbf074a07a405c41ef86ea0adc42a81ef108e207c0f986811df2058c31981db0bda213215bd11910e101562fd805483df21bc438835b0c723e5c43241d98a5e0f0a03ec07d056e1f241a5836903b20bec0f786c90f0a338c09e86d10b421a0477c90d12382467406a85e50bda1fd43f887fd0fce1ef425884a31efe1e7c15ccf31011a3d520f7c1d905f601f415b81ef0f91076603e81d90ee507be0f786d10f0907be03e8757056e1f241b48ef9238246742f285ed0fea1fc43de81572351076603e82b90f7a07643cf82c10e86026c0f78abf0ead07be03e82b70f92053c1bf9211030207bc3fa42c180fa0adc3e4834b06d20a140bf8645071a1eb43ab86d1141a053c77c87f52382136c2f28ff90fe1076603e82b90f7a0adc3e4834b06fa076c160874302fe1eb40ec83030eae338c91d85a118490b0603e81d915361d5a0ecc1db00fa0adc3e4834b1f8e0b1414981d8857301f415b86830f910ade03e87fd25421f9a0a1c34b02861b22154c0951f8a0224010428d868e440a144c09d0239076618187ac83ab0394070802083670e040668198835303941ea407d80fa07640d487cf03aa0e8c03e81b304fe1f020d4ca5b03b20e8c14684ab051206a43aa428994b64a84144428d83661f4c95087de851307640d983a30fbe1d6c13fc4ab035107660ec87ef03b201f43e284bb0359076625a81d884b7135c7eb42598c6a112486841d9835a01f426b823d0f9d075e31e84e280fb09640ec91f100fa0da40eb81b307420e8c3fc85930c72189c6db8da7200a3d7c2dc4259a3e201f41b481d709ce18e43fc41d980fa0da40eb87e309ae12d411e87ec80fb06cc03e84a9096a07643ed407d8366138426b87db141a01f43d387b30fae149c3ef42538c72034a026c4d70099091e0228f0a84870f6c1ee84f1000e0f1a0ebc4ab03ad08fe24f855b059908f631c84e280fb0b3c03e42278bf60002112c779078907ce368921c83df12a40ec41b3897e06cc312919f0eb507661b481d680fb17ec03e41d7874617ac379919c83ab01ec3a841b3836612fc8cf41d38d021a24368872f176618348e041c5813a05ea0d9c1b306ea135c3fc84bf237a1cbc3448b730e8e02740e280d5023507161ba84e7237a1cbc34487310ca6064c09e81810c7e0bec3c287ce8367178c3f941b1885e025a0d6c63f09cd06ae25f84e6835317ac23f86f10e5646f20d3c1bd0ada08520d2c17f10e5065e1b482190692074a0cac21b064e0a641258f2d008600820c8c4d30315063e6c48d9107d6) (ReplayFast.packedGroup 6 0x472085c05102c6164c87392a1134a0d4402881630572088c085906b1135042e184815702160b4c449422380a2058c2c990e704460f4c4c8422380a2058c2c990e70612055c0858abf12b1042e1ad86a30b9e17542c980a70a0e088c08542b986a201440b1859321ce22bc15c8f3514e61cc4329910313210ae61b4805102c6164c87389c7233a1cc432988ff06ca0adc4ac4163926201440b1863b2399058e0b189a0855b0c5474042718526484c0a781a906120384096826482c7058c1698955153619820b1c163134109960bc809b218d058e455816303bf0f4c4c5416380a2149c4df405180a2058c31d916b1191058e028893102c624dc13888c882c70144498891512460c0c1a3888f0b3e4874342867d19c6247436881570bca168434090d101aa24dc25884a3157e0ae4487405180a2058c31d916b11b9058e132805112e6058c44b827111b9058e028896702c645c4915416380a209944b38973157e24fc2c9835108ce19b42a182c5027a079c14c868e80a3014431d92a122d623f2028c05122e2058c0ef898105220d341b785ed0d3a2524318813d0cb60b8a0efc16300a245c413281df04e202341568631027a2394338871d12050ab647285c311ad02362588451011a08fa138c59301363f6490080e101ca030c04b868f01de33640bd8179064e0cbc0b786a308c640020efc98b0522170c4aa89f50c620dc44e1416380a245c41328163114226041b6829103be17b434e89490c66458439589a90d8612c417188ed027a026c9008b0902f602f404b41df9342058e1328051078218048b88163110209c447241638b262fa41a681df02c6226c14885ed0d9a18cc11687291baa1af415685fb165604a425884510585058e3c281630da1077e5f483890da23be40b190771135058e77c86810cfa058c2a185e51e6a077c0ee813d0962023435f46018caa01442dac59f12890f062cf898a80a30994028814f030e06a414c868f11f9015e31385b50ba61734053405180a2015c4a483c111d9163694a80d1012e3e0a20ac0e30b190f0604d830f03b6488c105856d039a010c08e405180ae09941a683030c02164c028888106060d343c2867d0a86338c36885e5027a1684340829921a20f0406a841511ad01462c98369061e119c44987850a861b4409e8051053207841e046018606015c4aa868b11f9119e04d830f03b63f14911820b078215b400381cc80af099412a8057060623b423383031341015e132825500ae268447684678b260c3c7ec9201015204fc233862f151a106e193876a85330a6409791a484cb099431d916b11fd099620d91710c8e259c4b18265127e17b4300867da0821e12132c96712c60d8c1a4917104320a0429e82650da1191e4d2841b0b3e264220dc9770836191c54d89588c8f106c4d28303115e1e144ac86d10a8e23fa20dc67d2426053c78681610d22164c8da900102262a0420d86471349106e187866f042a106c2604691934a0a042ff89c28cfb19f416888ae8b870d342e1853c8d1f164c1e042ad869a1af415686428d1b0a0446b454786ea151a345c1db0d15151e3408ef921a243b406a813d24163d1c2a3468b86960b1445543c182460f02342c915141a24e2341c9490cfb2afc450467191ba0a44472466f81363c42233c09b061e0604233817884cb168c77c86ab04ca1b1a1e0c443087e0f0421780208cdb0c0c46e454786fa151a252c309067606e4252866b84fa087409646659422087c2e783e2847f08fc0cd41338d7a190c10b81328cc717ac8bc8e2c8a730d7429f837f02c2053c18781870a724854809466193ea197e2fd8f3500011976481865911e9180644b80e91fb22372138c34722be180413882c48cb71b0436186430e56085c31b85a1152d195e04b817a8cab0c0c02bc0570a791926070809b025a05e20c3c09b061e061a323c281068e0c0c3234575843615d2323c6d9120518b61278115066e087454682ee8aeb18c454d838101d2051c0a6857500ea459230cc2fd055d15ee0ed8fc50a360c3c2bd4615810600822bdc0e701c61d04010413386ba15ea096c12d026600820a1c301028511fe1e7847e8c2308641408f0485b70b6c8a3460f8bda0bfc22b8291230d09b61ac826c8c030d9c2f6830122fe470406a872b0e6209e43618653039e2b1417045f9889a07ca2f4c0930c59171636883010a79170e12f86d0832f0a0417e8291032d167e85e921c8b372e348ce4457869e1b321e9c5ed07a5057e24f84a308ae3cdc0af459986ba18bc8738ba68b173a447658403191d067e10d837d033d162643d88750dd9161e2ab8f5504f116162158551084915fe11080208af7092c891862e8aef0cdc19482c6847308e4920457581d2339c31845658b6e16cc2ca86408ac717ec029455b80ea108204fc09f023915362d3900a8a97038c07380208a8f076c8458a4e85d70204175453985e60bd419b82990536078c0f080b90a711406024850082870db40a1449b806a40e215fc59109350ace15f82b288430d74210451b8436293a016caa300590cb61be832c876f146c1db454586921ac22a1c3670d9101f62a2807c82630d64098453f86ba1654317436586ca0a04131453d869217a229dc075023114e603a824e8a6f0d3c4b442eb84360baa29acaab1dcd14be2f992268a5b3d9453b824a854f)) (q (ReplayFast.packedGroup 6 0x13e48b6807b07350e4627b861322da46041a4807b12822594140839089ef283427b462d80da37e227bc5eb0c5a13dc8cf84bb112913de8bf800101aa18e400f8fd922fa13dc46d462d9132237c8c58fd88c331a8455380008c27184c30c897d139a0da42ff919d0e561b0c31489cb127a15d44b0860f120e061c4cc46298bd60c0c33e88b68897419c22546198c26186448b82c312e918663098619141a24ea30cc2c30c3228341818347116a0f4c3c2899719c61b442d18f5712bd18667e084bb1381185e2f5867c8c27002c8d086391fae467c0d584bb0c2618562c991cb2002091c8da46139222283449a45358c2614d45558e790c1a3bb2309c5cb0dea2aac77486131cf5162e85584a2821721242cf884e80f301e408586150b160ffc74e461588164a32160c287122a0b0448e45d597ca175216ec2dd1101180633688ec8bfb267442f82dd1149175642b8835050221022e7c8490606215a2e6c99d060625b22e1cb6b00b116d68bf88068b4f00745f689628b3316d449f430589b20c12266c5c70b4e17da1c1ce4903b60c3c26680a685d7076c8aa425f85fe097a14fc2870bfd08e63528238826b0a7c1c140e5826a03920f4c21b06fa0cfc053821b06fa0cfc79c81e905d602e412545898aa60bd22bfcd251a4211dc68d457386f644f22adc327252d15660be81810106025a2abc13d084b12f432b4131861204c20efc5950b31071e2cb80f7038e0314212843f03be046408e842f232110962cb80f7038e031486d41c1a4c63bca013c1c1004d072e1a38618821712a408541c78396071a0a6c357029909c654d82708063061401842fd813a12f41dc82fd084a1c6c2154189831235621cdc34d12b60e6c4c945398a72335c11a8cce8a7337fc4f28e4c808301040c140df8a52177201ac1571e21001601a81a3000a037a298ca0d03e5145619290f08a2312c4795450f9f8a02ca09dc18102f212f409d429982920a621ebc6811df2096217ec09d077242e421283d7012d08fe1078318838b0a4417e871c836328344154151897a06c2097cd4d1da211e475a40e5836604bc0be40e183360394070809702a212c40e28451047d142e18791fa85770c3441d40e981d20aea244c16103e5119e0ce8467091102ce05983c101ce048c8e280208937026c90f4419862a0a4c0ed8fc51fc2493c01080e316c5053631d8dfa828f49f42b840e98c6205340a38a9b01d20e04047809b08310aee074811a804f0aec01343b7823e0edc371849a8a0f158c0f945058bfa42aa22ac05300a902ce11080e3085e02f405943bb88aa0eea27ec45500a912ce28a807c894f21ec2c488750e961d8a252c3f31d7112260cc819d1fa246d2233d1b5008a400222ac4750ac510662bf903e87c7352c23e8eac83d7169c0f543c38ade10a21e0c11b0232020c09143a1811e1852020c0410301088e1b587290e5a1cbc357868904450dc61ad8f9686cb0c340a78ddf228a061c19381a0866f13f484c433586ae4782199c76700a50c1e5eb8bc285b717ac1e142d382460472162c4551a950b0e062920103950af60628597250e03da157c5fb07420002138c37f0526484c184814f0f9606a432441df818a0d642cb81de849f404c029421d88fa36da0f2c5730669072e06285970eb203da0dec4b10a21067e09f82990245052e2588df4822f05248ed4079821601e208ac3272165042e08584b30b15042e1fd8407081231da077cc8f24d60fd4640407998ea3232028c1a105dd002e028835d0b2a002c0628f2701ee460c7968331043e43640778d5b1bd601e415d91110ace37f428585a10ab2155c7b781df013a045c21480d5096e239444091d9120503be028800b01ee165486c804b018a3c9c2989201039503061988337061e0bba005c05106ba1064028800b033e23b4028800b033e16541ae8115029630a40de81df01760304077810b0a7e17ec79a91c10e5619342e58617095207940c082bd02f50796254809d212a19720efc24d049e0704198821d01de06740cc84c301ca04b428741bd80a222040cfc5950676026c18a86650c51052e0ef811580a2002c2ca84a511f9002e0288595022a08dc0d7800b22e215d40cf8967130222842f6834f06de0a440a58a72833f262c4b980510a7e172c1a385ed055e1aec8e0400b8016039c2ad8141033d045608a88fc82c70dac1a78291029704cc394411580a2058c06080bb022a026c2ca835d0cbe052c0de88ab2422066c26d832f03aa33648f6845903ca12842538175096e14120f2d15d0c5d06f60288163018202ec08a859506ba0b0c344872f137e09a429f82c50c6a179479a85a102963fe425885b3098a128c2a8805b043e0c1a0b1c0510b2a0d741278331022a197c0b192111155058e028859506ba093c10e821f049a06ec0de811505861a2439789bf04d201642b482c50c6a179479a85a10296079422880970a1d0456028811504e214e445582c30d121cbc4df848902c509c60a9827082c70c3c17a829902c50b16539872f0d120b0e7bf8954822b0c3c0288539013616541ae824f0662087408a83330c590ae602c83e324ad09c60a4807484d3173429f416383c201d2085c19b21ae0752028c05102c6164c873810b126d088e1ba82190b46037432182db04d1042e0b1810b00a20d6c138865f21ae066c0ea808f0186) (q (ReplayFast.packedGroup 6 0x86c45b898314e62734395872f0d861a2417089cb039e12c40c982750a5a038c07380970e4504ce1a782ff052217b41b785a30c6e1ca439586430d860b8448381cf04ae0c5c04d916b09a638a200ac0150016490c41040158016213c42b8363019a005438b834b07a6203c8e0872b0e621b0c3298389026620d42ea838113ea20842fd819710920c540e290e710d5071600585b10c42164c73f80cf0aae336a0cbc29108ae0b8410b822d039e48346ea41338016215c4278717069603341b191c10e5216540cb8849052204ca0cbc00b1ab621aa00ac0150016215c1a580cd109e20d443580d310921c5c0cb83d3101e0e0422b921103e617ec36c81c5045208ac09e8e0d19d22f5c0cc45cf90ae1c5c12445c981b625220adc65f02b6108a2dacbf111d9161e0678cb70973155c49844a5870a061a223c6810da2111a211c36b063a25121efc58707bd03be07784a5084612e464143a38bd60e8a2d5c4f525a90bc61d582f08b230cdc8094585897e0a2404e80f302350bc600589070616076c17885e506f246fc8188329027a293c33380d5185a22da2bdc5eb12f50bc618682f08af30cdc7f542f1873a18fc7da835706fa0c9c17881db120d15661be91a2864705fc4be80fb135a0c8c45b80cd120e076c00e432381f605fc4d6897d068e03341918559050e24f472489068ab305fc4be80fb135a033418d89cb0da23be40a785ff238207cc2f291a88aaf02dc433437386d20dcc4a4453d8bda261a27dc93f050a259a27bc9a1050a25520cbc8571082213c41a8197109113b63d08820897312941f88c9a894b03bc211840707de3212211c40b0812129217cc07105f2108c8be40ef81de49ac20683f71d5d105e20b9094893b46c48c74481a0fe006c1e4444d88ee11e46a843b58bf60ec61dd8000874b0c244ee4383830e269a15cc4e5236a13148d942678cf61382131c137029509261b4904883af135c25a81d68473011485741e3808a047209dc93d001620d2079c1130081022e010808b02a604ea048c091076a0cf419580230afa092c27640cd819a03cc8b8830102fe213a079c0cd05f603cc2e7866d06960c0c11c891503c61b4424e893f03b60df410f8b05112d078e18183690cda173c3408ef9233a07cc0b088971e521a9c0f1423986d20d2c14380b704c61b443698ef90cd225dc8ce818b03e604a40a541e3860624fa079c0cd02fe208417d80f3101e0adc55f884081e70a4c54f921302c228e466e80d503c62104308901315f620d2066c857019a05fc30040cd819a12e48b840cd85f603cc066821f86fa076c0a7923b22a6030414d80eb23a20ec405340cd90ae033449180b7170626741be81db02fe259c1a788a106ea151c33c818b134a04a40a589a90bd612ac0008481027a29ac060829b20e24742066c1db04920df41c1851b0e82489c06a80cd0bca45fc45040f390ae05fc4b3894904721a0c17d826701b6168c4d089ad1e4e0dac396864f01e6174c4d240f39e4e165c1d2821f0bc213ec07982b913520284226899c843f3c9c2cb837f030a016436b821f0af241940798b97087626a42fb83db133a118c2f5865884cf26b413489a4847325241b9885712462f9405b821904721ab413344b982fe215a23fc5250a5616e2225cbe922e20e2a20fcdf31fd50f962588558867f0c9c5294205a4fe49720f8c083013607c20f4c3db150a4a420ddc41f007e0f22082cdc508f236b2042c475030d00ae015929b0436392428d81db06fa07a4053833f020a16b412285ab037644d46e98dc31b6e0fc404241bb87ca02166b28dd31992361c0428d70820b0c3c28d8e490056086c79081e9014e0df414d929b067e0d54126810501d6038c0dd81db158e3f34109816d0e4106ee06a81db06fa08142d7856f040e489c29791350bca06ec9528c350b6906ee5e1886d09762b42082c02b049a06ec72481e9014e0a6c28d81db089608141038fcd023a0412225c02b049a06ec72481e9014e0a6c28d81db061e3f34109809b020b041479141e98b2248d2015c02b064e146c2bd923b076500ae28d80a91c92086c1be81e9049600ac02180a7019648942a541e98afa164401181e884ff26b425c827f096a26aa13fc9ad04fe228c8b6894b097212a4225899f0bd638b439586f108fd12e627b88a3097226ac13fc44b133e0f3c13f44f79f8226b225ccfdf1359112e4d6801b1356269c4d684750972178c27384c5013a268c5cb83b90b6216145d14193813a007c06a80e701c6155c0c943d78c3a187c02c439b83720d64790866b1ac10ad603383e0852f0d6418a91f9056a17242b4829701710e467e48b5e869303d45e5425f830e002c4d640b386fa045c0594187830e097c00589cc84bf061c1c8861300f645b48c0897b09f20c0c1a489570a7a1b4412f89968723061c309839107360f5c8cf84bb11590f5e18183490f0a1b4434084f70a860f4c33e8ce321da43444c785e50b4204f406a8f3107ae112a2a1c4bb233d13de77c919f09760dac4ab439b8c26061c1c88303069222d41e989c9132e150c25d813d0cde24121c8c97b233e12fc25d8fd70c7218544b841878722002c3098641073613dc0c38a9b0cbd061e1cd800b0c52061c4e546299e6a17ec72b828112c1061e0c3868d0bfd13de005897c8737002c314897c872313dc30983912302) (ReplayFast.packedGroup 6 0x11fc1e441cb86822f840d341c5802a23b40e1c30f043d069e213849100bd066e253805e818f031c0b3cddf06ae241a063c0fb11ca0bfc0cb88dc80af164c02b405f80be031c4cf80c700be26740b384bb1335059e02f80c7233e2672063c19b02ce075c0639169136d066e06391990335059e063916b11e9031e31f89b10c7e4a844de405f838a017c78f81cb06d20e14430892b050e0e3436886811df246740f98bd3063a229c0b081a680bf059c10181c512de031c453834b0c8a254c1e9805e818f07144d98167038a25bc10180c70696070c4a9416782ce07140e781c504060d1c32289530b3e069c79488f68407072c0e2886083bb17ac0f941cb838a059c0e581cfa3e2066c8c088a68397059c8f889bb0bd645fc06a8fd911ed07160b38fd70c72467c25d8615135d059e4de81c510be072c143816702fe0e142e68a0d137226d44d8808d0bf9072e0e2885f02ce24a44de8369243a1b444d886811df22dcc1b588a5082225420e2c00b137901361ba86811df243b431991bd027a179402681f280bf069c02f81308373444494c41a7930e47c40cd41a582362d7c085419b930a089a0cbc17f0215064e1be82ea831f002c3204163a5460052085c01502c6042c4398357072e20820b1c163101e033442b87850da21a0477c810b04b2370a085c163101e063c42b80cd06ce0d2c0cb810b1092063c0b1880f10ae0f4c42782b71041042e0c788570542042c0c780cd02c6203c42b83670696064c0cbca411081064e0c780cd02c6203c42b836706960e2c36885471041063e31d887282c7063c0b188570696033412485eb0911063e0b18857069603342e7416382c621cc1ab839882c70c5c410415ba326061a06ec63f035502162eb82ca80b70d3c1a58966802b016c47e805b010a4a8400a80dd02fe3b740ad8f270632197c0b1915d249a00020b1cf2702fe03ec258845102c608dc07a8baf19e9058e7ed912708d9056e00a808500b64a840bf8edd063216d46b9413397a6220206ec8ff01ba4a840bf8edd0b26023418c83691e6a17ec6ea815b0b6a058c22083871bda1b44099822f0ce21b1a0add2a11dba10443d08f8e81bb4a84476405b810a005406e801d02fe016c1c0815b24223cd20add2a100b610440b1813301f603340ad8369050e47d20add2a100b610440b1815b039e0e0407d898112ce0dbc31986cd0e5a085c4d2864f04ea09dc070808d01aa16842fc899c82c7492c1a7896682b703ec066815b1302259c148836f2329056e07d80cd06d20b048fa413381f6033449190bf1239016e95080fb019a164c02d837302fe04cc4c0894902c6259a099c17f01f6033409984fb050a0d1c85f894482670d2c1b980fb019a0e243688ef90845016e9508be501f6033432f808d03362694004831b0da23be40ad401d802a03ec04280dd254205fc2c9813300b60354928818f003a28940c9401d8b9603ec9288fa3019a05fc311901b032608dc26881af03ba06940cb801d113506962d38896832f072c78e828c83273f448ff8261123a064c48a418f82fe4a84351853f068a406c22586d10d022dec44d888f050e0c7202dd2a101f603340bf805b0d4614fc192832904ea406c0e782c116be07f46b9405ba54203ec0668593032e06942a690350002197c5af85b301420f7c54185a50a7a016c0c741a58b5e2d7c1008278832f164c7cb8325065209d42dc82df16bd063e0c784651e15064e2cf89228267005407d808501ba4a840bf80f5175e33cc80d82850b31038e0668d9a81bb005404280dd01f6490c09980e30842161c4d08287126104ce00a808501ba490c09980e381c61a0a099c01501f6033c042859506ba003c06e8e2702662d4c1018b5e8267490c07d8133001e389c0668f4319e904ce07d813308420d22099d24301f6033407bc0fb019e12e465c40dd810a005419a80dd134203ec066898b068e42fa071c98b09ee0c7206ec17f12e5021600a80fb010a03740d2897c81bb03744d640e1814245ea06ec59f133102164cc8085116e0db44838317002a17b4319872f0d120374353896081bb0de41a9915f12f902164838317133229fc1bd8a5122d6273477a893d0bde25f422b8ad70bf60dbc17f82190e5638ac4b086c3032d005600a80e30c8200540718873010a241c06e89ad13320c541808193139a17bc87740dd935a038445b834b12c226641b189070136037406a80f7127a08641408bf50b8903de18a8927142201ac7a940dd93322584483831501363dfc06e86890a8a24f4493829708ba06e40d38f49137a03dc18083c71a2e30e41f68d1481c325844cc89cb026e03844e685f10b462eec39586f1120e026c18a923f1e1e05e44de84a9027a120a042c01501c621cc4cc8085139a04cc07089ca826704cc4d6419393ea04ce1e988b6810b005407189ad010a21ca073c32504f5038e00a88731332039c49e813312fa038c4e682ff05221c741b78983233a04f445b872b0e5a42a431886c30d5e03544b085a30c1e3f52071c015133221cc0718317120d038e53f88b706da04cc4be82ff0522039c49e834d0bda18cc366872b042e0864361896105c20b8c1bc81cf027a09d407183e5139504ce073893d23ba3bdc4b088b706a2088a073c35501ce3bd419891831389039e4be82ff05220b0c2f6836f06aa04cc4b0857506f2))))) (q (q (q (ReplayFast.packedGroup 6 0x319402f8e30871b0e3463282b71c710e3614682c318c50dc626b84fe844716fc7a282230bc10dbe54282f486db001c1e44349a0fe36e46e2829f052236aa155cda306de3712016c585005908160bb816d04090a7e84a8549023506b66e18da7059609bc0d68dd283eb24b449889330c7207d44888303053e24c41c28a7b11161e14026c04d0da10a7e14f890b06920aac48c434987a6222c03d8932855724c48c08abf11150a7e074829f11160aac48c834906120d2c128434985562464074888b053e24c4252867d09ae055c889892c855703a41e9888a853f0c0418189191222106446141ff994a3b6414b8ec283230d2c0c841fd83fa07fc07741f7953227620e9c1d3113e22bc1e2887e83a722a445788b12342223431c815b10160dc412d8895053e22b20adc87f115e0f1444f88b1115222bc31c838506e2056a0e3d19d135106b694e8db682e30dac4b0415983ee214c2a1810a80c311b4237855500c1041625a84a48103002409981770359002609981771fbe074c1b6803f0012028c033813302d605dc0b881f301021384261839b055500261b6803f03a60024082813302d605dc0b8808309ce428486583550692071c09183a123e242548c781590b62496c6be8d7b056635da1b6c17102ee04cc8668009020a21fa155c1f3212a17ec04041d382e205dc08280090266074c865846d10fd074e0bb8133219606ac31c809d001204140b5817108260db40f980810bf60c24155846f11610026099816b02ee05c484d81d30012189478a41dd83ba00021c4c38905960b9c6dc43899b4202646cf436f824236ea082c10507120e5c0b5817706de42548198080820b0e241cb9095026605ac0bb817106de0414040838d007e138426185fb073716ac2738309079218e42c8846e86df0e5c1b788ea871b0e3415982e71b390e366d582751b410dbe1c48397212a0e3417d839b0bca17ec18484a506dd0e6e0b58177010207cc0c3839986120ed21cbd1f102650e3609991f101f607cc1c482fb02ee05ac84a80810bca19f21c4c133013a0e240f9838d05f6185a1c6c1ab0c7207cc1d381f687170bec3154389803604ca1b7c67d102d0db626b84132196127a1b3c27910250d5601f909e84070a4413a8e968313062429c828d040505662a5815886a70c241a6c18704fd099e24e8266869349748518318868f38d471e82731c95075671982b31c5d00260b8817702d604cc0e984d9033a0e04004909a83a713640ce832f2136023c0ea90cb024d04ce00a8309061a074c04e8132868b09244b34105820a34fa19ac32312c10cc612481f28267042c46e88ed063622042238132863723b417fc1610a61074e00a831b02c2220418688ed06120bfc085805b02ee04cc79280d903a633f218dc015061a0bfc0f98309063623b218ed03300010c6e02d82fb049317ac12442ff8016241a02fc40300bd0bae202805e85cf100402f42e5889e017a170c3ff00bd0b2e1fe805e8587102402f42c18956017a15dc3f900bd0ade1fb805e85670fd402f429787e6017a148c3f100bd0a361f7805e84ef0fb402f427587d6017a139c3e900bd09be1f3805e84d70f4402f4257881a017a129c40b00bd0266203805e80ff026403f41bf862a0e6a013c1bf004d09167eb800a8483467c00541f784fe21620fac253044506ee29281ba80f701ec00541d186fa0aea0aec16d0ea504261eb8108824b425494e807882430fec02f40dba222069a04fc39f03e647a402a4099889a353c23e8ee8810318644eb407f9a923ae423d8ec480e7036406d88768077017c255929e805b3d947bd906f08be17641e3803b1e1d003600682570abe0744039811b02150036025802d013209cc00685b280e714cc02580730abe12047a6400d8abe4164006911f013209ac13782570102012c55185330abe048403f84c30482027c0e682450871027e14a82b323d901fe040807e8133003488f809903ee02040258aa30abe14cc7a4812502ba10cc82e8493013e136c5ad84d508e6073204fc00d02ba03d41e58099013e3d520aec5331eaa003488f8125081e157c82c8f490abe05748d691b5087e128421684ea82bb01cc05481f501f104967a4855f024a057482c412580962a8c006911f0102157c039802101520b9482c8121892a12644ff400d84ae02040258aa30abe074413a8461024209dc006412184ea1184040804b1546095c299802d024209cc137826b056607340928241954601cc010854b0162042c12c84d4824b049412085b28243157c039808100962a8c13a84611e9a11a47aa8257081e14cc0e8802d1e92138c02c827701f204842b98fc109b6073490d856484ef02a405884d504b204740854275813207dc2af81d11eaa103c0c142578abe07445e180fb00962a8c2af80730a66020412b80a9004209d45eb8277086a393c7a6427788b2116c31683d484eb03ec7df42598abe01cc26b8f4c84af157c0e88b5e846b069c89a85b68463230c14388e6845f1674157422d85ce017a115c0b1023108a690a8f5c810f021c02f4227941e017a008c017002203e20f4d1a1001501e603c842b00bd04e684a81e8810b04e404242238016065a10fc3cf00bd08662f581ee842f0b6c14383a284071ed41018ccb0466337a101c231046a37da03fc50d00fd075e31c8f9681df10a4077805e839f) (ReplayFast.packedGroup 6 0x1440a4813f07420472028c309052605e4132809b064a014207fce6b1cb609d473040eb9b52367c13a8dba81b3326413b8eb6814b0d1c0ea827505ce38ea051c0fb02c6161a039c30f00d303346b940578172170a018c03101f620042da8057050e232c06c8f8500d1015e07d85b5102623a4477863900ae08c2034c25b03e5019609783e308f611dc6a3404f854a34d200dc0eb009e006c021404f80d2019401880fb009d01a65e18065806203ec03283b301f60194018925100ca03ec00280730082019401880fb000a01cc71380f5014a3f4410d80690632165c0e0407380723c52032c043014a001401880fb16be020401c80a300ca019c03180ff020e01cc081811f058207ca08fc4d702bd040e162887881ff03fc1728d2081ff019c072806301f60b946768d1b04e611e468c81f306e206ea072c0e501fe348c1468d1e81ff02641598d1a81cb348468e82911a4d035e6f98534814b010c1e2804301ae00040528005006203ec7e1863f0626020407a80db0dfe4684072916908a903962ef86050205035e052804300623f0c31f808101b646842fd91691201029602180a51f85032e00086090c1a182c6e240a580860de48f380a520fe03ec27e40a5862e010c8f389008087005402180a5003a14744b0915b02ce0072052c01d0062224c4408317029a22da021c283003a058c49892a112790076002803101f600742ea87a1008604a405289a5002a03ec783830f0532060c04a84af134102960218129006203ec00e87a10baa00141428959002a3c1c18782990306025425784f6808700540188005003a03ec2ea87a100860a1419a801d0f420c3c01880fb000a3c1c2ea8043181e0d742ca80cd178e33d407f8190808703ec450894901ae26b400a835d0b2a3c1c18780cd178e33d200ec015003a03ec0668031032e001414c80a51e0e0c3c0ed831f008603dc2c980cb0652088483e862f055206f415140cb81f6293c7138c68814b007412a85b50436077c19a401d934a23fc00e8287000a3c1c7e289cb126e010e10d851b06ba16540954005800a12fc07d84b7008607cc0cb805b019a0d1400284bf097a03ec25b804303e600c405288ff03a62e0c3bb8990814b269414289588087001425e84bf02c6010c4ac8283126d010e00284bf097a00545c188fe800b010c002816300620294186851d127a0a0c4b0814d116e456c48340a58086005202ec5eb073d010e0028fc3096a001419980fb073e01541ce87670d0e0c5c1de403d98fa09bc64440339d323ad413b8c96800b001405240219b760bac6cf400580ba12d425d803d000a0c3c01080928057321c1378c9480430174002803d019600c401080fb0a1100862b6830f096a12ec0b781db1f8a054c10591110066073401091a10a3602c401580a9087900ce07d80430065032e2b4830f01f612d401880cb01b605bc19681db02d2404c1058577060e293a06dc0fb17863f4c5af40cb8ada15a41eb80fb124e04c40df81e10721029602e84b501d5024e1098215150a036a02ec0fb007a00140669019061e005201ec03d0976240447491a1050e231201ec0fb11fe12c40f980fb019a065c02d824911d900ce92880fc800b00cc25d8005120200cc00280fb007a4684409403d806612d4002803101f600f45c3804f9e4a2f2a01ec0fb06ba00f41be80ea8067001407d84ed0b6a086c01981df120d00ce00285b501f613b44e5835d007a0df400a400581f6001401980cd014900ce25889cb01f6033423a817702da05cc69b8d2b003a047c167804f019617d424685f31b16017404981451b2619cc33b8f630d3e40446b481f91aaa00cc2c740cb812a022407d850b05ea17540fc835d0b2a0ba4125401d80620072052c17702da34dc07d81f3014a0bdc10f8d8a814b000423e9095000a03ec0bb80cd1b1500160b681d1046e2f2c07d84b503e612ec04a808902ee05cc1ee80e503da032c05281b304d609a46c68d2f1b3e047c13a80051b76081c6ac4269820e09bc67b42379a76041c67541b39b52041c67c419585ca087c6d440e59796039407d81f307b206548a98562832b165c0ca90a316ce3e6427884f30b520afa072c0fb019202ac0728a4f0365085e110821b01910746018816d02ee12d454e80eb02df064c28584cd14d503b67d6836e806300c4076918102de074425a816d255e06520d9c1b3050e0a1448641b392420a0c4a3416f83a206cc076918109b200c425a816f06f606520e8cfc101d906ce0768fc3036646040188194836712d479e41958bf60abc000828505b503b601880ed02c603ec276817f09f603340ca8285036607cc0b080148367058c4d284750cbe26b418785eb04d2000483885a31b2906564a482ff002903b601880fb0baa0dec52f893d05062582018c38101f600c490880ed1f8644643b3845481db00c41c09211230203ae07d850681cb17ec10b8000806327d401881c30cbd00c64fa865f032a053c90980ed01d606cc01880e5012e02040bd41b3829e065488c830d01ca272a0cac661038606cc25e88fe806316d44e58595032a00c20d9c661038603ec90980eb01da3c34261814f13ea065c1c084c1012e0a640d981d105f60c340f9805b06360d120e8c0fb02f2499401c803f08e208dc2da91190b22074211bc33f046e16441794397872e0b0c0908c60872f)) (q (ReplayFast.packedGroup 6 0x3c62023c38d18ce0a5c71d404398ca390412b838d253a390a01ac0090206005401a830f120d00d6004810b006a040c13f897d002a0d2c01288b7157e0c0c1288960806b0024081810b04fe005401288b7006a04ec16889610832241a01ac0150012040c0858025116e2afc4b0821b04da15640a0401da4f6004e01f81e28013009400a8013003a0c5c02180fb02c6161c0bf92a1139603840048055008e00d403d4047950235d409c8d7704ee09d462182071af900d6009801d062e058c01a920301b500d602180131aa6007407d81630b0e4a840bf83171ae605cc69482a512f900760098043002a0c3401a4013802a03ec009801d00e5004e00e80fb019a23b400a801305b900d60638d72804b004c00a400b8416084c02391f6801300948c98009004a002c08d811d006a017c02281ce80bf01dc87e8234806b047408d80a902ae12c42888097006a017c036847f0b1603ba005c10b05ca370a004c0a3004a002402c80a50016042c06683a9239603da052c059014600944e5814b026e038c04d8601063d028e012919880b715c48558588804b009425884b5014618ec4e54025814a055c01284a300b603bc2fa800908a211ac29280350ae102960ab805b03020c348f880a3831e070a02dd1f100b6026c08580430026016401281570012138c05180f5175e343c686828d1a21028e0c981db0b5e029c10685330149016e0ab8025094647c402d806980b201a404182f11aba40c2034c05902c6004c0858f25170e010c063810080b747c4009805900121904005810b019a070c792814b197e47ac29f8c3c804b055c01284e900b30c3c040402582ae3d5402c82f5061a04548f8817b00b601e42a8802480b7002432086a30a0101662fa91f1004b0b340d24009a3e20024012800b00b2177c88e864080b3002c0ab84b10c824474178830d2062060419b81f0804b055c0858043032e0164258805b019a35cc012817b08d204aa02dc19700b20c341bb800902ae18ec02d84e91eaa14bc051405b8962055c06984a280b300242ef863b0385009618781328013055c8c98059061a0c3c0048025038612c40bd846900bd009602c830f061a002418491930016177c2bc8337096216dc06f84cf004a03bc81084f505360df47aa82f880b301648c9805b0016177c1498df302ae01a40aa82f50ab607c47aa81b900ef057c03b40698446179c29485b880b7070c1bb91e50a3a177a02cd19302ae12c405b8f55094617cc2fa80590216010c06985e906ae01a202cc1570962128c2fa85f308a2466402d81370bb2126c1d2846d00b23424012405b80163f3c5db805b0336026c30040b7a326055c20d82f50be617d425880b70bd2034c06f829309363f340a384ce81bf2edc06f85b881a712c42f9810b0086098c7e78bb7014902de0ab84b109d20602051cbb724aa0844483408d90d2028c422808d10a2042c31e80d310c5023604688090146211443483d31096149c43140a390c6042c04688090146013442840a38216218c25d88690c7a139a046c10b011a214436f8868811b042c1a5918120d6212a042c24d010a042c31c8836810b009c0f7810b22d220c2026c04d2439009e085802710560234413881106223f0a013c8370146209c01388290a4e20c2013c0a3104e0d6c30d847502160b3c1b183010bde050c401818509b217ec8e1872b0d8602dc1c08305033a04f4171828f10620d0c53784bb004e021205bc38502160d2c36c88130c720ab2051c1b1011b20dc08586870dbe20a43bb880280f70b046bd405b9cfa397c13a8e668027016c074801302160dfc0a781630086119c051405b8026059c02d801302c6147449e405b80260c2c2be80e902160dfc1a880b7029e010c0cc80d500b61aa411d81af228a32dc13e81db1e11016e1c7865103163bac088401380b626844d680e9032e259c1a7810b008601ec04681f30bd6042c2c9819712ce03340b089230a7e10442e583731292172433181c70d8a12a4160872906420ac400941618216483c0e2894880b705c402d80e9032e0584568405b81d203340cb805b00f60234198417181d203343c286d11df203a40b8810a81d305840e880e900f60dfc0d4836483a70da433f91c080f701ec07d81c306fe297c4e5407b821601ec4e541d184e2097a0b8c32302e1070e00a89a5032e042c021805b038603341b983870da23be41b58958838707440e188fe83a3042c0bf805b0216033402189a506d20e1c368868117a6074a080ccd11c46040468541c18382367a0c8c191192507360e88c5a81b30734718407781b23a6a014c02900ee163a0e8ce1704ee38620c8c1911d29073663282771c71070662582771b5106fe62382971b3906f61708c50837707d448f41b38b6e18b40d3413186520c94610827b20e2045a010c1310042311c1658c4e8043094c010419184ee0b8475840219b460b840104169a3920c548dd812c82bf057c137829718fd057e64582e11d1900ae0158eb3192a09dc74b415385c20b0c74f414da1820b246f98570829307b404b8354828b146428f8e92806f3564503803718e500ae0158e89052e31ea015c2e1005504c60108c4a80bf369c6e6805f18ad04be89281ed023904ae1cb8e331c820b84633411f87120aaa075c0eb023e368c1378dac823f0b2c1488d9c8207002c0854051825a) (ReplayFast.packedGroup 6 0x30fc1e480e9192202942d784491951006608f8c790032327404c8c90803302ec06280e922223164289848f188212346ea84870202280457b843518623d540178c5f00321a647b181b50542180c6559005045103160628463021232aa08fc2531b79042655992b8818b0f7406283da81cf0384071813307ba0316278836c8177038c0708224807b10740f64015802a32241298eb4806700cc01e82e1052e3a2a058c5eb1d79008e016802280bb033406340478b6204ea021c04700850096012805d19160a3464c405d85860adc75b40259da6328414b8ebe8047031c01180ef0b5e009402e8dab052e36e202ecc8d193e11146414025804a008c62582b71b51009601182c3051a3122011c08b02020a7a002c0e10bed000e2d88003017604ac071816d24ce069c82380250a92046c02e4003817616c406d80e70256000c1cf802301d6038c7d6886d000a17ac71b8e4705963942011c0bb0256000c07385b1034e02c401140b9862a0e62058ca8501c605d4109881d1786003e00783dc804704ac2d880e302f2008c18a830900c317ec1dd8024804704ac2d881a7150a036c01185fb00c200945018bc30431008e9108900800704ac14f80bb01c6039c06d85b1019a069c06289a7010605cc0bb812b0afa008c06d80f7000617ec2d580b90bee05042818a45074214ec05881088173157420d86970949000e0b9817701c616b406d85b101ee047c082808f0136020c164927313b602e466686970ac20cbc00184151735047e041812b148a0a741d0853b094a02c419c9270818b038c2be802301b603dc29485db018a1702072c0e5023e0b2c1378ec2823f3a241488ea682330a7c0d340f3853e03aa073c0bb01c6499a072ced904063aca069ceb51db609d474c40c5886e08ac90440bb817616c408f40bb892e16c407780790156499a057c2e5011902b6849818d023502ae08882430249013e153804e813b032406780ad087501ee126826103750036109800d04290186066823e80a316c40634035851202a408d402d813a020c045810107ba018403d80350b4200b402881850136020408a80aa80a3027478c85b2805b018401a85a10136020403d80f301060274045810107ba130c04784a501d60d04028802d018a02f409184ef025a49748638ae7027e039c8ea4051813602040458101094a0184041809d07ba014401680ea80a300d42d0809b010201ec0798279011604042528083018a02f402880a680c300d42d0809b010201ec079808b013a023c0418061151249ec0cf82df014f09e4080822e8147028c05340ab858223aa030c083013a022c08083dd00c2029e6d08dab04de36e2030c08b0202020c04e83dd014500d60458101018e018404e85af01060f7401a406181060274045810107ba046406380db0116040404e8061011e020c1ee80eb079216ac04d80811e1614d2030c0c7019a01ec04581010986027404780ab00c202f433a8137069901862d2809d0106022c08083dd018e16b404d808100f603cc07284c5098603ec1d08149012e0a6421d83bf00c2407c05381970ba20eec2528e251dd2430c71040ab813a020c045810107ba031c066807b01a6132426384c3013602047fe8f9320e202ac1d08299032e0eec7378ee905223af2055c09b0102027404780bd017602ac33a8165026e0bd41af813480f70274045808f013602bc120807b018e130c2d891b5215e19d409c81370af101ee057809d0106022c08083dd00f5046608c81671d9a0acc758416781320a4475d41199dca3b041468ed6815f02740478167025e020c045810107ba03ac12080c7019a027404781670232064c0578083011604041ee809b0b620e0c78990d3031206ea0c9c119018e020c04e808b0202034c261809b0102023c07c80cd048206642d891b503260e0c09690db029a43048a841998116020c04e810107ba130c047814900f6059a0cbc5fb1cde026414683ae829305240754193812e19d20c7c1e906b6422206bc2f701ae0f820c2c1851d1e3a141488e9c830b061475682751d95061613782cb1d7100261d58008809b01340044105820a002206ec0dd001100b6016800882ff0964004417183ae00220b3c2670011058e2c2800882c30ae4004415da19600220abd0a1001105561c98008829f1894004414b835600220a3c23d0011050e27c800882830574004413ba31e002209cc28b001104ce5a38008825747c40044121a342002208bd181001104567e18008822341fc004410b9f820022081c5e30011040626b800881ef137400440e9895a0022071c4bb0011038625a800881bf12fc00440db8c720022069c4d90011033631f8008818f139c00440b789ca0022052c4df0011028e0518da904e6367a051c28d02423672045c4e1001101ee004834900f636a404c8dac80f70a341598dba80d317ac0e940359b7e371c1468db0804b009401a8c970596329a01ac2eb05c23b6a012cea918fa094c74c401585220aec64b40118e26083a004c015006a44740048103138a00940048103116e0024081803502160bc44b0837706d61cbc1868689072a01ec0088fd90232046c1e0813f00d2045a008c327004a002408580d50022451c09e841b05e601ac2ae81f105a501ee012800902160a2400f80c3017a004404540738b7216dc08d811d0c5a06cc07783cb097a))) (q (q (ReplayFast.packedGroup 6 0x3eb42d58f9901d6038c07085ab1f3217ec08b816d02ee037c2d890330a9e05bc07a8443012a02240a083d90139000e071803d0002001406f80151f5a03ac07085fb01c600f406f800302ee04540b690330402081c20d80c10496033c02d4015800a05dc009c11501c20772000c0e1082e00140bb8115002605b407081f301760002009c0e101be038c2d58f9903590016070800502ee05cc04d808f022a00540098019030e239a00cc18f05260ed2009c0df01c2001400c809301c6005409781770136004c00e8029206639c424580c4805301ec6c080e48033037c0718015025e00140bb809b02e6004c07080db0032044c01485df01e6043418e8d45009e15ea014c0050032005406f80db01c604bc0bb808302e6038400e80f305920184549829500e9007604d80df01c603840144019802a037c00180db01c604bc0028177022a023c04d81730026038400c801d005337cc20f8028803b0b242bb8f130392434c2d5829f00f6034c30380e48033038c0824015800a05dc08a808f0136020c0b680df01c6038415e801501b600642c1834d011e05cc0b6817701be038c1648f0b087a132c217925d074100660b980df01c20a7c047809b010605b40bb801301c6044c05e8123003213bc92e82050996116c19281f70262068456d82c9029a17ec12383bb01a5006604d80e301c2061c474401581be038c07080b702c2130c30a812324ba0e0a002c0df01c6017c00280db0c2a0912002c0df01c20a7c08e805f0186037c07180e1000a00741e485ab006e0052002c07301be017c08d811d0152004c070802b005e069c01b80330a9e17ec8198005059e045c28785030b7616a454680770b6206440e684b3003101ce03e805f81be0384071812f00e602b4059805f005502ce05980df01c604bc0708073015a01dc06d80cd070502ce07080df01c604bc03980ad00ee172c07080df01c604bc039811b023a02a42d880b31cea497c06840b381be038405690330066181c11383090775017e06f80e101c604bc039811b023a0a7c02f80db00ed017e29180a901be038c2ef841f0bb63fa418a850300ee10c407b85b10b820cac19e833b24f100de06f80e1053e004c071807d006e00ac7598c95003a0aec0ff403781c6037c070829f0236047406180e7057a004c3038383006e007405c80b2806f069c02f82270b5e16c418a81cb006d039e08f810880ab038c010886d01c2015406f81948043037c07080e7253a008203ec0df01c6038407685df1be60f6c809807d062a0c2420f83bb002901f607080e301da37cc80980df07b603c4009811d048e00bc0d3822700ee00cc20f85230b5e16c42ed8191006e00642dd81fb039a0b5c03e85171b3d03c6076811501c207cc0718df3049d03b606f80e301b603a630a80b681b3114c2df846e818b3aac764826f1dbd013e0278e6c817708746a1406b80d603c2059c0b3017639841298e6281770aec14b8e6a802b005476d8ca7052e3b12059cc6d18d60a44637407b80f603fa017c02f01b100de00c81a71ab2036401b819103460514119854103ca40a42dd85bd0e2200ac3258523036e1772052c1bf04de0292049c067018901ee088826f0596398a030c2c705920d64549405b888601ea009c0df01c2016c0098061013614141d8406181be038405d801381d2038c07080df002605cc04d808f00c2444478582c9094a0454474406181be03840794029856a03aa009c0df01c2038c074805b0126046c07d85fb00c2444400991b10b66006489a9141077600547048c5d1ca200a4653405b81d2038c06f805b0166026c10a9111020102ce02d80e901c6038406f80b3023203b4080411980260f22059c05b01d2038c07080df0166047408d85ab023204bc295813f237216ca059c4f309e2016c07480df01c6038415a80eb025e14ac2d985a90b5602ca088ce5d0522396202dc0e9022a038c06f811102e605b404d805b2182049c082c105134d049e06d85208223037c07080bb815a038c00e80ba81db05b407680ea81d3037c0bb80e301d204bc0708073015a02ee05d81be80e7046c0d38073226a000c2d940e982ee047407180df018603a4088811f819a073a088c0e902ee046c06f8109819a017a080c0df01c20462074c177023a030c07180e101be03a493d80b9094a01cc06d827e8173038405c40e982ee037c05d80e1053e06fa05dc0e101be09bc170829f017605dc62440bb875a02ec0748443017a2d9c06f80e1053e0b841378c4901c603840b9816d01360e84093925d064e0cbc252839511d103a606f80e1053e0b2c1378dad01be09bc070829f014a05b469c817702e603a42918d2d1b660edc6c540e981be05dc04d816d01c615c4855805b0aa6262407482d905aa3872074ca291c2102ee06f80e1053e02ec06f83ad034e16c40af40bb817605cc06f80e1053e023c04d8177059609bc2c98597022a477c6d680e301c2037c0a68382818b424c81185b68177037c00180e101760a7c165826f1d8d02ee06f800304de03840568db6814b0b84624402f805e09bc1708c62805f318414b8e2e8033006462882971b7900666d78019037a36f200cc019005e029405d80e71dc60b0c76a40bb814a4a747af8007022249ea052c0191d4a15440178e930266054a017c01918f2328c2a88525253a3d7c1668101000e) (ReplayFast.packedGroup 5 0x24000856f01be028403c800710da0ee404640099046001e000800581b6052a001c00101be02841e14001800a000402e80030256031c0038009010e03bc2d8813b17863d940094009804607cc040805902d608242fd800e800f04ac94e909502562a14000802300ba000c03c80090276042c2a483dd07b642048ac81eb01fa001c0bd91b1026e0062004c0ab04490016002800b001204ac94e90950019003e03f8065052202640584009800208b4005800f00960022007c00f0002000c00a8bc30025005600080508027008c0c48084801f0054005c12b000204940094005800204ac0028125002600160028001004602bc0058001045a003c00ac03f0011003e0008003001603bc023802480170004095917d203a032a002c12b0002031c0ae80db000a002c007817d08da018c009909301ad004e00080a2801f008c8f580670145002e0438079030201c47b840058002001484b80491d9e00260008157018e000c85785b1087d00160118183007e380a001c001000608b40028039001249ec00180a28013001400180091512028a004c1430046001401c90a7025602d4842800b0bca17ec2d5854f0026002414c80590ae217dc094813702ca02242e3841b07b20bbc0b8853706c218cc39486690315002e0958023018e014c1cf40058006008c095808701de001478c80450a4a49ec0a1809f001e0054005806504ba15fa005c5fb0a9e004c14c8571026e0c3c783804103020f64176800a802b000c07780c70b5e001400780230256021c78c809f008a49ec29280d5007617ec2a78013053215c409b830f1e0e482c0c083d90db6002a009c0d91619003e0118003010e3c64002804501de49ec0a180c70b5e004c05f800f01ea389c03585811eee442c020400f8006004c09580ef018e16bc02180cd0046021c78c804524f6050c292800f002a005c2a9808b014e49d400c40178256008c0018087008a03bc93d81431e32031c06685af000a149400980150086003c05f8571002e249c00cc59d02b220140268838802f07f40c0818300de025a00ac2790a2a085c2a9824b03f615c2009c12b000603bc06385af0086033406d8023010e3c6404f804524f6050c2928c3d1f9603240078017004e004c2b88159002a09e490581fd23dd005614088428027154c2b48366801f233c0878107051a30ea002c087047203ba001c12b0006008c61e83dc800704ac0019081253a37f2001c023001d000600080210002001400180db00a9000e0018001000a037c071801324ce076431380548027000400280df01c603a402a40038002037c05281c0800305dc00280010006004c06f80e101c6)) (q (ReplayFast.packedGroup 3 0x3c050856f000601e41c5800c801f002c441800101ba002400380fb003600c414288d9141a0df458288df03ce0244136400b801204ac08b85628013000409580dd03e6058c06f824106a604ac00080dd03e600241da40078002001c005814f02b60004005801f01aa3bf48de815a8017000406f80c702ae0574144802d006a090400f80dd02560bf42c6800b0ad6159c2d78057069a04dc937400b8002037c0168035003e0bf4144815d025605542c69115079a419c036862d084a03e409e8f3906c217ac8ce872b0de21212004c0010512037c0168035003e04ac2b7800302d201e431685b3079600440bf8102800f) (q (ReplayFast.packedGroup 2 0x406e8003000a2272003c003001a0dd4005800101ba228c00080dd0012001c00580fb001d0036004859b0019003e090859302a2227a006c003001a000c002800b0002037406f83511146227c3bd8146801b002c00080dd000a221c09088a2800b00241d38006800700040028009069601a4000800901be) (ReplayFast.packedGroup 0 0x70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30580 : (runProg 6 (evenMask 217) (s30580,get4 s30580 0) p30580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h46 h60 h63 h64 h76 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4768 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z6012,Z1025,Z1025⟩,⟨Z1832,Z6636,Z1832,Z1832⟩,⟨(R Z3051 u127 127),Z7548,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5203 u20 20) u48 48),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1203,Z6162,Z1203,Z1203⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6848 u104 104),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3460,(R Z7732 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z357,(R (R (R Z5401 u20 20) u42 42) u62 62),Z357,Z357⟩,⟨(R u60 Z1420 60),(R (R Z6342 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2514 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3774⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z5658 u48 48),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1593 93),(R Z6484 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2762 120),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4794 u20 20) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z6050,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z6690,Z1864,Z1864⟩,⟨Z3195,Z7616,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z187 76),(R Z5263 u48 48),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1307,Z6216,Z1307,Z1307⟩,⟨Z2238,(R Z6868 u64 64),Z2238,Z2238⟩,⟨Z3506,Z7750,Z3506,Z3506⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z5457 u42 42),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u29 Z1477 29),Z6380,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R Z7145 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩,⟨⟨Z776,(R (R Z5720 u38 38) u48 48),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6532 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2787,(R (R Z7446 u16 16) u80 80),Z2787,Z2787⟩,(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4821 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z6086,Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6774,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7660 u88 88) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z285,(R Z5317 u20 20),Z285,Z285⟩,⟨Z1353,(R Z6262 u104 104),Z1353,Z1353⟩,⟨(R Z2289 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3574,Z7783,Z3574,Z3574⟩⟩,⟨⟨Z529,(R Z5519 u62 62),Z529,Z529⟩,⟨(R u93 Z1498 93),Z6416,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2586 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4016 u38 38)⟩,⟨⟨Z926,(R (R (R Z5800 u38 38) u42 42) u62 62),Z926,Z926⟩,⟨Z1756,Z6564,Z1756,Z1756⟩,⟨(R u113 Z2927 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4515⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4866 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z6124 u88 88),Z1167,Z1167⟩,⟨Z2171,(R Z6819 u88 88),Z2171,Z2171⟩,⟨Z3375,(R Z7697 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z328,(R Z5353 u20 20),Z328,Z328⟩,⟨Z1382,(R (R Z6308 u16 16) u80 80),Z1382,Z1382⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R Z7011 u104 104),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3635,(R (R Z7817 u64 64) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z557,(R (R Z5579 u48 48) u62 62),Z557,Z557⟩,⟨Z1553,(R Z6452 u88 88),Z1553,Z1553⟩,⟨Z2626,(R (R Z7408 u16 16) u80 80),Z2626,Z2626⟩,(R Z4258 u20 20)⟩,⟨⟨Z970,Z5978,Z970,Z970⟩,⟨Z1815,(R Z6602 u104 104),Z1815,Z1815⟩,⟨(R Z2996 u124 124),Z7492,(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4584 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4775 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z6020,Z1035,Z1035⟩,⟨Z1836,Z6648,Z1836,Z1836⟩,⟨(R u60 Z3060 60),Z7555,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z175 76),Z5212,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6178,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2218,Z6854,Z2218,Z2218⟩,⟨Z3465,Z7738,Z3465,Z3465⟩⟩,⟨⟨Z365,Z5421,Z365,Z365⟩,⟨(R u76 Z1442 76),Z6350,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2521 113),Z7091,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3799⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5673 u38 38) u42 42),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z6496,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2769,(R (R Z7434 u16 16) u80 80),Z2769,Z2769⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z6060,Z1096,Z1096⟩,⟨(R Z1869 u104 104),(R Z6698 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3206,(R Z7639 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5278 u38 38) u42 42),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z6228,Z1323,Z1323⟩,⟨Z2242,Z6874,Z2242,Z2242⟩,⟨Z3533,Z7757,Z3533,Z3533⟩⟩,⟨⟨Z459,(R Z5468 u48 48),Z459,Z459⟩,⟨(R u93 Z1486 93),Z6388,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5738 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6540 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4833 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z6094,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1987 39),(R (R Z6784 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z3320,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z5322 u20 20) u48 48),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1357,Z6272,Z1357,Z1357⟩,⟨(R u109 Z2321 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3591,(R Z7795 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z541 76),(R Z5537 u48 48),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z6424,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),Z7364,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4190 u20 20)⟩,⟨⟨Z932,(R (R Z5841 u42 42) u62 62),Z932,Z932⟩,⟨Z1762,(R Z6572 u104 104),Z1762,Z1762⟩,⟨Z2942,(R (R Z7471 u16 16) u80 80),Z2942,Z2942⟩,(R Z4535 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4874 u38 38) u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1174,Z6136,Z1174,Z1174⟩,⟨Z2182,(R (R Z6828 u64 64) u88 88),Z2182,Z2182⟩,⟨Z3397,(R Z7705 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z334,(R (R Z5366 u20 20) u42 42),Z334,Z334⟩,⟨Z1395,(R (R Z6316 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u49 Z2490 49),(R Z7036 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,Z7821,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z595 76),(R Z5606 u62 62),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6460 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u120 Z2661 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z4270 u20 20)⟩,⟨⟨Z980,Z5986,Z980,Z980⟩,⟨Z1820,(R Z6610 u104 104),Z1820,Z1820⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7513,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,(R (R Z4604 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4784 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z6030,Z1039,Z1039⟩,⟨Z1847,Z6660,Z1847,Z1847⟩,⟨(R u60 Z3067 60),Z7579,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z179,Z5225,Z179,Z179⟩,⟨(R u29 Z1255 29),Z6192,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,(R Z6858 u104 104),Z2225,Z2225⟩,⟨Z3493,(R Z7742 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z374 u16 16),(R Z5434 u38 38),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1450,Z6360,Z1450,Z1450⟩,⟨(R u49 Z2525 49),(R Z7111 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3817⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5688 u42 42) u48 48),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6508,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u120 Z2773 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4806 u42 42),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z6068,Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z6726,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7644 u88 88) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5296 u42 42) u62 62),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z6240,Z1330,Z1330⟩,⟨(R u76 Z2272 76),Z6907,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3542,(R Z7772 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z495,(R (R Z5476 u38 38) u48 48),Z495,Z495⟩,⟨(R u93 Z1490 93),Z6396,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2557 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3886⟩,⟨⟨(R Z904 u20 20),(R (R Z5756 u38 38) u48 48),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6548,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u120 Z2877 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4850 u38 38),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,Z6108,Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3337,(R Z7676 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z298 u78 78),(R Z5330 u20 20),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1362,Z6288,Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R Z6971 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3614,(R Z7801 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z545 76),(R Z5546 u48 48),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6432,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2604 113),Z7386,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4211⟩,⟨⟨(R Z957 u20 20),Z5956,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1774,Z6580,Z1774,Z1774⟩,⟨Z2982,(R (R Z7477 u16 16) u80 80),Z2982,Z2982⟩,(R Z4554 u38 38)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4892 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1192,Z6144,Z1192,Z1192⟩,⟨(R Z2187 u110 110),Z6839,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3422,(R (R Z7711 u64 64) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5373 u20 20) u38 38),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1408,(R (R Z6324 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u113 Z2506 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R u76 Z605 76),(R Z5619 u38 38),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1567 29),(R Z6468 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2678 u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R (R Z4294 u20 20) u48 48)⟩,⟨⟨Z985,Z5994,Z985,Z985⟩,⟨Z1824,(R Z6618 u104 104),Z1824,Z1824⟩,⟨(R u63 Z3018 63),Z7524,(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R (R Z4655 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4789 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6668,Z1854,Z1854⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7597 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z183,(R Z5245 u62 62),Z183,Z183⟩,⟨(R u93 Z1292 93),(R Z6202 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,(R (R Z6862 u64 64) u104 104),Z2233,Z2233⟩,⟨Z3500,(R Z7746 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5445 u38 38),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1461 u124 124),Z6368,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2529 49),(R Z7129 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3858⟩,⟨⟨(R Z771 u80 80),(R (R Z5700 u48 48) u62 62),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z6520,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2778,(R (R Z7442 u16 16) u80 80),Z2778,Z2778⟩,(R Z4386 u38 38)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z6078,Z1116,Z1116⟩,⟨Z1969,Z6737,Z1969,Z1969⟩,⟨(R u120 Z3304 120),(R (R Z7652 u88 88) u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z5313 u20 20),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1347,Z6254,Z1347,Z1347⟩,⟨Z2279,(R (R Z6935 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3550,Z7776,Z3550,Z3550⟩⟩,⟨⟨Z505,(R Z5494 u48 48),Z505,Z505⟩,⟨(R u93 Z1494 93),Z6408,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2576 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3998⟩,⟨⟨Z920,(R Z5774 u48 48),Z920,Z920⟩,⟨Z1749,Z6556,Z1749,Z1749⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4857 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z6116,Z1154,Z1154⟩,⟨(R u109 Z2122 109),Z6801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3353,Z7688,Z3353,Z3353⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z5338 u20 20) u62 62),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1370,(R (R Z6300 u16 16) u80 80),Z1370,Z1370⟩,⟨(R u109 Z2412 109),(R (R Z6981 u64 64) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3619,(R Z7805 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z550,(R (R Z5567 u42 42) u48 48),Z550,Z550⟩,⟨(R u93 Z1531 93),Z6440,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4246 u62 62)⟩,⟨⟨Z962,Z5968,Z962,Z962⟩,⟨Z1811,Z6588,Z1811,Z1811⟩,⟨Z2992,(R (R Z7484 u16 16) u80 80),Z2992,Z2992⟩,Z4566⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5196 u20 20),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1197 u88 88),Z6152,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,Z6843,Z2198,Z2198⟩,⟨Z3451,Z7720,Z3451,Z3451⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5383 u20 20) u38 38) u42 42),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1412,(R (R Z6332 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u113 Z2510 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3765⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5638 u48 48),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1581 93),(R Z6476 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4314⟩,⟨⟨Z1018,Z6004,Z1018,Z1018⟩,⟨Z1828,(R (R Z6626 u64 64) u104 104),Z1828,Z1828⟩,⟨(R (R Z3047 u124 124) u127 127),Z7536,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R Z4687 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4769,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,Z6014,Z1029,Z1029⟩,⟨Z1833,Z6638,Z1833,Z1833⟩,⟨(R u60 Z3054 60),Z7549,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z5206 u20 20) u62 62),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1204,Z6164,Z1204,Z1204⟩,⟨(R Z2214 u47 47),Z6849,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3462,(R Z7733 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z359,(R (R Z5403 u20 20) u48 48),Z359,Z359⟩,⟨(R u60 Z1426 60),(R (R Z6344 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2515 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5663 u38 38),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1604 u127 127),(R Z6486 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 Z2763 120),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4334 u38 38)⟩⟩,⟨⟨⟨Z35,(R (R Z4797 u20 20) u62 62),Z35,Z35⟩,⟨(R u93 Z1083 93),Z6052,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z6692,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3197,(R (R Z7635 u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z190,(R Z5266 u62 62),Z190,Z190⟩,⟨Z1309,Z6218,Z1309,Z1309⟩,⟨Z2239,Z6869,Z2239,Z2239⟩,⟨Z3527,(R Z7753 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z434 65),(R Z5459 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6382,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2550 113),(R Z7146 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5723 u38 38) u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7447 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,(R Z4414 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4824 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z6088,Z1138,Z1138⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3317,(R (R Z7661 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z286,(R (R Z5318 u20 20) u38 38),Z286,Z286⟩,⟨Z1354,(R Z6264 u104 104),Z1354,Z1354⟩,⟨(R u109 Z2318 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩,⟨⟨Z531,Z5526,Z531,Z531⟩,⟨(R u93 Z1499 93),(R Z6418 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4031 u48 48)⟩,⟨⟨Z927,(R (R Z5802 u38 38) u48 48),Z927,Z927⟩,⟨Z1759,(R Z6566 u64 64),Z1759,Z1759⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4869 u38 38) u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1169,Z6128,Z1169,Z1169⟩,⟨Z2176,(R Z6820 u88 88),Z2176,Z2176⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩,⟨⟨Z329,(R Z5357 u20 20),Z329,Z329⟩,⟨Z1383,(R (R Z6310 u16 16) u80 80),Z1383,Z1383⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7015 u64 64) u104 104),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3637,Z7818,Z3637,Z3637⟩⟩,⟨⟨Z564,(R Z5593 u48 48),Z564,Z564⟩,⟨(R u29 Z1554 29),(R Z6454 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2628,(R (R Z7409 u16 16) u80 80),Z2628,Z2628⟩,(R Z4260 u20 20)⟩,⟨⟨Z971,Z5980,Z971,Z971⟩,⟨(R Z1817 u103 103),(R Z6604 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2998 u124 124),Z7494,(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4599 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4777 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),Z6022,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,Z6654,Z1837,Z1837⟩,⟨(R u60 Z3061 60),Z7562,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z176 76),(R Z5213 u38 38),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1226 u20 20) u56 56),Z6180,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2221,(R Z6855 u64 64),Z2221,Z2221⟩,⟨Z3488,Z7739,Z3488,Z3488⟩⟩,⟨⟨Z366,(R Z5422 u38 38),Z366,Z366⟩,⟨Z1444,Z6352,Z1444,Z1444⟩,⟨Z2522,(R Z7107 u88 88),Z2522,Z2522⟩,Z3800⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5675 u38 38) u48 48),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6500,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2770,(R (R Z7435 u16 16) u80 80),Z2770,Z2770⟩,(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4802,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,Z6062,Z1098,Z1098⟩,⟨(R Z1870 u104 104),Z6704,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z3207 u110 110),(R Z7641 u88 88),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5280 u38 38) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z6230 u64 64),Z1327,Z1327⟩,⟨(R u60 Z2250 60),Z6875,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3536,(R Z7767 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5471 u62 62),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u93 Z1487 93),Z6390,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5741 u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6542,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2867 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4840 u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z6096,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1996 39),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3328,(R Z7667 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z5325 u20 20) u62 62),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1358,Z6276,Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z6950,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3595,(R Z7797 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z542 76),(R Z5540 u62 62),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6426,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2591 49),(R Z7370 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4194⟩,⟨⟨Z933,(R (R (R Z5845 u42 42) u48 48) u62 62),Z933,Z933⟩,⟨Z1763,Z6574,Z1763,Z1763⟩,⟨Z2946,(R (R Z7472 u16 16) u80 80),Z2946,Z2946⟩,(R Z4536 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4884 u42 42) u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z6138 u104 104),Z1186,Z1186⟩,⟨(R Z2183 u110 110),Z6830,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3408,(R Z7706 u104 104),Z3408,Z3408⟩⟩,⟨⟨Z340,(R Z5367 u20 20),Z340,Z340⟩,⟨Z1396,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1396,Z1396⟩,⟨(R u49 Z2495 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3649,Z7830,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z599 76),(R Z5610 u42 42),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1564 29),(R (R Z6462 u88 88) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 Z2666 120),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R (R Z4280 u20 20) u38 38)⟩,⟨⟨Z981,Z5988,Z981,Z981⟩,⟨Z1821,(R Z6612 u104 104),Z1821,Z1821⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7515,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R (R Z4614 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4785 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),Z6034,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1848,Z6662,Z1848,Z1848⟩,⟨(R u60 Z3068 60),Z7581,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z180,(R Z5230 u48 48),Z180,Z180⟩,⟨(R u93 Z1281 93),Z6194,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,(R Z6859 u104 104),Z2229,Z2229⟩,⟨Z3495,(R Z7743 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z380,(R Z5436 u42 42),Z380,Z380⟩,⟨(R u76 Z1451 76),Z6362,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2526 49),(R Z7116 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z5691 u42 42) u62 62),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1639,Z6512,Z1639,Z1639⟩,⟨(R u120 Z2774 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4807,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z6070 u104 104),Z1108,Z1108⟩,⟨Z1956,Z6729,Z1956,Z1956⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7645 u88 88),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z244,(R Z5298 u48 48),Z244,Z244⟩,⟨Z1341,(R Z6246 u88 88),Z1341,Z1341⟩,⟨Z2273,(R (R Z6932 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3545,(R Z7773 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5479 u38 38) u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1491 93),(R Z6398 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2558 113),(R Z7240 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3986 u20 20)⟩,⟨⟨(R Z906 u20 20),(R (R Z5759 u38 38) u62 62),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1735 u38 38),Z6550,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z7458 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,Z4475⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4852 u42 42),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3339,(R Z7683 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z5331 u20 20) u38 38),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1365,(R (R Z6294 u16 16) u80 80),Z1365,Z1365⟩,⟨(R u109 Z2326 109),(R Z6973 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3615,(R (R Z7802 u64 64) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z546 76),(R Z5549 u62 62),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),Z6434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4216⟩,⟨⟨(R Z958 u20 20),Z5958,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z6582,Z1789,Z1789⟩,⟨Z2989,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2989,Z2989⟩,(R Z4555 u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4896 u48 48) u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z6146,Z1193,Z1193⟩,⟨(R Z2188 u110 110),(R Z6840 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3424,Z7712,Z3424,Z3424⟩⟩,⟨⟨(R Z349 u103 103),(R Z5376 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1409,(R (R Z6326 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u113 Z2507 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨(R u76 Z606 76),(R (R Z5620 u38 38) u48 48),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6470 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2682 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4295 u20 20) u48 48)⟩,⟨⟨Z986,Z5996,Z986,Z986⟩,⟨Z1825,(R Z6620 u104 104),Z1825,Z1825⟩,⟨Z3041,Z7532,Z3041,Z3041⟩,(R (R Z4667 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4790 u20 20) u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z6670 u64 64),Z1858,Z1858⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7599,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z184 76),(R Z5253 u48 48),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1293 93),(R Z6204 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,⟨Z3501,(R (R Z7747 u64 64) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5448,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z6374,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2530 49),(R Z7137 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3860⟩,⟨⟨(R Z772 u80 80),(R Z5710 u42 42),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6522,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2779,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2779,Z2779⟩,(R Z4388 u38 38)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,Z6080,Z1118,Z1118⟩,⟨(R (R Z1971 u104 104) u110 110),Z6739,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u120 Z3305 120),(R Z7653 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z276,(R Z5314 u20 20),Z276,Z276⟩,⟨Z1348,Z6256,Z1348,Z1348⟩,⟨(R u76 Z2281 76),(R (R Z6936 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3563,Z7778,Z3563,Z3563⟩⟩,⟨⟨(R Z510 u78 78),(R Z5497 u62 62),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1495 93),Z6410,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4002⟩,⟨⟨Z921,(R Z5777 u62 62),Z921,Z921⟩,⟨Z1751,Z6558,Z1751,Z1751⟩,⟨Z2893,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2893,Z2893⟩,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4859 u38 38),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1155,Z6118,Z1155,Z1155⟩,⟨(R u109 Z2128 109),(R Z6810 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3357,(R Z7689 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u39 Z310 39),(R Z5342 u20 20),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1374,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1374,Z1374⟩,⟨(R u109 Z2421 109),Z6986,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3620,(R Z7806 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z551,(R (R Z5570 u42 42) u62 62),Z551,Z551⟩,⟨(R u93 Z1533 93),Z6442,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2615 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4247 u62 62)⟩,⟨⟨Z967,(R (R Z5970 u16 16) u80 80),Z967,Z967⟩,⟨(R Z1812 u103 103),Z6592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2993 u124 124),(R (R Z7486 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4567⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5197 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1198 u88 88),Z6154,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,Z6845,Z2199,Z2199⟩,⟨Z3452,Z7721,Z3452,Z3452⟩⟩,⟨⟨Z353,(R (R Z5384 u20 20) u38 38),Z353,Z353⟩,⟨Z1413,(R (R Z6334 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u113 Z2511 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3767⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5641 u62 62),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1582 93),(R Z6478 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2731,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2731,Z2731⟩,Z4318⟩,⟨⟨Z1019,Z6006,Z1019,Z1019⟩,⟨Z1829,(R (R Z6628 u64 64) u104 104),Z1829,Z1829⟩,⟨(R (R Z3048 u124 124) u127 127),Z7537,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R (R Z4702 u48 48) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4770,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,Z6016,Z1030,Z1030⟩,⟨Z1834,Z6640,Z1834,Z1834⟩,⟨(R u60 Z3055 60),Z7550,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z173,Z5208,Z173,Z173⟩,⟨Z1209,(R Z6166 u64 64),Z1209,Z1209⟩,⟨(R (R Z2215 u41 41) u47 47),Z6850,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3463,Z7734,Z3463,Z3463⟩⟩,⟨⟨Z360,(R (R Z5406 u20 20) u62 62),Z360,Z360⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u113 Z2517 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5666,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R Z6488 u88 88),Z1606,Z1606⟩,⟨(R u120 Z2764 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R Z6054 u88 88),Z1091,Z1091⟩,⟨(R Z1866 u104 104),Z6694,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3202,(R Z7636 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z194,(R Z5272 u48 48),Z194,Z194⟩,⟨Z1321,Z6220,Z1321,Z1321⟩,⟨Z2240,Z6871,Z2240,Z2240⟩,⟨Z3528,Z7754,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z440 65),(R Z5464 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z6384,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R Z7150 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5733 u42 42) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2817 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4829 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z6090,Z1139,Z1139⟩,⟨(R u39 Z1983 39),(R (R Z6782 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3318,(R (R Z7662 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z289,(R (R Z5320 u20 20) u42 42),Z289,Z289⟩,⟨Z1355,Z6268,Z1355,Z1355⟩,⟨(R u109 Z2319 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3585,Z7785,Z3585,Z3585⟩⟩,⟨⟨(R Z536 u12 12),(R Z5527 u48 48),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,(R Z6420 u104 104),Z1500,Z1500⟩,⟨(R u49 Z2588 49),Z7313,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4042 u62 62)⟩,⟨⟨Z930,(R (R (R Z5809 u38 38) u48 48) u62 62),Z930,Z930⟩,⟨Z1760,(R Z6568 u64 64),Z1760,Z1760⟩,⟨(R u113 Z2933 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4870 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1170,Z6130,Z1170,Z1170⟩,⟨Z2177,(R (R Z6821 u88 88) u104 104),Z2177,Z2177⟩,⟨Z3392,Z7703,Z3392,Z3392⟩⟩,⟨⟨Z331,(R (R Z5358 u20 20) u48 48),Z331,Z331⟩,⟨Z1388,(R (R Z6312 u16 16) u80 80),Z1388,Z1388⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z7017,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3639,Z7819,Z3639,Z3639⟩⟩,⟨⟨(R u76 Z593 76),(R Z5596 u62 62),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1555 29),(R Z6456 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,(R Z4262 u20 20)⟩,⟨⟨Z972,(R Z5982 u88 88),Z972,Z972⟩,⟨Z1818,(R Z6606 u104 104),Z1818,Z1818⟩,⟨Z2999,(R Z7503 u88 88),Z2999,Z2999⟩,(R (R Z4602 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),Z6024,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z6656,Z1838,Z1838⟩,⟨(R u60 Z3062 60),(R Z7566 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z177,(R Z5215 u42 42),Z177,Z177⟩,⟨(R (R Z1227 u20 20) u56 56),Z6182,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2223,(R Z6856 u104 104),Z2223,Z2223⟩,⟨Z3489,(R Z7740 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z369,(R Z5424 u42 42),Z369,Z369⟩,⟨(R u76 Z1445 76),(R Z6354 u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2523 49),(R Z7109 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3811⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5678 u38 38) u62 62),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6502 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u120 Z2771 120),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4362 u62 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,Z6064,Z1099,Z1099⟩,⟨(R u109 Z1905 109),(R Z6712 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z3208 u110 110),(R (R Z7642 u64 64) u88 88),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5292 u42 42),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,(R (R Z6236 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2269,(R (R Z6886 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3538,(R Z7769 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5474 u38 38) u42 42),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z6392,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2555 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5745 u48 48) u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6544,Z1712,Z1712⟩,⟨(R u120 Z2868 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4451 u48 48)⟩⟩,⟨⟨⟨Z88,Z4843,Z88,Z88⟩,⟨(R Z1144 u88 88),(R Z6098 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6786 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z3333,(R Z7668 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z296,(R Z5328 u20 20),Z296,Z296⟩,⟨Z1359,Z6280,Z1359,Z1359⟩,⟨(R u109 Z2323 109),(R Z6951 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3596,(R Z7799 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z543 76),(R Z5542 u38 38),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2602 113),(R Z7375 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4202⟩,⟨⟨Z934,(R (R Z5855 u48 48) u62 62),Z934,Z934⟩,⟨Z1765,Z6576,Z1765,Z1765⟩,⟨Z2978,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2978,Z2978⟩,(R Z4546 u62 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4887 u42 42) u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R Z6140 u104 104),Z1187,Z1187⟩,⟨(R Z2184 u110 110),(R Z6831 u104 104),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3413,(R Z7709 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z343,(R (R Z5368 u20 20) u48 48),Z343,Z343⟩,⟨Z1406,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1406,Z1406⟩,⟨(R u49 Z2497 49),(R Z7060 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3651,Z7840,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z600 76),(R Z5612 u48 48),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1565 29),(R (R Z6464 u88 88) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u120 Z2667 120),(R (R Z7419 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R (R Z4286 u20 20) u42 42)⟩,⟨⟨Z983,Z5990,Z983,Z983⟩,⟨Z1822,(R Z6614 u104 104),Z1822,Z1822⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7520,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,(R (R Z4615 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4787 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),Z6036,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1852,Z6664,Z1852,Z1852⟩,⟨(R u60 Z3072 60),Z7586,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z181 76),(R Z5240 u42 42),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1286 93),Z6196,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,(R Z6860 u104 104),Z2230,Z2230⟩,⟨Z3496,(R Z7744 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5438 u48 48),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1453 76),Z6364,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u49 Z2527 49),Z7118,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3830⟩,⟨⟨Z767,(R Z5693 u48 48),Z767,Z767⟩,⟨(R (R Z1653 u80 80) u88 88),Z6516,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 Z2775 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4808 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R Z6072 u104 104),Z1111,Z1111⟩,⟨Z1957,(R Z6730 u64 64),Z1957,Z1957⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7646 u88 88),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z247,(R Z5301 u62 62),Z247,Z247⟩,⟨Z1342,(R Z6248 u88 88),Z1342,Z1342⟩,⟨(R u76 Z2275 76),(R (R Z6933 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3546,(R Z7774 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z500 76),(R Z5488 u42 42),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),(R Z6402 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2574,(R Z7269 u104 104),Z2574,Z2574⟩,Z3990⟩,⟨⟨(R Z907 u20 20),(R (R Z5769 u42 42) u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1736 u42 42),Z6552,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7459 u16 16) u80 80),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4853,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z6112 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3351,(R Z7685 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z300,(R Z5334 u20 20),Z300,Z300⟩,⟨Z1368,(R (R Z6296 u16 16) u80 80),Z1368,Z1368⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6974 u88 88) u104 104),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3616,(R Z7803 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5554 u38 38) u48 48),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1528 93),Z6436,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2612 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4219 u38 38)⟩,⟨⟨(R Z959 u20 20),Z5960,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1799,Z6584,Z1799,Z1799⟩,⟨Z2990,(R (R Z7481 u16 16) u80 80),Z2990,Z2990⟩,(R Z4556 u38 38)⟩⟩,⟨⟨⟨Z141,(R Z5193 u20 20),Z141,Z141⟩,⟨(R Z1195 u88 88),Z6148,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,Z6841,Z2189,Z2189⟩,⟨Z3427,Z7715,Z3427,Z3427⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5377 u20 20) u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1410,(R (R Z6328 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u113 Z2508 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R u76 Z607 76),(R (R Z5623 u38 38) u62 62),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6472 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2708 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4306 u20 20) u62 62)⟩,⟨⟨Z988,(R Z5998 u104 104),Z988,Z988⟩,⟨Z1826,(R Z6622 u104 104),Z1826,Z1826⟩,⟨Z3045,Z7533,Z3045,Z3045⟩,(R Z4675 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4792 u20 20) u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z6046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6676,Z1859,Z1859⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7603,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z185 76),(R Z5259 u38 38),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1299 93),Z6210,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,Z6864,Z2236,Z2236⟩,⟨Z3503,Z7748,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5449 u48 48),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),Z6376,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2531 49),Z7138,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3861⟩,⟨⟨(R Z773 u80 80),(R Z5712 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6524,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2780,(R (R Z7444 u16 16) u80 80),Z2780,Z2780⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4817 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z6082,Z1121,Z1121⟩,⟨(R (R Z1972 u104 104) u110 110),Z6741,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3306,(R Z7654 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z277,(R Z5315 u20 20),Z277,Z277⟩,⟨Z1349,Z6258,Z1349,Z1349⟩,⟨(R u76 Z2283 76),(R (R Z6937 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3564,Z7780,Z3564,Z3564⟩⟩,⟨⟨Z512,(R (R Z5501 u48 48) u62 62),Z512,Z512⟩,⟨(R u93 Z1496 93),Z6412,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2578 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4006⟩,⟨⟨Z922,(R (R Z5781 u48 48) u62 62),Z922,Z922⟩,⟨Z1753,Z6560,Z1753,Z1753⟩,⟨(R u49 Z2895 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4862,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,Z6120,Z1158,Z1158⟩,⟨Z2133,Z6812,Z2133,Z2133⟩,⟨Z3359,Z7691,Z3359,Z3359⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z5347 u20 20) u48 48),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1375,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1375,Z1375⟩,⟨Z2467,Z6990,Z2467,Z2467⟩,⟨Z3632,(R (R Z7807 u64 64) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z554,(R Z5572 u48 48),Z554,Z554⟩,⟨(R u93 Z1535 93),Z6444,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2616 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4254 u20 20)⟩,⟨⟨Z968,Z5974,Z968,Z968⟩,⟨(R Z1813 u103 103),Z6596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2994 u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4568⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5198 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1199 u88 88),Z6156,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z6846,Z2209,Z2209⟩,⟨Z3455,(R Z7722 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z354,(R (R (R Z5385 u20 20) u38 38) u48 48),Z354,Z354⟩,⟨Z1414,(R (R Z6336 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u113 Z2512 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3769⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5645 u48 48) u62 62),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1590 93),(R Z6480 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2734,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2734,Z2734⟩,Z4322⟩,⟨⟨Z1023,Z6008,Z1023,Z1023⟩,⟨Z1830,Z6630,Z1830,Z1830⟩,⟨(R Z3049 u124 124),Z7546,(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4703 u48 48) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z6018,Z1031,Z1031⟩,⟨Z1835,Z6644,Z1835,Z1835⟩,⟨(R u60 Z3056 60),Z7553,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z174,Z5211,Z174,Z174⟩,⟨Z1215,(R (R Z6176 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2217,Z6853,Z2217,Z2217⟩,⟨Z3464,Z7735,Z3464,Z3464⟩⟩,⟨⟨Z363,(R (R (R Z5410 u20 20) u48 48) u62 62),Z363,Z363⟩,⟨Z1441,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1441,Z1441⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3795⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5667 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),Z6494,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2768,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2768,Z2768⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z6056 u88 88),Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z6696,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z3205 u110 110),(R Z7637 u88 88),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5275 u62 62),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,Z6224,Z1322,Z1322⟩,⟨Z2241,Z6872,Z2241,Z2241⟩,⟨Z3531,Z7756,Z3531,Z3531⟩⟩,⟨⟨Z455,(R Z5466 u42 42),Z455,Z455⟩,⟨(R u93 Z1485 93),Z6386,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),Z7152,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5736 u42 42) u62 62),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6538 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2820 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z6092,Z1140,Z1140⟩,⟨(R u39 Z1984 39),(R (R Z6783 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3319,(R (R Z7665 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z292,(R Z5321 u20 20),Z292,Z292⟩,⟨Z1356,Z6270,Z1356,Z1356⟩,⟨(R u109 Z2320 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3589,(R Z7786 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z539 76),(R Z5535 u42 42),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z6422,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2589 49),(R Z7362 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4043 u62 62)⟩,⟨⟨Z931,(R (R Z5838 u42 42) u48 48),Z931,Z931⟩,⟨Z1761,(R Z6570 u104 104),Z1761,Z1761⟩,⟨(R u113 Z2934 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4534 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4871 u38 38) u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1172,Z6134,Z1172,Z1172⟩,⟨Z2178,(R Z6822 u88 88),Z2178,Z2178⟩,⟨Z3395,(R Z7704 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z332,(R (R Z5364 u20 20) u38 38),Z332,Z332⟩,⟨Z1394,(R (R Z6314 u16 16) u80 80),Z1394,Z1394⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z7025,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3641,Z7820,Z3641,Z3641⟩⟩,⟨⟨(R u76 Z594 76),(R Z5603 u48 48),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1556 29),(R Z6458 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u120 Z2660 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z4266 u20 20)⟩,⟨⟨Z979,(R Z5984 u88 88),Z979,Z979⟩,⟨Z1819,(R Z6608 u104 104),Z1819,Z1819⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7505 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,(R (R Z4603 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4779 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),(R Z6026 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1846,Z6658,Z1846,Z1846⟩,⟨(R u60 Z3066 60),(R Z7576 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z178 76),(R Z5217 u48 48),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1254,Z6184,Z1254,Z1254⟩,⟨Z2224,(R Z6857 u104 104),Z2224,Z2224⟩,⟨Z3491,(R Z7741 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z372,(R Z5426 u48 48),Z372,Z372⟩,⟨(R u76 Z1447 76),(R Z6356 u88 88),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2524 49),(R (R Z7110 u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3813⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5687 u42 42),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6504 u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u120 Z2772 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4804 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,Z6066,Z1102,Z1102⟩,⟨(R u109 Z1906 109),(R (R Z6716 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z3209 u110 110),(R Z7643 u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5293 u42 42) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,Z6238,Z1329,Z1329⟩,⟨Z2270,(R (R Z6902 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3540,(R Z7770 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u76 Z489 76),(R Z5475 u38 38),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z6394,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3885⟩,⟨⟨Z883,(R (R Z5754 u38 38) u42 42),Z883,Z883⟩,⟨(R (R Z1733 u38 38) u42 42),Z6546,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u120 Z2871 120),(R (R Z7456 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4462 u62 62)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4844 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z6106,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2037 39),(R (R Z6787 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3335,(R Z7671 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z297 u78 78),(R Z5329 u20 20),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,Z6284,Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6952,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3613,(R Z7800 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z544 76),(R Z5544 u42 42),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6430,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2603 113),Z7377,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4210⟩,⟨⟨Z936,Z5954,Z936,Z936⟩,⟨(R u39 Z1770 39),Z6578,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2979,(R (R Z7476 u16 16) u80 80),Z2979,Z2979⟩,(R Z4547 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4889 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,Z6142,Z1191,Z1191⟩,⟨(R Z2185 u110 110),Z6833,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3417,(R Z7710 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z347,(R (R Z5371 u20 20) u62 62),Z347,Z347⟩,⟨Z1407,(R (R Z6322 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u49 Z2505 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3684⟩,⟨⟨(R u76 Z601 76),(R Z5615 u62 62),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6466 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u120 Z2673 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z4290 u20 20)⟩,⟨⟨Z984,Z5992,Z984,Z984⟩,⟨Z1823,(R Z6616 u104 104),Z1823,Z1823⟩,⟨(R u60 Z3009 60),Z7522,(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4651 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4788 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z6038,Z1042,Z1042⟩,⟨Z1853,Z6666,Z1853,Z1853⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7589 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),(R Z5242 u48 48),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),Z6200,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R Z6861 u104 104),Z2232,Z2232⟩,⟨Z3498,(R Z7745 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5441 u62 62),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u76 Z1456 76),Z6366,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u49 Z2528 49),Z7119,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩,⟨⟨Z768,(R Z5696 u62 62),Z768,Z768⟩,⟨(R Z1654 u88 88),Z6518,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2776 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4811 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6074,Z1114,Z1114⟩,⟨Z1960,(R (R Z6733 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7650 u88 88),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z5305 u48 48) u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1344,Z6252,Z1344,Z1344⟩,⟨(R u76 Z2277 76),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3547,(R (R Z7775 u64 64) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z5489 u42 42) u48 48),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),(R Z6404 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,(R (R Z7296 u16 16) u80 80),Z2575,Z2575⟩,Z3994⟩,⟨⟨Z908,(R (R Z5772 u42 42) u62 62),Z908,Z908⟩,⟨(R (R Z1737 u38 38) u42 42),Z6554,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4854 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1149,Z6114,Z1149,Z1149⟩,⟨(R u109 Z2121 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3352,(R (R Z7687 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z308,(R (R Z5335 u20 20) u48 48),Z308,Z308⟩,⟨Z1369,(R (R Z6298 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u109 Z2409 109),(R Z6975 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3618,(R Z7804 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z548 76),(R Z5566 u42 42),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),Z6438,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2613 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4235 u48 48)⟩,⟨⟨(R Z960 u20 20),Z5964,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1800,Z6586,Z1800,Z1800⟩,⟨Z2991,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2991,Z2991⟩,(R Z4563 u42 42)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5194 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1196 u88 88),Z6150,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,Z6842,Z2197,Z2197⟩,⟨Z3428,Z7716,Z3428,Z3428⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5380 u20 20) u62 62),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1411,(R (R Z6330 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u113 Z2509 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩,⟨⟨(R u76 Z611 76),(R (R Z5633 u42 42) u48 48),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1580 93),(R Z6474 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2713 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4308 u20 20) u62 62)⟩,⟨⟨Z1017,(R Z6000 u104 104),Z1017,Z1017⟩,⟨Z1827,(R Z6624 u104 104),Z1827,Z1827⟩,⟨(R (R Z3046 u124 124) u127 127),Z7534,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R Z4686 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4793 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z6048,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6680,Z1860,Z1860⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7605 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z186,(R Z5261 u42 42),Z186,Z186⟩,⟨Z1304,Z6212,Z1304,Z1304⟩,⟨Z2237,Z6865,Z2237,Z2237⟩,⟨Z3505,Z7749,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z408 1),(R Z5455 u38 38),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z6378,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2532 49),Z7139,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3866⟩,⟨⟨(R Z774 u80 80),(R Z5715 u62 62),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6528,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2785,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2785,Z2785⟩,(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z6084,Z1127,Z1127⟩,⟨(R (R Z1974 u104 104) u110 110),Z6743,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u120 Z3310 120),(R Z7655 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z283,(R Z5316 u20 20),Z283,Z283⟩,⟨Z1350,Z6260,Z1350,Z1350⟩,⟨(R u76 Z2286 76),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3572,(R Z7781 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z524,(R Z5516 u48 48),Z524,Z524⟩,⟨(R u93 Z1497 93),Z6414,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2579 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4014 u38 38)⟩,⟨⟨Z923,(R (R (R Z5797 u38 38) u42 42) u48 48),Z923,Z923⟩,⟨Z1755,Z6562,Z1755,Z1755⟩,⟨(R u113 Z2921 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4506 u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4863 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R Z6122 u88 88),Z1161,Z1161⟩,⟨Z2170,Z6813,Z2170,Z2170⟩,⟨Z3373,(R Z7696 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z321,(R (R Z5350 u20 20) u62 62),Z321,Z321⟩,⟨Z1380,(R (R Z6306 u16 16) u80 80),Z1380,Z1380⟩,⟨(R (R Z2482 u104 104) u110 110),Z7004,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3633,(R (R Z7816 u64 64) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z555,(R Z5575 u62 62),Z555,Z555⟩,⟨(R Z1552 u78 78),(R Z6446 u64 64),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2617 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4256 u20 20)⟩,⟨⟨Z969,Z5976,Z969,Z969⟩,⟨(R Z1814 u103 103),(R Z6600 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2995 u124 124),Z7491,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4583 u62 62)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5201 u20 20) u42 42),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1200,Z6158,Z1200,Z1200⟩,⟨(R (R Z2210 u41 41) u47 47),(R Z6847 u64 64),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z3456,Z7730,Z3456,Z3456⟩⟩,⟨⟨Z356,(R (R (R Z5398 u20 20) u42 42) u48 48),Z356,Z356⟩,⟨(R u60 Z1417 60),(R (R Z6340 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2513 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩,⟨⟨(R u76 Z615 76),Z5657,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1591 93),(R Z6482 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z4326⟩,⟨⟨Z1024,Z6010,Z1024,Z1024⟩,⟨Z1831,Z6632,Z1831,Z1831⟩,⟨(R (R Z3050 u124 124) u127 127),Z7547,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R (R Z4704 u48 48) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30580 ok30580)
