import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 1044925280483311652) (lf 57349)) (node (lf 10846892702916925472774) (lf 9298023791147809767454) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035945575395639430) (lf 891797947497889800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205138888510980100) (lf 878296495940796446) (lf 8707908139066776682552) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 117659019165736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 1130531059349127182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930401964) (lf 9076734907762302648328) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 711647915559436422) (lf 589859) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859460773) (lf 8265006131814288850990) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881943) (lf 1130494776941264932) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585662906428) (lf 936826793187901454) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10671546515) (lf 7084360451406527102992) (lf 10671546515) (lf 10671546515)) (node (lf 532541) (lf 963875879145553984) (lf 532541) (lf 532541)) (node (lf 16980353237) (lf 1130531062167699512) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 13288128560) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3514795) (lf 9002947947960004640806) (lf 1204363)) (node (lf 57727112241189) (lf 9298167906335885885470) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 140747891343368) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 9002641686692668473352) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033287691) (lf 107213658587176) (lf 1107999865461932100) (lf 5033287691)) (node (lf 61026049777679) (lf 7822230229749414133804) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027423888) (lf 936833944576983060) (lf 14027423888) (lf 14027423888)) (node (lf 16577896691) (lf 134149814779916) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750796) (lf 963886874261880899) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577355943) (lf 8265096203806836424750) (lf 16577355943) (lf 16577355943)) (node (lf 5973401685) (lf 137999849750566) (lf 5973401685) (lf 5973401685)) (node (lf 17249042656) (lf 9932668948) (lf 17249042656) (lf 17249042656))) (node (node (lf 972878684649324680) (lf 9664266256) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592287) (lf 117653516173384) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 130852286480452) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 135252279214136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 127550328700976) (lf 9463472261)) (node (lf 57728185999369) (lf 783718699374067752) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 85221546950668) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047028777) (lf 134149546344456) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017446539126980612) (lf 918841538044854318) (lf 8560262136579375169606) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1008900880974020652) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135158293) (lf 891797948437413910) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 8707908114877520871436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013707411) (lf 7526983229984559317008) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 918833285130944564) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 1098969578946330662) (lf 680011) (lf 680011)) (node (lf 3416479) (lf 114359276273686) (lf 3416479) (lf 3416479))) (node (node (lf 855771350710796430) (lf 7822176178857304195102) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047669808) (lf 14227767374) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564942040) (lf 1071965573368102982) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473729) (lf 135253218738246) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 891813885987291192) (lf 4764917767)) (node (lf 3154485291) (lf 918826688061177896) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 698139315632504846) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 936823494653018120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 12885426211) (lf 9076870055333542608976) (lf 43432789811215)) (node (lf 31339638579221) (lf 8265105209906579554348) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269854716052) (lf 16845946950) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986913369) (lf 134149948997646) (lf 7986913369) (lf 7986913369))) (node (node (lf 14295670933) (lf 7084324422609508073488) (lf 14295670933) (lf 14295670933)) (node (lf 1548443) (lf 8265105214304626065460) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 138004279394352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326223) (lf 127554355527716) (lf 3326223) (lf 3326223))) (node (node (lf 55528894341157) (lf 7084333437505344225310) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 698136016694919176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1130537660848177232) (lf 1892547) (lf 1892547)) (node (lf 3244363) (lf 134155988795496) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 8560262117887677497380) (lf 155659)) (node (lf 10847144907794593103878) (lf 1134993975838048286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 972862740790706184) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1130537662727225452) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152083120300036) (lf 954849988058832926) (lf 1153055657374416952) (lf 9740205152083120300036)) (node (lf 130303739076749) (lf 6641611587432091074604) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 16845537300) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960527) (lf 9076842994153359736840) (lf 7449960527) (lf 7449960527))) (node (node (lf 783713206178758790) (lf 138546787188803) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 95662746697774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 137999715696676) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 8781587005880947834894) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416376981) (lf 864770298124697616) (lf 12416376981) (lf 12416376981)) (node (lf 8389107765) (lf 7896161332227578953792) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 15838576688) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 7084324435803647606824) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 1130484879725854732) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 6124994647185017716744) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 783720904101576748) (lf 140751984590916) (lf 13624270987)) (node (lf 855780147877691534) (lf 9297969755648862617644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 1130531059751780372) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 738667309266403340) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 1135024762163740739) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287270054) (lf 117659421818926) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510288981) (lf 137999849914406) (lf 6510288981) (lf 6510288981)) (node (lf 17248813248) (lf 134150351650836) (lf 17248813248) (lf 17248813248))) (node (node (lf 1269907) (lf 9664315408) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 14227767368) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 135250333057092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 14496235588) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 1044943972181000240) (lf 11074117765)) (node (lf 101716168335497) (lf 95668786282536) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 936833944040112140) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542568) (lf 1153011673687425032) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743109) (lf 11677491246) (lf 1153040265150922822) (lf 95117487743109)) (node (lf 91880723694654925561987088) (lf 7822338316140471222316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 64327135043605) (lf 1071941933532561430) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 6051207674188580175886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1220629) (lf 6346436645261274316816) (lf 1220629) (lf 1220629)) (node (lf 106115288703145) (lf 1008905279020531764) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 140748629696550) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 17181098006) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 9297915704756752678942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1135030259721961550) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1107994370387132486) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 129756331606096) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 7969885253729721565240) (lf 11208302727)) (node (lf 11745452171) (lf 1008898681950765096) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 747682759824424974) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788191944845590572) (lf 1107960283043233800) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43432789794823) (lf 112161125400648) (lf 9003056061838852423768) (lf 43432789794823)) (node (lf 31339638464533) (lf 9298167914032467279916) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 16846094424) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986683961) (lf 738668408778031118) (lf 7986683961) (lf 7986683961))) (node (node (lf 47830836371475) (lf 7822194185559232315408) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564827) (lf 138550545711156) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 138004682096688) (lf 8389402717) (lf 8389402717)) (node (lf 3178773) (lf 17181212708) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 95668115193886) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 10402988040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1130531064315183192) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 17181802604) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 140748628820006) (lf 1106053)) (node (lf 15503532199) (lf 1008893184392675358) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 1062934733338279944) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1130538762373087342) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907717) (lf 774711505823563816) (lf 1098987168514752580) (lf 9731907717)) (node (lf 1062952877763674252) (lf 7822203208151649861676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 6051171644292049518604) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361898509) (lf 13690830883) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 1135002771931070510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130531060825522212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 8781623034677966864398) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14564139159) (lf 8265006115321614434320) (lf 14564139159) (lf 14564139159)) (node (lf 12953559221) (lf 8265105220901695832128) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 114359611818052) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 2097200) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 972878680487821360) (lf 2483101701)) (node (lf 26940786647049) (lf 7822194198753371848744) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 738675560435449868) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 9127198728) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957195) (lf 107213927022636) (lf 140753998102596) (lf 1140957195)) (node (lf 1071961176664227982) (lf 7822284272944942678060) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 1130537656821645332) (lf 16309199059) (lf 16309199059)) (node (lf 8389566549) (lf 8560117989505461846028) (lf 8389566549) (lf 8389566549))) (node (node (lf 936828446616682632) (lf 15033983072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989973884518550) (lf 864790089333997620) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509781) (lf 1130517866820010022) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 1044916484390289428) (lf 3195139) (lf 3195139))) (node (node (lf 156136825651220) (lf 123154966773776) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564847) (lf 1135030259721961544) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 936857584546742342) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195187) (lf 16375513156) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1044953867785797680) (lf 1006706695)) (node (lf 128105521160357) (lf 8264952085320225423400) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 1130531059214909452) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 74771354484744) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 918841538447507508) (lf 8560262142076933308496) (lf 774698310208405636)) (node (lf 1466419) (lf 954857684640317484) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 11141341222) (lf 134704470319253) (lf 134704470319253)) (node (lf 974963) (lf 9529851918) (lf 974963) (lf 974963))) (node (node (lf 5704425477) (lf 756683907067609104) (lf 5704425477) (lf 5704425477)) (node (lf 516157) (lf 7822338320538517733428) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 10402431024) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 1153035863883120662) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 774706002158518302) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 9298167936022699835476) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 972891879123910736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 17181573200) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 13086818339) (lf 8781587028970692018232) (lf 13355835527)) (node (lf 26941055131685) (lf 8265060171711282511912) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 85221681168398) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 8560181037701221892104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365067) (lf 10939383880) (lf 9076897090125446414440) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 7822230230848925761582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 15973179502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 9076536752677232869390) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237139) (lf 7084333429808762830864) (lf 1237139) (lf 1237139)) (node (lf 2056371) (lf 12885491776) (lf 2056371) (lf 2056371)) (node (lf 761941) (lf 101165472186424) (lf 761941) (lf 761941)) (node (lf 3227927) (lf 114360350015526) (lf 3227927) (lf 3227927))) (node (node (lf 99517413499013) (lf 7896017198347805163550) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 747682759421771784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1130538760896692312) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 17181884534) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 8560181054193896308774) (lf 1597573)) (node (lf 8486285992611741450374) (lf 9298113863140357341214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 1098963530357309448) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 140754334679156) (lf 7986815079) (lf 7986815079))) (node (node (lf 756683911430455428) (lf 810740296400142376) (lf 1044949469739221060) (lf 756683911430455428)) (node (lf 26941189316623) (lf 7084360466799689891884) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 85222083821588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407344877742) (lf 108861046964236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175837705) (lf 116553870327875) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577454265) (lf 963865983540903982) (lf 16577454265) (lf 16577454265)) (node (lf 9076798002144061472918) (lf 1098968479434702884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 9003074035555431710734) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14564139145) (lf 79170072281104) (lf 14564139145) (lf 14564139145)) (node (lf 16980091061) (lf 138551351017536) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 127553751547972) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 118759604551736) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 1107986671322202160) (lf 4630618117)) (node (lf 57727112224777) (lf 9297933724652820332584) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 85221546786828) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 114358336749576) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167521805) (lf 107213927071788) (lf 8781587036667273412678) (lf 5167521805)) (node (lf 26941189365777) (lf 9298023798844391161900) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 1130494776001740822) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 9002902897670079692812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 6346391609265000529936) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 7896071253637961613364) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687700) (lf 1062940781927301158) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260675) (lf 90170020102166) (lf 3260675) (lf 3260675))) (node (node (lf 34636696838159) (lf 6641584558137745408030) (lf 34636696838159) (lf 34636696838159)) (node (lf 11806208975238779568176) (lf 117661435084876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474265) (lf 1044943975603830854) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522875) (lf 118760544075846) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1108013059601662000) (lf 1543626759)) (node (lf 1044936279962468516) (lf 7896071247040891846696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062970472298815690) (lf 1098963530625744908) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 1062924286098276360) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 12080021539) (lf 9003056057440805912656) (lf 918828891447050372)) (node (lf 1466515) (lf 7896161321232462676012) (lf 1466515) (lf 1466515)) (node (lf 990910679573217428) (lf 12349300792) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577880279) (lf 114358739402766) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 92368640737296) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371881738282) (lf 1008905279020580916) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056403) (lf 114359611818032) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 11006410788) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 7895981169550786134046) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130533262801600592) (lf 1876163) (lf 1876163)) (node (lf 3227975) (lf 135254426697816) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 8560262128882793775160) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 11274928168) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197523471) (lf 936833944174329870) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 7969930263337716285448) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 116561319460936) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 864786790799114286) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 16846340214) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 1071934784022118414) (lf 2056435) (lf 2056435))) (node (node (lf 14429708439) (lf 7822203192758487072784) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 7896125303430559924288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 936849887965347896) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 135251071254566) (lf 3473693) (lf 3473693))) (node (node (lf 8412490009117514285188) (lf 7822284265248361283614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 828747552714588168) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149)) (node (lf 3375445) (lf 8707691955289546227748) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 1062939679261229092) (lf 90117)) (node (lf 10847144907794660253730) (lf 86866653675550) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1035945575395639430) (lf 1130512367248523272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 140754334580840) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 864777994370547742) (lf 9003056044246666379320) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 123156577386536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 1071941932995690510) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1153035862943596552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 1335368) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702859460757) (lf 105564793733166) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 90170355744804) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585126035516) (lf 1071934784022282254) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10671546503) (lf 810727102596153360) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 1008911876090347584) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1130533261190987832) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 13959299120) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3539297) (lf 9076734924254977064998) (lf 1597579)) (node (lf 31339370061863) (lf 138549069316126) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 140754333794312) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 78074452492296) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 1008913530189774888) (lf 140751447654468) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 7896017206044386557996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159329734800) (lf 1130517865612050452) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662547) (lf 135249326424076) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605750792) (lf 1008922877850550356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16577454247) (lf 116559910174766) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348809) (lf 828753601303609382) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249042624) (lf 114359142055956) (lf 17249042624) (lf 17249042624))) (node (node (lf 118759605059720) (lf 1134986279256653840) (lf 118759605059720) (lf 118759605059720)) (node (lf 532543) (lf 639048) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 138004682096708) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 17181376568) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 129749620391984) (lf 10000343173)) (node (lf 101716168335525) (lf 7822203205952626606120) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 137998105083916) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 135249057988616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 95668451000366) (lf 8781623065464292442182) (lf 95117487743115)) (node (lf 26941055115281) (lf 11543314476) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327403610181) (lf 936833944711200790) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 9003056020057410568204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161191059) (lf 7822131135164449013776) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 98961281581108) (lf 12953526441) (lf 12953526441)) (node (lf 1558297154291384394) (lf 1130537658029604902) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3449251) (lf 118757322850326) (lf 3449251) (lf 3449251))) (node (node (lf 999886538786652302) (lf 7895963155152276619294) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187618913452080) (lf 1008923970718318670) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214564942032) (lf 1130534361642156102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 17181491270) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 936849882932084792) (lf 4765048839)) (node (lf 11745468587) (lf 92364211814440) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472298815628) (lf 698140415144149006) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941613) (lf 972852292208853000) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 12885450816) (lf 1153052360450097232) (lf 43433863553039)) (node (lf 29140480991253) (lf 117659287601196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 13959913552) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 135249460641806) (lf 7986913337) (lf 7986913337))) (node (node (lf 117110136283269) (lf 774698305577123856) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 117659824472116) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 129752774836272) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 129753378816036) (lf 3408145) (lf 3408145))) (node (node (lf 88255274414894044227608610) (lf 783713201413275678) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 1130481580922486792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1107999867945271376) (lf 1892515) (lf 1892515)) (node (lf 3293515) (lf 135255500439656) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 8707908128071660404772) (lf 548875)) (node (lf 11745435815) (lf 112160789856286) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1099009161364930670) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731907719) (lf 963857187447791646) (lf 936857579513495620) (lf 9731907719)) (node (lf 846771849111306380) (lf 7084333445201925619756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 738675560972320788) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 1153049057083326472) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 963882476215304259) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 963865983540854830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 1153035863346249742) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563860629) (lf 7527136352371890192400) (lf 14563860629) (lf 14563860629)) (node (lf 499757) (lf 8265096213702441074752) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 140754334187576) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 15972810800) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1153052357631524902) (lf 1089541)) (node (lf 57728185999399) (lf 774711499716657192) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 698140415009931276) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 7305586267904576503816) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 878297596391964716) (lf 1099005860212703300) (lf 13624500363)) (node (lf 1071961176664260774) (lf 864785691287486508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151123) (lf 1130533258775068692) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 76970377740300) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 15033172003) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287270038) (lf 123156980039726) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973385289) (lf 891803996086911014) (lf 5973385289) (lf 5973385289)) (node (lf 141304157438144) (lf 135249863294996) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269899) (lf 1134986279256702992) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 1135023662652096584) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 138005219033156) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 15570108484) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 1098987168514752560) (lf 11074183301)) (node (lf 128105521160359) (lf 7084360464600666636328) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947140) (lf 972862741059141644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542568) (lf 7305658325498614562824) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112709673787525) (lf 13087653934) (lf 9003056051943247773766) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 7896125292435443646508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632900) (lf 1130537656955863062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 7674521152677973508110) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3556941843) (lf 6420223621556246741008) (lf 3556941843) (lf 3556941843)) (node (lf 12953526453) (lf 12080185396) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 140754334040102) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 6420241643651337650206) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 16912449614) (lf 140750441922748) (lf 140750441922748)) (node (lf 876645) (lf 1130538759688732742) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 130855843250256) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 7969930289725995352120) (lf 13355786375)) (node (lf 15772016811) (lf 11274879016) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 1130494775464869902) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429720636300764741676) (lf 140746615717896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43433863667727) (lf 112155286896707) (lf 9076843038133824847960) (lf 43433863667727)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 15570526312) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852597337) (lf 7305649321597894688782) (lf 7852597337) (lf 7852597337))) (node (node (lf 1252017190627065862) (lf 94567664025616) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 2056383) (lf 105558351347776) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 134150821412912) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 11140464678) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552453) (lf 7084360459103108497438) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 16845438984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1130533263338471512) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 135255903092846) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 7674674288259443916838) (lf 1138821)) (node (lf 127004935774343) (lf 10603839518) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745223) (lf 1130533257969762312) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008067021611172) (lf 140753461534830) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 92918464454789) (lf 878296496611885096) (lf 1107994367903711300) (lf 92918464454789)) (node (lf 8707709974640019669132) (lf 7895990184446622285868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 85222083657748) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407344877742) (lf 90169349013516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854089) (lf 13690830915) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416606375) (lf 7822338317239982850094) (lf 12416606375) (lf 12416606375)) (node (lf 8191327264458147414166) (lf 1062939682415673380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 1153040261392826382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416360585) (lf 105562780467216) (lf 12416360585) (lf 12416360585)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 138002668585028) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 12348588088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 1044936275599491120) (lf 4630585349)) (node (lf 57727649128485) (lf 7895981175048344272936) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 1130493675819008012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 101164197019656) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005387) (lf 918828887084204067) (lf 7969930297422576746566) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 7896071249239915102252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 140754333892628) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 8707691942095406694412) (lf 8389566517) (lf 8389566517))) (node (node (lf 114358941237388) (lf 16912449603) (lf 114358941237388) (lf 114358941237388)) (node (lf 1515577) (lf 7527136372163099492404) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 1130522264866586662) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 7674737328758622568468) (lf 3219847) (lf 3219847))) (node (node (lf 156136825651212) (lf 138548129792016) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564831) (lf 16912449608) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 1130517868967493702) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 16509747268) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1062968266563715120) (lf 1543577607)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 1062934733606715404) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 891787497708060680) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 98961281540148) (lf 8781623070961850581072) (lf 918813498284261508)) (node (lf 11289920812058490978322) (lf 963864884029276204) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134705007239381) (lf 16845684774) (lf 134705007239381) (lf 134705007239381)) (node (lf 974935) (lf 101164599672846) (lf 974935) (lf 974935))) (node (node (lf 5704687637) (lf 7527028265980833103888) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 8265060178308352278580) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 16844881968) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 91270471270436) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 7527046288075924013086) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 138552693194836) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1130522267685158992) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 127557845188696) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 864770297789153296) (lf 9002947957855609290808) (lf 11208417415)) (node (lf 26941055131661) (lf 112161460944936) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556239) (lf 137998239301646) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 9002902895471056437256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 5235081283) (lf 9003083094431732973676) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 7896017207143898185774) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 16846274670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862694456) (lf 7674593210272011567118) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14429642899) (lf 783705504831881232) (lf 14429642899) (lf 14429642899)) (node (lf 1400987) (lf 1135012667535720512) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 138001057873976) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 118758396592166) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 8264952079822667284510) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1130494775062216712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437)) (node (lf 3244369) (lf 1153012775078117412) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 7969930279830390702118) (lf 1138823)) (node (lf 1384489) (lf 8265105202209998159902) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 1130537656016338952) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 140753998405750) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 92363808899107) (lf 1062963868517138500) (lf 1138699)) (node (lf 61026184060967) (lf 810742495758942252) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632368042000) (lf 137998641954836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1990771) (lf 114358605185036) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 639043) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416508055) (lf 1008901980485697582) (lf 12416508055) (lf 12416508055)) (node (lf 9076798001593970114710) (lf 1107975678689460260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 1153052356020912142) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101165137297544) (lf 954842291477479440) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091053) (lf 112155421147208) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 138004279394372) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 108856349327408) (lf 2483200005)) (node (lf 31339370061833) (lf 7084333443002902364200) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053954476615417994) (lf 137998104920076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 118756383326216) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 13087637548) (lf 9002947965552190685254) (lf 42334217707533)) (node (lf 35737416622121) (lf 918828887084433452) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 85222217875478) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 8560262104693537964044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 6641539514444890226704) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 8265006135112823734324) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 1130533259983028262) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 10066722838) (lf 3293443) (lf 3293443))) (node (node (lf 1288081174635470870) (lf 7084306415907579953182) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11806208975238779568176) (lf 123158993305676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 1130531063107223622) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 1099008059235991600) (lf 2617368583)) (node (lf 1044928033423917192) (lf 8265006128515753967656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990906280989769868) (lf 1130537656284774412) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726059) (lf 7674674271766769500168) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401540) (lf 107215269199936) (lf 9076843033735778336848) (lf 918828891648401540)) (node (lf 1990835) (lf 8265096202707324796972) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834406036) (lf 1269828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 118756785979406) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 9297915697060171284496) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 12080234548) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 138002668585008) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 108862657576996) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 8264916051025648255006) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 138553498501216) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1071971070926241872) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 17181638744) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 1008913528579162128) (lf 8707836081472738623544) (lf 1122313)) (node (lf 59926403915789) (lf 1134999473396236328) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 972862741193359374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598604) (lf 8560226073697495678984) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911371) (lf 117653516124227) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 7527136368864564609070) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 2097307) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 140747018207246) (lf 2056427) (lf 2056427))) (node (node (lf 1237127) (lf 8264925050528321617936) (lf 1237127) (lf 1237127)) (node (lf 1548349) (lf 8265060184905422045248) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130517868027969592) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 17181229094) (lf 3490077) (lf 3490077))) (node (node (lf 8412526037914533249156) (lf 7896071241543333707806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121538) (lf 1130504670667014152) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852630117) (lf 1099005862830047336) (lf 7852630117) (lf 7852630117)) (node (lf 3424597) (lf 9002839860469435924516) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 7969885242734605287460) (lf 90119)) (node (lf 88859811084653856798556166) (lf 954849988058873886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 936833943771676680) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1071986464089030764) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152082650513412) (lf 86866250981406) (lf 9076843020541638803512) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 9298167911833444024360) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 1130534357884059662) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 8560262102494514708488) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206245908618) (lf 589891) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 9298023799943902789678) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 828752501791981604) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088509751603462204) (lf 7674737325460087685134) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14429708439) (lf 810727102998806544) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232471756) (lf 1071957876786708536) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490079) (lf 14496235568) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3162467) (lf 1153035864956862502) (lf 1335443)) (node (lf 26940786663433) (lf 6420241649148895789096) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 698136016963354636) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 6051171642093026263048) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 11275624488) (lf 1044953867785797700) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8264952087519248678956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15034097808) (lf 1130522263658627092) (lf 15034097808) (lf 15034097808)) (node (lf 16443662515) (lf 17181016076) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605734408) (lf 14227767363) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16577257623) (lf 9298113871936450363438) (lf 16577257623) (lf 16577257623)) (node (lf 6510288983) (lf 1130504672680280102) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 118757188632596) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118759605043336) (lf 112159850332176) (lf 118759605043336) (lf 118759605043336)) (node (lf 4228243487) (lf 138546787237960) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 134150821412932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 13288128580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 936857579513495600) (lf 11074084997)) (node (lf 92919941079177) (lf 7895990182247599030312) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 891797947766325260) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 17180983304) (lf 15638249700) (lf 15638249700))) (node (node (lf 112709673787531) (lf 107214061289518) (lf 9002983994349209714758) (lf 112709673787531)) (node (lf 35737416605713) (lf 1135001672419442732) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 1130517865746268182) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 9003074034455920082956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 86871082516496) (lf 14161207443) (lf 14161207443)) (node (lf 1581241) (lf 954862082686779444) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 1107976778201088038) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 127553416003606) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 8264898036627138740254) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 14362001486) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564909264) (lf 1098987171132375110) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522881) (lf 118761215164496) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 972878680487919672) (lf 9597689991)) (node (lf 11611234443) (lf 954855485617012776) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 10403037198) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792429613) (lf 1044909887320522760) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 43432789794827) (lf 1135012667535654947) (lf 1153055658985029712) (lf 43432789794827)) (node (lf 64324987412517) (lf 9298122878036193493036) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 16846028880) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815065) (lf 17181032462) (lf 7986815065) (lf 7986815065))) (node (node (lf 954862087049461892) (lf 7527046280379342618640) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 138004547862576) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 134151425392676) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 7895990176750040891422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 698139315229851656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1130538760359821392) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 17181769832) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 1153049058962374692) (lf 548883)) (node (lf 96218610196615) (lf 954849988058923038) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852103) (lf 1044920334828765192) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1130537662861443182) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454791) (lf 10603749406) (lf 972886377069330500) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 7527055302971760164908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 1130493676355878932) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503516619794991923246) (lf 1153056753664835592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9346855575561) (lf 1008918477656555596) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 1008901980485648430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1130512369127571492) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 8560262105793049591822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376969) (lf 864770298527350800) (lf 12416376969) (lf 12416376969)) (node (lf 8389107757) (lf 116561118134336) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 108862053597252) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 16375513136) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3211625) (lf 891813885987192880) (lf 872488965)) (node (lf 57727112241161) (lf 7527046293573482151976) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1130485979237498892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 90169080578056) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 810742494416699427) (lf 1108013059601662020) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 7527136367765052981292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 1071941933398343700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 828739301813977100) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697043081) (lf 15033720928) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675349635222) (lf 9298167915131978907694) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288969) (lf 1130512369261789222) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 891794094777991188) (lf 3162371) (lf 3162371))) (node (node (lf 156134677839884) (lf 116557896908816) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575599) (lf 14362001480) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 17181139012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 15838576708) (lf 3309873) (lf 3309873)))) (node (node (node (lf 738671712145571973) (lf 3424633) (lf 1071971067906097200) (lf 738671712145571973)) (node (lf 128104447402121) (lf 810740296735686696) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 1130522263121756172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638249640) (lf 7674593206973476683784) (lf 15638249640) (lf 15638249640))) (node (node (lf 112711552868493) (lf 98960878886964) (lf 1153049061244076102) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 112161729380396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 11007123492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 90169483231246) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704425491) (lf 6641584550441164013584) (lf 5704425491) (lf 5704425491)) (node (lf 12416622761) (lf 1135006070465953844) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 101165472088112) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 7674674279463350894614) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 6641602572536254922782) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 117661971955796) (lf 140750441922744) (lf 140750441922744)) (node (lf 827427) (lf 140750777180230) (lf 827427) (lf 827427)) (node (lf 3227973) (lf 134154378182736) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 8560226100085774745656) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1134999473396187176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806735) (lf 85221681004558) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944442740780) (lf 7674737322161552801800) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 81604190059559036492267526) (lf 112163272884296) (lf 1153049062452035672) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 810743595270570030) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 16846225512) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597305) (lf 7969732108252646506510) (lf 7852597305) (lf 7852597305))) (node (node (lf 1252047976952643590) (lf 9297933711458680799248) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1466539) (lf 963875879145504832) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 138005084799024) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 11140628518) (lf 3162391) (lf 3162391))) (node (node (lf 125905692598437) (lf 810734799177547806) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130534362850115672) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 17181818990) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 936839987327434790) (lf 1204357)) (node (lf 11745419399) (lf 1134993975838097438) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 1071941932593037320) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 140754334629998) (lf 1892455) (lf 1892455))) (node (node (lf 11342520453) (lf 783718705078321192) (lf 140750776483908) (lf 11342520453)) (node (lf 1062952877763625100) (lf 8264925065921484406828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 137998641790996) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040935598) (lf 9395634188) (lf 16040935598) (lf 16040935598))) (node (node (lf 44531361898505) (lf 13691805772) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416606359) (lf 8265060175009817395246) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061571222) (lf 1130533259848810532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 1153049057485979662) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 9298023783451228373008) (lf 14563844233) (lf 14563844233)) (node (lf 16980123837) (lf 123158187999296) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 118757658394692) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 108863999754296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1062950674377408560) (lf 1409392645)) (node (lf 31338833158153) (lf 8264916056523206393896) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 747682759690207244) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 9127362568) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489035) (lf 918828892922937388) (lf 8560226107782356140102) (lf 5167489035)) (node (lf 26941189365801) (lf 8265006130714777223212) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309215443) (lf 738675561106538518) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 1062926485121695756) (lf 7852433461) (lf 7852433461))) (node (node (lf 114358941237384) (lf 16913031292) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953542185) (lf 864790089736650804) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272279) (lf 1044926383417786406) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 8560181044298291658772) (lf 3227907) (lf 3227907))) (node (node (lf 1279072875734794252) (lf 6346436652957855711262) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12819226783) (lf 13690847308) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 972886381565771846) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 2097220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 1108004263508508720) (lf 2617319431)) (node (lf 128105521160329) (lf 9297969753449839362088) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510062301325) (lf 1130533258238197772) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960523) (lf 972852292208689160) (lf 7449960523) (lf 7449960523))) (node (node (lf 7527046280383705464964) (lf 963869282075697204) (lf 9002983999846767853648) (lf 7527046280383705464964)) (node (lf 1482931) (lf 1008900880974069804) (lf 1482931) (lf 1482931)) (node (lf 134704738771093) (lf 1269808) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896983) (lf 9530015758) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981059645083369476) (lf 756683907470262288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 108862053597232) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 11006246948) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 774706002561171486) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1044949473161969744) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 130856380121176) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 89619861930000) (lf 9076734934150581715000) (lf 13355901063)) (node (lf 26941055082509) (lf 9298077839840896450600) (lf 26941055082509) (lf 26941055082509)) (node (lf 61029271330887) (lf 891797947900542990) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127590605) (lf 9076689871766028861448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365063) (lf 13086867528) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 8264952088618760306734) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 16846323828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338057388088) (lf 1153012773601722382) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10671546503) (lf 7527055287578597376016) (lf 10671546503) (lf 10671546503)) (node (lf 2056363) (lf 918839882334961728) (lf 2056363) (lf 2056363)) (node (lf 761933) (lf 891813891691561016) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 127554489745446) (lf 3375389) (lf 3375389))) (node (node (lf 6641602578041397330052) (lf 98966650126366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 85221278351368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349)) (node (lf 3277139) (lf 828752495148138532) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8707800042780114944038) (lf 1204359)) (node (lf 26940786663461) (lf 117658348077086) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 1107970729612066824) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 140754334695542) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 92369916067880) (lf 1071971067906097220) (lf 1006739467)) (node (lf 61026184060943) (lf 7527082324569524437036) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556881) (lf 891797948303196180) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986913395) (lf 127552744914956) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 1597518) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577405095) (lf 11677581358) (lf 16577405095) (lf 16577405095)) (node (lf 1777753) (lf 1130538757407031332) (lf 1777753) (lf 1777753)) (node (lf 1720439936224313406) (lf 90169885884436) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118757323341960) (lf 963849490866438160) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 954875276826345544) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 129752774836292) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 130854232637496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 114354578554928) (lf 4630683653)) (node (lf 57728186064937) (lf 783718698971414568) (lf 57728186064937) (lf 57728186064937)) (node (lf 1679437) (lf 828747552983023628) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489029) (lf 864786790463569966) (lf 9076734941847163109446) (lf 5167489029)) (node (lf 26941189333009) (lf 954857684640268332) (lf 26941189333009) (lf 26941189333009)) (node (lf 48933972369429) (lf 85222218039318) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 8707836057283482812428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 7084261372214724771856) (lf 3422740499) (lf 3422740499)) (node (lf 12953526453) (lf 105565196386356) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 1071947981182058534) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 101165136543766) (lf 3326211) (lf 3326211))) (node (node (lf 1288081174635470862) (lf 756691603649003550) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1441187619047702584) (lf 138552156323916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 1062958374113345606) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375425) (lf 129755660517446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 140753461166128) (lf 4764852231)) (node (lf 1044936279962468488) (lf 105564391079976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062963875027697804) (lf 1107970729880502284) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943819) (lf 8707691939896383438856) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 918839882200670272) (lf 8781713142954398154832) (lf 1171471)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 2056260) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 135805928259798) (lf 127552879132686) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12147925125) (lf 6420241635954756255760) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 8265096207105371308084) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 138003205521456) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 114360215797796) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 94568603549726) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 698134917183275016) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130534362313244752) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 129757942218856) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926016521) (lf 9663963152) (lf 9002983986652628320312) (lf 40134926016521)) (node (lf 90671650296583557193433100) (lf 116559507521576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100948774286038799349235726) (lf 1130522263255973902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 8781587002582412951560) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911367) (lf 117660831105096) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 864786791201767470) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 2097403) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 7674674275065304383502) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 95667175669776) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130522266074546232) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 12348489776) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113556504708) (lf 8265006123018195828766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661100425350) (lf 85221278515208) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 891802890871013412) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 8560181053094384680996) (lf 548871)) (node (lf 10847144904496058220550) (lf 10603790366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933166964805) (lf 1130517864806744072) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083120300038) (lf 107212987498526) (lf 9076897063737167347768) (lf 9740205152083120300038)) (node (lf 103915460010125) (lf 138549740404776) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1107970730014720014) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1153040260990173192) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 1597512) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 918829986596061230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 90170355908644) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 8707800029585975410702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659209) (lf 98965710602256) (lf 10134659209) (lf 10134659209)) (node (lf 499765) (lf 1135012667535769664) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 15570108464) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3228003) (lf 8707836071577133973542) (lf 1597587)) (node (lf 57727649128487) (lf 6641602578033813061672) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852041) (lf 698139315498287116) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 8781289765007005958152) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 13087604776) (lf 1098997064119550020) (lf 13624254603)) (node (lf 131403384938639) (lf 98967589650476) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1044920335634071572) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 738667307924226060) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 14362001475) (lf 79724190736521) (lf 79724190736521)) (node (lf 855785096216887446) (lf 8265105211006091182126) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973401673) (lf 91269867536422) (lf 5973401673) (lf 5973401673)) (node (lf 141304157438144) (lf 127553281785876) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302683) (lf 954842291477528592) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 963886874261880904) (lf 516143) (lf 516143)) (node (lf 12986944728738600517712) (lf 138005084799044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 13959299140) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 972886377069330480) (lf 10000375941)) (node (lf 128104447402149) (lf 8264925063722461151272) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 1130512367516958732) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542568) (lf 8707601867903835865096) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552835723) (lf 11677319203) (lf 9076770970644182138950) (lf 112711552835723)) (node (lf 35737416572945) (lf 918828887218683948) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327403610133) (lf 1044920335768289302) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 81373390077966) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7748434236364146507923) (lf 9297870661063897497616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 963869282075738164) (lf 1515689) (lf 1515689)) (node (lf 1810643) (lf 1130538757541249062) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 135249997512726) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459918) (lf 92369580261406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 15033172046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214430691536) (lf 1130537660177088582) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3547567) (lf 127557308317776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 7674737348549831868472) (lf 10134560903)) (node (lf 15772000427) (lf 963862685005971496) (lf 15772000427) (lf 15772000427)) (node (lf 52232238784583) (lf 738675560569667598) (lf 52232238784583) (lf 52232238784583)) (node (lf 68726792233005) (lf 1098953083654275080) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750407) (lf 112155286896675) (lf 8707908156658962727000) (lf 25840603750407)) (node (lf 64324987412501) (lf 123156845821996) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 14496784472) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815033) (lf 6125057700878335901710) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237015) (lf 774698305979777040) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 130852286480432) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 135250937036836) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414891845003001860) (lf 8264925058224903012382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1130484879457419272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1044953871208480856) (lf 1925315) (lf 1925315)) (node (lf 3440973) (lf 135255768875116) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 936839987327270950) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 963857187447881758) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1108016360619688046) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520455) (lf 1134993975838007326) (lf 1044943972181000260) (lf 11342520455)) (node (lf 1062944631225090188) (lf 783720898397323308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 747682760227078164) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040935654) (lf 78074720927756) (lf 16040935654) (lf 16040935654))) (node (node (lf 26939175854093) (lf 1008918479804039244) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 11677532206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1044925283906158628) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 8707836058382994440206) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563860617) (lf 7822284257551779889168) (lf 14563860617) (lf 14563860617)) (node (lf 1024061) (lf 9298113881832055013440) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 138001997414468) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 16509747248) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 936849882931986480) (lf 1409359877)) (node (lf 31339370061861) (lf 774711500119310376) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 10403020812) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 91268592222216) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 94568939323436) (lf 140753058463812) (lf 1155085)) (node (lf 1071961176664260750) (lf 864785691690139692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1098963531162615828) (lf 14430150867) (lf 14430150867)) (node (lf 64329148440629) (lf 7305739392490930634764) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 79724123619464) (lf 15033172035) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287171734) (lf 138550143057966) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691792317210438565960) (lf 936839992360697894) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3187075) (lf 936830091722784788) (lf 3187075) (lf 3187075))) (node (node (lf 156136825323532) (lf 117657408552976) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575583) (lf 1135024762163740744) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 17181925444) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326257) (lf 15972810820) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1098992666072973360) (lf 1105927)) (node (lf 101716168319113) (lf 7822230227550390878248) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 1044920335097200652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638233256) (lf 1153012773199069192) (lf 15638233256) (lf 15638233256))) (node (node (lf 112711552835717) (lf 107214463893556) (lf 1153056757825585222) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 9298077842039919706156) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134704738771155) (lf 16845668388) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 91268994875406) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 7084306408210998558736) (lf 3556941829) (lf 3556941829)) (node (lf 12953526441) (lf 918833285265195060) (lf 12953526441) (lf 12953526441)) (node (lf 1827027) (lf 138001057775664) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 1044917583901917206) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 7084324430306089467934) (lf 352291) (lf 352291)) (node (lf 140750441906360) (lf 123159530176596) (lf 140750441906360) (lf 140750441906360)) (node (lf 876647) (lf 140754334302278) (lf 876647) (lf 876647)) (node (lf 3260741) (lf 135253889826896) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 8707800052675719594040) (lf 11208351879)) (node (lf 1417261) (lf 7822338313941447966760) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 828747553117241358) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 7969885227341442498568) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723237347941498886) (lf 5235081251) (lf 9076897081329353392216) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 810743595673223214) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 15838961772) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 8560027918612425900046) (lf 7852466233) (lf 7852466233))) (node (node (lf 10671546515) (lf 6641611572038928285712) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 1008911876090298432) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 138005219033136) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 108862791794726) (lf 3211543) (lf 3211543))) (node (node (lf 99517145063557) (lf 7822230222052832739358) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 1130493675550572552) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1130537661385048152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178833) (lf 135256305746036) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 7674737338654227218470) (lf 1335429)) (node (lf 15503581351) (lf 116558836432926) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 1130534357481406472) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1130538762775740532) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342585993) (lf 810740295393411107) (lf 972891874627551300) (lf 11342585993)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1130504671472320532) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040902830) (lf 9395798028) (lf 16040902830) (lf 16040902830))) (node (node (lf 44533509398543) (lf 1135019264605519939) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819308711) (lf 112161863598126) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 1071946881670430756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 8781713106670514438158) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14564139157) (lf 918813493921644560) (lf 14564139157) (lf 14564139157)) (node (lf 12685058221) (lf 9298167925027583557696) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 138003205521476) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 114361557975096) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1098979471933243440) (lf 2483134469)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 1130494775330652172) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 108860778528776) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020038157) (lf 918841537910636588) (lf 8707800060372300988486) (lf 3020038157)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 747682760361295894) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 7674737324360576057356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114358941221000) (lf 6198817656675055681552) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 1130531060959739942) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 8560226080294565445652) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 6420223629252828135454) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265105227498765598796) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1130522267014070342) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 114362497499206) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 1062977062656868400) (lf 4764803079)) (node (lf 828755251310133384) (lf 7822284270745919422504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323533) (lf 1071941932861472780) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1044909887320358920) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 1008913530995081268) (lf 9076770976141740277840) (lf 918828891648401546)) (node (lf 12148170899) (lf 11543363628) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854716114) (lf 2056240) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986798679) (lf 108861181181966) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 8264898028930557345808) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 963869282075787316) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 138001997414448) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 101166076067876) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 7822194193255813709854) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 9298167937122211463254) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130531063778312272) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 134154915053656) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 107212047974416) (lf 1153035866164822072) (lf 13356032135)) (node (lf 59926672416805) (lf 1008898681950814248) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232104501263) (lf 1130512367651176462) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127590573) (lf 1153030365385375752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 116553870278723) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025331) (lf 98967723868206) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 16510050422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 936826793187737614) (lf 2072827) (lf 2072827))) (node (node (lf 1302679) (lf 783705505234534416) (lf 1302679) (lf 1302679)) (node (lf 2056347) (lf 7822338327135587500096) (lf 2056347) (lf 2056347)) (node (lf 1024093) (lf 1130512370469748792) (lf 1024093) (lf 1024093)) (node (lf 3391773) (lf 130853024677926) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113757855906) (lf 7527136360068471586846) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 137997836484616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 1071984265065775208) (lf 7047258181) (lf 7047258181)) (node (lf 3342675) (lf 1062939679261065252) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 8781587019075087368230) (lf 1597575)) (node (lf 22542605918217) (lf 123155906297886) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 1130538755527983112) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 76974940848136) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033271307) (lf 92363809120296) (lf 1098992666072973380) (lf 5033271307)) (node (lf 61026049810447) (lf 810742496161595436) (lf 61026049810447) (lf 61026049810447)) (node (lf 15034097868) (lf 1130512368053829652) (lf 15034097868) (lf 15034097868)) (node (lf 7986896979) (lf 129751768203276) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398537) (lf 138546787237955) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405079) (lf 7896161322331974303790) (lf 16577405079) (lf 16577405079)) (node (lf 53332287348821) (lf 91269867372582) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224555201) (lf 9932505108) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118759605059732) (lf 1008885487811231760) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592303) (lf 13690830920) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 138004547862596) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 134152767569976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 118753161936944) (lf 4630814725)) (node (lf 57727649128457) (lf 7527055300772736909352) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 1130504670935449612) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841))) (node (node (lf 5167751181) (lf 107214061240366) (lf 1153035867104346182) (lf 5167751181)) (node (lf 35737416622097) (lf 963864884029227052) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 137998776172566) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 9002983962463372509196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 711647910793822224) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 9298023803242437673012) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 1130534359494672422) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 756691604051656734) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702576) (lf 963886874261880910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764496) (lf 1130533262130511942) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 134153707094086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 140753863868464) (lf 2617434119)) (node (lf 1044936279962452104) (lf 9298023796645367906344) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132620) (lf 1130538755796418572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 891787497708224520) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 105558351306816) (lf 9003074071839315427408) (lf 25840603766799)) (node (lf 31339638579237) (lf 9298113870836938735660) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 13288824902) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913385) (lf 130851414065166) (lf 7986913385) (lf 7986913385))) (node (node (lf 14295408773) (lf 6641602564839673528336) (lf 14295408773) (lf 14295408773)) (node (lf 1548459) (lf 116560312827956) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 127553751547952) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 118758262374436) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338053) (lf 9297933719155262193694) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1098992668690514000) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 130857453863016) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740061023700435124228) (lf 9664225296) (lf 9076770962947600744504) (lf 9740061023700435124228)) (node (lf 90673421184014633310388236) (lf 9298113868637915480104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465358) (lf 1044920335231418382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 9002947931467330224136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6420178585566483398790) (lf 123158389325896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025301) (lf 7896071250339426730030) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 747687708499165220) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436585663037500) (lf 1153022669206519822) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1761431) (lf 9297942718657935556624) (lf 1761431) (lf 1761431)) (node (lf 4362575917) (lf 954868679756595264) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1044936279022436408) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 557104) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 137997836648456) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693605) (lf 1108013062084804712) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 972867685371641892) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p33755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15402b9018a3fb081c8fdc6970e9947e60a284fb097147de31b868ea3eb0a5c34a51f381061e2e3c591f190a61d3a3d5c84b0f5547be321820523db1a5c41551e590a21e9a8edd1db23ca020a8f5c3d507e647a604191e78faa4796428874ca3c700740108100a3c31b7c6b751df8996216c3fdc84f0ff547762f786f90d4e15828edc1cd0f26081a8ecc62b0c8d475e007878910a21cb242bc39f07751d0642b8741103216a2426c64114b91d0e3a1884c87cf0f4c1f351d590a21f528e9d1d323aa3dd410e8f60a3ab08cc1138f52a3a73d547c382211ed547462a6855f08b5473e0e581e4a39b0aa4349420d841a1a4a37fc3890dfd472e3158644a3831be48e051c999ee339c3728ceaa38f0f4c2fb841b07cd47163ac878ca3873f3c7e386e51f8947063518560a37f0ba42fc803b03cd3a3e747811d021e3b62747ce8f022e3a6a06dc6c10e1d035e06b801301b5448e1d99122a36746cc2d451bd874a03ac0de51bb8d7a1ae42f751b98da61c528dbc38d0cce1c0a8dac5ab23670efc399c81f10421f0a0e2c1a703891c462c18710879f074c022861105fa093c0fd43cd879e0d6c1e64731801e1ccc398465d8cba10ea201c075080541662d590558e3640e6881881688070f6c2878639080540ce82890330dd24162818d03920621b9c82a50398de21b9481c51b1848e19228d5c057023246ac7c051af8bf207928d5c11900aa013c8d551ad9dba3b6c3788ed28f230f6c3c851aba31a3daa8d4c32b0a2a0b542578164a34f0b6c1bc51a58afe117a86bc2d5065141b686b906b20da1b9483a50d7a1ae434437490daa1af1bc437390d687fb0f6c1fe51a384c60a2a41fc851107d32166428c830ac146868cf882c8fa320543e8519f90a61e2a1fec50507f9467631791948f231414200473f8e7e1e428cdc029015b06ac0565199815204028cbc3db07f946561ed83fea32718f4155518d87b646328c8c12118d9462e0f580288eff462c3bf511d8d0e0aba3c1c47d0e8a1e0a3f6d11d0fd9463e32b868ea31b18f41ff518b90ca205a8c4c15902be00a28c3c263055d46162bf84d8a3070f6c201518187b618f4201517f8f9a1d6642587588fd721943f547cf82aa1f3c3b5c8430ed520e64258838a2fb1a84361517b8dee1c428bcc8530f9545de40b87ff90ca1ffa8bac77710311d163a287ec8f3f21643cf5173a2222062402c821100945c63a18802a2df1f4440a878e900f1f2c42988068e971f2c429882c8243069c0d58100820f1274241810702421d2a431c6951f151e961d183a715f11d2e4d08ba3161e038c2cb83a70d161c6c431886b0e961d143de88550f4a1fb423f853f22de2dc415f82a306a60efa8b7c71f176645b487f8b4aa2db1acc1c48700a2d7195c33e51698f66213c42d51678c661a3a8b2c2630555458e3168644a2c3182436285df0c89457e8af86eb0dda3e628afcf9b0dde3f4a8aec6e91fc5193e3728fa08c9b19342e9864e8e8f3e7c7eb86f11fc10486090871f020e12742de85b50e8d456e2ef85e50d1d45662e985d50d1d455e3b1885ea29706cc38180af0cc619b28a4c74b10c61c6a3c2c62b0c991d1e5d18bb30b2e0e3c891914b140e0ea40de877f0f0a1d2c3a3885510da449489d871916960cf48a451558e32454e8818854a2a3219c8a7d111227545361c983c4a2770e1c89d5147869e0f1287fc34b21fd450e198836d056507660eb81d906f104865b88107093a0e040909143229a098c5d18a6b0b2e0e8c89b8b4b066e0ef43de874b10c61c6c3438f8d84160aaa39bd14f077904862bd85b50b7a12740838723228e3e3438487071342048405780b7158619b613182908243335437b843d09063a5422885611efe1a8c7c485fd07a6335437e86f7024219b4561883904c60a3439b83790c221f3417c86c909760f8a090c381134202dc1d183bf0f821d143b2812101ba071c8a5514fa1f21c6a8a3c6ab228245348a386eb1f0945364d082c51585451e8a38f86a29726845d180e1140d452637186e11f31451e35586f71f0a1bbc3708f7d1f1e18b4326864504961754303868f0e2645161af82aaa2870b1c4d051418dee0e6c33c8712a27f1b8436f8fd2a27b019404c8013020144ee2bb86b30e0144e63df877790b21dda89bc39704c607a489a8457051944d60f48397051521de1ee83df0ac121d643b8875005144ce0d8870102921aac26d513185aa44be131839706f144b62bb81b0a25744443df5129933203ac49f5127868e068a892c5770e01448e0d38177038944863048644a23f1e2434bc8510f25041e24e89a10766041a34ac6950bba1a5a083c39d1746281c0708599037a1e143a3886d020d209615f83be820f0e7438d868b07622c3a082c1050036041a3e2c86f07761d263a487c48e5f1cbc41285d0a23b2124435511b8e360a8c435911990921e9288bc59b0e35445609f8028838f069c0e35113895e136a888c85910ad443e0de910d8f7a442e432877ea21306f4883c86d220b20843c2510390ca218a880c3c506ba0ca21a4c34921ff0e441e250fd872e0a3287dc3bf21f3218c43287bc8ef70e7c1c082b7077e02dc3e181b30ec71d1c3bd43c3816e06cc090877710b21d8a1e0c58b0b550d461e18351078143de2b58381036116be2c783a1037516b62d7853b0b5943d633083730ac1) (ReplayFast.packedGroup 6 0x213c802840f201121663ee879d0409214e31b821890a3214480284051ffd214620c840d1ff91dae3b5800e909f10942069006909718bc8c148498c1a491a421c63b242903b602d80ec905308a48fe43c387160f0a413c61d23dd20862f992ae8a0318cc280481f8df643d23a3d15f0e8d2056028929690270154929481180c649aa3a9c3d50ea5203e36f90789017072c8d740db8dee036a404c5932371078e0e581e283cf072c0f343e387a60f8a1f2c3d307c90fae1e983ea841307341044201839a08021fac3d507e908160e682048407073410143f187aa0fc21fbc3d507ed1f1e20f923a8f0f1f1c3c3477d8f8e1df23b3c7c70ecd1f8641087e08f77208440f473d8f761cf23d7c7bb0f5d1d863dd87608eab1eec3aa4739902a1ce239dc8150e751f6e40a87da8eb720543ad47e990921fa23efc8490fbd1d9642487648f67213c3d947b790b21eda1acc85906b11f8e43287e28f63210c3d84433909610ca3f9c84b0fe50b4e42982d28eaf214c3ab472d90a21cb22e8c8290ba11fde41385d08a87204c2a147f5901e150a3f1c8090a851f8640885428f6f202c2a144ad8fee12b23d8c7f5095910ce3f084328e731f8c21943598f6e0d62169c7b105a5003e39c800e8e6b1cd4007472d8e5a003a39dc73b001d1cf639e800ea48b1c1c3069244a57f18a4031846b07e5138602e84e0a45314c4914525580c64952197c3db065d494620a925086230f6c18841e58bfe07928fcc3df23f1421e03190868cbb0f7432e47118dee1c428dec599237946fe11b91bea29b0eb48a643fd80ea0ff23c8c0750f21051e0d481468d531be4354426d83ae09b210cc1d5043110ee1ee843a83fb074c0fe41fb83a607ea0fbc1d303ed07e60e981f88cc31bec330470f8dee1c3a386c6f70e1912e61ef84b883eb074c0fa41c3834e070a0e4c1a7039107060d381c08e271bdc3895125871e44928a0c58322813b9e02e80631dcd4af61b6836706514aee01485e10431172e0b78028852b172c346428f851e0d7c14a52b98292067a91dc03d247547be11391eea56f01ac95ac63523294ace1ed8503065d4ac632b867aa2630ec4898479d8f761e72957c23d0c854ab6115929c86270c4c1bc52ab8c661b728f7c1cd053647ba954d1ed0c8541662c690589007150c40184f2a54f492c32152258c72489291dc3d30bee48ea952d13907714a661ea9298a54701dc8c052a182861582280c5010db94a7e0e682a104090fa61e983e8840f0734103529d839a1874103529b821a020a92ec60d24b94a6627383f4a4930734924480d8a86200e401884f10194a5e30e9252a52b01c48c152938bee185c32152918232020a947c6a1251b18ec36e528b8cae1c1c33d48338eaa20cc321528990661d52943c13b02d914368fd807e8a131434284527180ea49c2918c05f2461002600480eea50b18bc1ffc3db00d60ffa41bc853106d1d76428875c9083212c420528384f217f42249272a45f015c09d922ea5031e4c165527f852e0b2a917c4ef245e4952167c1cd059d1ed643287b506b1494e0e6822524a519a632986688113181c04444e18c4211e41f944dd89ba151c270527d8c12476293dc3f324f303bc3af87d8a3cb18b432342cf840a0b3c3c9d1e50f2549de32585d70db949d61d5832706ba0f123b6c8510ed949ce329866aa4e318bc3c8526f8bc2178c014526d852e040a935c3d50ea64954926d24d0fb514262848560a4d305fc0d1525180ae4942933c6a506f10c86190832306f149660e6805524b1022632b867e810f021c0008088a4cb0a6c346526387a600cc1f452618c561a4a923d2470e0e098c89a8684a4bf490c33d525d8d421c1c36151f18eee1e023e5d1f10f95496e0198518a4b3189c10352578d421b7292ac1cd0c52081a8fec1cd23fa021a929c299040949461ea862509ca0fd23eac7d510a21d34042524fa2f21f5a926c8150f3514062f2869889f7140427d8560a4974754415524985360812923c707248b19f4921c5e50d8514661e9860109860fa228bc5170a9e1462920c077231948fe299923d895e145291dc4c507d11d4e31284ef07e9100640a8752865f18e40358400865b0cb41b2832ea47301040939218a46f182432551bf839646fa919c1cd246503b60e68299040a03b491ac7970ebf212c3af52338c3a017c10343fb87b60fea918c1cd0276081c917c16d0f321dce4218772862301c41ff430d86220d74186522d8e3248ae88381baa45315e42ce85bea44f05e42d08514a44b140c1fd46cd83a601240fa46c78742163c8d946858d9a175c36346818d0a175434047a190921e82911c6b30d6a2e3a910c6570d21487e05180d0a43b15f4391521b87620c9a2f6c5ed00513b0e2e985d50d2120ce3dd88329d773b0c75f86ed1d753b0e37886ef1d8507960e5803704f6079290cc0a301a9171e37b87248b8b171c2a285c48f730d643e387b8a42f174c34852158dba0c94289431f863e144a909c59f0b7d484605180d2a41f06ac069503381460402818d031206548360eb82650051377e36f8ddea3d7015c8f5520b8c561a3a904c3ad078943be14b8692a10f18a41f9c3d507e541fe84386ed0dd641fa843d0870de243ba903c6350d1d48161ea806307e9480e16a8378a0f31b8c3709078a4030d841b9828aa3ff075431b85eea033)) (q (ReplayFast.packedGroup 6 0x135c3338ac307c22b729bfca0b176a2ef45aa859922760ea442a91030e361a1c34582af162d4df604b812ea6f7199c2b991b710ba1fa405f844ea6f30d0c3264ec193ba282c05f93790c82282c4ee8e2b072a1a047608a22a6f3282c4ee871f0d02288c3208ec0a6ef2a5c0758ad6a6eb2f2c0758b2ea6e7182c0fb537195ae02fc5da536f8d022b5c5da8bcb26db02fc760c6671d813d2e0758a489c9701d48cb4e2b87560d141e44e299e9638ac03180611c5138ae7a58e4b00be38aa7a5c05300aa015c7a5536b8c0a4c1a9b4c60b26cf01140fc5365845e4c1a9b1c051022601fa9b0d3050f16021a88ac06d22294d7e3148204a6bb4c1c08c91f2a6b700c408c91f3268546ae04291ab010d4d6630e93578bf2190a9aac07125694d4e09b89529dd3132477447f588fe1d143fa485380de214a9a8c61d00a21d349a7c697040d4d3603a8514a69701240fc532f80964cba0e3c5a1038d4d2630591d8a68f012c308830503f54d162de812f09454d0e2fc9306a6830eac87f533f8c36105c018933d8bf24cd299dc03301094ce62f285d50d914cde2fc861725ca4c1a94dc02d00a24a6a99ac833010513f627e84f90ac14cce2fb9330a54f185c23492a6a6630fa41f3856d0952113c3f487f4a493188c924532f84a2182c996c2fb03f54cae31188128c070bac301532980ea4672993c43d263f18141f3410d8c4600b4086931e8c07180c0f352cd8c0a4b32992c621005a046c23491eaa6470b5419553218c5e0c4298fc2a1263b020c98dd1fb04094c6610d864c8c9718c4305864aa62f18bc32553158c62192a989c63d04314c463108057005a11a408d930f87e6479e8f38080a61b103c3214f39880a3ce2985c44514c14a9e95383f2a6134b9c1f3526d80ca049c051926ca60f00dc13a91cea60b00f417481e6a607017c10353018a0a4b4a97fc61103f54bf616a83b106554bee2a28514a5f3174c8ca52f7872e19b297ac0cd08b94bce0b09112a5e305cc0a352ef844e0a6451e52e5a33e4b92976c54f0b7d4bae01f860525d20ba43e9873f03cd4ba626283e8a5cf45e4972c82d0c850b3e02d82990c3a0b3a971c21903f644c40fc52e186ce0a4296fc04503e94b76199819ea47300fc2fc8643105a45e48cf83e7239e10f413792389e3b187478e44638c3a08b4102445d88ba152423148598c52018c14d846910b149b631480630d2e49b41024853854e214a962d2c51dd94b6e1d9832aa533186c416882b22f247548e3848907e5196e0309298850b0d141e2426d850a196c13643c787560f1a965c039088a4b2a96cc5a90f6e2062965c4990fe21fbc8bc91d5259549e602e84e1053a49e2964c2d5060d4ab631d8218a52f09ac2f75253828e00a2927c29d12ed491e2ee867a84db029413652359ffe3bb28bfc5fd013a00e413c80c122fe0f9a90ac54f09b147be3159008a3db110c8e351af9ec21bc47ab50098c0e191a7b2c05f25593d4e3f187749e73016c8d74f1da3da4b02777c4c9174d056e0ad81469ddb00e491a4ee98c020fa2766c5f7104d3b2614c820490cb0d6c19847358e6a03ba428c29910c90cbe7668eed033206549698851065e01047ae8ee91d92025c7ad846b1dde18c491b830d1e393bbe7ae846b1eae3d4c92392149d9306647ae8ec91eb611ac7ab8f53248e4a5a774c19900823d747ad846b1dd23ce404b8f5714c63bbc7b04f3980d201747ae846b0132086c7b0861b07e6475441592af1eb13ba60cc8ee89ddf08f47aa4eeda0123b32774cee91eb93bae1d981c09dd33d5c7b08f530456187402d82070f361f6c95f8f5a90a321447ae4ec9849a01a404c4ea78c5a495a748c1d5005223be16c8146865f3b347498f5d23de0cbc0ca88511d4e4b4c7ac8f39013a00e422292c907a601645d088ef11e2266447a809101163d9450181691eb61cb439e87c90fba4b2a5cec4c9173926762e483e690a34b4c9298f5a8e6b1d7c39a432fa3de3d7442890091d223ba47648eed065e3bac03084e7249e3bbc7ae88511339493e01c861b246a212e92783f4865f01ac425832f1ddd466e2a885bea0134b4c7ae885123de3ce47ad8f5f200311ac2738ba09fff1fcc3e6485190a201ac42590011ffe106c804499d9dda47bc76492d11dd6139c7ae8ea702662672778c7870a850cbe19786e51de13c765a18f1d1ead3d960e1854f23353c7678e82ed1ec94b5e2cf81c2a5ab027439852d380d6465a968c06b1095466e0e081c306ca0d9c2a8814723354b3e21b80ac9a1b342c6868560a2870ec48a1473b8e761e6a966c44507cd4b2e1f385c907e54b262358f5a9d4f3b3408b81111d4d4b163a592aea3db47b49575001884a106480051efa3de4b12963d2af0bee00f4416917907d14b160c68f56a587186c1f952c180b60a6430e8204a55f17dc32151ef831e47ba94bd08724d7493492a5253880a3d628f7d1ef1eb948ee303864485c309cc1708358a3df47bc03391971ebe3b344288f5b08d62e842728f672476298c1928f53248f088c7aa523b8436093490a51ef831e47ba91ac445238d48567668f5b1ea63d548fec05d0c520a6442cc859210d47be7af86f11ec146e67b0840f1eb546be95f8629053221628afd15b0db943d68ac91caa0f3456c95550078b3e071a802d1590c893ff6315918e90cb03bc91a8204909f) (ReplayFast.packedGroup 6 0x22ac4548028a82b09dc618541383aa06a40d59413043608fc5ee8045005217640fc5413835606a4620861703aa503c01483db0bb231140fc840909c209143218c2517ba20c401980570802020ca08c10b0241503e620802b008a2f74211940d8c8620c4200940b8356069c04393630216040461240db8b020e6406d41f785fa07daa04c0bf0365501e105834704b950160eb81d50551500e2c6856b0f6d0ac618282b0a80309a415753ff87ba11629fec6bb0d7e17ba88dc26101c6446a9fdc3b327e54fe62ef85d30d914fde2b593e8a7eb0ecc0bb81c0a7e716840bc81c4a2370ae41d3868b2235060e1d9818303814fc62b593e922ea16a29f7c48f0b164fb62b593e922ea16aa3b3c76710454fae2ab85510a290d4e0de82838efe16a213fc28306a609fa9f4c38b016e06ca9f3d0991cf6102c85a516984160ab2179d16905e50ac630881fc841f0d1c1078256855b0ac41b382aca75b16549d653e589521f8a9f1c20b06594f868e084b8a7bf0ec49eec20b257b4af41554f198c1607f2379c7191e320cdc37944f38da613ca151c68b05454f6e2ce85350b7d2eae35986b5175540de81b8eaf1fe94f262be93c8a7b30eb415553d78ad245b29eac3ad228d4f4e1ca871f1c554f461ca871f07954f3e15590790651445e1d49116a79b14dc2e2538b82924e2a9e5c3ad21fd4f2638f917aa78f0bfc36246a78d4e12e288ec0dd22394f1630781f69c4f15e4713435786ae0bc237fc6b30dfd4f0e3198690a78307dc308860f0e2546de2b991b6a77f0d5c13882f0889f10c422744f38952148427953bd842a486a9ddc091026d4ee61d193938b264e4a9dbc6ab22494ed636993b387461c6242bc33510ad0a161d58284a76307a416b8306a75f165488193ad87524e4a8aac59507521b4c8aa90e6a757059c95c53a9893a15ec2df53a381924e8a9d3c1e9060d4e963188644a747030c01453a185aa0c2a9cfc6cf02ce0cb2895d12b0e054e762be870ea73710c422553998a6a17129cbc4b3028d4e5609682908ffb1df43fe53938da61c629c8c59901d606fa9c7c1e906113b161c98ec4a71b12bc28946f38d6a1bca9c5c6ab06154e2616785c4a70f167429a85c0a337466c22f5385871e1c0a9c1c161061515be2b7916ca703167c891537f874e0ea44f1537b872a3b1275ec3b51d794dde29285aca2130ea488487188fdb18e41fd447b8fda11ea9bac597086211fa9b8c0af0cc60a429b7c68b0e354db6303867b0bba19128b0cf0f1fd9197e53c868b149111fe38d87ed08fd02ae14880ab0cbe10ea0dac1b5029213728afc36d051943ce2b786b10e01439e3589124a0f7052426c505396460f845875027a2a61c0278cc74310d13c5e3f0886c9e1f2e8c3458b0e9d8b0eb41e544f5875a0aba267c4cf0ac10b961f784f485030b941404e278b3a389a75fc42f08993af607c90069d6714dc2bc85c09c4f14c42e04e2181f20aba167c2cf0b7a416a217c7e90ef10b3e241849d075638849a08e27200e416c38f85bb0b6a0d141e2835d06c20d8c1c9835f26fe10bc34083b702163acc76288551d7e199c83d90e720a63c3c11e86e7059e3f9c81380bf1d7a0c9409681a29d7f440c8858ad713ba16641d48ebf0e3644749bb4ec58ae646dc8b68aa69d672f2c5118bb30b320ea4759816702fe2f641f786d30e3213d4402c80510d93ace0d18fd3012e43ca217c42f1d662ecc293852b17b22f4c0bf84af0a260cac760c1a31d7718e41ff4eb3a6f62b0c55389dd0a4e44ec1d4859b15c621540bf910306563ac63678718885f10bc21885611746149c2958bc5095e2f02757c61103ed3ab621d85609c4f0eac71383930509389e24e8e21025204ac713905b0b6a16ec38f85bd01ba4d041d586811d660d0c12e825f078a08441ae83111d82448c7628ebb1d5e3ac475684091e313b169b880bf1e2e16647624ec18d0a18440fe86c500961a8c26c4eb3a0b61c7c34080dd0756448c1a281a3078a05fc1ae8eb322be3b0419c8641154e4db45b44ec1946e2a1c54080bf0cce149c75e4eb38d023c647608a371d662a1a78ccac317663ace05f86671d653b061d586411d824dbc78c8eb0a2bf29ac19c8b4aa1e719045434e279c4e416e1a283cc9e23012c0fa4e27893a1c7c2da8bbd0aee0d145da859701ba0eac1e2835d07222d54788916c9c430eac24e9379079a0f142de871f0b7616d4326835d06f60d7c1c883931c4e0374094812b264238845da8bbd16aa44ec2cb8f1190aa442c8818ebf2246282a75fc3a91d7d388606e91610d023c4471093711e33166405f8ec595d62a9c89d83a910aa442c8818ebf837e1c6475cc1670d9e0caa710cec51e32199c5618aa70d663afc71084151d713c665e585990aea0ea40d181a502ce05240df91f103693b167598ebd0dde3b12788d1611e22448c4fa4f118d023c4278bc0bf13b93c46788820b064e0ca4155817f0c5a457a788d1230d2a27a45098f1113b9389e8b0849d0d02120c803937d015e04b49bf8f030d2a389c4f48a1313ba27d4788ca230d16199c35990f29c4f389c34a8af7154e2da45ad80eb0d16199c78b4f0384160aa2713c6951c4e2b5c58e8bcb0cce1acc82d90f3053a3c62713c6950b3210c49c08bb3165e4dd43458f111e06108471353818ae645b442a885d0fc61fa4253844d089e))) (q (q (ReplayFast.packedGroup 6 0x27e2a6855f110215542ad881f06e60da445582ab03ca086c1668231047e08ec23082af0056005c00c83610522046425f8ceb013e11249908d8c813f09e44b2809f1a0e36343059316813f09e40d389d30bfa4a0c41d883d0eb61f443d7809f07d512fe25f8d990bfa4a0c224840b0d3720ec3e883e6897f18841ea82790ca618c425f8d051ae2182c2fe9283089217bc41a88b30d361cba25fc63106de156c18d831d097e182c702c5ef118307dc35444bf8aaa0fb42ad851b1a0e32d468d844909de2b2a166c8c117ba09e41b08373052222041b488ab055e33c4015855f0a9a06ac0d3846117fa17f49418449107620f44e9875b0fa21ebc1f58101013f15c406e8297021603041668ac7013e0e841c08599037a1e043bb87b7097e06c2460c36106e60a44440836911560abc2af854d008a1184a0a88c1025622e456648c18356069c1b983691156040415747ad89920bbc55041e586e60da445582af052e22041b082910356069c3d68e05005623040f28bdd008a3104a0a8c310bfa0b2c8e7940fa33e1ea20f2c27905961ea441b919f250607945fe80451a0d23062af854d18ae305413c84611b421124516809312c91eb64558297110200ac3d69415118217fc8e7878d0f560b2c1b9836928220aba3d6c37306d222ac15582af11020d84148855f0a9a06ac0d384610f5a381608581008f5b012c14b802b1c0a503ca09941904f20b2c3d6840100fd506e65e831b1ae15066620840b2831504e041874f0e9a1d448bc91d50f560b2c13c8c41184e17f47748c592826313c1238631246d503e62b8da104f211241058a2c9c0b015ca0c940f1c0a3702a0cce051889503e13c82cb0f5220dc9418d8d1c0b18f418848c1a82a30c468b811905961ea441b92831a0d22ae46088ab199937ce2c78352951b0464015855f0aaa15342ad936300fe319c02b93211a1922ae54688c11156086ca168231046608643188c0c915722ac4608cf1282a07943c687ab1a7206ac0d3810918c936f66b1812e91572a341b08373052222044608cf1282a15342aa855f0ab6207c0158c3117ba17fc11891cf0f121a5c6de88ab186a015492448ab8ca630c42ff802b0462473c8cf882d0f1e10043c481cb002e00641b0836f1be6313c318824b187a31041e988ab0e5e1a6c2f7860918b20c241758aa6915718846229321115537ce30b8643084631026dec36106e60a440d581a7287a2892546ca8d185d30460d581a728492a362a6855f110211841b08373052223046788653282a06ac0d38c11151a17fc0f2878d10721eac941866b117234e4a128c709a730a7408782ca951b06ac0d38d0708922a34516829d012603fc6334c11982236f46834c11843608cc10e8d39089236646088d2698a7042464248c1918233c2608c631043123062a6855f08c22204022802b06c20dcc1488c1118a631045ee85fd118230d410c86150c62313c11f940e918308944604c5384f2314c6dec4491a732a343458ac698a709e45fe8c531a4e08643188d99047e28da629c29b044a2892608c04b008a00ac10d81ef182209e46298bfd023234e4693829b0c4601541658793040934e610d8243048e35c46cc86171a7220846ced289235534e61b4836f082e10ac6c68d95230218f43c88d138a060caa629c279089217f49418a8d153a20ec14d87d107ce0fac0a98c8f17ca091c2118ca69823086c022802b18822f742fe88c1186a091c6278617281d23060d581a70536188c02a82050f36100408488aba6c63092440c36106e60a440d48369035650c445581d303b650cca1c80291102230413c941918ae30d4155829b119523061ed854d0abe11841b9836918a638146ce8dbd18220aac69c829b017e2302608c6210072086c1228247182237cc08c840b1177015c45bc08325124aba440ccef06c20dcc148854d0abe06ac0d488ab08c2074c014943903b650c41b4941905562202455d43106c20dcc14881a906d206ac45b943f282a22ac15581d5117600a2455d415035206ac455944111023814689829b1a72075401485e1284208646f9821b2835220645581ab034e04240d481ab287607544408028a88322ac0d581a718ae50f614e810918495056a1e941518a550fe2af854d08c150f613a82791a2550eea1d829d053234f2a1dc55f0aaa15342ad8c69053632126b1c1ab034e042245bc36106e60a442af854d1ac630e42308d0304f622dc2248d50a87330e46b1836106e60a442af81a90a9a06ac0e99433005211846a883db0892355447684090816357c1298bf4a86f349c14c8c70a86706a40d59432a63b06ac0d3810902420a5c085931ca86b47ec041543383f2074c2ec8028a86306a40d594310052508e2f09422a863178c2f4868ea85f0e841de48b7835206ac45a88b7005122e645c84470886310245ccc4908923642440c1a7117222dc44080eb18e21124612542da85a08741188bf0a85b33fc1128beca85750ac119822719fd50ae687821d1a6950a60958120a84f178c2ed8644a84b04ac07f54238bce1a3aa0dcd9d0c0a09d401c83db1b7a224c1268c110816506aa10c3db1b7a367420488b0a83f08cca0ed2e51015506e02b935ca83317641ed941904f222eaa0ccc41188a30c42fe81f9043609141238bdd189e00cc21180570c36190c418941788020212455c1a90356) (ReplayFast.packedGroup 6 0x335404f8dc918b122ee66a8be9047e18fc625802d0232384c45d8a6b231a096a709c61b00ae4cfc041840110624abc6834c4b99aa08fc61885f90062312ca0a8dc9821604849e34c4b99aa08fc95a8c570c2e503222fccd517d208fc60e809f2842117c625942518b230c42fc80312816100441886430c2a18647098dc888bf33545f4845f0abe15340d581a926b6116c04f860f03a62fa466a823f07b600a4a1886570cfe07ac53554318abe153422d8cd517d23074a1894391b2a11145cf543999aa2fa4a10935b035606a40e983db0052157c2a6845b047e027ca1c8da1287a185c32185f51b4a50fc09b8958a87f183c0f781eb0cfe17942ee86c90a66460a8d5c02d235550c66e894391b214d6e66a8be92862333245dc23f0c7e157c2aa854d0ab634349ad933700aa01440298dc11a5631d466088530636097a3d7cd8d267e341a22fc02d284208fc31f81ab034e22ec6c68d910c3647ac992846b1b4231c43d7845e917700b4a1f8db10c3622eaa1fc02d1dda1f4c3aa91aaa87b00b46ce5439805a08fc6ce9293255e185430c8e131c1d50c6016823f26861e3c20091aa98b308fca1283db035206ac0e9860f00523104015804b184e502c3a7840122f220c47749293255e316462b86190c3a195c62e8c350d4247faa12cc450c36015c6208033116d508608f81191891506608c8c2ea82b30c4622933f80ae4cfaa09c08300ae337aa08c12119aa0dcc1b0836906de0abc9e3895112e650ec31e91810f22140c195824306860a2c4c482b712c54f1e089811918494d2609b8120a517018c4135279813a043c23c9278a4fb18cc8c74e138a06460a6d6c2332685307660e851d013e1bc437586e51b59372611f8c5d1a364d6c99b805500a2383c6a28835190d36b62a6855b1ae236946d68e131b51307628e8cd5013e1bc437586e5183a08fc6e44c1d8a9a156c5fc8c1918423074709c60d24ba1a8438393c709b1372604f8cd50de2372493e9179105a384c957526fa4de18dc3198d44a4df383c31d8d3c9c27335404f86f11b9249f48bc882d252600cc30a928b013d372601986e50dd617dc3a7840122f220c41f492930a42384c30a861b0c3a00cc2fb83e9097637241ed926e9c2710044189293006617dc3a7917907d212ec709874d23aa4cd49a48dc89c27383c709925d1c154d2631a865707b6100441892930e9a1a5c3a791790bee49bc02a90ef04094cd602b83f4a517463c8d58c56a4fb08fc01987c719b246ac6138189010a014c615526f8066496c1f383e9087a12ec70dce1b231e382a70dc60d24de383c9458e1aa4df1834350925d1c2635246e6c65723fd37266e48dcd24ba37128bfd1e70ea538162fb8d50997701540298d1f063632ea2f6c1a9035617ac2f64caf84520212567c1a9035649ba564c37306d206ac0d3862b0c620aac08448b386d20dbc0c88328813f335404f8cee9103014c03f47ad813a043c06042cd8b7a0f2a04fc36106e60a44440809f059a1eb466d854d0abe118413c88b292cb337c2048cea907b20f445cc09312ca0474671483d907a0114516942b10a602447478964907b0114021883d0c56025491b483d86c215341b7855b061e137c54e815315911eb60158bdd008a010c6209415186222e4627883d184e30c462083610a9a0dbc2ad8c59061e137c3d648b98bfa08cc405919f105a4ad462284090c36190a166c2cd185d20ce02b81ab034e04241538c35097f0894314931c859b027c440802b06c20dcc1488119059a22e402b84bf106631fc6b182a71a6a0894314931d151b102c6cc483380ae17cc11f84170c364cd225fc8331b32046420584be906717cc11f84170c3620cc94d48b9a56a09e445c48c1863635d245cc55f0a9a11844598d8c88bf3664693823f08bd22ce2248acc88bf015430e931c859b027c440802b059a17fc11888b308be015c9ae840b0eb710446c8445f8abe153422f883d023209e403d836106e60a4445c813126aa1d6a45cc8b912c922ce16682310bfe4c1c3c78401013e220401581ab034e4674459935d2536015c02a8c750f5e34aa459c83d0eb6102c20a8d950a9a157c2308dad115716f424f475b8a9a0d8438982310bfe4c1c3c787d104f200ac1b982911b8a157c2a684611b1a11241f586b1159d0b3604f827911020d841b98291059a1d6c02581ef04a220f42a6855f08c20d842ad871309be22ac54e8acf15921adc0a98cae915711246b88da519320bb4553475b84f20d841b982910a9a20f43898d190eb601ec2af854d08c22b3c35986b1009a2a740b18ac8907b18248e5483b8f96020a3adc4491a0d0b36166827900f60d841b982910eb650b451b475ba692027a166c09f11020d841b982910eb60b349a4862b04320a5c11d8333023209e41b0836f151a1d4493e87ab06120b2419b8a26859b027c12382cd106b06ac0d387af854e0422166c75b023209e403d88810056319c166809d106a1d3c3ab87af018120d611d802b26c51ebe03d843d025e12823adc64d048e092c68244bf889245fa166c36106e60a442af854d08be04c47ae844712c907961b7855b063a230204fc881002e00641b083730522157c2aa83690a9a0dbc2ad881f11560aac0f2821b059a08c411f823b0eb6027c68b8df7097e36123adc36f0ab630c46278c3d097f182c318831d1c09)) (q (ReplayFast.packedGroup 6 0x32b2928d17904ea09bc6858d8d07a60f9c2e686011b8a37ec64e922f816648ba8f4ccd50476058ca10843f2362239c2af854d00ae01546958d0b048e116c9a951c599aa058ca1091b1238a015c02a80531a56330418d8d750476021a8e2ccd5005a058ca108080981b345c6c2932f1959239e2af81a90a9a06ac6278c0d1baa36e4016942108220f5402b91c523d209d468781d308b6366447388ed016600a40258ca7245e1d3c040522fa2f21cc40a683e4a3d3313c6068dd51b7250848e28057082200b42af81a90a9a06ac8f48d0f03a6116c6cc8abb11da00a402581f1194e2d040a980810f960f928f4d1c500ae104401681ab034e08c4992808326ba37dc3a785c90eae1eb463f931d02120a9c69a51c5888a36628d8c43f233a33aa6cec41d1b3a1fd28c9c28b0d01384e22d867e9b7b020c8fd92488a1b015428692489aff00b46bf8d2f1a4e33fc9b58d9da2de4b326bfc02d00aa020c3a7874d233e1a5c9248d1726d63682610cd2f1a4e33fc2228c1984ea2aea0b1c43f02c633aa5fcc23b1afd058e04f837306c2181c0b1828b0c8a2b3c0f5864c97db30d469e8d2b24f231a24b5c2ab1ac50b3601680331881058e66a81632832079404f860706e60da416693a505551ab666d840b19bd0b360f2809f02c6181c66a896b1b7a358c1b083690d5a25cc1668be58c5e1912166c36106d2367416684a495530944326496b9ac6335409788cb92fa264c424c2b712d51ab6a1d86310432092c1e246518c4247aa2f2c231047634120b1c1e5182a2f7404f860719aa0dcc0d483690356232c33e86810ca2179c2f485dd00521ab40b18bf10556188c6b18be1013a043c02d85e510a2086c111942d03ee2fe22f2c479233a30020b1ccd503ca027c3038bdd11961a0433e86510bba06ac0d485e90bce00a43568bfd155219240d581a9013e181c33e85e90bce00a42f28247009a308442481630d892aa621e80390432358c123824b17c22fb45fc809d021e09d43029365238a0302356cbfd182a0dcc1b48be50d5a2f84157829d1c251ab621e932118021884356824b0c911ab6356824723251ab65fc8c190c0200e41e9836106de2fb418481cb04ea0bac9b28aa90f121e3c39787d10d5a0faa709cc1906c20dbc10c824704962fb45fc830904ea0bac5444be597fa30643008c1506e60d841b4854d06de156c5f882ab0536358c5f0805b23d2012c7098be509be0c2c8d88bf8a3d32fc45f6942d260e447c9244e1384a21922465cbfd182a181c1b983690a9a156c709901917e20aac14d88cb04a207dc9978c1917ca137c2648b229197181c80c8bf1053630843838bf903a62ff42a6855b1832464c465804b03de2f9426f91b189920bb457848cb835206ac4658028a3270d841b793732866012c18550198c6246c2709cc1524762fb430a86310c5e2fc4a168c010536018c9b5911f0409079670981e49b3b367420a840b1b2936766c684211b6922ce018802d18611fd6118936a83cb027c459843f19aa313c6068d99005a04640f287f51a1e4dac302878f080236749ae929b00aa31fc41a8d349b3b102c95a8db88feb30340f2860f0fea463c30a86350c6e406469a80830e9a4c746ce4dfb80960ac26cec697102631fa0f2c65704360894118823b1a6a343c6bf81d50c6e183ca1981e5003217ba459c09f087e33541b983610516183c3fa8d9d1c26313c6cc802d023222cc6f391e90436089411d91931a6a35fc6ff8853063631fc663805109d202043a7874d22f21db428c92871bf64d1c65351e98cae183c3fa88b3023200b48b38de70cae37fc8f492071b7147a602b91e924a122ce95a8db9231e2b3c3198637009637fc69a8ca7044a48bc4598cc6a327089411d8d35063a35fa709cffd013d367621f809f1ffa3032625c1eb0c8d1fd695a87f5239630323fac7f50816472c6dc47f5a396366221fc43f0fea302695a8c090846105c22f4c1d983a301420d8bfc983b108c2148d908feb10fc66a87f5183a108c20b8c411b1a33c445d823f1a0e31c413a9343281e34e260ec7f5087e33545ee8c1517da09d411993430f1a1eac69c8be111763026600840917f91fd621f8cd506e60da43fa8c1517fa102420f8c01181222ec5f082af053a307410d822726262fc260ec1ab0352074c1ed802900962f9452481ef15ee054c5918533232d1fd60d581a903a6335411f8423082e31046c683db00521fd445dc37306d206ac0d3810923260c423fac04b193204640168da106e60da41578c71013a014414e88c91492231c0f78af702961cc43a7807e887f33545f4823f1176312c0168119087e30743fa8057010610044188d9c9b934a4c2708c709b3b33c49498cda983b10fc5f48cd5183a08fc673837306d206ac0d39411232a18f41558109025d31ee656928719913166028805318f61e4463147f5805a08fc6e08d8d1b3a4a4a21fc8bb087e2fa466a8c4b023200b404f823f256a463c30a86371a56015498e808318ea1d3434b881488bf4ad46c6443f97d2335460e88bb18960464016823f0c36015c041874d23aa4cd4271843f1b2a41e46d486e70ea635c40c88cbc887f2fa466a8c1d08be22ec6258119047e00b430d91eb00ae020c3a691d5266a16443a79179090617dc1f483e70ada12a421e843f0fea339c9a28cfa8feb1a1c06e87f49897) (q (ReplayFast.packedGroup 6 0x6ac0d3899d008a2b3c0148219055e040408583db0009267666a80c103ca20cc461837306c20a2c8c6855f0a9a116c2f28ac7145e25ac2228c310466313a4b5cd990466341a2f2c5e512d6111455d8405083636e24b5cd8d08d23682473c1a9035600a42ec85e70cfd230e13788d1118622a2468c0452865230e16488c30836313c13a8d0e9187230c8c6829491870b241f688af1862313c2f2823314c522be08e8275088a343c68b923518dd22a662482751eb90b261648c409067079431880c1049a402404f400599c630bc66f8cf119b611a42228004887f33341178cd883cb079425f81e5087e4d5466f42958abe15542a6855b188a09d468641e586e60a546718cd5013e0da4154883303ca50ec3a887f1112636b43c787d11dda50da449cc7f053234d23f8ccff0532319a3a8c65724c1079666a883306d20dcc154843f06c20a5414581e50bc622a413a91951a1507966718cd5106604741b48373055210fc1b08295051603040d481ab0fe2079401487512856224c13a8d070836343a449c95d012628923a8c55f0aaa15342ad8751233a224a3f8cce319aa20cc08e836906e60aa421f8361052a0a2c060855f035215340d5845b03ca00a445787f09127224c69548afa856157c2aa854d0ab646746108893843a34323f8c7f1012628f2419c36906e60aa421f829519c6030466a8c45186a3094618821d022e0a643a88757959e46523a8c55f0a9a116c3a8897512ee12144b947518126290451e8485147d10fe14a8ce3018233541b981a906d206ac21f875105521d5c61a8c251862087408b846b053229044618977012600a23abc36906e61d44154855f06c20a541458ce319aa1534419845b0eae111460c811d19fe3b9c633862908d6027414c927a906710143abcd0718e2349c13a846b05322a3a3a8c43f06c20dcc14a828b19c6030466a855f0a9a30bc3a8845b0eae103c2028d988eaf50ac08e87570fe2024c9858cda8fe3265c05f89628eaf06a40d58029115e09d46664751813e181c5648644897f0dcc1b4896a887f0d841b982950516027c2af854d0bb2179c70942c984ea341a14acce3035606a42af854d08b6074c06080450052079461781ab0352074c022802919b6111420288ec83cb0f6c66f41db835206ac44888930051058e145867e818333541b983690356069c0b191b1018230146d8942103ca376c0ed82ab1a5e042414d813118f211e44bb41db82c6030460291b11b62015c1668cd5284231240ed82951eba0b242058d9085934d743028d90852b33540b1843f2362239c31881e506e60da4123821926920aba0edc057047635e418d831d1b22330c6f1840b22fd03060ed82cd0182335421f81632362239c04f8295090a12fc2228c450592179225fcd8d00ae11a42358da118e2195c3158693054e12fc69345e58bca311214ac1db23620a54622841119aa058ca10809f0ea21854310918f18ad1d4602b930e852b076c060843d19aa10fc0b191b111ce027c2228d8d08220a540448dfa852b33540b181db28420d841b9828b03a6027c66a843f02c646c44738607035206ac4d4891d026200a45648c4a83b703045ee844517f9030604f8cd5087e058c8d888e703b62f745fe8ffd05290016202803909324b2c3f880050eae030214acc01080a00e408e81ab034e3054234862124f231bc5f087f10fde04248bc883f052e0a541f345cd869a095a0edd1b103b6104420e8d8c83b733540b19421013e10fc8d888e70c0e076c62285cd0436089498a8c348bcb11a462b45cd80ae33541668c4101061d3c3a891790fe60f9c63785c918ae47ac164c46b106630920edccd5087e058c8d888e7013e157c1b983610a9a00b416481db04623674145845b1b1a02249928da08593173466a8163087e46c4473809f0abe0dcc1b085550a9a156c164828b1a1a2344a1685e506360c7465a851b1a3613bc8e88aca91a3181c992922e859317340168cd502c6508404f843f2362239c303855f0a9a116c468899d0436091c1288d2b1aea0154041874f0e9a1d443ab86970f561eb492482c8933b298411293151a5523460b1802d19aa508402b91e711a1254e6d08c0d18e1234602b855f02c6153422d85cd005a3354a10843f2362239c04f899d0476020c992874f0ea21d5c3d587ad12a60b2612381d3035206ac62986570c56022434981eb03d20a5c01488d1066e0b224a9c55f02c6153422d809f19aa10fc8d888e70c0e254c0988ac90c8d30364298d26933b015c0168c0d1a463414705908707e626746934e0b88d211ac8f78c538abe0dcc2aa83690a9a156c0d581a70556314a6fdd3111b41348e02b87d30eaa0202682c607262931be2348498981b015c10d824704a2348c95f8629263a31ba2e6c02d19aa058ca10809f087e46c447386070abe15341378275238a1d3c3a6875122f247543f991e91a0a116c0448c0d043609446ba80570b993036a19804b181a12642348d751b1a32740fb8ee91b8930366d08c0d1b0a3ba40fb8e0a9a0b157c2aa854d0ab6343468280571bf60c6c18e8cb50ea6346a6fdc057285a37ea8f4d1c50e9e335413a802d02c6027c21f91b111ce181c11d91e924a24c942e6922fa396345a6fdccff257e18a498e8c668b9b4c941ea917904de00b42af854d08b602246d083e70b9a18047058dfb245e) (ReplayFast.packedGroup 6 0x1d54016808097f32fe4120823f1a992fe65fc8d5e994f2fb468f476b80921daa650c46b17410026004816c91a305fc0cf476b8c1e0a240fc443f99423344034876b0436335400288d1087d32863b58cd9044633523b5c21b03321dac18e8d05239131be22b920e98a7048409380048ed731bc10d876b18a60244567900898a7314c04c4c6f831a086c034876b06d20dbc30391e50661234614488d098af0044629c0410009312e1b0854d0d0219fc306870e989306a40d585e70bd200a261ec4ef163130c614b86970409309e12893169843089414c9363040347ec1004c1986e60d840d580d301ae01241464c11825a3036020809897c306a40d581d500ee00a25eec605007e47cc8e74b9b8abe153422c80d69597087c0414ac98d2e080251fc53507f528be10f84290c3a4cf2516c59b03792676085810492d701c46b14965802204224aacfff07cd254e2f9822d0c85239e0378108916f307445b8d9091b735646ed92491a5d23162bb9384918735642348d54917f44341de48b99abe105c6aa48af884610ac6ca48a994c628f407589bc913b20f4236846b1b81225603b9312912315dc381487588da315a428c31d0a2920f62af85550a9a156c63c8c8508d231d23b5ccd519d6089c66846738ce6347c11f8d348ce708941168d5e8bdb069c49b855f06e615541b4854d0ab60abc4aa894b01d631b463c8c85287611a403b8c748593503c16541db85364a0492440c18ed6055204fc6352441024e0028cd5185e043c08c8c6500ca2fa2002c09f0182076c1b08373000a0a2c0f58acf03da074c2f680930ce617bc1ed82530bca241a002c09f018200140ed8cd503520da40d582c903a6183c022824504a607f401483db107a0d242f288db058a22c241ec3db035206ac41e85e510e920f61b983690256319415485e519a20a6458742c999b63354060800503b6086c0498c2f087a00e4666827526d61e343ac87ad05911e4e01f8605107a4daa164d42918c9058e1e288ca812703040b1800503b6024c25041e585920794204841f1b690b266c68d99082636520f2c1e51b71058e0d481ab02c617642ed802882c7027c06081db06e606a41b081ab059200a42f3879304a6058a3c9c1ab03520b2401485e7013e19fc61781ab03520b2401483db159e027c060800503b6086c66a837306c20da4137828b048a21443c98d8d1a4e22441558da118220a6c44a8c7090a30dcc1b4885107b636e469a837306d20aac6fb8c11053631fc44ac47911891e4e1ed837306d222541558c11287622fc2048d2b18ea370496087931a712256567889186e60da4428d42905524882419c05b10a10b2604f837306c2074c2f4816283b7076c3268005018233541b983611066074c0ea828b28562244164889d04ea50a40ea8c3506d250146128299112922762f181d3232a22a444e4833915e0d841b980c11066011414581db0c9a335445c8c2f19b609d46d6878d0f5628ac4b292b5117633c469c8c649173011466648af818220cc02281db19aa08cc666483383b633540d581a90052229c2ec8233047a20ca454c4091a1520ce6668cd9068207ea2f2c96519b507962038de683b7193467540058182027c0f280050bca076c6ea824d23dd076e06081e503aa17946c88cd5035206ac41981db008a00a41ed8db10812228411e8d79063a0f3c6ef8de283b7179466a8005106603046c8809f0cae157c2a6845b06e60d842ad828b11523d7411981db145a010c51583e10cfe28c430684de906703040f281d50bca312404f80050cae157c2a6845b19aa0dcc0d4836103560924122828b115220cc01485d90cfd20ce7ae8d7906c20dbc021809319420c1c45c82e90172257a2f2c0c103ca075466a81a9035630bc2f2821b049a091441983db012a00a2419c8331b32343c6dc8445007209d430291cf080a20f68b783e69067157c2aa854d0ab621e44198eed258a1f4c30d873f1b5a3432419cd8d1a0e186c6d685f925c917962f28833107a21e6207841b1b1920f641985e503ca001431b8219052e3354617811d0d0e07fc41e8d8d12a6186c02e809d08d649ea41ec1ab035207940ea883d005233540028853185e04742af854d08b611140998878907b20cc66a85e5013e0794060800523de214c617811d06e60d84022828b107a111477687cd0fa61fcc39f84991b5a319c2358d0a906733542f2809f03ca03040ea800523de30bc1b981a906c206ac1ed8029008a0a2c419883d1dda1f4c39f8dad199920f602282c912d628aa419c41b059225ac51b45e5813e07942af854d0182075422d800523de214c66a8c2f06e606a41b081ab1b3211142f283db00520114021828b1a1e329c13a883c8bcb31fc6cc8db9080a11ac5cd40058182079466a81a91066001410d8249048a230c2f28c31189e315c6208c3d007e17e420d9293105a45e48cf83e903ce46fc25d82dd184e010c0b245e599aa03040f28833000a086c124824511860d841b9828b0abe153422d918d133a17941648295083622ba2f2c55f19aa03040f2854d03aa116c419800506c20dcc122828b04360924461918d023a027c47380930bca259a4cecdb91a1e37dc6cc846904ea111456348c3989236446ed8dd51af23d7499b841f081237446d892b30dce378a002cce319aa03040f28833118607541b981a906d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14468580830f16202a408c0ff0102047c408874f2825204608f80af010233bc2af85550a9a156c0d59179233e336c8e3843d01b209bc144880b0f5e343207fccef0cae020400880491182204421e80cb01fe45e45468d8d0d52341c08f933e91830124008808104de032407f919f1016333207fc0ff0e9e021207fc1ab034e015c02a80511a5631d415380fe9023012402380af0102035c08588110e9e020c02b805500a6363464e8d0b1a5633042fb9361118120460408cef233e204464c8d070bf2079c33f82ef0c1a3692408d17919de1ebc64e8ee91b8a183433f47af8102015c30d808323d61d3420091d5106220441fa4213810233bc0d58d5500ae1ebc10980830e9e45e48cf88c3185603640238e051aa2324c1f48ee9097635ac9228c4a985710f422b8d59238e3542461c08119de09bc144880b1a051ebe02b82130216020467781ab0f5e034c63780d1087a356413782891aa2471c68187d30e7f1cfc40547af8216186c0578081009238146a88d030f5e035c137880b0f121e3c8ea87d107e60fd41f384310b22122499947af9aa2186c0408cef08ae356494c92ae856301cc67782b102161ebc6aa8d6700ae230c0158c2a9187359c63788c3174530ae30d80af010233bc0248e051aa2340c9538d5908ae035c137880b0f121e3c8ea87d118551ebe0858cef0abe15542a6855b0226047c3d78c31190a376c6378011024130c630d808119de30c4354920f01ae00ac024826f1a0e17e4a0e4c318c36015c057808100664a4c416882b22f24754615c3f307ea11d423793328f5f02046778dc11b62115c63780d7005601246c6826f1a164a4c8d0880a856301cc04082b10f5e37046c6929317db20c420080868f5f02bc04080570c3647ac041874f0e9a10048bc91d510620fd43d788111b4122ce13780d89023164430d85f7261a0f9c21893308f5f0204677847908d24a4c99f881100921eba408c6a9035631c406980d902520a247ae46a988ae3642158c08119de06ac000802b006600bc6d08d8d0f5e326414482b101b2369422b85f5254e3642339c1290241084e0198d50821b0a2406c407381020014049804f021a01cc0378213198619cc61a802d0106100441888b88ce70204002807300de084c0868cc30ce60b34002804f0102187404991da8ce7001402780931abe313c69a8df7005a36f2109c10d198601cc6778657000a01b4037810d009e024c0408673042631146958cc1005a020c3a686972465084e0408093000a013c086807300de01b467786570ce61aa493e82128d53020401680830e9a1a5c8ea86a9196e47d423146a981021d4c92a868719de49bc8c746739b72313c69a8cc7005a18a440880831bfe1d3461893c28427313c6158c3518ba105c4084073821a01cc6dc8c751aaa02046228cef196a4a6c3a68697258234ac65d8c4518ea370465a80812536100441892931b1901ce109810d000a013c04980811166105c30d8bed0ce600b404191eb0e9e1d34200917923aa20c462080731b92320a039c07318c61a1c3544c41800a01cc67784790d5232ec66446a9809e1d4c35481ff24de33bc8c78da08d5307fc9378cef0c1e004400f836f0ab617dc1f383e9087a12ec63f8c41048607ec17e831d0d5237347074c7fa4de33bc3768e1a9883463c6c246738c36105c0408c250ce61d3c3a6917923aa0fcc1fa847108ee11ac166933318812fb61668005082e013c049808101061d3434b8bed24aa31a25f6c417000a013c049808101061d3434b836906e60aa45f692551a3d2fb6040841725821a545f64a8d8bee0f9a459c005009e024c0408d5f189e31fc0168a8d01061d3434b88b3198e01cc69a8629102522ce6af8c7f189e0014086807b02ce22cc03c4cd9852e4882459ca8d24f237dc31b8295a31e33ba109c10d000a013c049808106e60da44598cc301061d3c8cf8295042630be10a82a8852b36e46aa82951016342a109c005185e01ec12d82130126013c04088b3021a330c041874d23aa3364682933f187934169108cee99b30014049804f010222cc0868cc301061d3c8cf8d5f1a1e313c9b58d9899872a346dc8cb588463632546c417151930f663384e11a2d30e623c91ea985f0204049807b025e256228dc51b1abd2fe63119249040a224e1508c6c821b0da4002807106e601dc1548075009e024c0408cef013e224c6b38d511a3e31b46af8c3908460432449c08111262fe46418c7f18d23b346384bf98ce61d342008697106222e440a932b1bed22e669a8d3d2526349a449c081059a2fe444984231a4e32f440a879b08022202449c2cd198e34d444988b897f331fc2118c7091732b243a68880840331e4697867305320802339d29b185d146e2118d50887f18d4349408199de086c98c843f0ce632d43b5800500ee086c98c843f196a1dac0028bf90ce601bc03983730aaa0da42ad8081047e36e46638c7f198622e418e82af1bee146c6ff829d1879330e6dc8479197637da040d319087e19cc10d8cb50ed600140378d5518da020423c8d67197718dc8c74cb5996a357c11c8d02996b08fc1188d0e887f10fc5f448b98cae4c6410d836f0ab619cc5fc8081047e08c4687860f0ed6001400f801123fe07ec17e831d0d51020698c8bf9043622e46aa8d5f197608e430d8d0307e61dac3ee80931872) (ReplayFast.packedGroup 6 0x20c3a691d5187a2f7463884e11b4101ce14a875b00ae0fb466a802b002e0204677850d0d5211d43f880830e9a475461e8073107a22742708dda80e7015c04080830e9e45e40d591eb00e6188413780d9087a4c7c6d0447599de1aa40578081034e01bc819810b097e015c04080830e9a47543a791791bb636447ae8621263e18148f583f5086211d499846a9848e1daa286c05706e60da40d382ab0a1a041408580830e9a1a5c354450d8f160fb43f891eb107a22742868d2e8fe3047c4604295802e18ac14a420d8c56195c1b98369239a47bc3158657041a00123c5c6210c5234f23adccef002e3ff402b80810126020c3a6869719aa181c3ad93a507da329ca1d935e8eb7015c04980830e9a1a5c002806f0d5333c49248cd08ce70f9c8b791ce8ca310f4459402b8056335228dc6210a3501ce3a7874d233e47541f985c90c42473c68b402b99de005c039802a897f33c422fc4690ca101ce318923a8057117c0398cef002e02047fe80111a4e34ac205802b1a7a12fc3108c690a37044c61c445f80e633bc00b808108be0ac47fe81ff0056004425f850d18ea31e442c8c828a1b01540ff811301061d3434b91d52492236c95f8dc08563004400286070561117e00880050c0e117c158c4572476177433f80c90561117e22f840b083a36c222fc75b1b190ac622b84a084271814982407f8c5e48ea039c011233a005e03d808119de01cc00b851b19d6105c2148423183a22bc3548d8d0426004401580470092302464c8d071b4222ec2fc8c7100a2044c03f850d0e9e1d34693919f0eda18f48c081e70f22138c0a5816d1979084e1ed808119de06ac5f08c6f01b2349c094826f051218746388d07102600c488f880a81ff074c0248028802f33ac039807b19de03fc1ed8213002e03fc03982b10f1619cc1f6845e8f1701cc07f8017056219cc1ed80810f162f8402380491aa222040858113024231c23c5c07301fe005c15886730102349c41a80551aa231c408980831aa250ec45b467399de1aa40408011009e01dc038920f0216020c693935118e10ac600b80ff00e60204677837306d206ac3c582b10022013c03882a90ce6115c04f8c6f01b2042c137828901062f7468187f1116d19ce6ac88151a5d0ac63c5801701fe01cc67782b10ce634bc02a88928ce70dcc1b4809f0ce60aa2449c61d1125205663c8113286a2052449c08119de0dcc1b4809f263a0aa2158c78b0bee005c07f83db00e601ec040837306d20aac1588d1f1ab2359c02a88c30092096c45d88931479230e6778457010206a40d58c6f0052036408581d304de2f7468142b1906a50ec1588051116e22e60898082916f1d3420086971062118c45c42b198d20ac402a8826906b01ec06e81210562042c09486171a5e015445b478b802e03fc1ed807300ee2f84023883502163354089878b024231823c5c8c3021618f403b808102260ac43c5861710624b1c20084c5010a048462c48c380ee4ad2460c11318f120d603980ff07b62f84023863d010233bc5f688352526463c6564835810203fc0398bed00ee005c043874f0e9a45e43b687c7256a01dc1ed8be10092011c03d837306d220d4157889504be0c6c31e8c5900ee4a4c63d84e3230120d606e878ba5260ac62af85550a9a156c64286731bb5005e07f807301021e2c1588011008e012400b88c1118620d444085f717da4a4c9578d17195a18649b08e0f063a3612440cd07193217e46d086170c8620b4418919f080246fc440941a918700444608049008e0f6c0408cef12d6341c64c8c710bf20144041874f0802467c41881e70c860bbc30c86171b4a36a44618da092d700444608049008e120c1ed807b010233bc51791c7087a04d406b826f18561d3c200919f1062202c94992af19161864774896a9857020c0288c64945f1f4c8bc8755105a020c957805100a618646318325190d25ae68b8d1b1a32230e32b86a10c1a47fa460c1a70216047c08a903318d9005e1588011002e042c08f81152321005e040808700e60ac40248047002e1e2c07f8081080220c446088c300aa28ba461c40110621d3c8bc83db010233bc69388b9191e195c31a8ee9255e350430c860d1a8a1a842f748c19a0e33fc2fb88118c3a190a158c78b01fe0f6c039808119de06a40d58be1056210f446188111182020c3a7874d22f21a5c61591c71a0e349c0e98815005201c463848c1835206ac02780550052074c67f481180e61e2c15888c301fe0f6c5f0808111822042461ccef0356042c08f80d1118645bc61548c1887a02043a7840122f220c48e393591a4d0ac607f83db17c21e2c039808103560364907826f02160ac4405878f0802204604187af80aa3342158d20f021633bc0d580d905120f6c5f080811a0633fc02a861d01061d3420086971062205423192af05611e2e07f83db00e601ec6778213805600cc018802f17c2084a158cc71052e25aa109cd071932183c3b5828903fa0bec12e40ff80e633bc1588657042603fc39fc03319b503fe0408cef035603fc408878b0216034c63780d1118209bc14487d30e7e3d723c5c81101fe0204677878b00ae020c3a791790f5e230621e8a8d0d511ebe040805701061d3c8cf917919de02bc0d580d904de0a2440587af1a0d1e2e0408cef035636c422b8c6f0252036463a826f0512)) (q (ReplayFast.packedGroup 6 0x7a46044c3d858e2a0a227c489089d30e63a483bc986b16540de4c318f7e30ae3bb8474984b155c22c4c2184d217b260ec57727d10a4e1b68292982b0b5496d4c0984c60a32602c23126b90b3620482cc9803015461049538c3a254a5fec055195d2fe61c293be97eb103c9534bf18c364c325f6c41b25892f8620d8f1c90930afc424420f811e083a5eec597223528be2cd910893330e5c9c7496b84724cfa478c03d25d1236e02d8ec88f630f643d844ad87b212b2169c1d105a510ce1eb84328e730f5c39c4829871620a23f9c59b0fe513861c784e0918701ac60848c1807e4c7a45dc06326bd07de30881f6916f108492d48b3807a3ba2457c227258122a61ed92248ea701843a9489d875e401a449c4790c420a74329868c910341fc36f86e70dca41f20fec60f03f921e61ca93c890eb094c9b448358752442c8818834907b0ebc9f948358b361fcc0dd86cf02ce14521abc35704f920a62ba9408902b15d495294089027167c29b85c08feb15d41de913928111fce1d487188fe30e3c2bb8777222206c49c591248f5f0e640b086c106151e2e105921a8eb70dfc16283b88eaf15c49f444758aea11d239fc58d0b511ab62c486a98ad616a2349c09d006a0302339c5a90ca340e438c45ed87623c0a2e4c17707660c9a2afc36d06ba07a41464555872e457c184450d870643ca270c577036512fe33c871088eb02e40d9446383d2097a0fec049051207f21b7c60d1b990b3601985f70c3602143a7874d22f247541f4852126690ac602a8462852b00fc30283e881ff06a40d580fe841b183492f41638e0e04c62de872082430b74342408da5520812040c06d021101ce66d8ce7080e337a015c6050241005e106801700d6315c3ab4017802e2fa40b18c57005601cc0408cdf19c602342358c5318c902360d481ab11e223d4014408190f236c42048d9080e700ac0b1808106e60da40d3806900ca0aa4039808d1b6231d408b8879052902360328c650102058c015807306d201a41b980650552315c67781ab034e0ac44548295011a024c08b80d101a604c46c8826f087a3d742fb8120856310242078d90852b22a4046912912e501ce1b4806906e6019415481a71aaa3564636840f08d622a45848a03011a037c4cc402b98ae058c0158cef06e60da414a8073000a01a403282a9059a0ac466a42cd80ca3192158c0690bca33449778299011a25ca0b1c02b19d504c60d5828901a1048601f8672805733bc30393a519de181c8e58cef0c0e005c040837306d20aac0988121041a0194a1d802b02c60ac4049837306c225744a582530515058e049836106d209bc326808d04aa058a015c121002208340d5802b04de0ac4068402b99de04840088081002e181c098804f041a0a54032802b05630234326402b81020ac467781ab01a20a2401542b18abe15542a6855b1a7a36846ed8dc11e723212015d43b06e60da4155802b05620b3410087890d2e492446d811718d10b366c8811718e10ac67ae811718cd0a560968c6e841b005c5f44201807e18148e741218102005c677860702620014100804105620482100ccef0c0e0802098c37306d20aac5fa8d1f026200140208201959e1912098cd551ace019463684790542023c52041219802301460a8bfd17e2101442c402b834e04144bb889d107a11e46d840178056005c3564073821631bc049401799de01fc00b402b99de005c3038be519de005c0158121052a01cc66a80811b1a04c40028093009e020c3a6869708ea1554039854d0abe156c6778017005604846c68131188a335414a80930102001402780830e9e467c3fa8d0d0e9a1a5c303820d1b822fe480c8d2a8263020467781ab08ae31bc09480d9021631d414480510262342a090c0730242337a098c03101061d3c8bc81ab17ba194498f4121826200ac04083db17c20dbc100812102161ebc66d83db17c206ac0d4802903a60b3401980830e9e45e498e85c907ce10f406c826f17ba3332166c2cd1a4d08061ed802b17c2080402a805118d108061b483db00562f841b982a919aa06ac0d4836f0052074c6248131002e18bc040869304010b360d58cff059a19445ee436f8262005c67783db00562f8466a808106e60da40d5804f00e21fc4154836f287608043b5828904a2036421e84e10066020c3a7874d22f21a5c1f283e7097e12ec2e49245040a3522270cd271b4235c43118828897f00cc1f385c90c0208146a0436f8c5e4882100c7f106de08046c888db006650d21b7c1ab1a2e36840188bdd010609bc3a780d922f24c9a100c1ab040209bc06c843d059a49243cb879b0fe6100424c808308da00cc63842cd99fe349c018883b263d08060ed8cff17ba349a098c07319aa00ac677801700f602041b98369000a024c00f820123a20dbc5f08071059a0aa40989201011250ec6bf897710ea30921b7c081005633540398005012608040278cef002e01ec622802d01061d3434b836f08eb01bc69592491ffa37021b7c09306e60da463a8131041a370444e82af249d0b360158005003e005c03d8be100ea01c409882cd06de0da419342cd800a024c0408cef04a247bc2f64201809e007c6d88be100e20802039c73f00e50a56018803303560b346838457021901ce02b802b010233bc0d5875b052a01cc22b8c6f02520364085826f0512) (q (ReplayFast.packedGroup 6 0x41f48e3c3a32237453c3df8c9d866e0ef2560c38f2235243e16c878a8a8337fc2a08343121e2cb410591c68a8337fc2a08343075e113c60e8775220640645ee8af504162b043678c9d16b12f765ee8b58993b165c38a868705560d7c1e24ac184160ebc88045418686113c5528577070e45b442a885f0fd61ffc3b1912d02924fd441e817722460374570819f0b0e14745608ad5193a0fbc369854109e1471e0bb9274a38b052c0a7873c9bff37fc51a4d41a7ea05dc6a085c885470a8c53b51b1851646463079190a3430b641bc5191808a07ea8c6d13b13e54606668917f90aa44ea8b7d10b220633441b68cd4a2bf098c81c88670f0233528a5c44f154a27cc60e83a90eea442c6248b58a29344ec8a99392a25f182c14751298cc6117288fc77d10c244ea88ed14f0f01446e3bb9111225a0bb489251098d9e48fa6ffca85089e29443598dfea0ff0e1c2b88153036141f680c8ab4a0730e3c2bb87772222452a66ac3a919a940663598c8aa0131ac464550078ba61b127ffc77703611c162bb838f0e0a13827fec291051a35d602492fe9a9335246ba8a469f17154422d4f758092011c1834f6b822a38c279ccdc90f7931be1cc8c6f0e253c76a1191fe9e070abc155806f2065340e6818bba9ddb166c1d481ba9dd30e6436085810e2528b61d48a2c9d733ae45cb4ee7829202bc3318ecd8afe11842ab84de9d93382c02283069d730b1465d4eb199a21ef2747ccd10ee931a66348dc49c9f0e449044e498cce2eea622cc451729386e34380dd0559384e306867c9c1f0b0c52d41d783ae07541554e0b860e376c0fc4d559aaa1dd2702c04700920c326ffcc8b150937ee54182c315cd040e00881029bef20142784de7896e15826e8c37f077d243e6e88ae8921b243448780289bc7376c9a5830699a3166c1d48cd09bbf2ba415c8b2c99a3442c8818cd09bb70c1c308830a9ba32f745e44c6398c637445804c6f8612183c637471d90da1c726eac3a91891374615f82b91569372688187f29b8b0e8c1df4b1b98922c6a687c26107161ed41ac87750f0230746874ca7983a329a6e0cb8305470e9c07182a29b7b15fc22c4db985722b9a645cc8b183936d61d790fe8e0b1df43824d419a820caa6d8c0b715d136b66ac8da9a55a0caa6d2c5590a9613626d0c7751b3b0e9c8858c589b33366415c82bd1469366652382c31529365689c83bc9b231ca48bd4c3d987a2e5223fc59708fd363603280690551113e9a0844f172936160bd93bc9aff0db417c828c989f313c52d82bd16010bd637b839705ea0a342a682fd0e2535e63678167245906be05c81ae9aeb0af45954d71871e11d26b5c6d3145d359e1c7912c9ac70ea42cd922b222d357e2048e6c8aab0ea42aa4d5985aa0c9a6aac5972291331e1c78cc68e0b21843824d519ed63b441508f8a97f735345fd823d181d35365fb8d4f048235826a4c2bd150508861108e4e9a8b440c38b4d418c7601bc10c4d3d8972158269acd35045608a471e4d359eea09047174d2f874e4e4a695c7210791349e3458bc69a471bb47ef4cc1871e330268dc0410515155613182a922ca03743438d1b145907ce0f985549a3f01a49564d1ba20e445a68cccc91791345e2b984470e05088672482211d15343e62c8a209a1b05246864c7f87020efa620c3830e012b6e2e38cfc889f113c6228d0e889f343c56d8c7f187a310413186630cf20e0489a8bbb015e11d42ba87790fd2113c5e34d0f8e523e42686c0af0359342e2cb8718999b0ec41574ca78eae2f4256dcca707020e8c6668ae9058a0efc3de87bf22061ddc9c98adb0eae2f5c5e88d078a6634161a088d0999b1c946538cfb1a0a33345964d0587020e8c15f83bf0f7a442c8818c59272628845eb81791a0a1b3c16a834125b5341638c85971791340e2448bc6990b321423a4cffa3e211d256dc14902c206c40d68571016e2b6a678c38108e9329e37e8ca7069a1c9461e8f909993165c9b74cbd87423122656cc3910dd329e6648cbd07060e8c16a83b1194e0efc1628c6704161e2c19485c902ce1b3c4ed859b2459329e1d887bd0f7e442c8818777194e32b42cd8cd18fe63ae40dd4ca78f7e1ddc3de9103076205dc6688ca699df151c2ab846099d71ddc1628cb4999332f4131838319921bf465d4cd5a22e44745164cc78aee331a668c32b0b2e3ac2666ccfd2261332661e8c41226a198c2bb80af198f1c0c661d15709c133068888777072e15dc3f884e10e060db49b84cbd8dfa31fc65dc7271f2131662cd8c588b9705d42e54cb780ca026265ac7bf077d32be2468b1a995b30744ed4ca7983a2b5264ec48d07de11f264cc1a5033e019c04c4c93874a06f2647c1a905ae44ba63cc577071e322c0d840fd81fa31e2645d1572249321e0f89210990b44e41df4c83a21a0efa63fc2bf165531ee1b6835f061131e607d802898eb176c2ec836d06be09a41858309009631c60ab802898df0c24185804b03f131b649689310bdd31a63df87771839319e16382c5146931960ec929706f1318e15f82c51529318689c835098bb3a3c74a8f8302223b4208dc11b1d29316606f81bc85270a4c1874c5786f2076413385ee85eb0e5c17a4c5388ea29c2627c2c7057e291a625c4a31fa131260708599037931161628ae685eb0a3417a837898830e5c15f8c3d1656) (ReplayFast.packedGroup 6 0x26ec4e782c31279370611388ba9b7322fc0de494f856a0ae44a749cb939626dc15b89b493970aec16089ca86a7163c1d083529af31eec2d6495d9af22574160894a9b630b1415f82c7144936661bf838312d935e615b82bb1291352615e82b512c1349e881910b19ab098c1d88cd49123007400881648f8b0e8c3e2939285c70e3c3bb911109c2224405782e29a07454c3814cff8d0a1a9482f4c3d8c221b12352cc3d0d4a2d9a61ec6b31a052cee7898f150de23bfa081c013020507be1a681ef012a095a487c171121d033e22780cf16c928461c983ad22bd033e67f80cf097e042c59d40cf819e349c61e8b9514222f6a693ccff019e3e447628d4898b30e9c62c4d198b4248f2687c3b122dd340e3588b5c99ff033c6fd8f90995f07747aa4c8585424042067c21b019d31fe1c1870298c7110c5cf4c53896e051c1b88560988b18e48ee4c3184c20e141ac4b8b8762082c1d4859b0f1635e41944b83a2d6195c90b4b7ba2b24ac25accbdb1c922b9a25fc39b097d2cee2518d031fa12c5667f8c4894b70e6c1bc45c984160d1c2e44a51870e446a508d14f0f7e0cdc1a849fd8516195c3adc60f0cf51a9635a8bd085c7198c147427d8d4a1b12067c75b019e0b8c2278a51070e09f413189fd14b61c346299139152927f613e892d87360a12386c39b0cf23ff48a042e3819e2a142278a51070e0b8c8e38a5a85c709f456a875a819f1d6c13e870d019e113c2f485550d0e27cc4fe838707460b8c1de87bd22061c6c2cb8a108e6f0b6c194455584160ec42aa45e984160ec48b241d987461cda067c75b04fa1c340ec839b0e4e075c067810b1f223a9408e8541894a3f420ebc2630bd9033e386875b04fa07641ae839b0e4e03ec0eb83b50216082c8b2942327f641e419885cb019e01042518b3a83af0ed42f185e90d1e075a0ecc27d0eb6098c0ec828b03d6074c3868729162907660d3875b076a09f4131892d0dee0de40ec870d089e1ca42a0867103fa0ed41058b1522ca0104347862b04b52cee7c88e45023e3f42496c70d0e4a1d6c13e892d076a082c8b29159162a07ac06792b118112c561318b15076a098c10585ed05b24594a1180fc962b0ed40d38cfd06f10056010801501a51c363ad870d04f92c06885910319a91c361c993d48a833024386917b03da1a942a04af58b26165c5e14ad58e423b123adc75b150520961be8a948eb72cac3ad827d089e0e9c56a8c5922161ef457a882516760afc63f4825870e3164882886d22161ef4664882517052bd61cd89e695ab2b5450f49e78756451a3adcad5089e2c0457a8b2d13ce44ec1d4875a96032c041d3844f13e63164882886d16b12c061d38b0114423164882886d1a312c061d38b01223a3162580c3a7089e463442a910316011d6e3ad8854960333245084ad595aa1ca456a827d089e2e2c1cd84bf16f62bd45808b15070e30c454a4b7b95aa09f45bd8b8a97930afc7c84b7b874e0e6c25f844f16f62cec5a98bb7857e0e046424b7b874e0e6c25f838716f60afc1df87bd0f7e440c3bb84751a5e4fec5db4b7b870e0e6c25f8b7b08ea1dd48818d2f27f62e425c5cad5089e2e2c57a8b01165a2e5e1c091c697172e2c15f83a7089e0e041df87bd22062e5c69793fb16c12e5e5c583a7057e0e041df87bf0f7a440c664911122762f225c5c44f16762e5c1c3913b1872215442f8b8b22061d8c6978475225a2e445bd8149095e14cc8c24c39a0fe455c2b74b5999922d625eecac118712c860e981d504b12b5656a8a829637349c5954ae98082034a56ac27d075e0e4c8a34aa585b20caa173c8550eea0e1c89682e722490f2e1d7839307952a561d18c9c8f831ef43d1d10327251cee1ea873a8f3f442c8818a2d222e03743cf427d84fa1ca413e8c451f211e7e34382b285c70cdc4fe427d95060b8c13e839527a909f613e8ae68eb7442c58d427d84fa36e4595427d889e2d9413e8b2a854718bc2f7427d84c20a8c1d3827d0f02316450f42a3889e0a8c631875b154a2a5455a8387073e2b543cf91c907711e7e3de9103073e33223adc2a318c61e7c5238b01089e2bd419b875a8ecb0d74195475b874602dc1c5875b0f7a1efc3e091030eee1d943ab81ad164205243d1834702ee068403d8125195e2c323d1c3a30a664e4c593479f8f3e113c5ee479f8546318c1d387a304c209f43df838b0f3d1e8e1518c6304c20e9c13e87a31b811e7e19b83b884fb02dc13e41c78766071a151c2a315cd15062c086c88547113c05b854114a2291c6cc8261074e09f43d182a28a830b8c1ca83af228d09f61c587770f3e09f41ac42e39bfe150483e82e31d722ba2171cdb105c6442451042e395d2113c5b38a21165a377c1d282610716316468787810eee1e7c13ec1ad05c609f239dc0630e7622ea884c3b104160d0c884910510da1fcc88b86cf0d0e4af2884c3430752166c51681bb01ba059c634cc690bd941f62a0907d13b6113c552838f22120e8488d51098a8241f44ed844f154a37fc55a83ab068644248b7917ea21341f454a854113b6113c552914f0f0246f456a507d8a82307488f914a994f0aac1a38c6986da1e2a2a0c54118d22ba45cb83a3058a37443de87bf22061ddc9c98ca727d22f5c29d85a1030a44249d94c698a82113c1c7907d16762a941628c68a3930cdc55a507d871e)))) (q (q (ReplayFast.packedGroup 6 0x4cea98cc36306d64c5e37b83c50e45080e122824f04064c5a70ece1d1b2e106c6e9531786e20dac19353158a2a4b4a70ec41f084a364a6bdcde50dce35ea692cdab0dce35ca103cd8b0dce3872101cd2504064bbc1035313a626103c20d8d8ea62736cc2048d92a5e34bc46db841f1b1d4bc62098ce8a5df3384708c40919b9135630886c2840f094c676420384a6081c26a82031b75135610382530436135434b824524aa34da101c253048a081c6b0821b09aa1a5c69b8dc11bf2188c14d8202840f093c122836b06e2081c1934c958c720c42103c245040e349497842078436135434b8c95040e09146694d2586e20dac122824f08060ca264acc95080609147084c95848a093c64a8d2525de018c3738dca9c2333840318cd29a4b35dc0318d249b831bec9034c95848a086c26a8697192a080c6694c958436091412784d5192a1bec14b8dc11a8e0a6c21f8e109b83093c9808d6f8dce1b946be4c958d2e34846a786e71ade1bc46ae92b324aa355a26ac24f04a61bdc3e48dc11ac2353c3768d6d0c221b9c6b786f11aba354c8be85f709760fa426a803d1929370612982450436093c4158dc119d94c4637c86dca61b174c36e4dc19b824ba637d92e91ae64a4c9038d86a5d30f6c37d855d0df20ddc2a9854b03a64ba462285ef0c6a4c34987c6e71b554c3694993058dce3842974c60f0c224ba430e86ed1a854ba641092ab8dda38226e0c6fb25d24bc434a8297260a37048b392ee9b8337049578d8e9b831be46e0879b0fb64814271930d0dce4aac6d5530d8dda20842fb86f117e21b9c83c8fe71be2379470e81631c2d4c1697892af1ae54bc630d861d1a594bbe3738d46a5d34ba46e192931b1d4ba630d92e91b0e20843768e071c1a368c2fb86f117e237b46ee81631c294ba630d92930c8617cc2fa8d731a52367c37888591b2e36bc0b18d9292ab36ec6cd840b181d17d62fb85f51b4d126e22185fd12aa126a972c277239d4b6e02d822705320232966c069008a091404c52cb8b6e13f2962c62b0c6e096a046c61d01191c762cd83a7237a1a2c882871ca4f30e8c2b49278a58314a42b2873ea57f0e842c791b484fb167c1d781c4804b056c2598025004e137c0a38611237609f2948c0330bfa0fa26bac2fd1ae900b6016822525212b2e0188acaa57701541128082a40b18a4902469b889200e434d9282a55b0bac84f52a98a3e1ab2514ca2927654a9e1ad835d08064a8c19352a58af2135a94dc59d2719269694c89a10922269294cc497092a2e7a606d2011819439611d82351fed19462c68650a0ef3d7487282eb20ed4a5e0348218a503033414745a7a2ea169a889c5790a62444a149c39703d20a4a93ec5770b4a45cc892512990321ddc88884e1118a02bc894527ba3e206ea93cc3830e7e19cc40c882322221d2462086e3077949be16a8341270549861c98284a4bf168c394525b8c5e0fea929c5ad0e662a523e2c3370f8932761be8c9ca4a3168c927c729097d490e2c485250b5148fe1c381b0837f0ea40df523b874e19ca0d7c575035d0b3602b82cc97c3089c5f051c987024722487c347121d2bd62c68af499930e9c66448138af2204a91ac373002e198c1b08290a45f00c47ae4357870a0d5a564c05915911bce1d186f29b2b0e046ca41f38c1207ca51dc3a3074e28ea82ac58d20aa16a2731ce6308363a12916c38b036547261c591c8a45705c40a352258036004406c522183aa4aea6cacd950365447e0ab911ea433455c8db520f8eee1384057839705220db43f84c9381be324a900c01b0022034288ec63d0bdd3dae2c787750eee442c40c81bd022e16aa711cf6b223a388c08f8ed89bbf2c4c6ef51ff870246d26efce631bbe3a128f9c5d3230547be2ab854909b547ae1cc8712945328a443646518ca216aa8f4c58d2765479e51c82c512b547761b2835b0611476e2c683a323693a6e2248e9a990f0e5c1468c870521474615d87c49a9b0e8c82c4bfb97f635328e4c38f1571463622488ec82b712cc0ad51858846425a3fac38b0fe92fee5fd823b047e36028bfc38103652c4e58990a5081643026efc4091cdd2c4e20b8423211926d62b385651625134e6ef89b5058e134a8b7c3831b8926d64da8936a2cb381490c515f82ce145a88fc4b7223d453e0bf8d58a297183492186829c3f44346e84d7f872e35fa40ac38b05822052339c58d0ce5046e70f811aa28f0e04a17513982ce0a0a16bc52d16d9032e065802882b70b5c0ad512d8c1e4d9a88fc2d725e144767b58113022e38e288dcfc71f9a1bb47cb4afb95f611d44b844d392720b046ef44cf89a6133a62bc39718ad41f61b28146a0bf1ddc4144c71a166434420b8e789397010c63842b593960ad2808c193031a494a7bbc06b008a02627b5ced11ed63e0a141c58f050606ea78ac3a1221d3c4e0228cb69c3f387c74d81191c71387e08e811f1c3d0c3e1b6835f061d046e7c1811b1c613bfe2ef84b880df01b40378d58936b0b144da495d85722bfa4a7c95d129d3ae603581349a93141429c442d8c8210b2545c29d05323dda514c7bb0b55266e294852d1335253e5458d49129e28a2545ca8b14760b0c4b8495d9b622572724c5df0ba61b0a50cc529143117360f485cc856b26ec4f082b5139d37fe2c783a11bf716ac3bf81bc81ab028c02080d49bbf) (ReplayFast.packedGroup 6 0x1f5c8bc88f11962064c283c6f11b110f9637581318262141c34883e50dda35f21f2c6910a0e04c41f2879c88df11bc3f143e582620f923cec6ed1b151a4661e8cec805f015c01780848a0f36bc18fc9cb19f904c618f933b0262272c70c4209844e35b2098c13119f20c7c61e81db0df61be40cb8ca50c3632a436e84e30a0e0c7442580630412481434887dd052e1e72425cd29192232e44598061109532a618f89cb0c76352c319831f03b630f40cb8ca504130c7c99d89cb041232cc3ca420980c60c7c30d89cb03b632a41044cb3a2f232ca654cd6f1c2932966cd8ca911661f2434b91d5194a185431d86331a6e37e40318de3210d329637c86dd09c60c749028d36863f04c461e83ed03b607f437c85530ab237a46cb8df10c364cec6f78e03194a46ac2e9831f0db9380e1f686f90ab2154c4218d3300c622cc3e4869723aa421c90284e320f237b46f1c68b041129b65368a650d6e29326d7cdef1937184464d42078d363142098ce11040e04c436f89cb223904c60988e10840f30f470186cf1bc64cec1034cb39c3236bc94e8cb2a357012c996511da67637ba708cc3d1bd2272c70141318d9e04c41034de39c061b7c70c4dcf8452496264dc1fd0df21bdc9a38c9a98bf36ac7f3844918bd35be3458ba29ab70a6c51e4d2586ea0d8c9ca4c9b9b4a1b0a63ec9cb1b9d076e0ed8c3d83fa19324e5c5bd0dee1c82324c1fd0aba152c22d876b08b1076e67681db0c92338420b8bea8c93076c6708e110c9201a4033801f06d61bec37c837103a633b430585ef0c5a0cc2324c04503b607f41ba8363139617642f081f903f631f46088291187a4bc43248de91b76101c6cd4c3d8bc231f41b18371187a058c91b92ef1c0531f61b1837118fa4c4c61e92371b76366c2028dd6939715741ba81fd008a02644e58c9b0042076c1b1837103a631f40ca81991a4a4e8c6f181f49a4b07f402281db0aba0dd404c89cb193631f40cc81950df60d8c2a586f706e2116c6928ec91bb619ec1484c9b982204ac05649cb83fa01141b8855903a600a44088c9b182234944e5922a8e77073439d4c9b83b631f663e8c9b1b6e10146e94c9b8832101c6d94c7d9b1e364c2068d9683b7326c63e81fd008a01ac7bb83db06ea15740e981db118604ac05680291a4a447c9694d2583fa0dd41b181f503f6183c1484811831e06540a341db83b6326c63e88111c3a06649598d249a270a6c5244c9b83b60a8c6cd81db08561be46cb8c81266e36aa640c6e70dbe35cc99d8da698fb076c5ff4c238dbe306a0edc3db0df615741bb855306d6152c1b881d31846171c62281db00ea0cc20edc8110846074c61185c7083e106c0ed86fb07b6154c2a5855d06ee3114605836b06e20ff419841db83a61be437d83db0bde18d430a85c703fa0dd42ae83710ab201147bb81f904de076c0c78195028e00a49d180ad02564b4c6ad8d31198a328c27182272461076e0858dd31bda04ac63e8d5d1a66089c02d81da987b06540cc830a9847204420f842317c7184430785d30bee0f4c18892f9009e01dc0358bf31816304c60d8be30c3a473460b8653054217449a28c1e8ba3073434e85d10f3b1e74104482187b607f41ba855d06c6074c46180ad052200a488f81f490230a8c6764139839a0b741e983750aba0dc42ac812b025a320462880ad00b600a44e58139028e32a4349818f098a37a2151c1d30c160a8a121cd13254507f60fe88110486091c0e985c70c2220824aac05326392086676933319e907f60fe8ce08fab00cc8f645c78df61be41ed911c860b4aac6c142039ae6366c3768da683fb07f4101881104864c6461141fd87da2044123820303fa255418243e586c60dac2de83c50b8d0c16408824703fa1bec18286150c4237e41058698860b2044123824303fa360402b821b060a18446fe8d9b0dc600cc1f243059022091c12181fd1b02015c10d8d9b00660c146fe86e307cb38049a484e30faa4cd2182c0331022091c10d86fb0df21bdc61e86c303d212ec042874f22f24a441f28df5087a1a0a0fec811048635bc9a58811048607f418293191c310c1602b821b0df21bdc308931d0e9e45e436184bb267d07f69a58da71aa6105c30d8057043607f4946933483fb1f743ed8755106202148d58821005e310c6cf8c9b060a07f2946c811082e4a3465f8325261d4a3627186f90ea64a346d5534b9022090c99953498df24a32999c6ed1add351e9998d332676350c9a286df1a8d4d1637c9336a6670f6c37d855d06ee154c2a581d30dca351c62286110dd6350a408c81119a54a7620488b29023080c9998811253a308a99bc6390a061b7294ec6f706861c8a408d29d0f36100499b93330436204499d8055263a4d0e6d386eb1b2d4cfe2fb842324c54cf636f8fe690234ccc99d929d0d2e20ac99b821b0bea4cf440884290846364a99ed333253a1e6c2008055266e086c98e86f71b5e16f41a18724887f1bec21f529da66e015410d929ca6771be437b933aa513190c94492baa6770bf461e51cd8df60dd41b5863526aa473299bd33304a233b2935c6f90dba138c9355333a666080c12e533386d60dc4998862d06514cc63058644a6571b4c935d26b24090a8e37d86f907b60a8a993c6f90dee1b0a992c62f04b935be98c8d8a82631bdc0988d6ea63f11241f3531d8846)) (q (ReplayFast.packedGroup 6 0x7de0988209027217cc0ed81fd0d36197c0fb8bdf1aea306c28c9179105a4a4c34886df063a307a28cc1db03fa22cc5f391ab17c6146436f8001183e209c18e8bf283ef076c2f9869b0cc607f411f9293105a45e494884bb03ee35d467a81db116632240ed81fd0dee0bec53641f783b607f41ba8363052207dc62d88b318520bec788465f826204e40ed85f30d36082431f81fd17f64a4c416882b106245e434b84010cbe2f7c0198955151a30b43ce82970536225461b479d8272198c0e982b1186e171c19283fd0c22317c62686e118b5197e0ed863f17f64a4c415883f0262082430b81390ca607f41ba836b0cbe1d6c3ce868c8eb70a5c14d889517e5197e0fe81db02624a4c0198687041220c4200875b06ea0dac32f88950c7a01dc78193fb2305197e343837506d60aac32f47cb8b8e32423cec6870d1649041558a3c8eb70dd41b5810b02524aec04182af00a222546354209809e338209cc04f0272363c6df81fd0412300c896826f0ed6311c01c8c3d1b76355c0ed8507087a2a343e687590f5a31dc0958f12841307f43b58c47007230f46dd8d5703b61bec11f811904124a4c6e1850723ee10f46968a8d0ea71f2c95d420983fa1dac62381db287904e60ed81fd0df61be40e983db054608246cd8df50ed6183c62885c70bde358401c8d370c2a18d46fc829b0e96303c022806b1eee04e40fd474b844a046402a931b25750826104924119ae1a461138cd28413076c0fe8a6a8263013c6d982a31bae04c40278db30546375c1ed86fb0aba0ddc2a9854b03a61844622933b1af504c66f081018dbe1bac6f293451ba5013e3ee86fb0202482c080804f0d22110c22281310c92141c6fa82090c491a4609883f18c920fc2312c6fb06ea0dac34786950c6e0aa2104c20903fa214c31280490e96348411f869117e51d2e024820903fa08b41138bf70d23019409380988c4b30ec1138c368c4301141f9c127242104060278101026219242838e0708860fc60ed8b9e820311a40ed8ba2809f04c432486fb0dee1a446cd860b009e19ec6cf404f8262364c3a58da308d21d2c6d1862102620fc46c9864903b62ed43128447108a310c3ed80a307e6013c02b806117fe32fc093817702011d2e1f886630d22366c30581fd0df60dd437c836303a618ac2f7801903f20a440fe86911b36182c0e986f90df618ac2f7801903f607e44298d29041204c432483751aa608945ff8127190d18963488d9b0c16074c6a986250c2a18ac3188da31a52194c93246258df61be448e85ee87e31a446cd81311b26076c639846b07e21f643a58d5287e3017437c83f307e2185431284e30dba36aa3a5c6fb1082224c9058da28d2308246a9823d044e35cc69484d5863a135232dc05d08d64b0a104c20919b913566408daa841304c432481fd09aa1e7432d860b09aa17f4104803d029204c40ed81fd0d224c9c25d8da507d21f243e991d50eaa1d2c603818f23ca33143a98de48e97015c04246918292152c2ac84df1bc2132453e465b89aa082401e8149026219240ed81fd0a9615643ad861109be20bc30d86910cb63782348d1ed0e961a42417cdd71bfa110c2648a6e8eb71354098864903fa1d6c3ce8dd68eb71354098864903fa1d6c3cec44314e51d6e30d82090262076c37c86f70f39135609886490df61bdc26a875b1bb11e7696384bb09921b0c6f044d589aa326c104814909aa36940ed81fd14ca13142648dee89ab04c432484d50a0e1e746fa45078df61bdc3ad44d58c362fb4104850709aa186c0ed884b0cb7132496344d58df21bdc26a450784120524098864903b607f42a5855909be141c32d85310d332984534848714c5196e0ed81fd0cb61b4c533465b8c221bec37b867b1bea3a9c7f345078976186c9634209826219240ed81fd0fba4c2c3ee81fd04124d1c2ac854b0a0e135c098864903b6210c32d46918c364aba32dc1fd268e1a4441d84bb03b61bec32d91ab05f6174c3078f111bea09bc6b28bf1105a20ac417917923aa1eac1f483e300022fd49618e07091249fc34c465b83fa4d1c425869111421dac32d48a19b061bb46fa484b83fa38243b58c5a907717dc3008dfc8d2312ec0fe934710962284348883b0ed6180470448a1a65e182c0fe836b06e2063c8f2832a9077076c0fe86910ed6304c6b280570066498c08f883a9097076c0fe884388862982283c5070fbb04c467245f580724c7a283c2090262192437d86f70a0e110c2fa860b0cf61e7630581db03fa1bec37c81d31aca22842f786310c5634ec42c8e068d23182c37d86f70cf631522fac445088607f49a385f50cb607f49a3876b1b064aac6fa465b987e316c3768c508beb07f49a381db0dee46ac17d860f14da3822283c1fd026219240ed8a60841304c465182090c92076c0fe8a60841307f4221844519561dac61441318262147464d8691026214749a181310a3a15642a584d70d2208240ed81fd059a141c53284c3098a306c0c98cb08a0f1f7434843e58dd6141a104cc3d0412366c098851d03b6152c37b85591936135c6fe8bab0dde130c3708b451b02380417d8ca484130824098851d07da1be42a985590dd61b9464d8c1b1c2e08b44218d42841304c428e8c9b187a33b409881db0c3617d41f28da70f3a196c66587dd063608246a147dd87ca141c098479d83b6) (q (ReplayFast.packedGroup 6 0x1a40ea8127008204b4012820703be103c20d81e102b6184426e82098a664a8c7d24207804a06e40968f5d040e063c0c6832520d9081e03481d5008204b40ad861109ba066429992a3040e102483186ed213d081e83386ed217500960968fc7024e04b40ef802503c30634020818f00d206e40ea84dd25fe0be41808e0b02e24e8a012c1b900d20754020815b0c2213740cc8069008207540ad85d3043206e401281e082b707e40fd815b2745078603481d5024e078413193a3055e12cc83e41e180d201040fc86cd18ea3332012c04100d206e407f819f0a66000431b821925c60ec42eb80250a8e3a4406181e0804b0104000806901fe18dc97185d50bae08641d881b9033e14cc0ea80252746078636686dd2645077e197853303c106e603481d5008206540c9918902c2030c0fa81b903bd0786920884e83bf46bc7af41b983aa01a48c480c3018a026c09381871dd605840c981950392081c5268a2b137a298441491ad03723d0c7a286f11e7906e63ba8387113e12ec0dc805903be3e147c386f11ef9077e0f081df039609c43da813d05be1cf43e980871f25081e0968195024e080e920813903fb07f47e384131f6d07f6212840d1f7507de2bc85be83b70f341e283950e4107260e48f87046e3df20e4c233045e3e6a09ccfb91db63f141f68fd30272103c925865a82733f4c7dc8f85026317e41198bf0811b195c90b867a810f00fc1f4407784ee08bc8e7406d820e1702027c06d2065000610482a319da074c10480770b8e18440fe804f0546000403d8131090619240ed808d0886021c6b68a6117f60c748f040878faa1f4c3aa823f023e021a046c1d3041201dc2e386110546080c26a8077809e082415180010262076c03b85f3011a354c69480550566209c14b843f1b450236098804f03b6000410482a300ee1f548bc882d12a6348411f8d4725d101de6cd8d611a6e00cc2fe8443023e1d4c1f3404f84120a8c000813103b604e46cf8df5006617dc0278d3b1aca08b430e811f2511013e09c81d30df21bec10483db009e381c31a85ef0c2238241518df50dbe3f9c18e8304809f04e410482a31bea074c0278d3b0b8e184470486eb1bd601dc31e91830a064cf2027c1391b3e08241518df50bee00040ed8055104e3592000c13109061924027837506c6074c000860b0546363c6018875027236fc14884430392370c5da86210119072637d86f90c5624542f741398262120c324850680030004104408d88da31da000c131090619240008139011a141c609408d811a04c424186491936072437585071c1107261ed86fb0aba0ddc2a9854b03a637ac6f7860f0dbe31146f8408d86d60dc4046413980020f6c09884830c92076c0fe86fb06ea1be41b581d31bea366c3b5860f18a2171c2f78d61088a34dc31a8df905560a6c5834001827207246768cdd06d60dc4000808da566063c0cc832a8003000404681d30b8e184467a408d83a600042e386110ab2152c26b81310886120c324806b011a130c674408d83fa18f45379183011a1bac6ae823d1af902362a9855906362142000c13108860f6c241864903b607f437d86f903a607dc31a85ef0c2200046a1808d0dd634ca046cd430a9615640ca8c9109be2e72000c001044e08ac6b68d4f0dd606646ae40018c3a18d42f986fb0c8620b48bc91ed000243bc04641f79a7e35a41138a72839304e41ed86fb0df2074c6078c170c6a17bc3088c1b0dbe1bac60f9345181504e609c8bf7026204e45ff8443181e1a1c241864903fa0dd41b5875b162e29cc1558bfb063a4cec6118c1e827304c4241864903b607f402281390392318c2f9868706ea0dac0fb83f3055e31cc44a92db1a5107de331837506c60a44621844704f22b320e4c1db0262120c3248c631aa504e60988d9b088604c424183f08263013c0ed81fd026204e433181f7048607246dd8d9b181e17f466b88c3040e0f920e4c1fd0c160a8c601887523b234940e48dc2848707dc0988139009e076c0fe82431b1e36ec1e985fd0c161464997933b193e371c45987c90c8e1854315862d0c62370c6e58d2d0ca61a740e6872e8a33013c6bb8c7d1b6e146431686e91b9514660278d770c1607f437d86f903a617bc453804f0476355a121c1f704860a8c6b08dc11bf2076c0fe837506d6490469b82ab1ab5090e1518d61044a490469b41f7809e07dc1218d8f1b82368a121c1f704861bec10483e5240e305a1f2d2b719e5090e098804f03b6090c1f2933b18fa371c2a585591b6e135c2618ba887cb013c0ed81fd1aee0904535424383ee04c4121933b1b82383470a89cb0dd637b2159c22d00aa0232121c1f7056637041b583711b0e0f943c88243064d0f9631c930485670f6c0fb81310df61be40e982b30c2a17bc30883e51afa1bb46d742b38c7e01ec5fd81390be6076c973863f00f62fec09c85f303b61bec321883108020acc9038dec8567076c01988b70f8e0acc5fe851919e907de0fb8cd68a3307f40e98611268e1f2a159c1fd1ae635f46c487c7268e325a0e4c0450d0e076c0fe83750aa60dac9668cb7013234b463b82b300ce0a845848973039203844f141f7826204e433181fd041207dc022806b1eee04ac692882123e607e20fbc1310412185c09c85f303b607dc5ff823f0c8620ac34b8519248234a228cc29b0561) (ReplayFast.packedGroup 6 0x9e7d48fb9081638ea011c7211fa1007e1ed801e80330f6c0308019003f007c013802300e6337c2028242804f0f6c670840906b233b2011c02307ba0f7c01381a70b6616e42b041a787b60d6409c402787ba0f7c2da85bb0ac1008e00f83db1f860ddc20382431fb5007e15183db19ba3ed47d28cdb081a08247d4401980c20f6c1e8835900323e947d58417082638d47d4801f0b5a2064888912503321bb47c9401f80320f6c7d2806106b23eac2098fa9082e38d400f81a71efe066404b8f93047a228a00fc01907b63e9403083591f56104c7d484171c6a1bf40ca8f21003e06647c9401f85ba17642f582ed0d8a3ec200cc06107a20d640ef840b080e10247e38fd31c7a06647cd8019015e04b427081950eee1df4793881910c216b489282ed034d006603081df08120f441ac84071fa6102c71e81991f361bf4013801f0032008c74e803904560f9c0ca818f1e4e3d1409d82af103216b40d3890d05ba30e41498922855f0abc56087cf07c90f9e030835903be102474e86fd0bce17647c383e704de09e433e8fdc87cf01840ef840907a20d642058e3d1f8e04ac76e8f870dfa3a741158039080e179c2f085d90bd61eb43ac87cd07ca20642d68c6c87cb444415791250c020faa115c5e70bb210f4224867b1fb9077e030835907b63eec211841f1c6e3ee40ef81991f29077e03083db06b23eec20f8fb919c2179437e85d907ba17ac0ef86c3099e1b9c7e084ff0455077e1ed835903be3eea1e8c06106b20f6c1e88fa5081e3eaa1e8c40508363eea1bbc3db1f6a10147e143598bc21764322431b8846357a18bc337285d0a4e37e85d90bd61b141ee83df0afe137c23081490cc60a4c6b3431385aa0e5c9d34305a43220a2180c341229d0be61598d7085d3073c0e8835885bf440c66442438486338c67282091fa10ace05c8ebe85473e9c7da85b50b76337466d8876845717842f586dc841316e42d98876840f0e8c1de41a790f6113c46b4155888e3eb2030c06111fe05542bb822b11f2069c1038819054616ac241820911da121c47a4293a2ae23120d3c15507b63ea47dc829310321ddc88881a709c223142bf918c8527018447f85770b5a16a423388f48457018447f81550aee1bf425d82931f5233a467382af103216b42d484830b0e08ac2c28876855f1ddc8888d6709924492149c0610a5223fa030c155052623e43588155052623e437e85d90bd6449442f87631ace1b0c0308fd685270f7c2bc829309b21aac0a48c7885270f7c95241558566055447c84e30dfa17842ec85eb0d861b7435886d31fdd055629b8154834f0f7c3bb91111ace44940a486ab09bd0556159851d034e23b415788710aee0f6c1e88027003e006401188ff0b5220643bb91111ace13844149125118a052401a80af088202d445886ab0cc61edc25484ab0d66233c0aa8293241e4bdc3b4922103320644714872c856714740d388ed055e15dc47e853511fe16a440c87772222359c2709125118a11043db84c10a6623e2157c2b311fa14d415742b38b2223d2121c5bd19f60b7a0d3c24304560acc44381a705be0aba159c59911e908ae115857b055f23fc151c58b11e9090e2bb82a30906090c15982df11fe16a493e82af103215fc3bb88f90992359a16fc5bd0b6216dc67e88768567120c2a682af11fe16f467d42af8aee0f7c2d4927d10321aac3bb8d670292132426f88f88487090c151c577045615ec47f91290b51090e12188ff04e316f47da4243890616b493e88190d561ddc8888d6709c223140a480af0cc63b3435888f884570f749ff845b0cc602bc663420987ba0f7c2bf84d71b7a116c3558663015e1c12103d1110eee44946b386ab0292131c26e88f884070c5c18941fd8ba6177433f408591b6173c335408380a20454214808280a7014c018823501090786360926e839311143c9415b8bfa17d209cc1fd1fa63f142078fb8807719044e34025824e06340cc8025025a49040c9831d0a2e00ec09c832f0182299c5d3815b04663c9c0dcc4c51f55056e78f84c51efd03060608f3f09d23f0209cc193079e026c5d440c189ce13947a3409b80c23c842618f2880c3131c2628fb08077145c09c8fb91ebe3c947ec8f43079e13bc7d48eef1fad0096093812d037200ec0309241004a04e47af83cf09b9009609680250076018418e818d2482049c8e1851701363eec3728fc08137026c7a390011dc5026e27286e519423b72030c03b037204b40cf832500c23f147e786e91f2d018601d81b9033e0c94012806903aa01040968061013603140b8802881371a642bc92150b7d0186030809b22ba3e6a04dc64f047a1ba47c740619fa63e1411e8f988077009403481d5024e0104096851d0a6e063c0cc853303c23bac06280c300761a640e4832f02b61b342eb85d304321b7497e403b9f8e3e0c7cb823d1456298453489bd105215ac2c785a6804b06e40938041025a00940608203031e066429981e12546026c7db8fc707aa072c7918f411f2e00ec8df813b00c2475a03bc5ff00ed03060128127025a03040c78202818300940e581b9097601041038209033214cc0f092a301363eec1ea84051e9e01847cd8f2705d200ec09d80c084130094093812d0405081e0938025025a103c20d82090405078603481d5005212cc16c881083bf1bb47df40258372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d218ec421082a3e920e5c5690b1a17aa080ca89153e03ac4e6408d9d76144a043caa1017e2d42015cb69154e199c5aa402586d633f40128363262d009601287e719d9009601287e719fa000466b808d020201ec12d81cb0056272c37d868f0c66021a015c69106ea0dac155802a8397272c2158ce882430154565410182021f9c66b808d1b8204841ba836b05561a440008bf304b6344c60b41218aa6156475d818d03324c52080c10119fa00944e592f08203335c046810119c2334c66b808d0d224caa080c691000233e466981010bf217dc684410199c249ac945863319e5023667e8025063a272c043ccf90dca33a2012c02519ad00ae6698d5b19e500963f38ced004a000437d86f702023d746c9803f0c0a08cc0158ddd0c2e023409092930b8e20b421e9179233e1a0c04381e70c1a12ec5d58de082430f8c6c9408d80023d741198d93007e09bc405919f105a0f8c949402b9b2600047ae86fb0dee04846038423005609bc3408b831c2610f414b8de111821f2434b82b1039500ae21180011eba00fc37d86f70056202c21e8789011a19ec34b82970c1a0ac46f081cb8dbe2082090c1210df60dac37b86950396176ca02916b0cf64d54137843d262600aa090c00106ea15741b1854b0dee1162080c02500020dd42ae83630a961bdc66e841b0202048448181cb08b3116c8c941cb8396189400c804106e21564051901083970194312412199e6116430b841b0bee1bec37b82330b8e4d5c21e882d1056467c100826f0d06183467a803f233e079c8bc808703960f4c37b87d90d5e2e94344872e82031f9c0128cdd08361bec08081210bfa47dc60b45fd80022fbc119803f0bee1bec37b86172526171c416843d22f2467c043820103ce09bc341860d0d6a306a090ccdd024211660008cce8243047c3f3810112d6490467041018836000412d81011a0208cc53541018836089c535402599ba152c2ae84590fce000409080250c2618642fe87fd1eba37843fd810126251ff62fe844308362e7a2fec00106ea0d8c14685fc8c3300642a5855d08b200041ba8363051a1bec37c86150bde18646888dd704ee110c45a461983aa186430e88111a62110c47440258fce04842a5855d08b200041ba8363051a1ff401286190c3a20444108443157609dc68e831d1a0120866f2831d1a61204620d93131c3a4d146f247fd80020dd41b1828d0fce17f66888dd704ee110c56640258a96157422c800106ea0d8c146802508360f8e70e84230332301a012c0190bfa00043fd8f5d08862aec13c8c3307c6086c11f82c3044e2fbc4cb80251a010f8e00086f70c864c24416803d22f232341f182ff09761a123fdc5fd007e09dca0f412180021bdc6ec8d151bea00fc302823308361fec3fe92af105a45e48cf808703ce12ec09047fd8c3218747f3831d1a751fee00c8df500021bec37c86131c121fec30a861d0bde075469d47fb80023454302803f255e20b48bc919f010e1ad40f347e799fa1bdc9bc87228fbb2f143458b288fb300fc8bc919f010e1adc0f343c1891e0f023eac3a1070215ac0d987771ed632d23e7c4af0a62135a3e6c01905220a34051918a80df00641d8826305aa44c464781ab246a3dd4014806f185d1f2e8dc8f5c84ff077413f40cb8032031406547c18032183c6e640ff803203fc0024315834a0c540ce43178b1e16ac4118749070a0c5a3d6ccc9220e46f23cec3370cf91e4e1be92528ed30d0497e47658666343a3b0c33b0eb70b1c1a84759a1ee19ac0a492dc8eab13bc7dc4753858a3742379c56b0dd71cfc40b910327691b761d9817706824c8a362c6d30de51b0e07c93f48d370b5466846998ff61f9a237c593095215942d2881722061ffc38a846f09e119fe3de942e8c733f2c31c8fb68cfb15ac33e4359876a388200fc3530d8e0a7482a4019920e006400f89308033168c48380190e520d6233ec73f10461d24335c381040d193e06e864e8cbf13bc7c043cb8e420f2a324c3ab0c91196e77d8c8520b9193e5458d5087a316341e84649867a4c8a118c2311fee3fe411d8e468463192472e823120691926872822f1cb1087e110821f047240a200cc0190c7f0e54142463988f23b62310c8190e7d18061d585f58eca0a122f9c58d27e111fe1d3868b01c611fa2f5c7410e05140e1ba85028bcf0e4c71545e5881e10a472f45e181c235aa2ecd153236d173e1a2914c878f0e441e3454d9cd6153473b45c78bee00fc11993088b4f340c88b4585815e04ca2afc44508863a7a2a6c4091d1514661cf83be8a0f3e9c74d8fc88a07000414644ff871609e40d944e780020dd41b1828c89cb15ac1c092be86b30d647da44df882e398226ac2c11ba1133639983bc8993121c2d543c38ad60f0a263c33d0791130e00092e289830ecc0bb9322895706c43bb87bf040d119e83f87fd0999110619c8f5687e70e8c1f943c7867a0f1a1eec39107b910fe1cc830a87e70df43e08a9487e31ca406743e78da645443f943e58b0213621efc55f13310f7616a833d06150f6e16a833d07560c9a1acc3db1f860d642048fe487a312542d543778676474200cc01912690abe0608f4285471674289429388ae19fa121c09d108e1d84077422b8bfe4b92104c2770401077e3119302834f2c4c20a842b0842423a039c40708263992030c41f1ce1) (ReplayFast.packedGroup 6 0x3544058789233e1a5c416890d25263d1c20f93011fb10356137827704ea3f9c751845701a9027e0188e43007e04847e0806b013e3f3c5f082b1a33a3f8a04fc0311c86027c751805b02423f0410e92b7025a3fac9248795233e08ac1008fe704de115c06b409f80b600c472181211f8208749b587890d2e492403fd2b71fd500c60908fc100623ecc04f8fe30c5e0ac42108fd90f224c847a38ee300fe0fb475142b1813e3f8c7d98605006201540908fc1006e3a8c03f8205a6423b8a04fcfb30c0a01540908fc10c3a108c3fd82b1104e3f9c14b809f1fd501fe14c81211f820874102822b1fce0ac403f8fe28563087430e842305621a5c2fc407f824201fc7e042058532015467b8cf90f121e3c34b8401249208140288feb0c2a108420e8fd91f9e0b6c1fd84fd2596115424f43ed853208749b58ac90f11048609083ed1c86102c7d943ed824226f4314821d1f6600fc3028405080e3f3c7ec81991f420fb43ca919f260e08ac10086031d463f9c1378fef08ae07f489043eda606063c7a341219f6626f40908e4307da087444b8931031a3e82090c9bd0c52018c01881211f9e1f24751803702321d2c2ff8715052e3f9c3a88fea824300c44de862900c6087442c811f1fd60484315874f0e9a467c34b822b040a33647f347c9806208747d9860513961d343c487c900a2473c4608ee304de10f437d49cb8c52018c34b9249040a47d47f549bd9fc626f42048fb2937b18a4031821d269e17e62fc882b0c85266634b926d115e3b8a4cbd1211fdd24c60c38f2b25d6063c7ec472f843a4a1444b8067031e02647ec8255030e1cbc7d04897843a225c12a81991fb2226628b80c114cd225e0ff832c8e5f4bac7954715824247ec11246fb8252035a32ec6f11fb118963788fa086df15cc218854285b7029c228865c830306a42ae9234819b4fd41d8940504c60aa410a82db0df6033491a837906f6461c1b7896b0bda060431289c9238e26e2312c3b1280a098c154821505b61bec066923506f20dec8c3836f0d0e25ac2f683a10e2a1cbc44b88990b361c6c6b18cd10aee21b43ba885503624414286813b145a0164312472f866e24c4a17471594aa3ac441241818762501413182a9042a0b6c37d80cd246a0de41c9918706de25ac2f689bb14be460452540cd84c617b41d8940512d6461c34382a9042a1bec05780cd05b615740d4837906f60e4c397828709c20b8c3ba88670302165c687858d137e3af453b41818762343c38a871b0d9e0e8c195818113751cbe52f8a7514f615d40d983a31aa91bee1d882630552461c37c86fb22b23c7216dc3b106ba0b6416d855d0e5d25ae1d882630552085437b839b12d615740d491a092d70e6c37b83b104c648d48d3872e86df0e5c1b74955870246ca4a9c38109990f0e24783c290ef14cc43b49358b1a4ed2039c41500e51f3e12089548637106c18d402d80aa00b2112c055044918362bc87ce83c30e640f041bf8b3606fa229c4530c1900de01b8c0483e7181c0f947938a5a1e4a498cd0f0f79248e9d78816923b0e843a944cd899a16a22f1c5e31e360a6481548a58dee296a2edc8a5068e176a450c8a1285d2456516829d222d23e63458fec8c9f193c47c490d80be49249198fde920f15d46ca45db8bb62292481c3810742163c27283bf0222443a47fc56b0702476a47ec56b0f8123e67678edf05363b421e1c2b901c60f0a47ac38708e9205619d881491db12e475648e981be221a46dc18d0332145246bc3810aea06c2453c6ab114d233e1718780917f12a4233484f867e213a451c49d114522863de910b220622d213dd173248509e613d8e9f04f2228474948b98ad2310245aca2d1c36445a319c5290c6522c62b485a8914f0524889464785420a7480741ad816e06b22f1c6870cb60a7414d8ef48bb7509c590431d8436178c2ed81d503a6191c8e94027863a009a451c57b2335228613b8e94913f1efc8b748879e2a0d4213dc2791ec609d47c4427984f609e47aa487b812a07ac12b48778d824bca43ac62f252921c64d08851892e122c4d4484f8416435a091c1230ece16aa425c44f133d211e0398e5e8a071dd40d7436f85aa01bc37c80010a060dbc18440d3803600440694843875e4f4241fc8bf037520ee16a93bc8387006c00881c2905f0b541a0830a90433e847cc86e51f3520461d082bf1906324a3fec3a10702219c436886f0eee44143a481b3145a043c1df47e7892e16b23e2c3b501f207023bfc37d0f89070e2cf85cb01ea070a234cdd50efe0f02232c46508d21edc43387148fb30e0c89583be8f830e0405b8ceb24591b7e13186de8e5f098c8c386df855219b43e0828a89570e0425546afa21616ba349c777222244ca348c3a30ce5119e2b8815308cd089611292488d1300e41f440198146011c00c4683858a31849f4405180a222e2169c071232d04567e78ee3022a390a09ec13d05a61dbc0b646338aca16a2312c86710da1ddc88281bd0c33359c34984e08c2715ec24e85c282f705c40bd80ca8c1b1964053843a8033006488a45fd8032315a2e5c0190b9503f600c80fc8bdf0064632436f80320dba2f5c0192311171e00c93fc8abb00649d1454b8032483222dc0192375116600c85ee8053006401443e3a32a177421d43758e42033a1b5c12b196d0c7618e8e37080e)) (q (ReplayFast.packedGroup 6 0x58c7f3865325063a8c6088245032a063c7bc8f2b1e8e073414d805f007a04ec346816b0e6203945174039805a3f8c7d980190846390c2048fc1006e3d9c7c7802f256e107c7ec80390a0a3d1c4868f790c7a4b341228311112a1da406692de807300b47f18fb30032108c721840925a63f0201bc02f1f4200647d9802d1fc610247e08049083e3f642118e43031e06547a38f2b237e1e2434b9303056100be0168fe31f6600642118e43083e06647ec40198032390c7d9802d1fc617dc0179179267e12ec02a8fc1006e01240298fef00723f9c0ad8ea300ae190c418840100a23e8437887cf1fb23fc47a385bd1a91014602a8fc100923ecc0168fe300723f9c0288f670ff63e3a028c0551f8201247d9802d1fc617dc00c8e4300a63fbc017917900723f9c0ad8ea300ae190c4188401267e12ec01982fd27f2014202bc02d1fc6086c12082391f4235d47b3403980a63fbc0168fe31f6600647218033005e45e4546843d267e12ec01c8ff080a700b47f180191c863ecc0179179116e1bb44598fd91f42065c795405186223e3c0288ee2809300b40248fe2806f00dc7f840498c3a0ac201bc0191c863ecc0168fe3006600bc8bc8a8d1f9e111475191ed1fce00dc21e933f0bee015c7f586170c8620c420080831dc6028c0298f6700920432029d19f1f6600b47f185f703ce1ad47f7870700a500de0168fe3043600da02bc01900aa3f049aa8115026a268202acf8f005a3f8c7d980191c8600cc0179179151a10f42fb823f059a3f6402a8bf11f9e22ac7f8405580ae20c4200931c80731c1c106403784721dac7b3402f9f1e20b43a78fb30032390c019802d1fc608fc94980511fd63b8c9aa8fc100ae4c7200ccfb3005a3f8c2fb83d300323de4034802f1f82186c01b803900aa226c0ca8f2b007a01dc3eb882d17e24a4c7e78feb182218dc4298ff11d46086477185bd00ba02741fa84e30a7212ec0cc818f07d24bf43e991c5149901de7d9803900323de402a81951e5600f40168fe30bee20dc8bc919f07d222cc25d8fef039201a47d9802d1fc617dc67b91bf1ece3fc4022861103f2130c13786371c923fac37e87070cd23f9a02ac03900323de40178fc1006e3e3c0168fe30c363ecc1228f670ff63f9c1248fa10dda3fbc7f8870700a620b409881631f9d014e8bc919f11820a54100843d097609bc8a54039805a3f8c00c8f791fb200e4124862480733f6401b802d1fc600bc44c818d0c4900de0168fe3006e3d9c1198f8e806f00bc0168fe31f1e08f41158fa11fb20f3c0c681930182137404d8517174d00be1588019805a3f8c00c82271f1d006606a8f671f6600b47f185f700323f9c3078f8f005e3f049458feb0cae00dc7e780531dc600e47518289052500e62fb88af00c618743cd87db07ea1e548bc91fd08e211dc14c8039013a043c3448a8d0e7603b42b68521095205a44014053805a3f8c06a8f671f1e00bc7e080371f9e01141b5812b049e12947d08ff10b7a197201bc02d1fc618747d985f717e220ac5f689991d4500be7c78037005e3b8a01bcfb3005a3f8c2fb805b104e01fa017cf8f005a3f8c7d985f726aa3fac413929300be20b47a3917926023f64478809e803303547b381d3005a3f8c30e8fb30bee190c416882b22f21a5c0ad8ea3005e3f0401b824f1f1e3e844578f651dc63d1c00c818f1e561f1c7ec4037805a3f8c7d98f771186049c7e78f8f17c23b8a017cfb3005a3f8c30e85f70c8620b48bc815b1d4620ac4cc8f8e805b19340168e43005e094c7bc403184aa1932016c02f1ef23ecc0298fa1005a102c7e08f8f00623d9c3058c26805b014c7d0802f1ef200b401b8f670c1609447c7822523b23faa016c02f1ef20fb43cd84010f2a45e40178f7900a63e847d9932f04a23cac4598fef1aea3a8c0168f8e80a700bc7bc80551f6600cc114807700a6505c3cd40779f6600cc0178f79081601dc7e0405380a63f040178f791f6600cc03bd3211f1e30047714053805e3de41149254806f0b24017cfb30c62193410d824d048e092c7218f671f1e3e84019802f08163f049908ee326c61d3c8cf8603132d00be0178f2b1f6619341238f670c0a0934721803304963e847c7821b03aa08147e08057006e3a8c029874f22f2467c46080770402084c21e8fe704de3f3c08f808908be3faa029cfb30066014402982da84273ecc32682471ece18147c7824d1c8608147e08057006e3a8c019824b1f42086c03b82011fce09bc22b80890df63fac28d8ee2840b3ecc326824d1c8600cc1258fa11f1e091c7b3821b040a1d3c8bc919f052a01dc100860309763f9c13785f91fdd08167d9864d049a390c0198f8f04360144102402f9f6619341268e430066092c7d08f8f048e3d9c10d82130f1e10049b18ee3005e4c847e0402f881600ba109c2350425047e7e78e43023e3e3a2fcd2451fe1094e12983ed81aa3d9a16dcf4700323b8a164c0d51ef10ac69208f78845708f40e4421d845609dc16441c983323e82090c2530c9903560188f8e813f061c79540319f6600c4721809f1dc604847e7812b01a9048604f8ee302423f040e493551fd5072604f8ee30062390c10e8623056207247518041024e48e43978fe2856304847e080311c8601ac20d82b081ab027c771803f0062390c0908fc1043a4c8495b8fe31fd6) (ReplayFast.packedGroup 6 0x682003c06d0ad60034005800707b20f5c2c6940307aa4b644338781103216ac166825304f60aac88b822b075228b477687f308da059c36783d302da0eac1a281e106561dc446a82d10ebe0e1c3dc8111053e03ba1e9c3d907ae01b4a01886705561e0488b858d0ad620642d58a2d08da094c13d8581059a4b6428e83d50efa21dc469923f02920d1446842ab859a01b42b583d907ae163496c82ab107a0fa2155c06d0b1a15ac1ec83d72806206496c92430a5a23ea13dc253059a01b42c6856b07b20f5ca0188190b56120c96c851d0fc2217c1ea877d04f6100441e82ab071e0f4c27091250e06345c0a480af0d56198c8f791a52486242a200c06d0b1a15ac1ec83d725b20fa6296888484f701b42c6856b07b20f5ca0188190b561f8442f878110ce4b6488b8a2d0fe611b448f86e12249094e166806d0b1a15ac1ec83d7280620642d592d90f02219c129883d04f6445c516846d0c662462166c2cd07d201b42c6856b07b20f5ca0188190b561e044338883222e28b423688de859b01b42b583d907ae163496c851d07aa1df4a0187bf02ee10043e2875900da15ac166440180da15ac1ec83d7280620641f488730782237a1f4c06d0b1a15ac1ec83d728064b643df886707020e8c8f486e907790b3645e82cd11bd0f56036856b07b20f5c2c6854287a70f641eb83e880db01b449742f9873e2eda164c6e10e010aae292892884f714a444442538a4a094a115c3d907ae3c5c11542538a522482115c3a904a508a633c866c83834fd40c1c0f501e200a207ec3b501fa070207ac0f50305089e2b4827b22d901b603688e304560aac11393d30451089e2c983d907ae15dc11387b70a4e219c164422984560f54484888f0a4e08a411342ab845609f40b382ab0aee210c499422b8456249a164d3ad11090aae1ec83d70b262034155422787b20f541eb8593044d08ae29a822a8563445c2368a2c845708ac03688e284570b24158843d0b3a08ac16d840110fe24cc1e983d705f1100616482b110fe124c24488f287d3359c2bb8f5285631674489857b0b7e246c241849d10fe20f444683a905610b26167938924521c7c4928933088a0b2216dc57d0e3e1702115c5630b8201b4115871f0aea2372115c5770aea245a036c06d04560e8c16d892684571674115857b00da4e0429a85bf089621fc48d843f111908ae115891280db08ac475840110ce0fa4036859f0b3a221447d83a12725100611588eb08ce22142cf840100d9119e23383e98a3a14d41f488fa88cf08ac47583d907ae23cc2cc806d0b3a23ec1f483f30f6e1484466857711ee0784484406d8af601b42df445fa2221ddc6b388a7224900f62ce803c88b7047c26c44598d824502225c22b093a244a129c25309d21fca21fc48d08b10ace01285608497052446b422b887e0e8c115890505b6092a115c22b08960aca115c88d0b3608ac22d42b3920a0acc43f42db8a4e0b6a22dc57507ae0f642a1877d0fc21f0c1d1866b04a6235c19993aa88b30e841584457992a144a225c48307aa0f5c75e88c912363324345859708f50b361ec83d7059910fe21f8925088b14ac482443f84560f4c7d442b181c20ac2159c493056508ae11584018a3a14d49c083e9111508ae2ba859b07b20f5c3f1822b0f7a1fe443387f30a3a0f4c1ec840109961b8c33544018a3a14dc29a83e912410fd6225869909950fb63de882487d30e8c16d43d18d6a119a16dc3d907aa0b6a18ec6d31bee4e4a16dc6d32726164c6fb42958f6e0a52166ccc90b2e3c5a164c57707a60f6487386b123bd0ace1e983d719e215d415942b187aa0f5c2cc878303790aae1ec83d50da613da129c3d907ae094a14ac86727250a4e1c1942e84b3442c88287bd10da50bc37493b284a73bc40dd411187b20f5c2a187870efa06f408881b2849748a44934229849608a2113c7b7044d092e8b888692759089e40082268493092407180df1425092658e80e113d1091e154894e848b0ec410582ab11420db41998b8a84830904857840b219909062118417212908fe8859103122908e616a843e846b075429f847e845b074c8ba88f484570f5c1ec87b6845314f429d82278da613c2112c66f01a908867c98f9b08123e52044c57d0e25020e04180888263167c09881c4843f0ec41a193dc84270e8c1c192790ad20ef437486ef204e47a2102c58d0b5507b60bb93f5033603c407a811e83ab0e9c247868b20b1074e2b383d083931cac7e841c386fe476a0cbc84b1691060613480ac813f027c4b5417b813e06020b1c09f0385056e04f817a80df027c0374155813e1f32065c09f019504c604f85ca81fb027c07e411f813e17aa08ac09f0b8d043604f855c81db027c22d40d5813e1162014c09f00510336933870e813f0c742ed409b86fa476a044c55f1d2d020e283855f02a901fe10f82211fe608b48064077891e46d202bc56907810126881910b0b3601240dd40558da60062029c50d10aa440c9dc4051a04e4eb2024d39f0fe500f625785310a2900e60f68c08806f09740228258805f04ec02c872c805b016404e873480333e3c017802d1fc63ecc00c84231c86107c1158fd8805f00b47f18fb30032108c721841b1f9e10247e092b71fd60124035841f1fb20f4c0178fa1006e3d9c7c780390f2a1e5c3cc883710821dcc3768ff11fde))) (q (q (ReplayFast.packedGroup 6 0x74e2b585a30e52074c25f8bc10a521cfc40c91110a1a2f2a0e9c3810ad6074c40c8c2b176918ce319907e8e2b0cdc334c3a3099918ce3bb88190c6519763bb87bf1049146615f851887a7439c29483d288af168c32e856b08ae26244c0898d0916162c2d588190eee41fc4c785330c4a19a222bc65d10e219742b584570b1e0e842d588230e9232742b5858f1bfe03741d08983130a14b41c080eb099a25bc19d82630bda253222bc65d0e2a4fec3c9893e838f12bc2998457038d1c5632e93fb12751bee8868c9c8de314b4501447b8ad611ea370c4091f851a660a984aa8d1316345144669894a3f1232ec5a3094a18dc17145a18736151c25a870f091245ea22bc1790b42115c91346578c6e168c0e4c4a50391190e15f8b228c6f123c4288ba28c4b14b44c4461da0fe260230dc1a91bcd18661d08c9c8c2f0a44147804b0a9518562c78dfa8c0b184412d45f9815210ea2f5c2bf13d1172694c85c88bb7488c59f86b1166d17263958c4a8ac70cec15d83508a9b151c97d453b8a52250a282c5291645137e9f3831b09be422a27bc54b015904962d6876702490906120854c83a7074c1e08bb489971b3c34844c3804212dc756417382fa05ca244c6770d9111fe16c88a488ef08d45c24467891e12545ba43d98a5227e20b9c173005108a602b863f005d08160f49135051e1c1c63d41d584160d1c39b402f935e2e4c1148a1d07422f14017859922161ef41c081d507b20efa0eac381143a0e841df82050aaa0752114d3810451112e0708886887f1ccc39f43e9857e23a2114cbd500ae26bc5c983e9087e0e6c2b583810b1a14142d588190eee33c48bf8bb9015e08a20b6c16d08031dcc00743e995c60cf61d188fc85c71ca47e84205965211fc50e411d8cee19c406a405797b226bc2658057023a081417183ad067a0d3c9ea835d06be082c9e74205840a10041f49381068e082c2258383058a276408888a1066e2a8a225cab313f63074687877488030b1c1618ab287d328cc1628a5887b317e4571420588ce176a08ed261023a015c26589af03aa4e041028a1d074200bc2bb8781119e44440f48400840b4e040ea855513f507562b18b92823b26bc265811d03aa15dc10282bf13ca14ec5168781119e44441f4420588ee2bfa0ead38100ad047608e8a59057e291208ec2c7057a2bfa02bc9af023a112c4d784cb00ae04740ea8205091e130a19eca8105862b8a0eac1d515c20ae459341d5867a0f641d783490bd615a415c81d485c72ca415c8ae2823b498402bc4cb135e172402b8605058a276430a8ae080af172426589af091213dc02b8a1b1786113c1d08b6118921e0488587bd07062b04a174057858e15a402b83a1023a3dac27040579386283c02b82e3103113de5c88b810ad2015c40c911120720e5c27b4489935e185c5c88aff091227ea30bc2bf164e279430ac577023a1f52302cb9115664fbc5c045db95260afc55945c9899626bc2ed85f915c62e4c1638bd51502172402b8bc48b93206481c835d0b9117e61628b928bb72ca415f8b9287db375488583ec8a0f0e1c0d944cb97b2141c26583ad135e17e487f85db19162b8a2fcc5070b9e132a2fbc11f09b9132e26589af020a1a5429d87dd1df1132e9c084ca8a0f132c4d785f70bf20e0c2bb938107461f043ec83bf0cc61ef43df910b0eee4444283917f2276098c05792f70cda27c41ad8b008bf3132c2fb89af270227ec5c08dd50f021ddc8888c1d09c2231489d8ab3015e198c97b8b3883ef14dc0fb444d87c2113223bc47713f517de39186950fba4172274d1530add132e27484cb1975130e1d690ff15a640645ab42058ad20eb487f820510321ddc8888c1d0985132e5ea89af15aa10fc2b489af0bee2f142c583c110320e3c3bb91110e021c0c16684e11ace1aac33184cb015e052476645f78d02128c7e48bb90cce2b8a2f5ca9320322bca19ec33d13ca2a4c2c793f10a5a2c2a19ec5690bf217dc247833d15a617ac62c45f98b1e0cf22fbc5ab27da205c6ce89d887d307a41f442e3a2220b8c89d81e913e114ee29d89e501c6283a2f5d1f127ed176e3598b628ba30e3416645cb871a163416645c79b4235c2274c72109d1141e28389d88ac70b1c540402f978a312450e4007800e00ba016c0070059157e00386188abb001c2e8400f800e003a2a1c0070e7914fe00387f68a7b001c39845079baa2b4a041c0830a0d14ee06f80e11631146e7da85158b7a3ea2282cb29057e476a27bd16d167113a634a87dd1fd907560ea8ad289972b649f78bbe898745b45514235891e08d2244cc592216205c02b8b8088ff0e04408447b8faa240c08ec10f023a37fa23bc7ad1701119e162895c88972b84227901916c111161618cae887f125c5d643c385aa1fc219ec9e513b20f0c50741a1867a0682200d16d16c50fa68b68af287b30f6454982c314890f6615c82bd14650f5e1ae8d4087ab1a2c243937487a735e442f42e787460dfc66482b721f50b3687991730c650aae243868b1a990a7e3de881710aa0ef413dc8b10dde22e2129c3a1056e387c8de422b85ce30c20d0c39105aa1fc4006411185aa0cfc5c5406d9dda01b451640ef8aee1dd442a84ff118901b600386b300b244ec63c885f0276053c3b1816d09c24b543b7400d8f02219c3f98eed0d9e059c324400b812e) (ReplayFast.packedGroup 6 0x160c33c87c480ef200415f839f119a15ac15f839f00ee163445e4077857e0e7c29483810ef6163403b8ad0919b0edc2e4802f0b122332469c041243d233e2c482bf073e233629288bc9183490c3d1881690032304464856b073e26ac1c0858b119a25b43cb8525100246ca466c381073e0adc8d9852d1345232e2778fc2919315a410948c1876e168c3928bc8878315ac1c0877b0a321f0c3dd83c1153d22f62b58954916f123c5774759808e1d62459c3a52721116e2bf845a8f6b056c44580ca8d6f14cc468456f8d9a1ed2179c56f0d6e054c17948b182e22a92457c3b119a1229e23388a690cb0d744324467915e119c41f48af883210942138e64915739ec63884131cd9229e7318e7891433f247ee841b1f5920564ed881513e5226e00989648d4b1a94844470b8dee027c89880f702f502ae2b0870b015522663b38560912f1134217884a8777068c17f819c81f303e449683ba84bf095c9d2825e908f16044234895812e464207cc3bb249e03e2447c82723292236079940091170b640ac939691133ce433546998ae21a6232ec65d20fd21ee16082b7148d0eee1dd863f172921c636692df025d1b7e04b912685cb149c17243bb90e21b0c43883b107462b9c1bf8a1f0dbe0b541a08cd102221ef41dd8a828dbf287c4388ae716ca0cdc1bf859b07e620940ec862717aa1ef43df868702ce442c8818777145a1fcc83f80dd0d9e2f3c29986df0a2d21c65738b2b05ce2f1a135c26b22cd20560ee89c48f8b0e646c847b5a78a1182393c15100591b7e920914282db05340b646d181e2025c0ab819a8cff025c1a381ec827b440c3da87f30da204f207ccbbb172a03e443d86de81f303e436f87c502ea19fa36fc0f90e4e1b7a3e2c7270d022d647f44765818604340b9808b034503e65ca8765150603e419d881481f31f1407c867f143d20561c08a831656205450f837727f62f5240ac92b10e11f165418ae7074620523b2c7c502ea1d9443dc6c3143d1d963b28ae68f8b1ca436fcb2b0d2a23e45e3467f87022a0c1d1881515ce0cec33f41758416243c0eb834710f505be045802881f31f141da80f902de05d436f487b81ee03cc43d802882af055c0ae8028910f16041c3839b247e06cc0a480af09b61c1c33644eb868e31a20e8c4a90a420f420e7c1cf03a21ed21c4c6b307120142240c4eb090122162be871f0b85169e2b985a683e307c401445d98bb24e4a1ddc2c106760eea441c59127c911362b68431090a113243fc59b094e20d243bc10d051d19fe693867e8d270e3c349487387461dd43bb823f196921c62ba83a3120e02f405a866b09561ef4885910301cf34bc07348598512096a416c82d07f51d96414877507461d943fa429589520a52429ccad276521463ba88f4909f1c7c9bd484b8aea45fa073ceed145a04ec073816c8dcb006489f8fd70dca3f82424c7070e8d211e1cd87131dd23ff2421cd7f1ff921061cd86770c121c4a41fd09921a2108473d4831a32a0c4475c482d85a6209a23fc263076211fa415cddf034e211a413c63524820ab22afc13b0abd20360b3803c8a8315044ba480b8ad231fa263c391098d200e124897c90030afc4d947fb8572232a3fcc33f1ab11f5613487d486170db41af830a8fef20a44b047e1844e2c123edcd2f15ed1f66369923a85931ef40778dd084270e0c1d1858d24f2084c14f87bf2206444416491e880db44ec42a910b00d91b7e8c3810d0736456c36f44a7894e1f8a13fc2c304fd1f5e4ee866714451f561d892028fa7162c50a47cf81e603dc01447cd8582294a3e4c52d0b491c1624a897c85030e343338829017e1dd43bc87050f6a1e8414047519e221362323d24122bd0a6e3a886471dee0a6c77947b99f063f2c14d8f708f373b0c8e544c98b1613223a8d04d203e0a6478445a1895e16822b3c1a918a50f561d383d48993159c264455d80be157215cc2b902161d4231bc63710e107561d881d48f330e5c9d84131876604c23cbc1c904511e4e1d8884e8127042c04944658b2e1192313c3a1107d11be28f846e8abb189c2ae406f872e01ba3c1c381003d1dce2b589528ee30e6408a870e890f2df42438b848ed7162c509476784ca099c21d475f873e0adc6e842ab8ace0aaa3acc043025d0ae658182b9156d1d4642482c5152d1d3e44090e88cb7178c32d474d8a960a2a1fbc62907ed1d2e1a7825c8e171c2c3388eac8127005c04986631831038e07189be87cb12bc1f2473f8c0e44ba39ec36d028e152a0e4d26103911cee13280ac8e6b490439a467b891e12545a7460f8522183c33d4737a4823aec1964735a64a1cce12e933104ad1cc62d184a48caf195c4f4472f8ba6491a370c2631b1a02640228d1a8c1f0a44307828a8caf08d45094541892a2c5a233c42b083e39820e9c6e11fc907260e9899324be074c2d18467097e15040e44467a4be168c0e98467189517262c088768a83123c5c244598a8e30920e9c1d324be168c438854088af02a42b041d383a6115c2e484590cad17260e984570b461ca406d85c88e5b0afc1638a488a1b28342868a1487a7168c65d41d383a6123c2b583c110320f4c22b83970702168c3948fd1094644dc25f91db058e40e454343d3870215ac0e983c110461d2428c88190eee33c424785a30e522c5c25f872d07a62cba396c2131649)) (q (ReplayFast.packedGroup 6 0x52416a8ec8887f03ec092882a879317442c7893c824b049403d80fb279615ac1e4858f09824fc42c785a9103244443bb8d71224a2ab435587d8879317cc4e7412580f604942c7843f09820eb41a583910b4623a41e444c78e563b22260d3f1157110fe092858f0ad616a440c911100f610fc1d6834b0b1e15ac2d4869b102d0c2618480010e5510fe9f890e71561049607d812513be1f4c9f84125847601ec07d8125072210fc1a582d51d9233a4395443f8332393a092c9f92012273a03dc07b0a3a0494466843f1335049623d807b0a3a0edc07d856b0f8a049421fc1611a0904961db87d5067614ea091c6ab09b901ee1c0807b0ad6048c2c786c7098e16a440c877722220cec4ad84c11291048e1db80fb09a624dc19d843f06a101ee23d858d076e08ec07d84d30ad616a440c882322221d241a883331192202c45c86630d5601ec24787f70fb2143203dc2d51b0a01ec07d8125024602bc06e868311fa055c1868045005233bc9154683817202dc4e9453b87b21dac341853a898f163c2d488230e92131c1a8829323cd08ee1a0823a898f163c2d488230e920e84266875b1b3108ee11d81a5098e1bdc1cc872a898f08ec0d185a311d23f6c1d8817f098e1f12474ce4f0e491f5629489c08e570b546c286dd02ad069e2d181a68477168c16a8d8504761bdc1cc81e10dba055c0cd817f0a7108ee1d8851d01f6168c11d83911a5508ee2d1872b1c8a3e8c7c884d3047615ac52e83530226256236ec1ab0fa917462e8899481fb102c7e140fb876a0b540bb86dd0682361490d821727e6448c9fa854f01f6055c0cd814701fa011492b830c8fef125424793f1158d1b563fb898a89df00647a084ef1f6d10ce2d48817221620641d490550ce628b477682e90ca6187c36a84ed0a7e4b6423980a10865172e4e785cb13f110de2348bc084d3162c4ea40c584d203cc21b80c5015920ae4748946834f1ca447d40739ffe2062030cddf1056069c0398060920b10448604903858a28da47fc6cf08c91cc61c5856b0361008e3988637004523f613492ce91f7168c25286371fa1192672492570c9108469a0821091f3206496048f7826a04cc04580ca91e714b455e48f18abe06ea0b7c09102dd23ae2458a0691d324e42e5894291c714a450b48c9928e277c9f78a14918f0e3c2c78df3050616a48ba855e8ba325842e8898e90971eb45b5480182c2341a3c1c52915bd0e961d287828ef72e1c5bf85d1155d1dae29489d68d53024401442ab8f5a2e12108c63d04220aac5c986a90a5a2eb233ec3a5003d0aae31e82110cfa0aac2b5876b04262f2a3b5c3810ad60e942c791bd01d6442c6ff848b053e2eca155c63d17320aac382c52d16e10aae2b482aa8cfb084431e867d0d5214a42e487ad17811aa61d2856b0f0519f6108863d0cfa14a42e48b8c8cfb15ac155c3a51be603ac5c2421180ee287403b821113fe2324511421180ee18f4354867d0422282c1558a128cfb0e7c2e4867d142e14a43b588bc8d5301dc4ff467d93fe0adc4ee463d800e2bda2a0c05902d905463828540829b15ac1d0858f102e206488587770b5e06f487b917f02a2053401643839246490a003d341000d09ee2af81bc800f01dc003863d0b1e15a44638b0307420e0c14f82cd221616bc0de855f0eee1df43df881910c209ec149455f80b2157c0d8463d8ad2084c4f04007a682001a282c7750dd237220b6c38b245a02cc0d8803502d9001e03b800713d22c0c59483a1100108462d1877a800f01dc4f48b2f0b9214140034049868205fc36d832d0c7a145a003c5c90b1e01244da85a9102e20648858777118e2c0c58b83a106a616bc46b884b017a02d482a867d117a20a4003833b0f4e34e2024c5a30e520e642c785830e221c3c337811516060e84354867d102e0ccc19d80490422292223bc473110501de03b847715ee36d4581442d80fa0fbc21648df8bbe401a3e4caa716aa46dc5b4447788ee2d6c664886d0f7615ac3e48b4a87af0f5c14248dda7de2cd246ac18f04b9233e9f88ad088ef072423b42d78a4a0b5a237c68b170911962b584a90a3e1194237447780ee36d423b899288cb119427848b78f2e20062b588c08fcf147c9f847c98b16122c3e447d9a2221ddc1c784e11ace3b9c38146eb892e4fb203bc6eb00ee2bda375c3b70b461ca403b869511f22d6a368c5250fb1194688182c880ef01dc0e4c3b305aa4fd41a081771a8203d4368418584ca4b3a03bc077039225bc1d181850ea62a243cb893510da1eec45b9376830b01dc0e4896f076e1ef43e191030f7624d48f492c1005e1b3c57881851a3214743f38aec839301dc0e48651076e15ac40086eb005d20062b5858d074617240bc89790a521a443b986cf06663052328c077039223244bf44c189fe202a0e4c07703920cf454783a3091e15ac47f86511b621b3c1a684c08de7123c58e42df8a4a1bca03bc07705be2614664886d0f7615ac17392430f2e257a16fc07705bd0f069fc925700a90b7e1c083c10a321e5c3e185250f761ab203bc0771002072416f46eb919e490a16fc56b073e1bac2c688bd0b520adc40b82df12cd1bae1db85250a5200bc2e486ea8de7162437946eb934e0b9c4b441c9876e072401785890ad6233437548cf902e440c49a48cd876e1f16292802e80ef01dc46787968ef7) (q (ReplayFast.packedGroup 6 0x147467d85ad10461d2429c8025052e0adc15a812d08a239147da840b1f86115427e42b581ea001c9be864d1fca00ec2729147047a294a00fc0f507460df41df83bd066a04bc04b82b50ad641fc00f8a42859b05940d492a0856f03d400389ed168a2cc40a68a9a840f1d84535416b880205aa0e1c3850746070c1708206854b089c4ca412587e6264a07ac0f5075e168c09240f581ea069a11ac54f08b507b68378277205d048e1cf823481eb0a9409182cd01ea1b0c15b81c081eb048c2b5838127ea03d40bb858d01e20e8c445811f005202440f6819d0666147426642cd854a048c2c482df0ad61b0c9fa80f502ee19fc15b80f11116047c014809103da0674199851d090e169440b881b22061d0c36993930dea1e943208a3a856f4fd407a8177068a03c444586a903d90a96091800702f108d615b88bc82f315fc89193f501ea05dc33f855101e21ed4445856f0052047c048804c827b26a4345897c824704f4166883d02f2048c11a82a482f30b340bc883d027a048c152858d0ad60e8c19e8ad1091e1a248ff86cf058e0a7c51842cd827a048c2c682cd177e149446742cda7de2b72152cab127de2dfa091c13d024626b211ac33d152208d4568413d82460a942c686330b1a001c03b83b505a20b340bb813d0d9e0b5c114858d000e147c95493f1102e2a7c3ff846485af16344d78985255245dc23242d1800e20f44c088dd15310b36003802f13021f9c54c42a5854a197403b42a58aca048c0bb82a5074616342b28007059a0cf454f848f0d1247fc36782c7053e289a166c007130d0a960a9833709550a7e1a393e2827b0d142fa41238d8601dc2b58387224605dc1d9858702460d1409e851d0b5220643bb81b10292066c04b83d6827b0ecc09e4123a7f61b0c14f812315b22efc58f82e71711048e09183f300ed0a7e361807704c341fc3bb88f883971b0c03b41c1a7ea4fec06e8b7915fe0f545c0413d82ee1b7c0d18d4101220b640e04125868a076a091c58d00ee4fd49fd81770766037458183a708de1c6c433886910d645c488c8ab704c230c415282d117262e145c681ff11fe0cc207dc0c511ee03dc06593bb0051008e0e586650865001e2b582dd004608443688006804704944008123027a15ac01180fb14460c14505843f1032490c50e4123827a048c2b5802301f6084c4ef4123804603ec9e589fe80f7215442f910b0ec60b5a011c12505ba008c23b807b03c2048c1c0858f097615ac14f85a90a3a0f649218bd8853f0e0440c88230eee1d241e1914704e70cec54341238ad60e041d0858f05ba058425d82730b52147426e86ab053e1c04091830110a90a7e9218ae484e715ac1c088171032208c88587770e9216bc1399147067628e2139c3a10b1e0b3414f413d824a4f2c139407b88ee4f2c2c7856b027a01ea23bc80102490f6609183c38ad20e842c782c906030b34357412382c21df4430812311710b5e0dd82cda21606f40e7855e8047008c0f7c34d05aa082c4878d8503de00a40798c2080f70b5c2d4402380f6168c0114273a4be036a03dc12500f61724139822880f7049440b807b069a1b040b0830b0f5e0d9458042738c6e4dda134c1a50336147489c412581f604944ee812507b2163c2b585a9027b0b3440b412581f604f44718269076e15ac09283990dee168c39482d506820ec4395882f1bb61aec139821719f617ba139c2d506820ec4265832884d303ec09e83c301f604f42b581250b1a16a440b88190ffe1ddc4148269279627e2134c0fb0b1a0ec41a082d50732168c9e5872913ee1c442c1866f0ee2085c193830102ce13cc4fd416d874220a428287f4829b11ec1d0838b0ad6163c2d4835320aa0a0c40b881900b21ddc174816d08ee053209ec273027a09a42968ba8827b09cc294856b027909ce26085290ad60ea44608272859b0b541a088ae84e7163c2b585a910321ddc1c58df305060164174816c84d30e841c5856b0b1e1b1c1a984cd05060b0406e833302ce31a453e412581f609a413989d701f60492139c27304d215ac109838f0b1e4f2c1668ab084e709a49e58ab9074247242c7856b0f060d4c14184cd067603740b3833318d228e2134c56b04d2084c9e5826904e603ec2e5426984e609a42b580fb2796280434883d30d9e0b043c989c887a716341d188bc84e709a413993cb0ad60e2c2c785a910321ddc888870309fe0f4a139c56b04d24f2c09e84c7171d04f62c785a910321ddc916838b102e442c16e83a10d8e0d4c2d7827300b2440c9c9813c898f4f2c2c785a910321ddc40b9103221623941d48eed145a4e4c2a044c1a7962e32134c26901f62864134856b01f614a49e5821313f111a63f98eed116a1b3c32342698ad609a49e5838b0b1e0b341098b8c84d314a45e9423b8b1e16a440c838f059a0ba4463412593be0e3c13482cc80f708ec03d86f7073204921e4c5250a522f32092c2d50682131a03dc07b024a0f249e5862487930f240b081250a3a1494682805687934f2c1e443d98a5223ca1e4c3c90ad601ec2c784690ef50f26092807b01f60f0e9e583d8824b049403d80fb078613049e5856b0b1e16a440c91110eee26541e486d4898315ac4a38939060a2504310843fa2220f269db87d8878704942b5807b047603ec1e48391069610fc2c785a910321ddc1e1896d0e62) (ReplayFast.packedGroup 6 0x365425586271b721ef405a80bd0296016494381cf0801007e31e856b070201fc33e84910a46031c00f40e588e603a407287e30a8613b434f84ac856b04bc1478097012207ea158cafd1a5e2e02155c34d02ae1e62037c34100dd09a61be82bb10ad096629086c484a70d0439541c9870e0bca0d4c59105c906161d892bc829f0db4421414d8b2613ca09dc51d08cd048e36181c8819b06a423f40c785ba0842059c0c7030901ce0d484c280771be406640238ad60e0a004c0091586002412c8aeb00e600ea004c023001226849f78ba2801300ec00480738b1e15ac09d856b0a5a0aaa004c03b0b1e1bac1298007001200ec0118123029a163c375838b0ad614b403985a9029e205c40c910b22061ddc91680b310fa039c884897c829b163c37589868247048c2c08009072a00ec2c786eb0046001c9e089870c9a00ec09180090716053415a4253804626ca0a6c1dd0c823d82011c023012e00241a7803b0b46076c1ce856b07160b04134851d029201ca011c03b0246094c1588a6b071615ac2c78a87060a29cc011857f150214cc53c848b02990ac61298123000e168c1588b4b03ba1c847b493c50d9a3c447578ecd02a50ac612985a30c9a1c843208fe484a7002401d8123000e0e542c093c10716094c1588a6b056b15ac296807302920ea446083450d6e2a02158c1dd06720d147ab42538c9a2d2c529852d0c823f4c2998252807700242d1803b069e0eac0ed403b81ea281c00389f50012271c326803b06720d147cd412382462b740918261000e2a9a091c0f502460ad415882b70ad610da15bc123056a26b2158c94327de2832091c009068a002415b82b10246147400383a9058202441d588d10292059439882d91d1d0b062b5858f04d2068c0a4816724f61cc215bc12301ea0ad42968a04856b14a409142b18792048a039c58f00e616a2155c3a90475048e00382590ad603d415581230b1e16a41308819222244ec5e942ab8ad627d42c7838b0b5220648888b6921e62d7a12cc63f0011094e2b5858f0b52205c88193ad16c5091619c81dd05860d5a0e1c17f224d06ce2c68668801f05fc36f400b8caa1a3439c88448013002c007856b001203745c283a90c2a122c5b8400b8016003e004800f0b1e03741d081bd0ad60d4c1c0858f04b1069e0b8888a801f03d44ee856b01ea001c4fa858d0746003c64e87c30f7616a447586f082db445c3438244829b0ea42b590590b56185440b881908e6129c349400f8ad6003a004c009034d04ee9eb852d0e8103f64258af8810f442c88182b08047148c011407f9bfe4afc14e8d4c803f14b45a0400f8b56206441187490eee45fc0e190f68013003c03f800905562c0a007c0090e0a042c00f84bb001201fc14b856b0b1e16a440c8777102e442c0038b3d11c22adc283923f029e052c1d490550ce63bb451680b300b200b40078473280613b434f87b080ff03d400489fe801703d44ff400981fa0534004852d17461eb45874009829a03f403f8009159a14945718007154e05fc2758a37066a451c3e187bb02750026292851d001615ac14b810b0a5a20940b6831700121ef2005c00716aa002c0434153973e0c145d9407f81fa007c29280c50afe147400385a30a5a2eb4257817f09d61ca422d8a6b0c9a1d44045821500fd053607e80f50a5a281a07ec14d0ad60e842c785a910461d2464e800701fa2a9a0a6c0f5000e1e744fa401f803e2e34294801f171a007c2b5800701ea27fc2c785a910321ddc83f8b3c80130e842c7910b220606f438d846d0742163c2d78009037904ee2648ad6810f13245ad401f810e007c09d814d04c22b720a6c01f010e04ec1308bc107421bec1298b230b5e059c0a682c109d629f20a6c4e509162ea2004c05909321fbc3ae876d001104ee09d80070a522d7a005c3810ad60e8400388171032208c88587770e9216bc0d8942f1ba2059c0a483330016040209dc3810ad60e842c78773050616a4199816710321ddc95c81b082031f345534087810e03d4080812384c2285a080c0070a5227ba043c0f5056e03d42b581230569007e07a80070a3a007c2b580870276163c2d488190eee040209dc9eb04c227e2080c101156241fc54c410190521cc45bb81531665021e00f856b0a3a04042c783a10b52208c3a48c9d0a3a15ac2c785a910321ddc1a983a10506016440b8007070206c40d983a5027600d4043809d029a22b454e8a9f0a7a10c43b78883250d040628e80f5020215ac28e82d0856b16a42c582611419048e40c877720fe285a07ec58f0ad60e841418167117a048c160863d09d6294a00fc51d01ea007c15a856b0b1a16a440b88192216440c3bb82d701fa445c516846d20fe2dfa16bd1032216001c4f59117145a11b459a42b5803e120c28e879d05690b461be858d0e290ad628e80f50202163c2b582b48203001c2b589cd0b1a0e8c1e981230202415215ac5a910321ddc15a42b7800e27d215ac58522fd0406160863d0d0e45a44dc40fda0fe27e200fc01f0b460b8a00fc51d0b5a208c3a488190eee040400f907f1719007e2d1872919f614e4012851d01ea05fc15a8695003e3fb422a812d08a23c3c7228fb509fa03f215ac4eb0c9a3f9430c803b04c22812080c007167a168c39480f50a3a3b942d688230e92001c15a863d0ebe040215ac5a30e52))))) (q (q (q (ReplayFast.packedGroup 6 0x2d94167922916c609f40b38b5b03522d2a0bcc5370bed05d60b086c109b505ae360809c81e703cc0d34015802a17a40bc85e916f600542f4816b02ea075c9aa835d04160d1c90d88d50272020c5cf41a782e641e20bac175094105e6315873f0c8905de7978f3708123cca00ac1d70bd20054143820b01a6096c962900481a7028c0938ae8802b17a40eb820b04c60ec400a80f702f6043416c837922b24ac427340158146034c00a921115d205540f592b10c0e096a0b5c26313fa19b2080c10125ee0ad48ac918682771ccc326410186b64b82075c007089d028666490f904d1002e2c983a30aee0b24182910b22063bb451687f3222e1b5c27687e3014211cc00540b1812e04b48d8408788623324433886b10da1edc3a2910501d500e60038039010e03e45b08b9717ad021e9c0803902760e8c5b18a1d066e19ac3de80b10cd61ef43fa8889221628b406e8eed02ce0dfc2cd81d90d0e1b3c8a192a3221628b406e8bc51772021c24e86388163440c3ee91168073001c08080f902761c940b581770d86001c19b816b01f205e40588039068e21ea0bcc0070cfe21ec3bf4177800e03e41378b670746014c2ec8b5d02f22d4a0b5c00701f205ac00383a316ce19449c94101a70204020b1cebd02c614dc5a58b5b232e1a5457b852707de1a2c861410182760fcc1d186d3272621b443791050e9227d42c983a304de28bc6e881bb0ebe03740b3810109d62bda0a5c8a3015e06d2060c0c10eaa006209dc13b0296054400383a302ee29445eb4177800e0df41d1859304b205ac8a48bd10d862cb41bb867f150905ae00383a30da60cdc8a48889144105460038b64829704ec0a5815081d7164c459868b01d612020a8c72316d22d8c2bb805327722d7c43385370af23acc2a78692829704ec0a583a307e62944572414b866e4e040a8413b8276052c00380f907462d8c5ad86d3272621b4882938113ea46f457b8a2f01ba027a05ac00701f214dc0d380b48297052c19b815187e628745e2866b0f5a1ef46938b28816b027c3e780f7012205ec05a414b800e4e0407c413b954e0fcc571400980122472092c1250e9e220484186e921e10496355880f110243ac377908481eb001c63340cf914e04ec067883f083a4292067c429230902c600386850d49026e003881480ef001c55a8e0f1321017e02f8a7f0d66293a02fc6b10d6a295202cc4e90fe500e60038cfe806b001c067402d8416329a011c00707e100263de910b1979001e004800700464f2c2d18adb00dd007e37b80cd03e1002600f802d001215a401a821316790026016803500722da403b8589001215ac01a92510cf616ac40c8777001200d49288b3d19e22d5201cc987006b00d42928076806b007c016807707e601dc1138035007201dc356881d0fbe205c8818009004620243438b730bd2125c5c3842d14bd00e603b83f3054900d601180390012173c2b580770d5a20643bb8507247e052c01a88170b46016411680b10e520024928802304c60e6c1d885810b461c3c8bd86b9023a085c3cf809b02ee26942518f51204a017c0e6816a8137026c4fb4059824a01da01cc0390ad616342d488190eee41fc1c38023001200b407a83a30366415402c83350d0e17a453f40f5807215ac2c685a910321ddc83f911122762e3a01cc07709c603d401185a30012493c1ca800904c6450433c93f91ffa00e492b81d50d9103d603b83f300ee00b42b5858d0b5220643bb822b03960ada04dc1cf0746008c82c809b0d0e0b1c2f489c68047008c03bc009003e1e5a011c02d0046007c0a88589058201dc004925101ea0e8c11d86f30ad60a0c597423b858225f207ac01f058203d44b84151858205444be40f582a2008c16080f524a21f8403b41518ad6042c2c682c1004601dc0a885ab10321ddc11f823a85830e9c004801f116d0ade1168b768047007c011865700462512158d10510da4e4a011c0230f2e0022155c97d0f5a26a20f8c39706821b7412982d5259236140f8428380b216aa130c2c513b908fe6788b1684770e1c57d422b8c3a263a108c6310659073e24a8a0a839712a429283d0838310bc226411fa5a6465c074c071025d039e33c92f481cb219c881822a818f198c9cd40bd80420aaa05ac2630762027c45280f301ee047c18a4059870e20645ee8822803f002493085a30e52007c05a80090d8615ac5b88a0704260e8c5d9870b00b102d601680b480b315ac460890116e22d2c0368059176612fc5cf40b5803e168c394869522c1007e016801f0a5a163400486c30ad616a440b80b51a4e27fc1098a22816b15ac2c680090d8616a44118749102e349c4ff88250e1627d204ec58109ad007e00f802da4c2002200fc01f0b1a15ac29685a9102e00b40e5863d017a0e9c11f823b117a2e62016c52d0ad616342d488230e922064888882522762e6200fc58d0012168c39484bf0ad6042c29680b50b52205c40c91030eee02f41d482831be64eb4063802d003e2cf2016d1030fe6445c885858d0ad60e1c1308507247e073c04e80350296039c072802c817b16342d488230e92205c88189ff104a24d410889f4816b14b42c6856b039616a44118749104a2df42c6856b0a5a12442d288170fd6440c9fd93f503820ac406e83ef086211f203fcb110f5a2e9202cc56b11820e042c68337104a) (ReplayFast.packedGroup 6 0x282a0b4c3b700560e1c0d780390a6a0cdc5da88250b2e1ef49fd81d92216440c505868b08d22c5a03dc16105ba06bc29b85790702204c06d8eb3141601ec5de414d854a16541d08381029a1b4c9c9813d145e219c4368333067603743bb910514fa3bb404b816703363434097414d854a07440158571070216541d084e304e6053414b86d3272604f44398a2f003221bc19981b10a021d240a483bf04724a3c545414d854a15c41c085950742042c3699393029a0ac414a8a2f10ce05a4238877705d206c4393917e84e7014c15282ab03a200ac1c08595165e1b4c09e81ef04e50aae15280530da61c745e542a5854a4e04155414d829a4e4a158c52109520c72155ca17095214841d185930da64e4c434917109e2281c1f78a12854b03e40d68053054906d607c82a4827b0e8c4294111856a04449c08944822304f408889b2827b0aac9e982b4822315dc09e89af0712044209ec2b5055604442ce813d0a6a26cc89d885507560d140bf88d12206068c0da87f28557044415a899306fa166c19b83f30c4e222434c89af02ce1b3c01e89ac827b167429a82da82230ac4015813d0222256209ec3810056166c19d888903b2189c36781670ed204f2088c11105550ac6015934113250a0e07c87208433171490e85be838f4fcc01c41c19e1e218a0decba5174245245a1407b8aee12ec2a7858709b601ec9db41b58d9e010c45891a883670b5418493a0829b20140a641a98fae282a0a8c00501fe0dcc1b080170cc60a345cd400186e20004183414b9f8639142058fb4809b043402680288203022c04b821881f7107416c40ef883e1f1c4038282818f14741cc870f0d5645ec3318535078e2e145c68b7d172612a45b884310ada0f8424283f480570544015938113e900ae015814b02a203bc5b180c71c4e2d7a063c0c7005606a2077c0c7130e00ac59e81b300562cf41d082b0818f03bc553802b167a054401c859d1c4e14d43098b5f0b8a17045aa857116b6120c2be859908622d2c5b483e1112e02bc07d88d7036a0dbc3f187870fca031c08041b5897a3ea2080cb5b0b3200ac59e83a1237a06f457b80dd020103ee5ad8599090600ac59e83a10eea1de488587e9237a06f49cd8af701ba198c08040ef80562cf40a880390b3a389c3098b5f16aa2d6c05f882903822d2a015c0ef0056261c0e380fa81df05440158987059e03bc1718b6881df1bf41d482e1154e3e440da80ef0f462d8a170c5e705ca2da40a8802b130e0b3c17080dd026602bc27087752206071c50887db16c50b960a8802b130e0b3c171c84f110a2d6c57b859d0e3a1b4c5b142e182a200ac4c38a2d220a21b43c091110eee09bc16788d909c202bc51788c5222e449430f86630ca617ec34e853f1072020c9394007800e2c6a07cc00701f10b7e0038374832f001c0cb42d9800e126a16bc00716b10b460038c4e8583001c4bd42b7800e24aa15ac00713610a960038bda850f001c4c84283800e14ba13dc007143509a60038a1e84b3001c5b7423f800e2e5211dc00715cd08b60038a348457001c4e24227800e2a1210bc00714e1084e0038a8283ab001c4ab41cf800e29a20e6c007178d072e0038b2a835f001c5dd41ad800e2f3a0b1c0071761035e003899e8173001c5a44051800e2c32015c00716ca0ea4015857900a214dc2e0854f16b631243c0877720f606b2015cb5f005602e457b402b80562d8c0b18c590f021ddc3ab85e7154d02e65af802b16c6058c2b883a91d8a2a9c9f481cb0ee900ae0038b650216167429a81c70b820b6c2bd8b6916aa02e42e38af71d8a035c340802b1d3d06b60038b651ace06bc5b48b550e3e12fc553838b0359072e8858c4916b5071e0038b650e3e06d60038b6916ca069c5af86850d6214d47eb852b1695069e1d4859b08be219c3c087f303761b3c40640fb80a22d7c5b180fb02c7001c5b2871f22aa2da2028c0510976058c4fa81a70452052c003859516ca236438f8b69071e15dc1d486d3272628bc433886d0eee441447841a7800e058c4fa8b650a6e15e425d88d90b3a12bc0d38b3d0e3e2da41c785770b360ea434988350f021dd413d81ba834f058c4fa83b70295058e003938116c901460038b650a6e15e402889f52426071c16780fb80722cf2028c00716ca052c38f82cf16d248a41c7857716c6014493080fa8297058c5af814b034d058e25d8162836732f45ad41a7967a261c2cd81a706660cec529838110222bdc2aa8aa71a1e1ef448e41a78b362cf44c383e9034e2bdc16382c514a6155455341a7800e166c59e83a116ca0d443de910b220606ec9d993ad02ce1b3c5b1803d02c72d7c391816316c6069c0d4cb3d0752166c4c383810ae220443e08af7154e1554529833b058e112c5ad41a7800e2d942be93db000e2d7c5b285350b3a4ea45aa8b4b07c214ac28a416387524e4c0b18b3d130e05e62b887fc82c72cf4271803882972cf401c8007029627d459e8b650b3a14c4257817f106a00f49c686df0f7a19349208ebb14a634d4335414b82964fec5b1414b800e2d94271816281f7001c3558b6516d21c8c35882cf16be48a45b186d301f6215488187ff0fe6069c4fa40fb800e2d941678aa716d20e343e48577118a198c0a58af7018a03ec00e81788297001c5b282cf24522d8c69788670eee14dc0a541a7800e)) (q (ReplayFast.packedGroup 6 0x48a05cc5370b3a12bc46881a7106a052428189a280a3001c00680510f7a02e405d882516e102ee02887bd0eea02ec4b189831312158c4a8824b05c102ee06f8a2f0d9e1b4c017817f007902e605c8af9035225ca05cc007001a01443ba8025076202e405d8cf1166206b455540bb92c606fc4c140b9800e01443de80b9104a262205cc00710a201462cd83a92216440c7768719275a059c367803d005d00362cd905f10ce1e043df800d017e065c06b88251926096402880b90b0244241ca819705ba035c13781cf2782111205cc59b01ae324c02880bb032e0b740e580b910b6217445a87b30f42082c12281ce817f003407c830502c5003682f87bf0f02219c414877d10c246dc0068eed02ce166c1d493ad0e321b3c01e8baf017e2db430c875f09aa2d1c58581ef14cd02fe0e491bd1741003641487790f4202fc82f87811dda059c433859b07524eb438c91170d9e1a1c01e8057005e26bc006887919262d1c3318b0b04fe087c53341cb82c6065c33386fe839300dc38f8e271615071e433878119a906fe012806e835b323c0f8401ba32e006c00e88ec82ef06b40bb41b58aa217020d6c1ad1e6a101479841ad881e106c79641a987020e8458a82f91611048e6b38b4c81eb04d4711811081d703ac088402d876200b2077ced31db63b5476e819301de3b1a072c1bf0055028629a819c80ef03d403b4007824600ac003826900da08fc050811107da0732050c1b5000e09a4036823f0742048c528802a80db0724088800704d206a40e5800704d2048c015806d1a1e442416f877504260e5483f88f5067206b40078581014208ec131870c814309bc16181dd27823fd2003c3b300da076c05083b30246001c0e3823e800f048c0da802b006e4fec16d81cb000e2bd411d83a701ca1c6a091c0eb02224d0411f81b505aa01b40918269074208540fa859b1dda28b43f9871b02ce1b3c3b4932303960d6c14e87f1113d048e0758123022107d60758111036a219c88181f4842b03ac08881b50f02442c0fac7f105920e5c11d40a180460442036c06d068a08fc1a083470056008c10981110d86073405081ca80db0d1411f82b704d207d408881b5068200ac01c84e300d907d61a2802283531eb40e6415b904e0ffa062cedd1db2106c76a409b85560ad415882bf1cdd01662eb930c806f00dc1d681c9068a4534167815b27a23af404d9341018a01640fa81a90d662bac54381dd088107d646f9256835306a44e38a8107ce2a1a0d4c3391ff606a40ee8aeb07ce2b8a02cc2cf0d9e48a434281bf00b20ce47cf4059938e29f402c8a86837f1acc0df40f3855209ac156403781360eb4105834313ce49d41af85ed1f1a03cc8ac91cb006d072607c872120b506fe35a8bd2835300ac4e381dd13b906162be80f881370d1404d40c583ea1b34022813681370314904835f09ea03741d8835d06560d641ca809b02ce288c0df910510da4eb40bf8bd88137056c062920906be13d406e83b106ba0cac0b3835906f645340c28215043e22349a0809b059e1acc89d885510b6442c3d981bf13ba271c0ee8339206e07241788bf9142e0d5414081f70a6e08d4007409b818a48241af835907620d7419584f501ba056c1bd914d043e4d040b386b32276215442d910b0f6606fc115809b06720bc41aa914902fe09ea0add341005503161d8920906ba0ca419582a7035203140ad88b102de04ba0d4d341076248241ae8329054e0e4c1058871072a0dec3438681042e089c0d48785045906a6343920906ba0e541c983b1042e3af419581671ac606a2113c3b10652082c113800f146e199c54342279d7a0ec4194820b001e2a1c2d389c6842f0ec4904835d0652082c1c98395044e085a116c22d04623fdc11e900a846308dc1179056844f4d041d8920906ba0ca4153839304160e54340832b0c9a21c416b8231045a127c113422da06a42041198ff8844f05fc197822f031e40c210bc227045a0c1410b42c18c464a7a15dd0cb2176106c84842878b6e13ea01dc70f22f600ec24440b981721acc0b140ef898a03ba0eac2d1050e0b0415d81d4844b19d411242e1867e0c4a16dc0f907950b6653c8f4b138d0afe15a840f1d090ad615582b1084a103473842b18852109c48242ab915631c4215841521690a962a392ec852b0a5426f831b0bc90a5626f8295083a101473842959cca10448474273829a2eb2043c9ff170a16640078b03170a27fc5c98575010d07660c192d6835f0dcc44c41698a9a4f6a09ec57b1f164ea203dc265018602b421c860e802b022c048812d025613dc0b7400f835e04f400a8b7d02d200ac9c083411416003c5de86f703c20e640a68bb90a6a23441298bb50f5a2c5a007c13d16fa06bc9c08a0b074205a40158341002a1bf4391807b1f46053419d8bb914e614d4007413d835e05a4015938127a6282c0d08bbc802b04440ec8bb916fa05a401583810746164c9c986d310de04f43a4833b0ea614645398acd162e007c00a41d9822206bc5be81d902d200ac1c0859b102205fc16a8341162e4bf43c586cf14e60cec09e416985ba06bc0b48b7d27a62ef49c08a0b005624440d8c3e700d905a60158169035e06c40ecd381141506c60d8833702220df41d083b90f7a442c6248bb48363044415f82c7162e29cc1be81af104a1ef4881938102da) (q (ReplayFast.packedGroup 6 0x5243a640878012034c0b2834d05f6193403083f9026101c677f80a8809b050c0a2819c807303e4006839b030a006c38785b50e26198c00b86f7093a19c403c85610b7a02fc30684b309ba058401c815f03120764043401b817e03e400680710036030c02686c1018e0312069c04b027e1d62063c59d093a167c01c8087818e20b404340c7801203c403040c58036030c02680f9018a1c1c75940c58036061403880c3009a03e4006849d07361bdc0d78009108e0a3412880610386392c36f40c381f2003424e818507361bdc33b861122f60a342da81ae809b03e4038804d0b3a02a49fc82ff01a6009a054c0090c8a0fec030404d830a03e4006849d003601c437b81af009a15842e080f9001a12741cd870705220a3406182fd267210ea026c0f9001a12740c286f7035e0e6c004836902f648d400b8663051a0bd46ba825127f21b240f283fb0d424d3200dc01b00e2009a00dc04d001a03e40c2839b01521a8c038849d0dee490406386c92672031400d40c7895e031a069ce4b033903160c288410c09006e92086a30ab6153c0a78ffd06ce031400d80c79c9613440ce40c58ab6155c284850b0661013600680f9030a0e6c05486a30ab6153c0388009093a1bdc36082f705fe0bf435f828d06ce099413385fd05c21934030801b07f201cc02640a98a9e01c407c8185013f1c1c2e0407181f2003424e818507361bdc2de85b122f6198c3388677002e01e426791c100e21b2413182fd051604a404f407988a610ec054812e80e306141cd800d01f216f48bd8663002e12742d880090dee01e41b382650ece06bc13684cf238247e409781c5021201c40a54079830a0e6c00680f90b7a45ec33180170cee19c424e85b10dee031403980c70252114c08682872596080c03c40c7830a0e6c00680f90b7a45ec33180170ce216c424e86f7051604bc17e85a10bf21582062c009018a0a2c08f8aa904810316331801708a6133c8e083410d9102fe07c82cf0019020e09683cf0515020609c8008801b02fc07c8185018e170c383808101fa066407380970c9a00249ed92d32702003c041800d1142034c08380c5013e048c11e82d8818f03e407b808101fa066407380970c9a00240c293db25a6063c045819501220e6c2a785b30e7a23bc8bd810d05162254063800d029b053419d8a8081fb020407c81850b7e167407e40bf81f2061405f85bf0b3a020407ec09700124b4c3268138817f02040ca816301f20e6c0c280810e26002404b93db03324b4c05f8177047200ac8c880fc82c702040a9c0970c9904c6086874c81ef02040c280f903ee14dc04b80910116153c2e2809d02ea136435e870703f6056443b40c990ea04d2040c081030a033c4208be50102009e0138008810304d404080f7026e0334086408181f214dc04080c3026d020606480810212239c03881310172054c2e6864c82a7061405c884127f21912098c185017221041cd8713026e0a24078825723ca0cb2078c3470c99032607c80f1026e0324098413f819204fa0a4c1eb027f468c44d41338072021a067c0cf0011048e7bf841b1f05041e7d58fc70886003a07ec2ef0f9503b60c2857d01d502662ab84b70e7600a203dc04500d63aec96992850b3a14d4076839703d2026409993a9223e00a400a854b00f6155c14888db0e0e0492076c3ff0ba601140fd824f0bbe4b4c03592851d7603f407685d30bbe1b2c09240fd8af212bc01e818709b103b61cd804503f603b438386c9052200f41f2813f0a9503b6127812481b700240e98fb481af0fbc00440bf857602fc202840921b102fe84f840f215502ee12080088137026c00440b9852a002203fc061001100367ca8f97081e3e6a004c00916e2003482d406d8e3e001a006c00d000e1c7c9c0815300da4984562406d80da49844e8406d834224040d8802a801b01b41a2857b0e3e041c9c093db001a00dc5d6937f0da64e4c00c886700b2458c28080b900fe282205cd111224a3c3c6918f9c801b15ec08393db27021c7c1148bb3140e1b4c0d083a907ce28bc4c180e1037900261c08051001a2684503859b10222c3c5d1800d1342002465e8ac3221615543de820680a34e04003400d800e014424e800f174610c405c859d0176281c29a80bf001a2ea42b6887f0eea1ef406b40bf8176281c0038051093a003c5d18431017214d43d68b0f0b3a2ecc1828573158621fc3ba87bd10aa359c1498c41038e0bb41998cc1005502ee9fd80b9800e02e49c08a068173001c028849d001e09cc05c800d801a001a05cc00700a212740078ba30f5a2c3c1db8bb3060a0094561806f007101460288bb3000e15f49ed8bad04e602d61f981e10055014600383b70dfa014439193cd04e5014600383b70b3a14d410c400d80a200349e980bb017e0b7405c803916da02d45b586d30e3a2be205fd3d3017e078459840bf801a01449e980bb03c200e205dc59d095e14c441a87750f7a02ec05f80d791ae19ac0a4833311a102fe0b58b30817714c4257859d106a1ef43ba80bb0c322aac2ba888701f902ee71380db017202ec01c8b3081772eb42bc839b0e1e45ec33880ed0da60fcc51780dd016a070400c869515f218ec2f140b995562a6c1f98abe80a3001c02883a90a6e4f4c1a285750172015c9c9886710da1ddc8828eed02ce067c0a48161247e) (ReplayFast.packedGroup 6 0x58a00dc1630d6a00aa000c001021603ac0ea807704c600d4392839b0e0e3ff2000c16b0a6e0004342857d0736006c131870d1ffa024c38383b10075000600d8537003e3924016819103160004037402d8a6a01bc98887688043042c0ca818f0332008401185370a6a017c000802d01663924087839700361b841b49130821f042c4a792570ed102ce085830d06163c4c96693a106b60e5c123405f804614dc0108051021600b4342805f016644f477040b3822e043c7e68ea111861934055405f80be0b1c2ed40ab9f623efc0768fe0805b008400d802102d6042c1cd83b10dc10086011802d004216f40cc818f00a23b9463482488043042c0478151005a317429a802f0a6e06640c78195004a05c43fd80ab0042029405380b302420e6c17083c10afa4e742d985610d4e0152090c12102e605bc10690fc824304840f4868502ed02ae08587fb18ba0254047802915d202ac0ba828908b223ba0bbd11b01ca045c770417582e60e6c33c828d08b21cf20b9c68502dd05c60cc818f18d105be18680e51dc2045c7e6402d80a2063c29a899d005a41e414f401b82161cb400d416b82d60b1c1618ab682d7240c52e41698c9a05a40158a7903a2035c0918a7d0a6e3ee20b4c2c315ae031406b8fba821b04347d580f71f75043608681431f49058e5c682c714f9056e228843a82970a0c25241459f5605a47e94103a5a60b4c09a40859982219a01cc007031a06640c9803925ae05140818cb68073193401c80070332064c0a58f271fa6056c04281231439056e0a581b9142d03062a693868073193401c819925a6041a01cc199031a001c0ac808d0c9a16740c9810700d6230c75d92b524820ffc9f585d30ace00e404880c102560054447864f03fa07e40b140efa3a6289201cc1990c9a041c920806b256a138c0db8333227a3ddc077815b0071041e0838fbb1fa6039c7d540c7818e04c40a08fc4818f3ea40638fa682d3020c7e341679fb63ed40a08fe48073193c8e980391295058e8e982791449058609180d71f71041e0b0810702823e920b0cfb901da3ea20afd38702b3151c2a68ebb0545053e76d8ed701ce3b520a6c14d029e427c07390d4829f03e407190a6829b43148488083217502362ce82a5011a030a065c549036903060038199011606340c993a90a9e030447780ca829703144e34149a08241240739050828f40fc083903a8037297400d81108207064c0cc818d000e05142cf81c5076a040c96b41458b3e07141b292d7012204ac0c182a5028d002621080088287108c0044141883e002203ec07d001104fe2498008827b12340044139890a0022099c41d001104c620d80088247149c004410d882e0022084c4150011041e209800881fb104400440fb881e002207cc40d001103de205800881db102400440e7880e0022071c4050011037e215800881a710a400440c7884a0022062c6410011030e29a81688183127409e40bf81da31ba03bc10b00ed00ce01980fa817b0d040d940b1824e234a02dc05b058102ae00e80bc80030d8c00040a981da47aa04fc38f0abd02762bb869281334b4c92d80ce810b15e425784d881071064004406781820aba030c2770bfe0a6416587a90f4e20dc34b8084807300e407189b68073037c0708a4080370b1c15e8b02801b0e6c37b80f9030a003424e801b025a04ac01c92d307fe16742ee807300c2170403d828b04ca05ba030c0f9003600e429a92d2807303e400d80bf001200e404b8535033214dc32680610442053442640618072003407c85bd0036025c3268fe48073006c030800d073600e4021812d011605840ac86170a9602c201cc0610036061c07c800d073604ac0968185007215442da873b22f6025c0458193002a055c0a080b106ce098c6d48326807303e400d81850b82019c030808300721c1c04b81930c9a1d1a041c00d003604b491a80f9093a06141cd86f70042050c055406780360184006812b025a03e42ce80430116061c04c851280c303e4006801b030a01842ce85c107361274095812d0dee025c048808b0c9a02640d785130522063442440618036003407c818500c217042a8801507361c3c2a78171011602440cf873d01050186030801b00ce03e400685b5025a12740c2839b0dee024404e82910e0e019c048809d105e02c204ec1af028a152a030c0f9001a006c1cd849d025604b405f92d700c20a3c145870704c60c3c0994061833e06141e78713105e225201cc00d003604b491a80f9093a06141cd86f701120a443b393e1035d006e01c801b00c2490472587ed065901860308026810f1f3c15640618072006c07c800d093a06141cd86f70b7a16c48bd870f0cc619c400b80790ac2133c8e091f90972050c0cd403981f214d407c859d0036003424e818507361bdc01c84af013a06bc06186c100c21cd404f8ffc80c30024288916300c100e60c280f9001a12742ce80090dee00e4010801d00e6186c2ea85dd07c61914030403981f216740c2801b07361bdc9fd81a5034600e4069817d02e61d940bd8457025d00e607c859d030a17041cd801b00124fec0d281a301a6142c0b2876500c20814326401b81f20034004849d030a0e6c37b801b0e261c3c33186710cee16d42de801700f2158401c804d00e212d408e93fb010e0674285817d00c20434326812f04a2)))) (q (q (ReplayFast.packedGroup 6 0x18242e9821b027641bc84d90df203a00fc30187890d2e018c1ff83111e0e456402d406381e2000c02c8607027641bc30490df0c163d7410d909b007e180c3c48697203a42dc03188bb02b249240a7413ba2b2055c305800300b23d7407886090ba617c410d814507fe0c44994813b02a2058c0ad805b1e12077c765415ba02640847268009203622a40ad405b80b639f48388dcf0012438445490d282c7405484e805b1e0105463ca919f03ce05443ca919f03ce058c83990131cb641c477e8f4d0012194c150855d20d622a483a416385d63f320a2c60b00063d7407886070c12086c0b18795233e051481e41638006086c0acd00f24aa41120abc60b000601647ae80f10c0e18242e985f104ae0ffc0ac810b22b2055c14b829b00a204120abc21b04ee055c3c4869702c6404c45d906682c7042c10d827702ae1e3441c87890d2e058c45d908b217642e4175805b250649cc782802b1d6e10f41ef916482c7405480b80e70002406a0adc6e32045056610d85f10c12181c00180f100b2182c7ae827702ae1e343d591590f720b2a0abc14503c605469569062829f0a5c76190dc80cb000c02c8065049a4904087c10f2145019602c80f10006086c0324145807e08040f68603209e09dc86f4109a0c6419c07b8e5a80cb182c7ae86090be2428c8129077007e079c3c486970ba643d4871805b1e160c4492a90be80b3019402c80970221016600380590b7a05449208271028a391202cc05902a10196032810902ae042c2528f7b248202cc0a74157821201941268f7a8213019408584a50ba616f4084824d07fe3dcc7b780e71ed904262de81091ee638bc0048f6c821316f402cd24100b238ec28d80f71f71016602c800902123e920a8c0f10ba61cca0a7ce45028a146a059c0b30212002484a40dd81ee4322032c1ff01e2182c30380dd029e07fc12b8ee502161294250857b00c9053e2e980f10c16095c1ff810b094a16f40a780f10c16095c08584a5094215ec303806580ca0144819919908c103768ac80dd03fe0ab40288248829709bc06e810b1006227415c41398a2a001a093c06307ed045e0a8909c81d716f40a540b18b760aca019ce3901ee3eda001c6070ba6120c019800f027e0444001844301c620c47de4061812e02ba001c06100060954057400380c2000c12680ae800700cc007813f0c16181c03081390006181c0589043088e3aaa058c73f0c16181c058844701d609dc56b40b1a0063ad413a8ad680073eb47b6811104ae049c10d8f7f1f4a3d6476a8629053220cc001821c80c3174c019800f027e04442418830806701840198f7e815f38d407e8fa4806701840198111027a181c3058fad015e2b5c13b8f58815f00cc0888607090604f422e80af0c1245045e584e10efa218489d802b067e07ca030c607090600cc088813d08ba182c30485d30be2086c09980e300c2045c0ab80b102b20ffc7de4159826638fa0abcf5b07fe0c4471240b1815e10f401f827704122b5c3c791410fa22f2c1f58cc321cd018607181330106182c30485d3016201847aa40b182660ffc7184061a096394c8238255049a063c81682eb005647743fc40338c0e120c22e843d0c16174c085928102ae20c40198f591efe3e9413b80fd15ae38d423580b11da900ce10d803301c638dc7ad8f81049a02c47b780611dad055e30385d3090620c47d680e31f79055608985bd020d008e09080231c6a04c471e402381a6008a0a8c0f7026642e2011cfab0266008a0a4c14901c603f473541499cee04cc84a4021804242ec73f80f7213d02b61a082d5015a06041b3835f1d92061c6d641479c8a3ed40a2c0f71f8504ee7ae922f007e3982010c021212203f4733402182660082090c0231c71024e71e80931c75046e003853502fe0d040ac81a2818f059c2dd80c70289044e089811b1f56038c7dd411b826203ec7d241199e2a19aa089cfb71f4e03b47e3410f9d0603dc85f40cd83ae098c33c839b019a0552086c149028e03b40a0904681d7182c75440bd93fe0b1c4e340b39c6a039c73b40ab9d1605047354093828238d203ec64d020d01de5c280e113fd017e1638a7901c2271a02cce3701ce38d202ac03900823262027c01910421ba43738fd28003001c00085370a6a017c1e6871f00aa013c02c917d22c6279c9a092a701ca02aa027c019000214d4369804e80ab000429a804f00aa000402f8535009e0a149a08393254e05a202fc3450001013e08593d300ad007e00f874a807739a40718e74806b428485e80f71d0100b6053815a80473f1c0a18fa68037043400d40219ce6038c73f400180020084011834d006a0ae40f4846303e6097a011c0210002008c29b810b0a6a00bc0168035868e082ca03813b0c5a18ac9ef402d805607443218b8c803f4a8c05c401b9c6a38f40768e36800300840858001000e14dc29a801b003e00d472083411c6600b44a786e30dda006471e81f323c900b65f58e4117d2042c0178051017a44c41cc802d058a28e43588a30806b006c1a0801b0216001c000802100a200d42de811b1c46381490f8397017a041201ac113023201440858ee51d4a013c051819b02ae20ec082402d94ae26ec8aa8a5e803f008400d807d003e0d04719401f847a088c1178e3d1c5e192c716401b800e14d429b851d0056006c085802f117e) (ReplayFast.packedGroup 6 0x4b40ab801a8013001c00b8663000e00cc0848361035604b4094810f009e0034044922501b2011c26c81a500120114326833f27f1002607f800900fe490495a888f04b650b4a1d8a48809f05143914033800e03ac67d403182863ed2003c0070ac20c7c08440218062013c0758021017e03243c881128043013c07580310042063c0908fa724e200ca03cc103022500c6040802100f2013c07580630226181c8b180450c6200c41964081819201e402780eb022501e602780eb02ba013c45480eb00f208a4969925b0da602ca03cc08d009f013c036872f008a020403c83ff019d01e62508081009e01b439780450d0220c41ff80c100f10206027806d0e5e01140408145009e01b439780450131013e027804501a618bc045409989420202027c0e709420204027809881cf02fc06480e707fe0552073c0c9017e01fc18880f081bb03ac06e86d3024643aa06ec0eb01ce024a069c0c909410306188924110b204ba03cc0eb01d2198c32680fb094202fc048801700f246541fd800700ea01a425780d303460d2c06e40098182410482880091cad035606a8e3c81f7193407584a1017e0ffc08340f981260354073c0df028604e206acfd300123eaa064c0bf0089031e96880c880730d3c01c40c384920442058c3811b8901f609e8110809f052406a808326da0504027808d021a033c0c98187018649740468746809f052404180d526da01f4046810d0282039c063925d009d01f607380c7011a067c0a4808301aa4db407c807d01621bbc0a640f98a1e0492063c149011a00e412a80c681cf02340a4808301aa4db406740d3811a05f444880d28123005403f407d81f6024407c807c8123418c0739066811702447d48fb901c63f1200ac153002a022c09f9197020d057605f883081f741a483580e320c902c60589097211a03ec85240b1816242cc07690d08163038c09890c0800f02c4003414b8296001a0aac155000d031e06380068197032c00340c38186001a0add387000d0226044800682b309f40034157a596001a0a8d3d1000d053e51f800682934f6c0034145859e001a0a0d229000d04fe2ce8006827716cc003411d8b62001a08dc531000d045e29b8006822b167c003410f893a001a086c5c5000d04262e08006820316fc00340f58b76001a079c5b9000d03be2db800681d316d400340d58afa001a041c57b000d01f60419060802b005404b807c812302447db80e71f4d024607c80831f49005694280072752024404b808b002a031c2df4015800e0dac09692b724820ffc44780bf002a193c13c828f01dd034e0cf819d012e00e2060c0c1207e050c72a40c181be050472840bf83fa003439740798cb201e2032c6d300c902ce05980bf1d0204c474440bf828604cc86d40b3a15a39a406990a0815b3f7474e84491f55028631a806ba32a01a603580e880ab0eac880404b8c5e20c2021c25704ba012c78c403d868a1c8a010c021022100a600380a1004a015401e817f0b3a14d42dd80b300d21cdc468938d0546010c01480ac816714d401e817f0346070c0ce83410c9a02cc44880bf232a1b6c37240bf8a6a01fa059c03d0c1902b62ab82cc814305fc00180070a6a389c9c380c102be028408d86db11220352001c0030c9902ae06f8009215d026e0558e8680ab01549cc800680ab0154046c535000d000e1a3800300920844322405582fe015428b808d0092026a046c00702fe023202ac17f00aa1cdc034c347007101560bf924100aa0cb41a280c30e51015636d831101e90126326800322c500f6003803d27a602cc02a403d809200f43914055800e14d4012817f00d21a1201ec0bf000e14d42ce804902fe15f438385bf094200f407980ad00aa4fe41ff82a280ab12dc05f80070a6a02b4677804102ca23441a3805481e7001c29a817f033a070c1dd864d11224fe406ad19500fd00f60038049017e14d42ce857d0b7e1284383817f095e00f49c686b90d7a1b6c64a8ebb248203540d18435103e0c640798694817f001c29a859d009205fc9d480bf007a4e3405986db192a3aec078d195025e0376391800d244902fe00385350b3a4ea405686850afa0124384817f0dbe00349e093f922424ce401280730d1e02fc03f924106220ab432791d3149102fe0bf86df012200e40b288d0815b001c29a802502fe01a61dd80691a0902a60a4810e8093001c7138049068203743424049809214d493440498a6a05fc0af402982364e1c0bf911f0a6a16741a087370a26155c2ac811b27b623440ae80290a2e1b6402480ad012e128405493410e4502a611280a8815b0b5494b83db0e4602a408e80be80530d0416a8d850f1607c40148c1106d602b2034c17f0a6a16741a087370a26156c2ab851702be0574024911f0606497412983410e6e448434a810906460c8403481010a960f1407841099ab20f6c1b387230cc20452078c7fb021903762be9386816714c42ce817f068a4a6c760923c80f711e47d780ed1fbd01962c983a321f64eca02cc0b32152037474340458c9a000c322403f9f5a3f740768fbc802b0ffc2e992d3025a01149b381fb00f6447c29a80cb0029008609f800e800703c4001860b0c0e182402c8f5d00ca00fc126924100420424175802b015247741a4872280c700cc7d3405b822e39f201fc60b000601647ae80f10c0e)) (q (ReplayFast.packedGroup 6 0x2c41c08025010a00e40078a23041e0332002c3a31a8a1ef2001cd0b142500060028003003a166408c83330002002c01480371c960582002c001000e000c014803701ae0014091802d00920032002c00301ae048c0148001000a0b4c7dc4005800600fc000801d1e1a00140628b3b068e2972002cedb01d63b62001c007000a06dc0048027004600040098029008200cc969802f0036000c05285ec8013001456b8b850042007c74a400580120e0400280310eea1ddc88187bf002200ec0b68a78800b00140074011806a2c72004c007170900160008017001200a40088037010600143f692d301b900263268049005a01143188009024600dc0bf8516801300647dc8f7304361b4c0044017897e2f2c041804702b600da00ac0170029000e0018043002900fe001807c807b1d4c00a403b8ec2005201cc5eb002900de0018228805f000c017403585f20052019c003181900c66788014804f000c900402588ea0052011c0032065008605b8014803f0b1400a401d81c2005200dc00301a1001600281008027009c0168020801700040094005800e000c0058381000a04fc01781150aa604441f980650056098403785ea801704544ff80058006001409f802f022a030c516910510da002c9dc8b028017000c09f8115000a030c516910510da34bc017400580060444001813f005e045400580051ad5002e001813f005e002c00e803f016a2f02005c003027e00bc1d48297000204542a2854f003600745e08bcb013a002c3c087bf15ae30d4058855500bd0076001813f0bc200ba00dc003027e00bc6b5805301c22f2a009c0130345005e05e82610bd217aa00ac003022100460898011020d002692a924d024d0016003807680070024000c001003a00140008003002a03ac1fe80b8802b001c046802f0da6012400c4005800a005400d4005803e001c0468005005e005400080490da6005a00fc015000202a200ac3fd0007000c00a401d800a008a00ac001002a03ac00e401b800202ea00ac01f0003063c0004013802600a496940138026055400a8029000e00bc000804900cd000600a80510026023408b80eb027603cc01292d3022619340228095011e177c56780012332478c69e4001802a0234969801301d6044c326824d009243d41568007011a00bc01d84ef0c9e000403e8976802b005404b864d011a0014009810302a9004e00980290092006a009c02925a6001c009803480374b4c06d4013802a006c0028fd0800f0d141e6800701d600a401192d3000e03ac011818f02b200a4009822900da044c024804d09dd008e018802d0045007e01e80b880270d140038005003600dc0148033012e007c09a887500921e6c02d804b002500ce01c8007000a19340199275033600dc68f86008073001401b8007032a062c09b813502b2028c4739274806f0eb40a88007006e03ac82d4037807200dc028804d80fa00a402b8a13008e2f2a01cc039000e045c0148033009a1924342404d800e009408b804d0722094c1ee404d81ca3f3201cc3ad008a193487a8631228a4f52003c007002a0444014800700724b4c02683ad078a0d7c083804521ea18c49ec404da4c200a400392d3002a08a402880438d2a041402181231f723b6c7c280d7053a052c547404382463f52003c00700fe00a4951834524ea100c02a400780860d140038054808718b40148345050a06940d18393064a49dc9a0804280971b4c3ee40478aee0e3c2ca86d307520f9c8aa93ad145e219c436877705d2441404f81ba807f05e49d6403b80760062018c03100c500d60178035003100f6046925b004500ee32f8f3a806b232c7a4403387fa044a018c0af01c600c200dc005011a00cc063801b00c21932019c08d000a01e200dc08d003604c40718fbb01c6023400d8153006304cc71b401b800a040a00bd0b1219e03dc7464013806a00ec09980fd2125003636990c68013005c002804b0115001e3188044800b001487a8005001a0024087800f002603ac0038032801b001408780bf231d001e00480a0800b001400680070062004607580da800f00240354005821e003c00485dd002603bc08e80eb007a009400d9241023e01a427c8073000a004400380870bf2196c8298fb48037043c05f800d001e0024056810b003600fc095804d01da011c76a8f7f1d2e3ebc14e805d0486224a026ce9908923e92023c0ed00f63b5201ec0090026046c08f810f01d602fc006800f006702b47e180ed1f6900c60068106802f00540104013801a00240488029023d00360a9800c802304740778013002210ec00280068013002408e812d027e005c92d80e900b1005e00480e9023a005a010c09301aa050c06f8fa88013002407780f5025a008402c802d8c5e0112010c0ef01ea005e096809b015643b40a190a88013002401685dd002e03ac022812d003b3f940188e44802f00b42ee812d002e011403f4017819600b42ee85d5021e04b405383e307f601d49f5916301f10026004812d001b0114317802701d6051a004c00d001204b400b8109009a01fc920801d005212e472587ed033a068c2688865011200f200ec5d7096212d40384017825a03ac00b85df029e02ea00bc08d022e03ac09684b9003a465c05d400d801a043c064400d821e02fc096800d07f6006a006c10f00420424004855b0ab2) (q (ReplayFast.packedGroup 1 0x6000800713fe0e8c00080050d0e00243de9103000500260038001002a02c2002c001000a00ec1d1803d104a1c5c4338777138e2774015834d03d2) (ReplayFast.packedGroup 0 0x51000e00043698029005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33755 : (runProg 6 (evenMask 217) (s33755,get4 s33755 0) p33755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R Z7525 u98 98),(R u1 Z3 1)⟩,⟨(R Z957 u27 27),Z5266,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1815 u100 100),Z5994,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z163 u12 12),Z4196,Z7718,(R Z163 u12 12)⟩,⟨Z1120,(R (R Z5404 u56 56) u120 120),Z1120,Z1120⟩,⟨Z2003,Z6148,Z2003,Z2003⟩,⟨(R Z2784 u120 120),Z6861,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4573 u56 56) u100 100) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1351,Z5537,Z1351,Z1351⟩,⟨Z2222,Z6352,Z2222,Z2222⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7129 u98 98),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4827,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5726 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2361 109),Z6512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7609,(R u65 Z28 65)⟩,⟨Z993,Z5305,Z993,Z993⟩,⟨Z1833,(R Z6026 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6728,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4276 u100 100),(R Z7746 u98 98),(R u1 Z207 1)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6202,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4651,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1401 91),Z5567,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u60 Z2245 60),(R Z6404 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7192 u16 16) u80 80) u98 98),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1556 29),(R (R Z5762 u100 100) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R Z6554 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,(R (R Z7442 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R (R Z7646 u88 88) u98 98),(R u65 Z62 65)⟩,⟨Z1009,(R Z5332 u103 103),Z1009,Z1009⟩,⟨Z1934,(R Z6062 u98 98),Z1934,Z1934⟩,⟨(R u60 Z2648 60),(R (R Z6790 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z270,Z4388,Z7776,Z270⟩,⟨Z1212,(R Z5468 u100 100),Z1212,Z1212⟩,⟨Z2146,Z6258,Z2146,Z2146⟩,⟨Z2991,Z7022,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),Z4775,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 (R u76 Z1442 76) 91),(R Z5608 u100 100),(R u91 (R u76 Z1442 76) 91),(R u91 (R u76 Z1442 76) 91)⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3331,(R (R Z7299 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z771 u80 80),Z5201,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),Z6586,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3617,(R (R Z7459 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R Z7688 u98 98),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z5373 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1975 u98 98),Z6102,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2731,(R Z6840 u98 98),Z2731,Z2731⟩⟩,⟨⟨Z309,(R (R Z4537 u56 56) u120 120),Z7813,Z309⟩,⟨Z1310,Z5494,Z1310,Z1310⟩,⟨(R Z2188 u98 98),(R (R Z6316 u16 16) u80 80),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3055 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4802,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),Z5638,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z6472 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3390,(R (R Z7405 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z901,Z5224,Z901,Z901⟩,⟨Z1723,Z5958,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6620,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3665,(R (R Z7476 u16 16) u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7546,(R u1 Z12 1)⟩,⟨(R Z962 u27 27),(R Z5275 u100 100),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1821,Z6002,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4227,(R Z7731 u64 64),(R Z167 u12 12)⟩,⟨Z1140,Z5418,Z1140,Z1140⟩,⟨Z2034,(R (R Z6176 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u63 Z2801 63),Z6872,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4583 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,(R (R Z5543 u100 100) u103 103),Z1355,Z1355⟩,⟨Z2229,(R Z6364 u98 98),Z2229,Z2229⟩,⟨Z3197,Z7148,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z594 76),(R Z4849 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1507 29),Z5732,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7622 u64 64),(R u65 Z34 65)⟩,⟨Z997,Z5316,Z997,Z997⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6766,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R (R Z7753 u64 64) u98 98),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z5441,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),Z6212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z6949 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z383,Z4687,Z383,Z383⟩,⟨(R u91 Z1408 91),(R (R Z5573 u56 56) u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u60 Z2254 60),(R Z6412 u98 98),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7199 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6562 u98 98),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3546,(R (R (R Z7446 u16 16) u80 80) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R Z7654 u88 88),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5336 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1943,Z6070,Z1943,Z1943⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6805 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z285,(R (R Z4407 u56 56) u120 120),(R Z7781 u64 64),Z285⟩,⟨Z1222,Z5474,Z1222,Z1222⟩,⟨Z2156,Z6278,Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z7054,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z459,Z4784,Z459,Z459⟩,⟨Z1450,(R Z5612 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R Z6446 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z776,Z5206,Z776,Z776⟩,⟨(R Z1655 u80 80),(R Z5830 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6594,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3632,(R (R Z7463 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,Z7698,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R Z5377 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,Z6118,Z1983,Z1983⟩,⟨(R Z2756 u56 56),(R Z6846 u98 98),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z318,(R Z4554 u100 100),Z7820,Z318⟩,⟨Z1321,Z5501,Z1321,Z1321⟩,⟨Z2199,(R (R Z6324 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3062 60),(R Z7085 u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z525,Z4806,Z525,Z525⟩,⟨(R u93 Z1491 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R Z6480 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3412,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z920,(R (R Z5231 u56 56) u120 120),Z920,Z920⟩,⟨Z1736,(R (R Z5970 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6632,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R (R Z7577 u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R Z5287 u103 103),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1825,Z6010,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6696,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4254,(R Z7738 u98 98),(R u76 Z178 76)⟩,⟨(R Z1145 u88 88),Z5424,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z6184,Z2041,Z2041⟩,⟨(R (R Z2835 u120 120) u127 127),Z6887,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z357,(R (R Z4605 u56 56) u120 120),Z357,Z357⟩,⟨Z1359,(R Z5549 u100 100),Z1359,Z1359⟩,⟨Z2236,Z6380,Z2236,Z2236⟩,⟨Z3208,Z7154,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z601 76),Z4854,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1527 93),Z5738,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R Z6538 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3496,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7636 u88 88),(R u1 Z38 1)⟩,⟨Z1001,Z5320,Z1001,Z1001⟩,⟨(R u45 Z1873 45),Z6046,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2605 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4332 u100 100),(R (R Z7768 u64 64) u98 98),(R u14 Z249 14)⟩,⟨(R Z1199 u88 88),Z5457,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6224,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2958 60),Z6986,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4696 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1412 91),(R Z5598 u100 100),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2269,Z6420,Z2269,Z2269⟩,⟨Z3319,(R Z7251 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4894 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5781 u100 100),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2466,Z6570,Z2466,Z2466⟩,⟨Z3555,(R (R (R Z7450 u16 16) u80 80) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R Z7667 u88 88),(R u1 Z89 1)⟩,⟨Z1030,Z5347,Z1030,Z1030⟩,⟨Z1954,Z6080,Z1954,Z1954⟩,⟨Z2681,(R (R Z6819 u88 88) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),Z4436,Z7797,(R Z294 u78 78)⟩,⟨Z1254,(R Z5481 u103 103),Z1254,Z1254⟩,⟨Z2172,(R (R Z6298 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4789 u100 100),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1468 29),Z5618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z6454 u88 88) u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,(R Z7376 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5212 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,Z5845,Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z6602,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3639,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3934 u100 100),Z7708,(R u65 Z127 65)⟩,⟨Z1096,Z5385,Z1096,Z1096⟩,⟨Z1990,(R Z6130 u98 98),Z1990,Z1990⟩,⟨Z2769,Z6850,Z2769,Z2769⟩⟩,⟨⟨Z328,(R (R Z4558 u100 100) u103 103),Z7840,Z328⟩,⟨Z1329,Z5514,Z1329,Z1329⟩,⟨Z2210,(R (R Z6334 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3072 60),Z7093,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4815,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,⟨(R u93 Z1495 93),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6494 u98 98),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3425,(R (R Z7415 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z926,Z5241,Z926,Z926⟩,⟨Z1787,Z5978,Z1787,Z1787⟩,⟨Z2522,Z6648,Z2522,Z2522⟩,⟨Z3690,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7599,(R u65 Z23 65)⟩,⟨Z985,Z5296,Z985,Z985⟩,⟨Z1829,Z6018,Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R Z6708 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4263,(R Z7742 u98 98),(R Z190 u100 100)⟩,⟨Z1154,Z5432,Z1154,Z1154⟩,⟨(R Z2053 u56 56),(R Z6194 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6937 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z365,(R Z4623 u103 103),Z365,Z365⟩,⟨(R u91 Z1393 91),(R Z5560 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2240,Z6390,Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7164,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4860 u100 100) u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1533 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),(R Z6546 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,(R (R Z7437 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7641 u88 88),(R u1 Z42 1)⟩,⟨Z1005,Z5325,Z1005,Z1005⟩,⟨(R u109 Z1917 109),(R Z6054 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4340 u103 103),Z7772,(R u14 Z262 14)⟩,⟨Z1204,Z5462,Z1204,Z1204⟩,⟨Z2133,Z6244,Z2133,Z2133⟩,⟨Z2978,Z7006,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4769,Z406,Z406⟩,⟨(R u60 Z1428 60),Z5602,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6430,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3323,(R (R Z7293 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z741,Z5195,Z741,Z741⟩,⟨(R Z1627 u16 16),(R (R Z5803 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2473,Z6578,Z2473,Z2473⟩,⟨Z3596,(R (R Z7454 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R Z7676 u88 88),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),Z5367,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1971 u98 98),Z6090,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2713 113),(R Z6824 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4453 u56 56) u120 120),Z7805,(R Z298 u78 78)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5488,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2184 u98 98),(R (R Z6306 u16 16) u80 80),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u91 Z3041 91),(R (R Z7074 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4795 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5627 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2323 109),(R Z6462 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R (R (R Z7401 u16 16) u80 80) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5858 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6612,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3645,(R (R Z7472 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z4016,Z7712,Z139⟩,⟨Z1111,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1111,Z1111⟩,⟨Z1996,Z6138,Z1996,Z1996⟩,⟨Z2780,Z6856,Z2780,Z2780⟩⟩,⟨⟨Z334,(R Z4564 u100 100),Z334,Z334⟩,⟨Z1342,(R Z5532 u100 100),Z1342,Z1342⟩,⟨Z2217,(R (R Z6344 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7114 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z4819,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),Z5719,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6502,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R (R Z7421 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z932,Z5261,Z932,Z932⟩,⟨Z1811,Z5986,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3707,Z7517,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7526 u98 98),(R u1 Z4 1)⟩,⟨(R Z958 u27 27),(R (R Z5269 u100 100) u103 103),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1817 u103 103),Z5996,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6672 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z4211,Z7720,Z164⟩,⟨Z1121,(R (R Z5408 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨Z2785,(R Z6862 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4574 u56 56) u100 100) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1352,(R (R Z5538 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2223,(R Z6354 u88 88),Z2223,Z2223⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7133 u98 98),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4828 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1504 29),(R Z5727 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6516,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,Z7610,(R u65 Z30 65)⟩,⟨Z994,(R (R Z5308 u56 56) u120 120),Z994,Z994⟩,⟨Z1834,(R Z6028 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4296,(R (R Z7747 u64 64) u98 98),(R u65 Z221 65)⟩,⟨Z1172,Z5437,Z1172,Z1172⟩,⟨(R (R Z2080 u103 103) u120 120),Z6204,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4656,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1404 91),(R (R Z5568 u56 56) u120 120),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7194 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4866 u100 100),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,(R Z6556 u98 98),Z2435,Z2435⟩,⟨Z3538,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R Z7647 u88 88) u98 98),(R u65 Z63 65)⟩,⟨Z1017,Z5333,Z1017,Z1017⟩,⟨Z1936,(R Z6064 u98 98),Z1936,Z1936⟩,⟨(R Z2651 u56 56),(R (R Z6791 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z276,(R Z4390 u103 103),Z7778,Z276⟩,⟨Z1213,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1213,Z1213⟩,⟨Z2150,Z6262,Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z7024,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4777,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1444 91),(R (R Z5609 u100 100) u103 103),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6440,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3333,(R (R Z7300 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z772 u80 80),Z5202,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5823 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2485 u80 80),Z6588,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3618,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7689 u98 98),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u98 98),Z6106,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2734,(R Z6841 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z310,(R (R Z4539 u56 56) u120 120),(R Z7814 u64 64),Z310⟩,⟨Z1315,(R (R Z5495 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2189,(R (R Z6318 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3056 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z505,(R Z4803 u100 100),Z505,Z505⟩,⟨(R u93 Z1488 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6474 u88 88),Z2329,Z2329⟩,⟨Z3393,(R (R Z7406 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z905,(R Z5225 u100 100),Z905,Z905⟩,⟨Z1733,Z5960,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6622,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3668,(R (R Z7477 u16 16) u80 80),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7552,(R u1 Z14 1)⟩,⟨(R u91 Z967 91),(R (R Z5281 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6690,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4231,(R Z7733 u98 98),(R u76 Z172 76)⟩,⟨(R Z1142 u88 88),Z5420,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,Z6178,Z2035,Z2035⟩,⟨(R u63 Z2807 63),(R Z6873 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z353,Z4599,Z353,Z353⟩,⟨Z1356,(R Z5545 u100 100),Z1356,Z1356⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3198,(R Z7151 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z595 76),Z4850,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5733,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2384 45),(R Z6532 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3489,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R Z7629 u64 64),Z35⟩,⟨Z998,(R Z5317 u100 100),Z998,Z998⟩,⟨Z1838,Z6038,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4316,(R Z7756 u98 98),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),(R Z5454 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2096 45),Z6216,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2946,(R (R Z6972 u88 88) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z386,(R (R Z4693 u56 56) u120 120),Z386,Z386⟩,⟨(R u91 Z1409 91),(R (R Z5577 u56 56) u120 120),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2256 60),Z6414,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7200 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4881 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5772 u100 100),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6564 u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3547,(R (R (R Z7447 u16 16) u80 80) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7657 u88 88),(R u65 Z69 65)⟩,⟨Z1024,Z5341,Z1024,Z1024⟩,⟨Z1945,Z6074,Z1945,Z1945⟩,⟨(R (R Z2678 u100 100) u124 124),Z6809,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z286,(R (R Z4408 u56 56) u120 120),Z7784,Z286⟩,⟨(R Z1224 u56 56),Z5475,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨Z2997,Z7060,Z2997,Z2997⟩⟩,⟨⟨(R u14 Z465 14),Z4785,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u76 Z1451 76),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2316 109),(R Z6448 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,Z7323,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5208,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6596,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3633,(R (R Z7464 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7705,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5378 u56 56) u100 100) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,Z6120,Z1984,Z1984⟩,⟨(R Z2757 u56 56),(R (R Z6847 u64 64) u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z320,(R Z4555 u100 100),Z7821,Z320⟩,⟨Z1322,(R (R Z5504 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2204,(R (R Z6326 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u60 Z3066 60),Z7086,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),(R (R Z4809 u56 56) u120 120),(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨(R u93 Z1492 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6482 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3417,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z921,Z5236,Z921,Z921⟩,⟨Z1737,(R (R Z5972 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6636,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,(R (R Z7484 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7580,(R u65 Z20 65)⟩,⟨Z972,(R (R (R Z5288 u56 56) u103 103) u120 120),Z972,Z972⟩,⟨Z1826,Z6012,Z1826,Z1826⟩,⟨(R Z2574 u98 98),(R Z6698 u64 64),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z179,Z4256,(R Z7739 u98 98),Z179⟩,⟨Z1146,Z5425,Z1146,Z1146⟩,⟨Z2043,(R Z6186 u88 88),Z2043,Z2043⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6932 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z359,(R (R Z4607 u56 56) u120 120),Z359,Z359⟩,⟨(R u91 Z1388 91),Z5552,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2237,Z6382,Z2237,Z2237⟩,⟨Z3209,(R Z7157 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4855 u56 56) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1528 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6540 u98 98),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3498,(R (R (R Z7434 u16 16) u80 80) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7637 u88 88),(R u1 Z39 1)⟩,⟨Z1002,Z5321,Z1002,Z1002⟩,⟨Z1894,Z6048,Z1894,Z1894⟩,⟨(R u113 Z2612 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4333,Z7769,(R u14 Z255 14)⟩,⟨Z1200,Z5458,Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z6232 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2959 60),Z6987,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4715 u56 56) u120 120),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1413,Z5599,Z1413,Z1413⟩,⟨(R u76 Z2272 76),Z6424,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3320,Z7257,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4899 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2467,Z6572,Z2467,Z2467⟩,⟨Z3566,(R (R (R Z7451 u16 16) u80 80) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R Z7668 u88 88),(R u1 Z90 1)⟩,⟨Z1031,(R (R Z5348 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1960,Z6082,Z1960,Z1960⟩,⟨(R u49 Z2682 49),(R Z6820 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4439 u103 103),Z7799,(R Z295 u78 78)⟩,⟨(R Z1278 u27 27),(R Z5482 u103 103),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2174,(R (R Z6300 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7071 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4790,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1470 29),Z5620,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R (R Z6456 u88 88) u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7398 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5213,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5848 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6604,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,(R (R Z7468 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,Z7709,(R u65 Z128 65)⟩,⟨Z1098,(R (R Z5386 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1993,(R Z6132 u98 98),Z1993,Z1993⟩,⟨Z2770,Z6853,Z2770,Z2770⟩⟩,⟨⟨Z329,(R (R Z4559 u100 100) u103 103),Z7843,Z329⟩,⟨Z1333,Z5515,Z1333,Z1333⟩,⟨Z2212,(R (R Z6336 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u60 Z3075 60) u64 64),Z7099,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4816 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),(R Z5715 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z6496 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3427,(R (R Z7416 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z927,Z5242,Z927,Z927⟩,⟨Z1788,Z5980,Z1788,Z1788⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3691,(R Z7500 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7605,(R u65 Z24 65)⟩,⟨Z989,Z5298,Z989,Z989⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6710 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,(R Z4273 u100 100),(R Z7743 u98 98),Z194⟩,⟨Z1155,(R Z5433 u100 100),Z1155,Z1155⟩,⟨(R Z2056 u56 56),(R Z6196 u98 98),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2893,(R (R Z6938 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z366,(R (R (R Z4635 u56 56) u103 103) u120 120),Z366,Z366⟩,⟨(R u91 Z1394 91),(R Z5561 u103 103),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2241,Z6394,Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7169 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4861 u100 100),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5753 u100 100) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6548 u98 98),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,(R (R Z7438 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R (R Z7643 u88 88) u98 98),(R u1 Z43 1)⟩,⟨Z1006,Z5329,Z1006,Z1006⟩,⟨(R Z1920 u103 103),(R Z6056 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,(R (R Z4356 u56 56) u120 120),Z7773,Z263⟩,⟨Z1206,(R Z5464 u100 100),Z1206,Z1206⟩,⟨Z2136,(R Z6246 u88 88),Z2136,Z2136⟩,⟨Z2979,Z7016,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z4771,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1431 60),Z5603,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2297 45),Z6432,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5197,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1628 u64 64),(R (R Z5807 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2475,Z6580,Z2475,Z2475⟩,⟨Z3613,(R (R Z7455 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R Z7679 u88 88),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z5368,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1972 u98 98),Z6092,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2714 113),Z6831,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4516 u100 100),Z7806,(R Z299 u78 78)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5489,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2185,(R (R (R Z6310 u16 16) u80 80) u98 98),Z2185,Z2185⟩,⟨(R u91 Z3045 91),(R (R Z7075 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z495,Z4797,Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6464 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R (R Z7402 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z883,Z5217,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5864 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4032,Z7713,Z141⟩,⟨Z1114,(R Z5395 u103 103),Z1114,Z1114⟩,⟨Z1998,Z6142,Z1998,Z1998⟩,⟨(R Z2781 u120 120),Z6857,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z340,(R Z4567 u100 100),Z340,Z340⟩,⟨Z1347,Z5533,Z1347,Z1347⟩,⟨Z2219,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7117 u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4821,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,⟨Z1500,Z5720,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6504,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z933,Z5262,Z933,Z933⟩,⟨(R (R Z1812 u100 100) u103 103),Z5988,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6662,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3710,Z7519,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,Z7532,(R u1 Z8 1)⟩,⟨Z959,(R Z5270 u100 100),Z959,Z959⟩,⟨Z1819,Z5998,Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4215 u100 100),Z7721,(R Z165 u12 12)⟩,⟨Z1131,Z5410,Z1131,Z1131⟩,⟨Z2031,Z6156,Z2031,Z2031⟩,⟨(R Z2786 u120 120),Z6863,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4575 u56 56) u100 100) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,Z5540,Z1353,Z1353⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R Z3183 u61 61),Z7137,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4830 u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1505 29),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u78 78),Z6518,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3465,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R Z7611 u64 64),(R u65 Z31 65)⟩,⟨Z995,Z5313,Z995,Z995⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6734,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4298 u56 56) u120 120),(R Z7748 u98 98),(R u65 Z226 65)⟩,⟨Z1174,Z5438,Z1174,Z1174⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6208,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4659 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1406 91),Z5570,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u60 Z2248 60),Z6408,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7195 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4872 u56 56) u120 120),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5766 u100 100) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),(R Z6558 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,(R (R (R Z7444 u16 16) u80 80) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R Z7652 u88 88),(R u65 Z64 65)⟩,⟨Z1018,Z5334,Z1018,Z1018⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z277,(R Z4392 u103 103),Z7779,Z277⟩,⟨Z1215,(R Z5471 u100 100),Z1215,Z1215⟩,⟨Z2151,Z6264,Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z7028,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4780 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 (R u76 Z1445 76) 91),(R Z5610 u100 100),(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R (R Z7301 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z773 u80 80),Z5203,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),Z6590,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3619,(R (R Z7461 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7690 u98 98),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z5375 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1978,(R (R Z6110 u16 16) u80 80),Z1978,Z1978⟩,⟨Z2752,(R Z6842 u98 98),Z2752,Z2752⟩⟩,⟨⟨Z315,Z4545,(R Z7816 u64 64),Z315⟩,⟨Z1316,Z5497,Z1316,Z1316⟩,⟨Z2197,(R (R Z6320 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3060 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4804,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z6476 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R (R Z7408 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z906,Z5229,Z906,Z906⟩,⟨Z1734,Z5962,Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6624,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7556 u64 64),(R u1 Z16 1)⟩,⟨Z968,(R Z5285 u103 103),Z968,Z968⟩,⟨Z1823,Z6006,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6692,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z173,(R (R Z4239 u56 56) u120 120),(R Z7734 u98 98),Z173⟩,⟨(R Z1143 u88 88),Z5422,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2037,Z6180,Z2037,Z2037⟩,⟨(R Z2810 u56 56),(R Z6883 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z354,Z4602,Z354,Z354⟩,⟨Z1357,(R Z5546 u100 100),Z1357,Z1357⟩,⟨Z2232,Z6368,Z2232,Z2232⟩,⟨Z3206,Z7152,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z599 76),(R Z4851 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1509 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6534 u98 98),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3491,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7634 u88 88),(R u1 Z36 1)⟩,⟨Z999,Z5318,Z999,Z999⟩,⟨Z1843,Z6040,Z1843,Z1843⟩,⟨(R u113 Z2603 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z4317,(R Z7757 u98 98),Z244⟩,⟨(R Z1197 u88 88),Z5455,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,Z6218,Z2107,Z2107⟩,⟨Z2952,(R Z6982 u98 98),Z2952,Z2952⟩⟩,⟨⟨Z392,(R (R Z4694 u56 56) u120 120),Z392,Z392⟩,⟨(R u91 Z1410 91),Z5579,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u60 Z2259 60),Z6416,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3317,(R Z7248 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4885 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6566 u64 64) u98 98),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3550,(R (R (R Z7448 u16 16) u80 80) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3860,(R Z7663 u88 88),(R Z87 u98 98)⟩,⟨Z1025,(R Z5342 u100 100),Z1025,Z1025⟩,⟨Z1946,Z6076,Z1946,Z1946⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6810,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z289,(R Z4431 u100 100),(R Z7786 u64 64),Z289⟩,⟨(R Z1225 u56 56),(R (R Z5477 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2159,(R (R Z6294 u16 16) u80 80),Z2159,Z2159⟩,⟨(R Z2998 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z466 14),Z4786,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u76 Z1453 76),(R Z5615 u100 100),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2317 109),(R Z6450 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,Z7345,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5209,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5839 u56 56) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),(R Z6598 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3635,(R (R Z7465 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,Z7706,(R u65 Z125 65)⟩,⟨Z1091,(R Z5380 u100 100),Z1091,Z1091⟩,⟨Z1987,(R Z6122 u88 88),Z1987,Z1987⟩,⟨(R Z2760 u56 56),Z6848,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z321,(R Z4556 u100 100),(R Z7822 u64 64),Z321⟩,⟨Z1323,(R Z5511 u100 100),Z1323,Z1323⟩,⟨Z2205,(R (R Z6328 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u60 Z3067 60),Z7088,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4811,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R u93 Z1493 93),(R Z5711 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R Z6484 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R (R (R Z7413 u16 16) u80 80) u98 98),Z3422,Z3422⟩⟩,⟨⟨Z922,(R Z5237 u100 100),Z922,Z922⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6640,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7589 u98 98),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),(R Z5290 u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1827,Z6014,Z1827,Z1827⟩,⟨Z2575,(R Z6700 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u76 Z181 76),Z4258,(R (R Z7740 u64 64) u98 98),(R u76 Z181 76)⟩,⟨(R Z1147 u88 88),Z5426,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,(R Z6188 u88 88),Z2045,Z2045⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z360,(R (R Z4608 u56 56) u120 120),Z360,Z360⟩,⟨(R u91 Z1389 91),Z5554,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2238,Z6384,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7162 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4857,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1530 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R Z6542 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R (R Z7435 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7638 u88 88),(R u1 Z40 1)⟩,⟨Z1003,Z5322,Z1003,Z1003⟩,⟨(R u109 Z1905 109),Z6050,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z6783 u16 16) u80 80) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4334,Z7770,(R u14 Z256 14)⟩,⟨Z1202,Z5459,Z1202,Z1202⟩,⟨(R u109 Z2121 109),Z6238,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R Z6996 u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4716 u56 56) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1424,(R Z5600 u103 103),Z1424,Z1424⟩,⟨(R u76 Z2275 76),Z6426,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3321,Z7259,Z3321,Z3321⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5193,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1593 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,Z6574,Z2469,Z2469⟩,⟨Z3589,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7671 u88 88),(R u1 Z91 1)⟩,⟨Z1035,Z5350,Z1035,Z1035⟩,⟨Z1965,Z6084,Z1965,Z1965⟩,⟨(R u49 Z2693 49),(R Z6822 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z296,Z4447,Z7800,Z296⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5483 u103 103),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2178,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2178,Z2178⟩,⟨(R u63 Z3011 63),(R (R (R Z7072 u16 16) u80 80) u98 98),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4791 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6458 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5214 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5853 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6606,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,(R (R Z7470 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u100 100),Z7710,(R u65 Z129 65)⟩,⟨Z1107,Z5388,Z1107,Z1107⟩,⟨Z1994,Z6134,Z1994,Z1994⟩,⟨Z2777,Z6854,Z2777,Z2777⟩⟩,⟨⟨Z331,(R (R Z4560 u100 100) u103 103),Z331,Z331⟩,⟨Z1335,Z5516,Z1335,Z1335⟩,⟨Z2214,(R (R Z6340 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4817,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),(R Z5717 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6498,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3451,(R (R Z7417 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z930,(R (R Z5243 u56 56) u120 120),Z930,Z930⟩,⟨Z1789,(R Z5982 u88 88),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3703,(R Z7501 u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7607,(R u65 Z25 65)⟩,⟨Z990,(R (R Z5299 u56 56) u120 120),Z990,Z990⟩,⟨Z1831,Z6022,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z6712 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4274 u100 100),(R Z7744 u98 98),(R u1 Z195 1)⟩,⟨Z1158,Z5434,Z1158,Z1158⟩,⟨Z2071,Z6198,Z2071,Z2071⟩,⟨(R u49 Z2895 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z369,(R (R (R Z4636 u56 56) u103 103) u120 120),Z369,Z369⟩,⟨(R u91 Z1395 91),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7188 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4862 u100 100),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1553,(R Z5754 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z6550 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R (R Z7440 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R (R Z7644 u88 88) u98 98),(R u1 Z44 1)⟩,⟨Z1007,(R Z5330 u100 100),Z1007,Z1007⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4379,Z7774,(R u14 Z265 14)⟩,⟨Z1207,(R Z5466 u100 100),Z1207,Z1207⟩,⟨Z2140,(R Z6254 u98 98),Z2140,Z2140⟩,⟨Z2989,Z7017,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),Z4773,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1440 91),(R (R Z5604 u56 56) u120 120),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2298 45),Z6434,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,(R (R Z7296 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5198 u100 100),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5812 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2478,Z6582,Z2478,Z2478⟩,⟨Z3614,(R (R Z7456 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R (R Z7684 u64 64) u88 88),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),(R (R Z5369 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1973 u98 98),Z6094,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2719 113),Z6834,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4519,Z7808,Z300⟩,⟨Z1307,(R (R Z5490 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2186 u98 98),(R (R (R Z6312 u16 16) u80 80) u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7076 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4799,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),Z5633,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z6468 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R (R Z7403 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z894,(R (R Z5218 u56 56) u120 120),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,(R (R Z7474 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4033 u56 56) u120 120),Z7715,Z160⟩,⟨Z1116,(R (R Z5399 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1999,Z6144,Z1999,Z1999⟩,⟨(R Z2782 u120 120),Z6859,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z343,(R Z4568 u100 100),Z343,Z343⟩,⟨Z1348,(R Z5534 u103 103),Z1348,Z1348⟩,⟨Z2220,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2220,Z2220⟩,⟨Z3158,Z7120,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4822 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6508,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z934,Z5263,Z934,Z934⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5990 u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,(R Z7522 u98 98),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,Z7533,(R u1 Z11 1)⟩,⟨(R Z960 u27 27),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1820,Z6000,Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4216 u100 100),Z7730,(R Z166 u12 12)⟩,⟨Z1138,(R (R Z5413 u56 56) u120 120),Z1138,Z1138⟩,⟨Z2032,Z6162,Z2032,Z2032⟩,⟨Z2787,(R Z6868 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4576 u56 56) u100 100) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1354,(R Z5542 u100 100),Z1354,Z1354⟩,⟨Z2225,(R Z6362 u98 98),Z2225,Z2225⟩,⟨Z3195,Z7147,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4834 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5730 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨Z3467,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,Z7613,(R u65 Z32 65)⟩,⟨Z996,Z5314,Z996,Z996⟩,⟨Z1836,Z6034,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6744,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4300 u56 56) u120 120),(R Z7751 u98 98),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z5439 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6947 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,(R (R Z4679 u56 56) u120 120),Z380,Z380⟩,⟨(R u91 Z1407 91),Z5572,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2250 60),(R Z6410 u98 98),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7196 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4876 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5768 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2457 u16 16),(R Z6560 u98 98),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,(R (R (R Z7445 u16 16) u80 80) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R Z7653 u88 88),(R u65 Z66 65)⟩,⟨Z1019,Z5335,Z1019,Z1019⟩,⟨Z1940,Z6068,Z1940,Z1940⟩,⟨(R (R Z2676 u120 120) u124 124),Z6801,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z283,(R (R Z4405 u56 56) u120 120),Z7780,Z283⟩,⟨Z1218,(R Z5473 u103 103),Z1218,Z1218⟩,⟨Z2152,Z6270,Z2152,Z2152⟩,⟨(R Z2995 u124 124),(R (R Z7038 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z455,Z4782,Z455,Z455⟩,⟨(R u91 (R u76 Z1447 76) 91),(R Z5611 u100 100),(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R (R Z7305 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5204 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2487 u80 80),Z6592,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3620,(R (R Z7462 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7697,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z5376 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1982,Z6114,Z1982,Z1982⟩,⟨Z2754,(R Z6845 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z317,(R Z4553 u100 100),Z7818,Z317⟩,⟨Z1317,(R (R Z5499 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2198,(R (R Z6322 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z3061 60),Z7082,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z512,(R Z4805 u103 103),Z512,Z512⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6478 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R (R Z7409 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z907,Z5230,Z907,Z907⟩,⟨Z1735,Z5964,Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6630,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3674,(R (R Z7481 u16 16) u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7570 u88 88),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),(R Z5286 u103 103),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1824,Z6008,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6694,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4247,(R Z7735 u98 98),(R u76 Z175 76)⟩,⟨(R Z1144 u88 88),(R Z5423 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2039,Z6182,Z2039,Z2039⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6886 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z356,Z4604,Z356,Z356⟩,⟨Z1358,(R (R (R Z5547 u56 56) u100 100) u120 120),Z1358,Z1358⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨Z3207,Z7153,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z600 76),Z4852,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5736,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6536 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7635 u88 88),(R u1 Z37 1)⟩,⟨Z1000,(R Z5319 u103 103),Z1000,Z1000⟩,⟨Z1871,(R (R Z6042 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R Z4330 u100 100),(R (R Z7758 u64 64) u98 98),Z247⟩,⟨(R Z1198 u88 88),(R Z5456 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6222,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2956,Z6983,Z2956,Z2956⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4695 u56 56) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1411 91),(R (R Z5582 u56 56) u120 120),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R Z2264 u12 12),Z6418,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3318,(R Z7249 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4890 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5777 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6568 u64 64) u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3551,(R (R (R Z7449 u16 16) u80 80) u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7664 u88 88),Z88⟩,⟨Z1029,Z5345,Z1029,Z1029⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6817 u64 64),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z292,(R Z4432 u100 100),(R Z7796 u64 64),Z292⟩,⟨(R Z1226 u56 56),Z5479,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2165,(R (R Z6296 u16 16) u80 80),Z2165,Z2165⟩,⟨Z2999,(R (R Z7069 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z476 14),Z4788,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u76 Z1456 76),(R Z5617 u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2318 109),(R Z6452 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R Z7356 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5211,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5843 u56 56) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),(R Z6600 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3637,(R (R Z7466 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,Z7707,(R u65 Z126 65)⟩,⟨Z1095,Z5383,Z1095,Z1095⟩,⟨Z1989,Z6126,Z1989,Z1989⟩,⟨Z2768,Z6849,Z2768,Z2768⟩⟩,⟨⟨Z323,(R (R Z4557 u100 100) u103 103),Z7830,Z323⟩,⟨Z1327,(R Z5513 u103 103),Z1327,Z1327⟩,⟨Z2209,(R (R Z6330 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3068 60),Z7089,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4813,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),(R Z5712 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),(R Z6488 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3424,(R (R Z7414 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z923,Z5240,Z923,Z923⟩,⟨Z1770,Z5976,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z6644,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3689,(R (R Z7486 u16 16) u80 80),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7597,(R u65 Z22 65)⟩,⟨(R u91 Z980 91),(R (R Z5294 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,Z6016,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6704,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z184 76),Z4261,(R Z7741 u98 98),(R u76 Z184 76)⟩,⟨Z1148,(R (R Z5427 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2048,Z6192,Z2048,Z2048⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z6936 u16 16) u80 80) u98 98),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z363,Z4615,Z363,Z363⟩,⟨(R u91 Z1391 91),(R (R Z5555 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6386,Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7163,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4859 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1531 93),Z5745,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6544 u98 98),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3501,(R (R Z7436 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7640 u88 88),(R u1 Z41 1)⟩,⟨Z1004,(R (R Z5323 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z6052,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4336,Z7771,(R u14 Z261 14)⟩,⟨Z1203,(R (R Z5460 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6242,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4768,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u60 Z1426 60),Z5601,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u76 Z2281 76),Z6428,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3322,Z7266,Z3322,Z3322⟩⟩,⟨⟨Z724,Z5194,Z724,Z724⟩,⟨Z1606,Z5802,Z1606,Z1606⟩,⟨Z2472,Z6576,Z2472,Z2472⟩,⟨Z3591,(R (R Z7453 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7673 u88 88),(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),Z5366,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1966,Z6086,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z6823 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4452,Z7801,(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u98 98),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u63 Z3016 63),(R (R Z7073 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4794,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),(R Z5626 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6460 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R (R Z7400 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3644,(R (R Z7471 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u100 100),(R Z7711 u64 64),(R u65 Z130 65)⟩,⟨Z1108,(R Z5392 u103 103),Z1108,Z1108⟩,⟨Z1995,Z6136,Z1995,Z1995⟩,⟨Z2778,(R Z6855 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z332,(R Z4563 u100 100),Z332,Z332⟩,⟨Z1337,(R (R Z5517 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2215,(R (R Z6342 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7110 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u91 (R u76 Z544 76) 91),(R Z4818 u103 103),(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,⟨(R u93 Z1498 93),Z5718,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6500,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3452,(R (R Z7419 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z931,Z5259,Z931,Z931⟩,⟨Z1791,(R Z5984 u88 88),Z1791,Z1791⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3706,(R Z7507 u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7608,(R u65 Z27 65)⟩,⟨Z992,(R (R Z5303 u56 56) u120 120),Z992,Z992⟩,⟨Z1832,Z6024,Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4275 u100 100),(R Z7745 u98 98),(R u1 Z201 1)⟩,⟨Z1164,(R Z5435 u103 103),Z1164,Z1164⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6200,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u49 Z2907 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z372,(R Z4643 u103 103),Z372,Z372⟩,⟨(R u91 Z1396 91),Z5566,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2243,(R Z6402 u88 88),Z2243,Z2243⟩,⟨Z3306,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4863 u100 100),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R Z6552 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,(R (R Z7441 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R (R Z7645 u88 88) u98 98),(R u1 Z45 1)⟩,⟨Z1008,Z5331,Z1008,Z1008⟩,⟨Z1931,Z6060,Z1931,Z1931⟩,⟨Z2628,(R (R Z6788 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z267 14),(R Z4384 u100 100),(R Z7775 u64 64),(R u14 Z267 14)⟩,⟨Z1209,(R Z5467 u100 100),Z1209,Z1209⟩,⟨Z2145,(R Z6256 u98 98),Z2145,Z2145⟩,⟨Z2990,Z7019,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z434 65),(R Z4774 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1441 91),Z5606,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z7298 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z750 u13 13),(R Z5200 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5817 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),Z6584,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3615,(R (R Z7458 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R (R Z7686 u64 64) u88 88),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z5371,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1974,Z6096,Z1974,Z1974⟩,⟨(R u113 Z2726 113),(R Z6839 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,(R Z4523 u103 103),Z7809,Z308⟩,⟨Z1309,Z5492,Z1309,Z1309⟩,⟨(R Z2187 u98 98),(R (R Z6314 u16 16) u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3054 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4800,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z6470 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R (R Z7404 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z900,Z5220,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6618,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,(R (R Z7475 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4035 u56 56) u120 120),Z7716,(R Z162 u12 12)⟩,⟨Z1118,Z5401,Z1118,Z1118⟩,⟨Z2001,Z6146,Z2001,Z2001⟩,⟨(R Z2783 u120 120),Z6860,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z347,(R Z4572 u100 100),Z347,Z347⟩,⟨Z1349,Z5536,Z1349,Z1349⟩,⟨Z2221,Z6350,Z2221,Z2221⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7127 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4824,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,⟨(R u29 Z1502 29),(R Z5725 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6510,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,(R (R (R (R Z7424 u16 16) u80 80) u88 88) u98 98),Z3460,Z3460⟩⟩,⟨⟨Z936,(R (R Z5264 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5992 u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),Z6666,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,(R Z7524 u98 98),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33755 ok33755)
