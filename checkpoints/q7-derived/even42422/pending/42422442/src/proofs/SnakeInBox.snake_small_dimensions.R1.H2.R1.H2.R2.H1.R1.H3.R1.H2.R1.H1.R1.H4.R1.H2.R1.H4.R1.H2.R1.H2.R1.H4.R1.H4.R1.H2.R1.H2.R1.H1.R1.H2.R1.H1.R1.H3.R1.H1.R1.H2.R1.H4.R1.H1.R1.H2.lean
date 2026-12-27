import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s21216 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 819750799357165614) (lf 90119) (lf 90119)) (node (lf 90673421238057828838834188) (lf 1130485979774369812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610181) (lf 828752495148040224) (lf 64327403610181) (lf 64327403610181)) (lf 16577781943)) (node (node (lf 112709673787525) (lf 112160789856286) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796951) (lf 1071947981182058534) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056403) (lf 1108015258624950320) (lf 2056403) (lf 2056403)) (lf 3162391)) (node (node (lf 87421443301511) (lf 7822194193255813709854) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1130534364192292972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443580645) (lf 3244399)) (node (node (lf 417827) (lf 9298077847537477845046) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1062968266563715080) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 16107462768))) (node (node (node (lf 1335443) (lf 95667712540696) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 1130494776001740822) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330671253) (lf 891820483057057824) (lf 121510330671253) (lf 121510330671253)) (lf 1693417238545760312)) (node (node (lf 87420906365067) (lf 98967723868206) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651925158) (lf 138005084799024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 8560181070686570725444) (lf 16980353237) (lf 16980353237)) (lf 3375405)) (node (node (lf 13745439023113) (lf 9298023791147809767454) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 1044916484389896200) (lf 4362592303) (lf 4362592303)) (lf 6912794663) (lf 3473789)) (node (node (lf 12148056197) (lf 10402136072) (lf 12148056197) (lf 12148056197)) (node (lf 7047159877) (lf 891789696731316236) (lf 7047159877) (lf 7047159877)) (lf 1080995317913796782) (lf 954857689941966892))) (node (node (node (lf 13221798021) (lf 8855148807692109463576) (lf 13221798021) (lf 13221798021)) (node (lf 3557187603) (lf 138001863180320) (lf 3557187603) (lf 3557187603)) (node (lf 16577519767) (lf 1108015258624950304) (lf 16577519767) (lf 16577519767)) (lf 210014640652382)) (node (node (lf 3422740499) (lf 138550545711156) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719541) (lf 1044942876092203076) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095064) (lf 8707908146763358076998) (lf 123709958095064) (lf 123709958095064)) (lf 3408183)) (node (node (lf 101715094462613) (lf 7527091331768779194412) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 127550328406024) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 10939990040)) (node (node (lf 127005875298439) (lf 138004279394312) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713566560397) (lf 972858889278324756) (lf 112713566560397) (lf 112713566560397)) (lf 141303419347177) (lf 100066497511478))) (node (node (node (lf 1188963496369373188) (lf 819738700300075032) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93091568025198314593337364) (lf 1044925283906158628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866671256) (lf 1153055656032239652) (lf 123159866671256) (lf 123159866671256)) (lf 3195139)) (node (node (lf 810731505810817156) (lf 123158993305676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11584834534455200006170) (lf 1130537660177088582) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892547) (lf 1153052362060709992) (lf 1892547) (lf 1892547)) (lf 3293523)) (node (node (lf 86441664369572614550798358) (lf 918829986730311726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750441906360) (lf 891820483057057800) (lf 140750441906360) (lf 140750441906360)) (lf 139104127639757) (lf 12886237248)) (node (node (lf 15772000427) (lf 891797947766325260) (lf 15772000427) (lf 15772000427)) (node (lf 6510207053) (lf 1153051256911921172) (lf 6510207053) (lf 6510207053)) (lf 139104664576213) (lf 11543904300)))) (node (node (node (node (lf 1106053) (lf 98965710815284) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 85222083657748) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632900) (lf 1107976775717404704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913337)) (node (node (lf 918813498284261508) (lf 131951999451166) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 107762541953072) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 140753863868464) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 10268893319) (lf 783713201815928862) (lf 10268893319) (lf 10268893319)) (node (lf 8389140541) (lf 1130538762373087342) (lf 8389140541) (lf 8389140541)) (lf 15906676933) (lf 3457393)) (node (node (lf 1466531) (lf 8265096213702441074752) (lf 1466531) (lf 1466531)) (node (lf 5973270597) (lf 1071986461069115400) (lf 5973270597) (lf 5973270597)) (lf 7584210991) (lf 16913031292))) (node (node (node (lf 872488965) (lf 112160387203096) (lf 872488965) (lf 872488965)) (node (lf 1071952929991475342) (lf 1130511268676403222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 1098986069003108384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 96217938927759) (lf 11677581358) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653868811560468630) (lf 882806692436803640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 1153030369411907652) (lf 6510338079) (lf 6510338079)) (lf 3408175)) (node (node (lf 31338296188951) (lf 954849988058923038) (lf 31338296188951) (lf 31338296188951)) (node (lf 4228309023) (lf 82466593488904) (lf 4228309023) (lf 4228309023)) (lf 15638257831) (lf 3408255)) (node (node (lf 8412526040113556504708) (lf 137999849668616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 729097) (lf 8707908114877520871436) (lf 729097) (lf 729097)) (lf 1974385) (lf 1135014320024813612))) (node (node (node (lf 2617319431) (lf 7822194189957278826520) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 129752774836256) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568218308758) (lf 1108019656671526944) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1720439936224313406)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 1071964473856475204) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589652184) (lf 1153055658313941062) (lf 140752589652184) (lf 140752589652184)) (lf 3440955)) (node (node (lf 118757524684948) (lf 918828887218683948) (lf 118757524684948) (lf 118757524684948)) (node (lf 11806208975238779568176) (lf 882795691481792520) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040943819) (lf 819744752580083736)) (node (node (lf 15637880999) (lf 138004682096648) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097464516) (lf 140747420729364) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577896691) (lf 954875284275494988))) (node (node (node (lf 11476770955) (lf 8265006119719660945432) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1130538757407031332) (lf 103916265447589) (lf 103916265447589)) (node (lf 778267) (lf 9076861025044543668262) (lf 778267) (lf 778267)) (lf 3449251)) (node (node (lf 954862087049461892) (lf 15033172046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 1044953871208480856) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 9076897092324469669996) (lf 1925283) (lf 1925283)) (lf 3490139)) (node (node (lf 855771350710796430) (lf 1135002771931119662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 1071964470836232200) (lf 1614019) (lf 1614019)) (lf 139104396091597) (lf 13690830915)) (node (node (lf 1417261) (lf 698140415144149006) (lf 1417261) (lf 1417261)) (node (lf 7584096335) (lf 972859988789952534) (lf 7584096335) (lf 7584096335)) (lf 139104664461493) (lf 12886081600)))) (node (node (node (node (lf 1597573) (lf 1135007171320184886) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1044920335634071572) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 135247849455648) (lf 119311307530389) (lf 119311307530389)) (lf 7852597337)) (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 138003205521456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 8560262128882793775160) (lf 8389402717) (lf 8389402717)) (lf 3195173)) (node (node (lf 12282159251) (lf 6715425577628246376478) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 1062926485121237000) (lf 12953559221) (lf 12953559221)) (lf 15369543845) (lf 3449251)) (node (node (lf 10773132750418740527108) (lf 1135019264605536332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 860231) (lf 140753863868424) (lf 860231) (lf 860231)) (lf 7449927759) (lf 1134996726899245086))) (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 1071941933532561430) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352199) (lf 1044943972181000224) (lf 14564352199) (lf 14564352199)) (lf 1711436585126035516)) (node (node (lf 783713206178758790) (lf 138550143057966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 1062950677531951160) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 8707908145663846449220) (lf 1843423) (lf 1843423)) (lf 3211569)) (node (node (lf 18143619751945) (lf 9298239963929923944478) (lf 18143619751945) (lf 18143619751945)) (node (lf 516127) (lf 972859988789870600) (lf 516127) (lf 516127)) (lf 16577781959) (lf 3539327)) (node (node (lf 10847144912192639614982) (lf 138001057775624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 9076861011850404134926) (lf 15772262603) (lf 15772262603)) (lf 62129856913457) (lf 1008901984982138926))) (node (node (node (lf 2617434119) (lf 783709903281045528) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 1130494776941264932) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 972867685371478052) (lf 5973385241) (lf 5973385241)) (lf 141303419248833)) (node (node (lf 1220629) (lf 112163071557696) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 972886381565771846) (lf 12416622745) (lf 12416622745)) (node (lf 106994141370981130044981282) (lf 9076843038133824847960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 118759605084308) (lf 1080958476085739564) (lf 118759605084308) (lf 118759605084308)) (node (lf 11806208974138999439392) (lf 882796790993436680) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 68727060930637) (lf 13087522846)) (node (node (lf 15570616484) (lf 17181138952) (lf 15570616484) (lf 15570616484)) (node (lf 8707854107422429315212) (lf 8707745989688981749780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643) (lf 138551552344142))) (node (node (node (lf 13624500363) (lf 954846689524039704) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 1130511269750145062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 1044936275599491120) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 30238650343447) (lf 131955623329876) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564827) (lf 1130534362850115672) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 1153055660998295662) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 8191210140077751713934) (lf 7822284277342989189172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5704884293) (lf 972886377069330440) (lf 5704884293) (lf 5704884293)) (lf 139104127590573) (lf 639043)) (node (node (lf 59926403964965) (lf 882790748645785614) (lf 59926403964965) (lf 59926403964965)) (node (lf 925793) (lf 7305793441184017317910) (lf 925793) (lf 925793)) (lf 1135041812513980596) (lf 15033565280)))) (node (node (node (node (lf 1597575) (lf 138548129792078) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 85222217744406) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 1062950674377408544) (lf 134704738771141) (lf 134704738771141)) (lf 1693418338862825560)) (node (node (lf 9961448981879698046982) (lf 116559775957036) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107859607) (lf 138004547862576) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 9076843020541638803512) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 12282159239) (lf 819741998834958366) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 828743699054886920) (lf 16980091061) (lf 16980091061)) (lf 7986864231) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 85221680726024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047012361) (lf 1107962482066194444) (lf 7047012361) (lf 7047012361)) (lf 132507192090799) (lf 918828892922937388))) (node (node (node (lf 11074117765) (lf 7526983234382605828120) (lf 11074117765) (lf 11074117765)) (node (lf 1369155862660497452) (lf 137999849668640) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14564253847) (lf 140751984590880) (lf 14564253847) (lf 14564253847)) (lf 139104127525053)) (node (node (lf 9731948684) (lf 12080234548) (lf 9731948684) (lf 9731948684)) (node (lf 35737953542169) (lf 140754334187576) (lf 35737953542169) (lf 35737953542169)) (node (lf 12986944728738600517664) (lf 8560262136579375169606) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277107)) (node (node (lf 48929945329673) (lf 7527082324569524437036) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 101158828113928) (lf 12819292335) (lf 12819292335)) (lf 925801) (lf 95667175669795)) (node (node (lf 12282290311) (lf 138001997414408) (lf 12282290311) (lf 12282290311)) (node (lf 7315497029) (lf 8707538824106122330132) (lf 7315497029) (lf 7315497029)) (lf 13577312605488510992432) (lf 98966985883700))) (node (node (node (lf 13355835527) (lf 6715425574329711493144) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 882795697320525860) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272277) (lf 8707836070477622345764) (lf 15101272277) (lf 15101272277)) (lf 1157563658807279808)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 1130533262130511942) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 9076897081329353392216) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 1269907) (lf 819750794927980590) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 130849266073608) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792233005) (lf 12080021539)) (node (node (lf 1400875) (lf 738675560435449868) (lf 1400875) (lf 1400875)) (node (lf 7449731087) (lf 8707908119275567382548) (lf 7449731087) (lf 7449731087)) (lf 8389566549) (lf 83572548026392))) (node (node (node (lf 1207006484530044932) (lf 95668115193886) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9002857884217955877012) (lf 1044926383417786406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1071964470836232240) (lf 1827019) (lf 1827019)) (lf 3195149)) (node (node (lf 10256632912558071889926) (lf 138554572243056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056371) (lf 1130534363923857512) (lf 2056371) (lf 2056371)) (lf 7315693605) (lf 3309923)) (node (node (lf 53330676293657) (lf 8265060178308352278580) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284410613892) (lf 1098987168514752520) (lf 954875284410613892) (lf 954875284410613892)) (lf 8855504637150434525356) (lf 14228676692)) (node (node (lf 59926403915789) (lf 1062934733740933134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 8707908120375079010326) (lf 1990867) (lf 1990867)) (lf 2023543) (lf 86871082909726))))) (node (node (node (node (node (lf 155659) (lf 95667175931950) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 85222083526676) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1062939679260966944) (lf 48933972254741) (lf 48933972254741)) (lf 135805928259766)) (node (node (lf 112711552868493) (lf 10603839518) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 1130534359494672422) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 1108016358136594480) (lf 1728667) (lf 1728667)) (lf 3211543)) (node (node (lf 100615985504407) (lf 8264916051025648255006) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 1099008061853302892) (lf 1548349) (lf 1548349)) (lf 15638241477) (lf 3285391)) (node (node (lf 1351843) (lf 954863182198456374) (lf 1351843) (lf 1351843)) (node (lf 12027736546106338197510) (lf 1098997064119549960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584211051) (lf 16107044931))) (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 85222217875478) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 972885277557686304) (lf 134704470204565) (lf 134704470204565)) (lf 2072827)) (node (node (lf 96216999387275) (lf 100067235512366) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925142) (lf 135250333057072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 8707755023276515573828) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 31337759301653) (lf 918821190637289502) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592287) (lf 1062930883167813640) (lf 4362592287) (lf 4362592287)) (lf 16040927463) (lf 3539325)) (node (node (lf 15369412773) (lf 90170355646472) (lf 15369412773) (lf 15369412773)) (node (lf 5973254153) (lf 972854491231944716) (lf 5973254153) (lf 5973254153)) (lf 131957436268718) (lf 1008900885470511148))) (node (node (node (lf 1105927) (lf 9297870665461944008728) (lf 1105927) (lf 1105927)) (node (lf 7717953587) (lf 108862053597216) (lf 7717953587) (lf 7717953587)) (node (lf 1108007568621060294) (lf 140753326932000) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 210014640652350)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 1130531062973005892) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564942040) (lf 1153049061244076102) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424567)) (node (node (lf 119309428007063) (lf 8264961094718503436332) (lf 119309428007063) (lf 119309428007063)) (node (lf 35738356228145) (lf 129749620097032) (lf 35738356228145) (lf 35738356228145)) (lf 16040960235) (lf 13087473688)) (node (node (lf 8486322024707295297670) (lf 129752774836232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 1062930883167911956) (lf 130305886871693) (lf 130305886871693)) (lf 132507124990184) (lf 1008906383028650038))) (node (node (node (lf 1006739467) (lf 8264961083723387158552) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 1062939682415673380) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 1107976775717486630) (lf 778333) (lf 778333)) (lf 3219847)) (node (node (lf 954846693886673028) (lf 131955086458956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564861) (lf 1130538759688732742) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 9076897090125446414440) (lf 1892515) (lf 1892515)) (lf 3391829)) (node (node (lf 86441664369572614550798350) (lf 954858784151945262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 972885277557686280) (lf 565315) (lf 565315)) (lf 139104127639725) (lf 12885450816)) (node (node (lf 11745452171) (lf 1044920335097200652) (lf 11745452171) (lf 11745452171)) (node (lf 7583948877) (lf 1153055654958497812) (lf 7583948877) (lf 7583948877)) (lf 139104664576181) (lf 11678122030)))) (node (node (node (node (lf 1138821) (lf 954862086713409588) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 137998641790996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974708232082422267924) (lf 101158828245024) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986815065)) (node (node (lf 918828891648401546) (lf 138549069316126) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633258007) (lf 108862053597232) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 7305793459875714990136) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 12282175639) (lf 8264925058224903012382) (lf 12282175639) (lf 12282175639)) (node (lf 4094074925) (lf 140753461534830) (lf 4094074925) (lf 4094074925)) (lf 15906676901) (lf 3482023)) (node (node (lf 1351717) (lf 9298113881832055013440) (lf 1351717) (lf 1351717)) (node (lf 7047012421) (lf 1099008059235991560) (lf 7047012421) (lf 7047012421)) (lf 62129856700463) (lf 810737553727979550))) (node (node (node (lf 1409359877) (lf 10201186328) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 891797948437413910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 1107993268392067104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711436585663037532)) (node (node (lf 6420178585566483398790) (lf 116559910174766) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 1130511270958104632) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 8560262135479863541828) (lf 778319) (lf 778319)) (lf 3457327)) (node (node (lf 48930482233367) (lf 1008893184392675358) (lf 48930482233367) (lf 48930482233367)) (node (lf 516151) (lf 828744798566531080) (lf 516151) (lf 516151)) (lf 16577847527) (lf 3441023)) (node (node (lf 1368103) (lf 10402267144) (lf 1368103) (lf 1368103)) (node (lf 860169) (lf 1153051256375050252) (lf 860169) (lf 860169)) (lf 7584211053) (lf 810743601377476654))) (node (node (node (lf 4764803079) (lf 8264916047727113371672) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 138004682096672) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 140753863868448) (lf 1777753) (lf 1777753)) (lf 141304224686305)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1107993270875504708) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 1153056757825585222) (lf 843877) (lf 843877)) (lf 3506491)) (node (node (lf 972878684850667668) (lf 8265060173910305767468) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806208975238779568160) (lf 891802890870751240) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9224444023324234301610) (lf 89620398850072)) (node (node (lf 15637880997) (lf 138005084798984) (lf 15637880997) (lf 15637880997)) (node (lf 990904631520952460) (lf 1153011674492731412) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662547) (lf 1080976073842098252))) (node (node (node (lf 13624254603) (lf 9298023787849274884120) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 91269867372582) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765570287955020955674) (lf 9076897053841562697766) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3482023)) (node (node (lf 954862087250813060) (lf 16107044942) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 1062968269717995608) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 1153055660864077932) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 8855392014166615818286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 1098986069003108360) (lf 1630403) (lf 1630403)) (lf 139104396091565) (lf 13691805772)) (node (node (lf 26941055131685) (lf 747682759824424974) (lf 26941055131685) (lf 26941055131685)) (node (lf 794701) (lf 1062931982679539734) (lf 794701) (lf 794701)) (lf 139104664330421) (lf 13691387980)))) (node (node (node (node (lf 1138823) (lf 105562780581952) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1130531059751780372) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319301) (lf 17180262432) (lf 134704470319301) (lf 134704470319301)) (lf 7852597305)) (node (node (lf 25840603750411) (lf 105564659515436) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855638) (lf 127553751547952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 9002983986652628320312) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 100615985488007) (lf 7822230222052832739358) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 1062927584632881160) (lf 12953559213) (lf 12953559213)) (lf 9003074085041038983332) (lf 3539321)) (node (node (lf 10773348927599370608674) (lf 1135030259721961550) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581641) (lf 1153002877862707212) (lf 581641) (lf 581641)) (lf 7449927727) (lf 783720904101576748))) (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688749) (lf 1130534358420930582) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577667283) (lf 1107994367903711264) (lf 16577667283) (lf 16577667283)) (lf 14020088509751603462204)) (node (node (lf 9731948684) (lf 100067638165556) (lf 9731948684) (lf 9731948684)) (node (lf 35737953558553) (lf 1071957876786708536) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321375) (lf 9076861041537218084932) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 31338296188949) (lf 6715398563727063498796) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953575607) (lf 1044917583901540360) (lf 12953575607) (lf 12953575607)) (lf 16577781927) (lf 1335440)) (node (node (lf 12282355879) (lf 107762541953032) (lf 12282355879) (lf 12282355879)) (node (lf 13758980235) (lf 675621310113693716) (lf 13758980235) (lf 13758980235)) (lf 7584210993) (lf 1080959579020197934))) (node (node (node (lf 4765048839) (lf 7822203197156533583896) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 90170355744804) (lf 31339638579237) (lf 31339638579237)) (node (lf 794713) (lf 9076626836764408348708) (lf 794713) (lf 794713)) (lf 141304157569248)) (node (node (lf 46732801155093) (lf 12885540928) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 1044943975603830854) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 8781713147352444665944) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 253979) (lf 1135001672419491884) (lf 253979) (lf 253979)) (node (lf 141300197744825) (lf 1062940778772611080) (lf 141300197744825) (lf 141300197744825)) (lf 68727060930605) (lf 11544059948)) (node (node (lf 127555698213028) (lf 17181925384) (lf 127555698213028) (lf 127555698213028)) (node (lf 1062970472097415308) (lf 9002893894868871446548) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9224480056519836713138) (lf 1135039060579942512))) (node (node (node (lf 7453250302387237781643) (lf 1134990677303214104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 891803996086911014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 1071957873766367280) (lf 2056413) (lf 2056413)) (lf 3227913)) (node (node (lf 30238650327059) (lf 138552693194836) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 140754334449752) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 1153056760509939822) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 35736342749209) (lf 8265006135112823734324) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377247941) (lf 1044943972181000200) (lf 125908377247941) (lf 125908377247941)) (lf 139104127393965) (lf 1597518)) (node (node (lf 26941055082509) (lf 891797947900542990) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470512450370236071954) (lf 8707745990788493377558) (lf 12470512450370236071954) (lf 12470512450370236071954)) (lf 1135041812513849524) (lf 16107307120)))) (node (node (node (node (lf 1204363) (lf 1135023663994601556) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 137998775877654) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 1071957873766367264) (lf 119311307415701) (lf 119311307415701)) (lf 1693418338862825528)) (node (node (lf 9961593105863866925062) (lf 123156845821996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669463) (lf 130849266073627) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 9076861034940148318264) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 6715326495144419672198) (lf 8264961087021922041886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091053) (lf 882786895388639240) (lf 16980091053) (lf 16980091053)) (lf 7449927751) (lf 3391869)) (node (node (lf 12148121765) (lf 85222083428360) (lf 12148121765) (lf 12148121765)) (node (lf 729157) (lf 140746883858444) (lf 729157) (lf 729157)) (lf 132507192058031) (lf 918841537910636588))) (node (node (node (lf 13221601413) (lf 711652309242986520) (lf 13221601413) (lf 13221601413)) (node (lf 1369155863667154990) (lf 10402267168) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16577667223) (lf 1108013059601661984) (lf 16577667223) (lf 16577667223)) (lf 9445872513900345000124)) (node (node (lf 1187982) (lf 116560312827956) (lf 1187982) (lf 1187982)) (node (lf 4362543157) (lf 891820488761327684) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490649) (lf 8707836089169320017990) (lf 141302345490649) (lf 141302345490649)) (lf 3391797)) (node (node (lf 31338296188937) (lf 8264952087519248678956) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819292319) (lf 107756703186952) (lf 12819292319) (lf 12819292319)) (lf 16175145191) (lf 95667175841838)) (node (node (lf 15503646887) (lf 118757658394632) (lf 15503646887) (lf 15503646887)) (node (lf 5167947789) (lf 9002686729286012026900) (lf 5167947789) (lf 5167947789)) (lf 132507192107241) (lf 1008905283517022260))) (node (node (node (lf 11208417415) (lf 7084360455804573614104) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 891802896575283236) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 8707908128071660404772) (lf 14564368537) (lf 14564368537)) (lf 141303352131776)) (node (node (lf 99516071190661) (lf 138551351017536) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 1071965573368102982) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1153055659521900632) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 1269899) (lf 8264961095818015064110) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 17180262408) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 110016824881924623630630956) (lf 12080930868)) (node (node (lf 3154485291) (lf 747682759690207244) (lf 3154485291) (lf 3154485291)) (node (lf 61028197556239) (lf 9003056024455457079316) (lf 61028197556239) (lf 61028197556239)) (lf 8389566517) (lf 954846693550620696))) (node (node (node (lf 95117487743115) (lf 98966650126366) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424645268) (lf 1130531060959739942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1062958370958917680) (lf 2056415) (lf 2056415)) (lf 3244301)) (node (node (lf 87421443301523) (lf 6715389548831227346974) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 1099005862830047336) (lf 1400987) (lf 1400987)) (lf 7852564517) (lf 3342691)) (node (node (lf 303139) (lf 1008905279020580916) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 1107994367903711240) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9298240007368015970476) (lf 15033720928)) (node (node (lf 90671650296583557193433100) (lf 1071941932995690510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728659) (lf 9003056025554968707094) (lf 1728659) (lf 1728659)) (lf 974963) (lf 819749699845537836))))) (node (node (node (node (node (lf 286731) (lf 1080959577745129518) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 738675560972320788) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610133) (lf 1107975676205760544) (lf 64327403610133) (lf 64327403610133)) (lf 7986913385)) (node (node (lf 112711552835717) (lf 116558836432926) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 1130537658029604902) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 140753461166128) (lf 2056395) (lf 2056395)) (lf 3277079)) (node (node (lf 10671562903) (lf 6641611579735509680158) (lf 10671562903) (lf 10671562903)) (node (lf 4362575925) (lf 1108015258624950299) (lf 4362575925) (lf 4362575925)) (lf 15638241445) (lf 3342703)) (node (node (lf 1368227) (lf 1008906378532208694) (lf 1368227) (lf 1368227)) (node (lf 126457193447558) (lf 140751984590856) (lf 126457193447558) (lf 126457193447558)) (lf 7584211047) (lf 16912769148))) (node (node (node (lf 7158066364012550996100) (lf 100065759117336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 137998776008726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 1044942872669356064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056435)) (node (node (lf 87420906365063) (lf 105564793733166) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076626847213796245654) (lf 138005219033136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338127) (lf 8781541999571487998020) (lf 6510338127) (lf 6510338127)) (lf 3457325)) (node (node (lf 48929945346069) (lf 7822338308443889827870) (lf 48929945346069) (lf 48929945346069)) (node (lf 532543) (lf 82465519747080) (lf 532543) (lf 532543)) (lf 16577798375) (lf 3359103)) (node (node (lf 99517413499013) (lf 137999715434504) (lf 99517413499013) (lf 99517413499013)) (node (lf 7046995977) (lf 8707754992490189996044) (lf 7046995977) (lf 7046995977)) (lf 131957436235950) (lf 1080971124496269356))) (node (node (node (lf 1006706695) (lf 6715389545532692463640) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 138001997414432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917878626533526) (lf 1108016358136594464) (lf 999917878626533526) (lf 999917878626533526)) (lf 210014640521278)) (node (node (lf 12013707411) (lf 112162400469046) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1062957274601717828) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668572) (lf 9076861042636729712710) (lf 140752589668572) (lf 140752589668572)) (lf 3359035)) (node (node (lf 119309428007061) (lf 8855256905078282829868) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953509409) (lf 135247849324552) (lf 35737953509409) (lf 35737953509409)) (lf 15906726091) (lf 774708756306296856)) (node (node (lf 12416508069) (lf 138004547862536) (lf 12416508069) (lf 12416508069)) (node (lf 121509793800333) (lf 1098959680723746836) (lf 121509793800333) (lf 121509793800333)) (lf 140753663541484) (lf 1080963977066709046))) (node (node (node (lf 2885804043) (lf 864774696573861912) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573477) (lf 1071946881670430756) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 8707745999584586399782) (lf 761939) (lf 761939)) (lf 3293443)) (node (node (lf 954862087250813074) (lf 138552156323916) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548467) (lf 140750777180230) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 9076870070726705397868) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 86441664369572064459407374) (lf 1008901980485697582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 1044942872669356040) (lf 581699) (lf 581699)) (lf 132507057823949) (lf 13087801408)) (node (node (lf 15772016811) (lf 1062934733606715404) (lf 15772016811) (lf 15772016811)) (node (lf 794703) (lf 1153056754470141972) (lf 794703) (lf 794703)) (lf 134706483601589) (lf 12080775220)))) (node (node (node (node (lf 1204357) (lf 1135006071808557108) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674252) (lf 882790749048438804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400518164) (lf 129749620228128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986815033)) (node (node (lf 918828891447050372) (lf 95669054717996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65425170161703) (lf 138001997414448) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 9076680890955053170744) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 100615985488019) (lf 8855220868584682405918) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 140754334679156) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3252619)) (node (node (lf 29140078338053) (lf 954875276826361932) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294601) (lf 1108015258624950280) (lf 4765294601) (lf 4765294601)) (lf 7449960527) (lf 819744752982736926))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664227982) (lf 1044920335768289302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 140750642249760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436585663037500)) (node (node (lf 783713206245908618) (lf 123156980039726) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737953558581) (lf 1130512370469748792) (lf 35737953558581) (lf 35737953558581)) (node (lf 6375989279) (lf 8707836088069808390212) (lf 6375989279) (lf 6375989279)) (lf 3506479)) (node (node (lf 31337759301641) (lf 1134993975838097438) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 882787994900283400) (lf 4228243487) (lf 4228243487)) (lf 16040911047) (lf 3473791)) (node (node (lf 10846928735012479320070) (lf 16844718088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047159817) (lf 1107963581577822222) (lf 7047159817) (lf 7047159817)) (lf 62129856946225) (lf 819750800632234030))) (node (node (node (lf 1543626759) (lf 9297933715856727310360) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 138005219033120) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 140753998102560) (lf 6510288981) (lf 6510288981)) (lf 141304224686273)) (node (node (lf 14161436819) (lf 131953610063926) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 140750642962500) (lf 12953526453) (lf 12953526453)) (node (lf 942181) (lf 8707908156658962727000) (lf 942181) (lf 942181)) (lf 3522875)) (node (node (lf 972878684850667668) (lf 954857684640317484) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806208975238779502624) (lf 1062939679260966920) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1941613) (lf 1134996726496591896)) (node (node (lf 12349391012) (lf 135250333057032) (lf 12349391012) (lf 12349391012)) (node (lf 1062962225558880396) (lf 140747420860436) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662515) (lf 1135019269370642508))) (node (node (node (lf 11476787339) (lf 918817892102406168) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 137999849750566) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1153055656166457382) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 1237015) (lf 16912449614) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1130533263338471512) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 1153056760375722092) (lf 1990819) (lf 1990819)) (lf 3375457)) (node (node (lf 999903581552459926) (lf 7084369478396991160372) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 1107993268392067080) (lf 1663171) (lf 1663171)) (lf 132507057627309) (lf 639011)) (node (node (lf 26941055131661) (lf 85221681004558) (lf 26941055131661) (lf 26941055131661)) (node (lf 925773) (lf 1107967979624333334) (lf 925773) (lf 925773)) (lf 134705544077493) (lf 1179726)))) (node (node (node (node (lf 1204359) (lf 112159850348620) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 1062934734143586324) (lf 61026184060967) (lf 61026184060967)) (node (lf 117112149942421) (lf 882806686598234144) (lf 117112149942421) (lf 117112149942421)) (lf 7852466233)) (node (node (lf 25840603750407) (lf 112161729380396) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104703966975552176150) (lf 138004279394352) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369941) (lf 9076770962947600744504) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 10671546503) (lf 8264952079822667284510) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 675621309442588680) (lf 16980123837) (lf 16980123837)) (lf 1892455) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 9298239993616737894484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159879) (lf 828739301008474124) (lf 7047159879) (lf 7047159879)) (lf 7449731119) (lf 810742501865848876))) (node (node (node (lf 4630814725) (lf 6346391613663047041048) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 140754333909014) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564352151) (lf 140750776483872) (lf 14564352151) (lf 14564352151)) (lf 141304224719085)) (node (node (lf 9731948684) (lf 105565196386356) (lf 9731948684) (lf 9731948684)) (node (lf 4362543159) (lf 1107986671322202139) (lf 4362543159) (lf 4362543159)) (node (lf 1826975) (lf 1153051260133146692) (lf 1826975) (lf 1826975)) (lf 3309873)) (node (node (lf 48930482233365) (lf 8264925065921484406828) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953575599) (lf 1062931982679457800) (lf 12953575599) (lf 12953575599)) (lf 15503777959) (lf 1597584)) (node (node (lf 11745419399) (lf 138001863180296) (lf 11745419399) (lf 11745419399)) (node (lf 1053954476615417994) (lf 6789077440436839301140) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129722695729) (lf 1135002774548742190))) (node (node (node (lf 10134610055) (lf 8264925054926368129048) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412517) (lf 137999715532836) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 7305793448880598712356) (lf 6510288921) (lf 6510288921)) (lf 141304157569216)) (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 1130531063107223622) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925349) (lf 9076861052532334362712) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 221203) (lf 7527082325669036064814) (lf 221203) (lf 221203)) (node (lf 141300197728441) (lf 107756703318024) (lf 141300197728441) (lf 141300197728441)) (lf 62129722466349) (lf 13087637548)) (node (node (lf 15570763942) (lf 698136016963354636) (lf 15570763942) (lf 15570763942)) (node (lf 7449731143) (lf 1153029266679037972) (lf 7449731143) (lf 7449731143)) (lf 2007157) (lf 10201727000))) (node (node (node (lf 1155085) (lf 9298113859841822457880) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1130512369261789222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 1107986671322202160) (lf 1810587) (lf 1810587)) (lf 3260681)) (node (node (lf 84022336846697872777953286) (lf 131956428636256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 1062977065811017832) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 1153056760912593012) (lf 7047258149) (lf 7047258149)) (lf 3539297)) (node (node (lf 53328528793625) (lf 9298023803242437673012) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747289221) (lf 1062958370958917640) (lf 117111747289221) (lf 117111747289221)) (lf 9298240007368016167116) (lf 14228414548)) (node (node (lf 59926672416805) (lf 972862741193359374) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 9002893895968383074326) (lf 1745107) (lf 1745107)) (lf 1103514964915290292) (lf 16912613500)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 738675561106538518) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771093) (lf 1107986671322202144) (lf 134704738771093) (lf 134704738771093)) (lf 1693418338862694456)) (node (node (lf 9961593105864873598986) (lf 131952938975276) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135801968320663) (lf 130852286480432) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 9076897063737167347768) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 1253401) (lf 9297978755151535980574) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 891794094777597960) (lf 1564735) (lf 1564735)) (lf 7449927719) (lf 3416479)) (node (node (lf 11611185285) (lf 85222217662472) (lf 11611185285) (lf 11611185285)) (node (lf 860229) (lf 7305649320498383061004) (lf 860229) (lf 860229)) (lf 131957436268774) (lf 94568939372588))) (node (node (node (lf 11074183301) (lf 7822131139562495524888) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 16844718112) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 140753058463776) (lf 14161600663) (lf 14161600663)) (lf 9445872513899808129212)) (node (node (lf 1187980) (lf 123157382692916) (lf 1187980) (lf 1187980)) (node (lf 3825639449) (lf 1130512371275055172) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474265) (lf 9002983994349209714758) (lf 141302345474265) (lf 141302345474265)) (lf 3424565)) (node (node (lf 48930482233353) (lf 8855247897879028072492) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819226783) (lf 108856349032456) (lf 12819226783) (lf 12819226783)) (lf 16175145189) (lf 107214598701110)) (node (node (lf 100617059360903) (lf 138003205521416) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315496973) (lf 828743699054985236) (lf 7315496973) (lf 7315496973)) (lf 141303419363565) (lf 1080962877555081268))) (node (node (node (lf 13355901063) (lf 8264952076524132401176) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 1130512369127571492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272217) (lf 1153049058962374692) (lf 15101272217) (lf 15101272217)) (lf 1157563658807279808)) (node (node (lf 117108257235077) (lf 13690847308) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 1130534361642156102) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 9076861061328427384936) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 1302559) (lf 8855256906177794457646) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 882806686598234120) (lf 140750441922748) (lf 140750441922748)) (lf 110016382146554406048989228) (lf 13087703092)) (node (node (lf 11745468587) (lf 85221546786828) (lf 11745468587) (lf 11745468587)) (node (lf 61028197523471) (lf 9003074038853966594068) (lf 61028197523471) (lf 61028197523471)) (lf 7852433461) (lf 1134990678645768216))) (node (node (node (lf 112709673787531) (lf 100066161770526) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1062940781927301158) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1062968266563715120) (lf 1826971) (lf 1826971)) (lf 3162383)) (node (node (lf 100615582834835) (lf 7527046288075924013086) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056363) (lf 140754334580840) (lf 2056363) (lf 2056363)) (lf 6778560549) (lf 3195245)) (node (node (lf 319523) (lf 8265006136212335362102) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 140750776483848) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9298226494919463764140) (lf 15033172035)) (node (node (lf 90673421238059478307651620) (lf 1130534357884059662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 9076861016248450646038) (lf 1744981) (lf 1744981)) (lf 974903) (lf 918828891647868972))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135002773273673774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 1130494775867523092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 140748494503968) (lf 64327135043605) (lf 64327135043605)) (lf 7986913369)) (node (node (lf 774698310208405636) (lf 123155906297886) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424767508503) (lf 140754334040102) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 1108019656671526960) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 100615582834823) (lf 6715398556030482104350) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 1108016360619688046) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 3375473)) (node (node (lf 1400995) (lf 1008911876090347584) (lf 1400995) (lf 1400995)) (node (lf 581701) (lf 1062977062656868360) (lf 581701) (lf 581701)) (lf 7584211023) (lf 16912449603))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 882790749182656534) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 1062957271447273504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056427)) (node (node (lf 96216999387271) (lf 112161863598126) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651826838) (lf 17181138992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 9002902928456405270596) (lf 794719) (lf 794719)) (lf 3359023)) (node (node (lf 18143619768329) (lf 9298077834343338311710) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309039) (lf 738672804676943880) (lf 4228309039) (lf 4228309039)) (lf 15638257863) (lf 3383707)) (node (node (lf 125906229502117) (lf 91269867290632) (lf 125906229502117) (lf 125906229502117)) (node (lf 860249) (lf 8707836057283482812428) (lf 860249) (lf 860249)) (lf 131407344877742) (lf 1135001675037114412))) (node (node (node (lf 1543577607) (lf 7084324427007554584600) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 138004279394336) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621060246) (lf 140753461166112) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 210014103650366)) (node (node (lf 14161191059) (lf 12214452278) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1130533261996294212) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668568) (lf 1153051260267364422) (lf 140752589668568) (lf 140752589668568)) (lf 3391803)) (node (node (lf 101165338640532) (lf 8855301941074556616748) (lf 101165338640532) (lf 101165338640532)) (node (lf 96716463925156082222497824) (lf 17180131336) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15906726059) (lf 810737553325326360)) (node (node (lf 15637733541) (lf 130852286480392) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 1107966880112705556) (lf 130305886822541) (lf 130305886822541)) (lf 140753663525096) (lf 1135007172595253302))) (node (node (node (lf 9597722763) (lf 7822284261949826400280) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 1130534359360454692) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 8707908129171172032550) (lf 761883) (lf 761883)) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 14227767374) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 140754334302278) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 1153052362329145452) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 105014031999119) (lf 1080959575597367342) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 1062957271447273480) (lf 680003) (lf 680003)) (lf 132507057823917) (lf 13691543628)) (node (node (lf 8633859947400709554314) (lf 1071941932861472780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 925775) (lf 828744798566613014) (lf 925775) (lf 925775)) (lf 139104664461525) (lf 12214992950)))) (node (node (node (node (lf 1335429) (lf 100065222443062) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 891797948303196180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530437) (lf 130849266073632) (lf 119311307530437) (lf 119311307530437)) (lf 7986683961)) (node (node (lf 918828891648401540) (lf 98967589650476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633159703) (lf 118757658394672) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1153029269094957112) (lf 6510321741) (lf 6510321741)) (lf 3178789)) (node (node (lf 10671546515) (lf 9297942726354516951070) (lf 10671546515) (lf 10671546515)) (node (lf 8389107757) (lf 140754334695542) (lf 8389107757) (lf 8389107757)) (lf 16443547813) (lf 3424633)) (node (node (lf 55528894341157) (lf 1080976068271784012) (lf 55528894341157) (lf 55528894341157)) (node (lf 729159) (lf 140753326931976) (lf 729159) (lf 729159)) (lf 7449960495) (lf 1008895937332641822))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 1062934734277804054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834291348) (lf 972886377069330464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1711436585662906428)) (node (node (lf 783713206245908614) (lf 131953073193006) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772813337) (lf 1130531062167699512) (lf 31339772813337) (lf 31339772813337)) (node (lf 778271) (lf 9002983993249698086980) (lf 778271) (lf 778271)) (lf 3178801)) (node (node (lf 48929945346057) (lf 9298113863140357341214) (lf 48929945346057) (lf 48929945346057)) (node (lf 516143) (lf 891795194289242120) (lf 516143) (lf 516143)) (lf 16040911015) (lf 3506559)) (node (node (lf 10847144907794593103878) (lf 101165472088072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 1153022669206519822) (lf 5302231115) (lf 5302231115)) (lf 7584211049) (lf 819750794189783086))) (node (node (node (lf 2617368583) (lf 7527055291976643887128) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 17181138976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729173) (lf 891802890870849572) (lf 729173) (lf 729173)) (lf 141304224555201)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 140754334285892) (lf 106115288703129) (lf 106115288703129)) (node (lf 843843) (lf 9003056061838852423768) (lf 843843) (lf 843843)) (lf 3350935)) (node (node (lf 118759605084310) (lf 1008900880974069804) (lf 118759605084310) (lf 118759605084310)) (node (lf 11806208975238511067168) (lf 140748494503944) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 68726792478765) (lf 10940039198)) (node (node (lf 127555698213028) (lf 138005219033096) (lf 127555698213028) (lf 127555698213028)) (node (lf 1062970472097464460) (lf 7305793440084505690132) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880275) (lf 131954482479182))) (node (node (node (lf 13624270987) (lf 9298077831044803428376) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 882796796832153638) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 891813885987192880) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 17044108140563) (lf 123159530176596) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564843) (lf 1071975468972752984) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 9076897093423981297774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225)) (node (node (lf 999903581552459918) (lf 8264961099116549947444) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 140750642249736) (lf 1728707) (lf 1728707)) (lf 139104127590605) (lf 1335374)) (node (node (lf 59926672416811) (lf 828747553117241358) (lf 59926672416811) (lf 59926672416811)) (node (lf 7584096333) (lf 828744798566744086) (lf 7584096333) (lf 7584096333)) (lf 1135041812513980628) (lf 14228258900)))) (node (node (node (node (lf 1335431) (lf 116557896908878) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 140754333892628) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 1044936275599491104) (lf 121510599237781) (lf 121510599237781)) (lf 7047159865)) (node (node (lf 43433863667727) (lf 11543363628) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 129752774836272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 9003056044246666379320) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 12282224791) (lf 9297969747952281223198) (lf 12282224791) (lf 12282224791)) (node (lf 12685058221) (lf 81366008102920) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 3219847)) (node (node (lf 10773348927598900822020) (lf 85221546491912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973270537) (lf 1071933684510359564) (lf 5973270537) (lf 5973270537)) (lf 110620845065368920025317422) (lf 819749701120606252))) (node (node (node (lf 10000375941) (lf 6420178589958019465240) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 90170355646496) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577667271) (lf 1108004263508508704) (lf 16577667271) (lf 16577667271)) (lf 141304224653533)) (node (node (lf 9731948684) (lf 112162266251316) (lf 9731948684) (lf 9731948684)) (node (lf 3825655833) (lf 140749837656120) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 1153055658179723332) (lf 1843297) (lf 1843297)) (lf 3195187)) (node (node (lf 31337759285257) (lf 8855220876281263800364) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 1098960780235292680) (lf 12953575583) (lf 12953575583)) (lf 1908841) (lf 94568939913260)) (node (node (lf 15503581351) (lf 108862053597192) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 7969669061156398088212) (lf 1679437) (lf 1679437)) (lf 7584194609) (lf 819754099167117364))) (node (node (node (lf 11208351879) (lf 9297942723055982067736) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 828752501791981604) (lf 31339638464533) (lf 31339638464533)) (node (lf 729113) (lf 8707755005684329529380) (lf 729113) (lf 729113)) (lf 141304157438144)) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 1062958374113345606) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1153051261475323992) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 1302683) (lf 7527091332868290822190) (lf 1302683) (lf 1302683)) (node (lf 106115624304824) (lf 108856349163528) (lf 106115624304824) (lf 106115624304824)) (lf 68726792429613) (lf 11678277678)) (node (node (lf 15570763940) (lf 698139315498287116) (lf 15570763940) (lf 15570763940)) (node (lf 5302181903) (lf 8560181044298291658772) (lf 5302181903) (lf 5302181903)) (lf 8389566565) (lf 783709907710230552))) (node (node (node (lf 9887797121270128132100) (lf 94568603549726) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 1130522264866586662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 891820483057057840) (lf 1827027) (lf 1827027)) (lf 3293449)) (node (node (lf 10256524826167014998022) (lf 138553498501216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466523) (lf 1130533264412213352) (lf 1466523) (lf 1466523)) (lf 7315693637) (lf 3260771)) (node (node (lf 53330676293663) (lf 918833285265195060) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276964839618) (lf 1071965570347876360) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9298240007368016167084) (lf 14227767363)) (node (node (lf 59926672416781) (lf 1044920335231418382) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8560181045397803286550) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428) (lf 783713206245113886)))) (node (node (node (node (lf 1597579) (lf 94568200896536) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 1130493676490096662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206597) (lf 140749836845088) (lf 134705007206597) (lf 134705007206597)) (lf 1693418338057388088)) (node (node (lf 9961593105864873598982) (lf 138550008840236) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7010591510958326464662) (lf 134150821412912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 7969885260326791331908) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 18143619768341) (lf 8265006123018195828766) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592311) (lf 972858889278226440) (lf 4362592311) (lf 4362592311)) (lf 7986798631) (lf 3441021)) (node (node (lf 15369347237) (lf 137998775795720) (lf 15369347237) (lf 15369347237)) (node (lf 565257) (lf 7969732107153134878732) (lf 565257) (lf 565257)) (lf 1080995317913796782) (lf 107213927071788))) (node (node (node (lf 13221666949) (lf 8264852997332330070040) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 107762541953056) (lf 3691421747) (lf 3691421747)) (node (lf 16577618071) (lf 1071986461069115424) (lf 16577618071) (lf 16577618071)) (lf 9335178535360133824700)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 972885282054144068) (lf 4362543129) (lf 4362543129)) (node (lf 1153045214564942040) (lf 1153040265150922822) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359031)) (node (node (lf 48932092846089) (lf 7084369473998944649260) (lf 48932092846089) (lf 48932092846089)) (node (lf 864796144030826654) (lf 118753161641992) (lf 864796144030826654) (lf 864796144030826654)) (lf 131957033582820) (lf 13087408206)) (node (node (lf 127005875364007) (lf 127553751547912) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 882786895388737556) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363561) (lf 1135006073083625524))) (node (node (node (lf 13356032135) (lf 7084369463003828371480) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 1130522264732368932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622493337) (lf 9076861023945032040484) (lf 123709622493337) (lf 123709622493337)) (lf 3162371)) (node (node (lf 117110136316053) (lf 116561923440716) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 1098987171132375110) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 1153051262549065832) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 18144022421519) (lf 8265006131814288850990) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441922744) (lf 891813885987192840) (lf 140750441922744) (lf 140750441922744)) (lf 132507057873101) (lf 12215148598)) (node (node (lf 11611234443) (lf 882790748511567884) (lf 11611234443) (lf 11611234443)) (node (lf 647245) (lf 9076861015148939018260) (lf 647245) (lf 647245)) (lf 68727329169461) (lf 10604380190))) (node (node (node (lf 95117487743109) (lf 105563719991326) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772796967) (lf 1130533259983028262) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 140753058463792) (lf 1728715) (lf 1728715)) (lf 3244303)) (node (node (lf 10268893331) (lf 774706002561171486) (lf 10268893331) (lf 10268893331)) (node (lf 2056347) (lf 1071986464089030764) (lf 2056347) (lf 2056347)) (lf 15906709733) (lf 3244397)) (node (node (lf 352291) (lf 918834384776822838) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1044953867785797640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007367613317292) (lf 15033983072)) (node (node (lf 90673421238059478307651596) (lf 698140415546802196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327135158341) (lf 90163174998048) (lf 64327135158341) (lf 64327135158341)) (lf 16577880247) (lf 94567664304172))))))
set_option maxRecDepth 524288 in
private def p21216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a332c665000d370622c8dc09bab014c6ea427b86d609ea6ddc1831b75065627c819486c3188c1b04d8f895a363a331c3690cc5351e19a8d469b03060c6c0441f86d2107a067c159019d174e31285d283cf061c0f343b586da0ed267cc17719f106a60c181a886f30da41bc437f86d20dfa2a5c6270a9518ee311863a849f0624127416b82ae05aa0b8c15702e105a60ab81688c7f188c31f437b86d20dea1bbc36906ed359602f8d649af70da46bd4d35894634d26f7c2f505de0a82371c5fd0fcd083e1fa84428417082c173820e8d9f14c46b8469f8a5a35c21e3c509078d1086367869e882b1c74371429d884210520d8c17d0361070e02d8185053a070a6f6c03f004935ae0be8d6a9bd7145c6e8480d901a0182208c41109111c3624f84288dfb1c5c37e467d8e2a19f2380c70d0e0113de0fb84f7077e15726e2c04b024202fc6e24de98d2a08e26e2c28f1b8a3752357c17d0d5d1c162cb869f0d9e1c126ebc5030d8b106c6eb46858e4e1b1417046758d0a1c0c33a4ddf8a4e377a6e8c17d1ba1379e27f85430b7615e2217c5c90c0510ae215846f085d0df61b4837c8d5f06bc11d86958d5e1a52340c7150d010f1e1b483c69b4b05f46d2455d8a8215726f2c0bf01f1378e27084e3004937861b584ff078f00ec1e3837a878b0f141e084889bbf140c29f4db98b7636e26d2c51f1b4937762dd8d729baf0da46eb4ddb83ca0c026ecc17d0a3e0a3c0d84dd7807e0df26eac17d0a4206c26e9c5230b4d374610981ae9b9f08440584dcd80120064286841906f9372e20d80e29b9311e41e447098a561c24272859e9ad708540d74d1d80be35aa33bc3f5088d0a9e1b48d1c854b1bac33b40f7854a0bb4153404d809a057c07b4dc78d3219fe386867e801b0034004811a9b8b03e434d83858e061a1213dc059070909de13d82e504ed370e0a984a70662191468281609b83126425884c09897041425a84468bef312c603825b179117ce19184a90c7915fe2fb84d70be515ee2bf84d50af51c2e24e864b09891a9638586a49317176c2ee898a9b7f19542634dbd83b608826ddc5110351105620a84889b73150c2cf4db78b9217c26dac339053d1a8e26984d50b3d132626486a2832b05ec01881f903291b6e2e487088a6715cc32944c98e3a1ca2065c157019612220e1c5330385131e264846d098d1b3639882e10db61b326d9c2931b631cac361c7110d850a6e14d84449b5f0cd42cf4dad896613026d5c18703be00926d4cd0305a603826d3c5230b39369614281b09b470cd41ab4cd9802e13ba64accd90c26184464a4cd9993a185c66c4da1848e0c02648c6090c0e32426cfc1850a5e13ba40dc17d024e0a3c03081b1101b1694337480b903620342ec880a9037176c2ee881a8d231a4438b86708d671c3435946af8e2a1aba6cec3ab072226e2372c1dd04491026204871f0e221b922e7c4ef0c4a173c244471b86420d22333c71b0cce1bbc25c470f8e3e1874334c6690e1d366e43c817510410f2e23a8487079536660bd8194976b04c4093813b1769168611285a093ff27fc4ce811f133527fe098812713fd365e186862c9b2b148c29f4d938c4a172c244408f8bd618ea045c08b0016023a690c33b1a4118f631e84b89b23054c19480f102c1363e0a9832d012e058a6c1c3211b0536362f385e109dd1bc618785590c6118f61a685078de21bcc36b416d82ae05b21b0c4a30c7903ae311863b0c7a172428384ee81cb039400680ea86bf0d84171835e8cc700fc1bc4661800e198c3304d8b8c8e362639286ec883f140c1bb44138826107c2444d87849a0c026c2c2470541360e184834c9b030c6418d81a89aff0da40c18041004935f61fa848893fb077410349fb93fa27ec2444d7b8a2201041bd4d798e2e1a426bbc5271ae101ce0ad80729ae30dac1c24d6b86d635c2343cd6b0d0d35d62c0822a9ae7150c2ce4d718a6a0e126b7c185038535b6064811a9ad71c9c3764d6981ae03740124d6783ba08aa6b2c1850a6a070a33dc70d0cf5358e18a835c8dff1c3437f4d618b9217ba6afc6230c79357638e86a29ab7342c3774d59862634ea6abc621050a18626aac5db061a18ba6a9c1dd044d3546292853e9a9f134c3014d4d89be13942ce4d4b89a613542ce4d1189563442384c52b0c0519ae33587089a931c9438c4d4786260d5a6a2c3131a870b4c1ab4d01859e34026a0c2bb069108be15482f5045d34fe0c38189060134f669c834a9a7707741064d3986a2191a67ec58719f934de1d984889a6b188c18d85730c7d349e18f8d269a6734a41a54d319a520d22697c19b062e081a065c0cb02d91aee38e86ba9a5b0db41b784889a570aec2ed83490c5a34a668586d29a4f08fc1494d258596053a691c0df02a134860ab810302d9347e280853e9a3b14341be45a58e2a1a522d1c351069d02be2d184dd0b4902b60568013015d1b6639883490cdb19b436c4d1b8b1217f43214d198c8e345e110872d0d571c2c3554d158b12344e25786469a23161c32346a78e4e1a9a687c0c3004905be0ab816e9a1b0fd42144d0b8e3a1c6a684c6d11a0f1c9c3434d058e5e1a36379868c8e4b1c9c3924d03859a3406188835699ff0c5c1044cfd864a12ac3238cfb869a0d4639287270da10d3e1a882d7069d33e60a984a90646058267bc3b10791) (ReplayFast.packedGroup 6 0x2446ba4e6b9cd6088235cc6c30d7139ae34686ac8a2f126428b4e698366089a733c64d06bd3996167835e9cc7076c11981fe9cc3156424b86328de3125c3784e5f85be07ac12f4e5d8962131272dc1bd1b69396619283489caf0c9432242038666080a71ac5db1c69395616383569ca7066c12482709ca31bb4727c7251c9b129c3484e4b8bfa18726b5c31b1ad5392624d84c09c8701fc7214e47893a1302722c5890c8d390e03d80249c8311e41e74d319a6218ba71fc5f901da03da2efc23f0bbe389a71ec7190e4a38ee2578690899b125430e84cd0c5d38e669486309c6f020c05e4e35847e389e1868e269c6711742634d6b893a35aa30dcb8d0c3538c61fb80ce9c5f029c1124d6b8c9635aa716c64b098d38ae38c8d549c5312b404b81649c4f098435e871f0c5d070e0e181d49c4b066c1394e2386261bda70dc5dd0c3938660cd82709c2b066c1044e13896211742614e0b81be09d2704c057004935ae2b58d5e9a1f0adc2fe86910bb211445d84ce98ada3396041820c99bb12546aa4cd589663482662c3150ded198619e866099670cc43228d0502c5326e2ca864699031ca4634cd0b1aa9317e17a8208988312542ec862e97fb17f46794bdf9a9218ba5d8c61d171b19a439546f7866a0d72375c33504551b9e255869186561a062fe86448a2f12c428b466181521bda2c2c4990985152e169835e8a2f116426144cd8cd21c7a1e9c3b50911094e19881650c8a026e07685f9054501360d98224808b01546874003896a05b2000c0030002094c017c0590d3d001601c80bc80072e3404d8cb3071a33141d18cd508722ff40028c6917620114017866f0cfa1a04620812702be013400180990426320207ac09901e61982017c09b19662e341c68cc50746335421c8bfd005e2ec4022854a813703d45c6809b19aa375c266409b81ea0f4c04d8cdc87a70eb45c642019aee017422340f5800a31a45c68bb1008a2f7c0158201193604dc03080bf17fa03d42908517198a388466e40f597622e34022800518d22f7c0158201193604dc1e940bf8cde1a042d2867102fa382414180bf099e06b437580f487a7018433785a51ba232020c8c257032108065ef820107a514be288858484032e341008e1907263312100cb8d0396317c0158bb1008a14bc67485011c160002002cce519ba0014100452f89f6096c0308691032d00165c68e1b19ca33746b58c5f17621b9c000852f0009384625a816e9ad733940e38cdc8b9b17341274005971a00b402280610ce235e40028d1f19d133b601d83788dcf1b9c672cce5198a0e645c64ce5800214bc02f8d70960b13d4706471d86663402373c00119ba16fc67644e589ca13542fa458580820df22a5ce1100c113361d58cdc800300041e9ccdd07562e321a1c41b0cc5000600082539c26331211dc03f0e39000670e80008403072464d409b971a0ea41cf83d319a9019628e8d6a800332046728b8d1762000464d809b0b4a01940e48c688137000464d8201171a01143378061171a384c6628e1917be08ec04d8cb28477384c6628b8d0746335421c8e1484032e3401681cb18bd00065c68001005e00ac6598bdf0137375c1d48cd48003384c0008cc480cb1474373400584b2152a000cc8119ca2c1410b8b8d1c4a011471186710cde19cc3598e270cfa000404d80050006019410085a50b0a374470b8c68840335e411c823b060e0d141a184af0c8a1ca43978d5d0d6e1a34100825302c2065c14084cd0489389e1ec8ce49c4b2e346408ce5042e011401480631c4619bc33e83d90135388e5c68061027e04b409b8cd517fa2f7c21c8dd7198a0e346594e2180ba35da2a5c4fb032d0ec61d8854a9c3f091c1514e1d8a4e09ea70dc13b188138665c6812102722ff421c8cd49c2f017c6bb4e159c222ff2709c393171938460938c409c1f0ccc6814e0d806207cc6cc4e0b99fa33b2704c051050606c2703c24706720a8a702c46d088d380e04183cc9c03037c6864dff81fe033a6fec3351a0537ee23b84c099fb148c67e441782be1f7a208c4b502d50f4e6eb8cb2879b0f3423883d28247105c20840f5817e048c07a420385920d5a034c2030a8e01a26fcc33306b1027e1238270813b07942774001813e000404e442388460dfa6fbc4dd0ae901a603481e69beb0cd41ad4df389360f2206cc0d9019d37c617182a89bd7140c1bd4dc788f21312693c33702d133f62df853e9027202415d8812992311e4260481b846e33f2393c4b302d51c7621182a680e70ecc039471794b62974244422f867208ba38ac04f1bd51c4627f853e8e0714241bd46fb9a96365237cc65106bd1bde259816e8de7026c6e381ae8dd7024c33046e9808e206a2f9c1770be513de2d684f68dcf01246e846e18c0a3242047c623011d058e0a98162832705ec0c9419982f606620c8c17b0321065e0bd819687070ab4693416582a605920b0c15302c106b60be81ac835f05f40d7436586ca0e0a363c6f30d8d0fce37583f28ccb1bac33246dd8dd61b7235ec7110d791ade38e86b688d71c9c23546bf8e4e1afa32fc7030cbd091638b82448cf31c5c33c40078e2a001a268c6fb09a11b2e37c84d08d931bdc268446b8dce11aa363c6e908d50fce37083f285c31b2c17046b98d920b8235bc6c705c1091635b82448cbf1ae412240078cbe)) (q (ReplayFast.packedGroup 6 0x1ac239bc4fb15bd19e64df839315a5009e03b814300960bec0ac82e902b61cdc6bb89e3137e27542848d7f040e29840f98027076e056c0ac836b030a009401f8a111afe298417482f707520fac1bb8ae90832116457d827904b624ea013c9e302b605646bf8a6103e60dac0c28025007e284401383a915d210e451686790995275603b8d77128226fa33cc67100f319e403c4941873e2b0249ec3a9073e2afa12bc99b05d20bdc0e489af04e2095c49e89398b82274239bcd770e6d20361cf8a6e8ffb012440680648f330e7c564473780ee05640ad89bf073e2b046bf81d08d6b056401e826b028a038233dc345156d1786016802913b102ae01e8ea480ef012c055854302860bec0ac82e905ee120c0ad86b306d214246bf82070756265c4d181f300622c141c883a70d2626dc4dd867b0a5a00bc4cc80b7086e01dc39b83b709de0ddc2be85e10ba502ae0ac815b015635fc359c3ab073a26ca055c14302b6055c1d58997138e268c2d881f3160a1a4c35986950472266410880bd01551a7e01e80e88ce7150c6cf414382862a4c1d589aa8a2b06941034191830606140e8414382860ef402584ff03210ef60ac815b1bc50a6611380b08287050c544839f1355050e02584ff008200fc14c81430323064429f4143941226ac17d82f102b6055c28a85230a52149c2928a9d14d6089c5458aa30092371451181cd0286003413e8dd50d3a1b741b283dd1d650a664d583a9151d06462e08aa680971e640258299151206444d583bd09ef0eac54943bd808200fc4ee8a9714a607e450482e905f60834243847505ee0f3c20f83bd08322a7c13c825b127106464d58a8f072e0eb40c84299809626ac1d2838d03232a4c6bb8a8a80970a644e182990f32012c5628eb5158a35dc1c68ad68097009c020803f1d5e298c4e18a1503220ea45758027099628bc21c8ad7009601840988a488997011c090806083232794338866f0ce635e42d286b31b322c140c884cb09e213ec57a8ab1160613dc575839715ae377c0e485a914fa08e40248dd104223adc4fc44f7890e11d420c83cf06ed01de031807685330ba417d820d0532265c0fb848708ea0f3c1de84f68b2f0e1c4db42998532165c1c9869f13c1165e1de848708ea0f3c0fb82e905f6083427bc0bd0ff90efe1c983a915a10a662cb82110f320a644e383bf132d0f466bc86b0877f16b40fb82390d621bf46bc84f7032a26cc02089a285330bec1788597044e08ac1088799004e0a6475789d509f2366434986b30b6e08e214cc2fb05e2165c113822b0f320ba4106848702b211d40ad8d7f07a200f40ad81591afe0844013815713b60efc2d6894103ee08e435886b50dfa0a9427b8061141a04740908137144e2aa414c800c9283277c1c68a1c877f279c56481f7077e06840d981c5127225041588ab293b7056c0ac8d7f0096287450289db15b528764ed89e0940b16b40fb82390d621bf427b8abb13b714d413d49d5804e121c23e847509063abc4ec8a650b5a275411c86b10d6a1bf415284f714b200fc5028a1d00c2012c4ed4a1d82b2055c08e81370242295c50e82990235296e2548e9493b709ec38b49d58a6a14a452d839914c1165e2cb8eaf02b6055c05882e905f6083405987e08e03011c0908de48d2b085c11c459785d20bec106848702b211d40ad8d7f07a2165c564870113cd165e23a848702b605646bf83d105d20bec10685ad02b605646bf859703ee1c044d989d514de085428e804904721a540d749d582b605646bf81c707562b02380c1f7077e22522cbc5ad0a82265c2cb89db038e3ab44f1459782b6055c10a851d009206bc34c87010b2e02c41ec89d49d5f3af475789e49d7b07cc0fb8a629d773aec10b821315013aee243847d08ea120c4f5821513f53ade0ad815701613ace05889ec8f330ba417d820d090e11d47598a9713ba3adc1e78a5303f20ef43cc4eb793ba2a5c243815908ea056c0c18d7f004a0f4454483bf0ed53ace759815902b63adc0fa81f713b2060c6bf802513be0dac1c389e09d6f0ba417d820d1d6d3ae6191834a8f3305640ad87990f36009275bc15902b61d4c3aa80249d6705640ad89e51d6600940c18a6303e60ba417d820d0ea53ad61d28af49d670da4758cac506d62b5c1c689c29d5f07d44ec4ead82b605646bf89df074a265a047c4a10632023a2b2c1b3059607522afc55f0aca13ba755c4911a6618c2754c1790fa93a9e087811500493a961378e909d470da41b683c89d43178c2f484ee9d3f129c7268d8909713a7619d84b5022e05b274dc4df09a617d274cc33b020605a20b5c4b5020a05aa74bc4b5020a05b2089c33b022605a274ac1630d0f1a1c25c4e93870e0e7c5af4e2f836608a20ffc307046207fa0dac2e705c606d47174e918a1e06a2747c1b5039908b616581b9039908a611682ef045107fe0ed81fe9d1b01d405a4e8b8ad20f22744c1b301ed3a1e19c8e85836637be6f782269c3719145c682bb1c353a0e258845d098139862ed85591cc234ac38c871f0d0a1af472f4e73893a39ca740c5951a2e192273fc4911aa939f618a8d5e9cf70c54327835c9cf30b4c6d14d138662344a73bc65306bd34561968d149ceb0cd46804e738c9e357a738c5fd047e1b34322425d83d609721adc31106b539be0698be29cdb18745c686449aeb) (q (ReplayFast.packedGroup 6 0xe6c4d940ad85a6073202fc0830ae9010e0218007015a26fc70e80070096010c05689bf087226744d582fb05e20bdc4cc89d9138e08ac1ec82171aee10dc02f89cd055224e44d340ad800e016c02583c70d65010e003804b0086016a03cc03509fa3662021c3c70531001e02582fb02b20ba417882f702b6001c33786b500f20efc02181850a52377407a817d0b82050c1b483c71bae009402b822b016e02b40e381c9042e09c41ac89ef0d1e204a0bec04b000e010c29487108087012c00389d900f20efc0d786b501ea0854025807901ea0bec17882270d6a001c0a183c71bae009c02180ad016e015412b869d054a05f4014802b13ad095e03281af872629ca0bec393141e132c51540ad82ae02b41eb880281eb0e4c56d40798d6a19bc003804b05f60bc41b5817d0f32009c021805d00b208943798ebb016e200c40680f500f20ea45774079816e0bc417d8225004e010c17b80790d3a0a940d7829f10020f644f4828313dd06be013804303961784030845707b227d207acebb1006203439c873b02ae1fdc17882f7086e0aa440081af0d2e1a6434e867f054a03d412b81cb0bc201841ec80f113d103d6243847d08ea120c4f389fb146200a407a42579006012c28e85870d5e20142e08256901b27ac1ec8a808f33012c1e3836b0cde05f435a82fb02b20bc40ad893d00b200bc4068799004a089c10a8756927b012c1b5866f02fa001c17d82f1044a1bcc0038e2106d619bc0be86b51d760bc417d822500960f1c17b880d127a1e6421b82a9073e27c45138acb07b224e614789588de7149c6dc46e98032336207ac06301e91ad635a839315151ad6374805913da0dac337817d14d60124003804b13b22a7435a89dd00c60262374c0070096009c35acde1073e2a2233ec177103919be3378009004e00ec0a1c39f028506be03281af0a3e2c1a33cc7e501a61f52337c0091aee001e0258007078e1acc003804b078e250227bc18300720092003c00707260eac5694007804e017c00381d080f3147403281af043627b2003c02700be075402c805d008613dc00383ab13ed001e1d589e3145a29e403c802900c60ea40038ae90cde1ad42658a108b4b1304329415f87b2057c3fc4417807e105a267c17511d10f3e085814a80ef01dc56940f382b2056c33c408b8a3e1ba2044c2fb05d2056c044808b0072082205fc037010d012e07980bf0096279417d82e9041202ec0d6417d82b2056c0c2805f004903ce54b80bf14c6012c4f282fb02b20ba40ad820902fa270c524802d079e01642678025030a29f4079802f145e1cdc57f44cf809627944e1803b073e2b121e7c9c307262b5a0d6c48708ea056c045808700760f220bec47502b60044751808c817f05f453e81ad0086270c1c983ab073e0ea40798ad715ea2b145758a2f00b2375c4fc8a150056072c26580bf156106b602589e50072060c0ac815b1afe3ac4012417d938605640ad8393073e2b5c562805f1afd012e4e18075090e11d41e783ab073e2bd4562850306f6002402540f387260ea456b843915d5026610d851d07b21bca003c17d0cfa16940d781ad0132133c0798006926712bc0b147ff801202c23cfc05701611e76684834a8e6f049c3fe43d78d1e0f641eb8ada8e2f1d843a081790ef51b5636983468d2b1a9436a468f890e11f423a848313f60f544f9441782b2372a1e8c4af1c7634146c8419587a208e202dc027008626ac4cb805b1332015c20b8695138607dc38b8737004e016c4cc8057134e01544ce8417032a072c4d78283132e26ac34a89c303ee0ba417d820d05ee0bc414f87fb014e24cc4a2823506ae24fa0cac0271356016c4cc8057082e1a5402189c3132e07dc38b8059136e269c29089a3032a1a3c2d281af042202bc39bc5bf13a11c5e4d389ab138e16b62d6867a8d2b26ac38b86950b66271a38bc417004e016c4cc8057134e01544ce899713560bc417b871703e6268c0e589af053e0a0c34a89a713560bec17889c7044e085449c895c8e2f009c02d899900ae269c4d580430cf6271c34ac9d9082d19ee10a8de900c9105e013805b133226fc02c8391136d016e013867b00b6267404881570166105c4d0467b812226ac17d82f1134e089410980b30fc519e626c84db0049165e1c8839d1575095e33d8a4e80f327dc1098a7880ef0e1c560402784ae009c03b839313c101de12b8079004e0eec03b814387262aea03bc257028601e403b80270cf2012c17d815905d2056c6bf8207076e379c0ad81591afe13fc243847d08ea120c1c9871715b607cc34a86b1077e35e41bb8e0d08321cda12bc079076e050c03b80270cf2012c17d815905d2056c4cb89b7077626cc6bf82071346379c0f989c70b660f5449c895080f3009c0ac815b00f2095c4d18d7f0533165c4d9425785d20bec0c5820700f2265c0a181f3009601dc013867909fe095c4cd89d505310f2e16881cc853326dc0ac815b138e0f544a4879d0f3e37b41e5425785d20bec0c58207132e050c0f98027136e01dc33c804b05e2056c0ab80d113b6271c2d983d50ffe095c14c80b693b7012c03b80270cf2276627f89d480f3012c0a18077004e19e427f848702b211f423a848302b60e4c1cf89e1157635fc38b81f300f21a5456d89d58b76365234ac15b02ae16cc34a82391b9e27ca03cc02900f2) (ReplayFast.packedGroup 6 0x266a134c269102535f675487e89aeb1fa40bb87de9ac71244247892693db060c0c489ec9a871154226883c940b0c2450289dc8797066c1e549ed89da136c4f64d3385ba0c246994c519a161bc25d1cba303f2314269ec31f052134ae3ce81629a3711344924cd989520c8c74a49ab8e4a341c0ee8339135532ce00a800901d1132673184c909f5293e0b98a4e8d5312846c6863a8d130a4c6d889f4843f16242578153047e0cac1198c0f03b61ca434486a90c920584147821e8d1f0fd43474abb847e303a4b9c50f0be1093e16382cd049d217655d885d12e5068616881a10399326e0a9888688d311a47154a9381fa2a4a64ac309055a3374649cd290e35317e4fa8b8d0c3d0d6e166835a933312d44cc4a8986722a2242ec34110b9277e184863088d30c3410cc725043211a434845cf8a62173a2d3c4d30b4d1a2e34589de988f0b4c733468b8d162ade3618ab6981f076c18586b6956f17f44f1c23f055e278a4d7c091156d095619c81b3066212bc2e689af054107f66ae86b704aa07f214bc31b052d217655d82bf10b92bae2c08aea960f0c6c1804b03833e082a4f5c53d13d52bfe10385430a1615d257dc46318d12bd61578292885b127c24483c1085917462e883fb049d25be57a896f12e52bd615d82b112f9293e1988a4e93cb06cc19c89e495df08fc12f4aeb83660ce46a94ae9864a34f256fc4e309d2167256dcd070e4a26aa320c5810c812b5e1828abe95a70ccc72a4219847e0862568c0d317912b2e0c18185039d169e26a85a6810b0674042820a9593161c4b24ac5866e350a560c33706260d7210cc5fd04312afe1928a9695770aec15e8868956f03b42fc8581045d2ace29384ee95630b94151496f856a25ba4a0c33b128117262e48e9b0c052aa619b83d6837706ec0e94aa7836608ba551c33903660b1c551868d0e5e178468985f90b0237ba551c2c7066212bc4998161012203b454eca9d00992a7e11382cb153b0bd42e64a9785760d2a549c24b0b992a3e163835e9517092c1804a899a0e1c9404d82f51355144e1b9851295031aec12f4a7d863e0d2a4d5c331135529e611f87290e561aec361866904c20a4c092861c94e7320471d4a6f8a0217c2535ca090cb5299619a83d694c70c946884a61860e07f24c4c989130e25f422886e70bfa2ec252cc00901c526fe0d089be94af12bc198816094a70c642f584a10c7d0a1e198828692670cc4499499d933a235a527c34b1a12277a524c1f10c5928c62c08091045128be0c38185044d28b60db82289457189c6ed428b865612bc2f0828b02c1289e24f8d7c9447232c1e88886943b17246a785ee942b0c1c1a64a1181da06ac14f409b895e0cc404d4a0f8bfa133204dcd070e4a026a2c5c1db0b1528362558e809413128c2b4863e85130cbc35382888d7f015408d4219864e1c9435f82190d0907ee0ed81fa940b34a41a649fb865e08862c48220928312d408b81708b17162c4a049f9866e34024fbc65b1abd041e0838e5a84cb0bd4132820893eb0c9c68d49f389c2139c2ce49af8bf203b44d749e5866227924f8c247053d27be0b6805502dd27b62f7827293d714ec27749e98a4a180a4f2c1dd044a354c048858113ca24ca4f3c3371a0527966828d12834f159c0d349e381e20a4a4f0c0ed0551277e2578d9093bb0c2431749db860e226a4ecc0af181d275e2c480af188d086610c864293ab037c13b49cd8336082a1e7c2c5079d271e2b6820a9387196c60f49bf81b609c21b0c56906c126ee2558c9a936f195c60949af8bc234140b0409b8bc2026c0b04945831225124d5cd131aea24ca4d3c46d1c810a26144821e901b0a1c40642df88b623ba10cc2df04320a42266c5d908a213324d1c2b51195267615f82b510c5266e684816293333a9c0b64997856a246a04ec2f505ce0bec04e4959892e23824a2c249004925066c7832d1cd5027669f809d060124fe191831f123524f668582dc92730c5c49c41e78f3a3642036c06d03cd24e6104881384c60c02406c66d06951e6619181628e7711fc1e441e383c601320d3c317034e1ce60ee8208813316642cd84ee809f013c04c472386123aaa388c30b1cbd13ee1978e4480b713ec02d45978a0633f203bc59700ed132e01584ca8de712bc65946b5862e38921f9c36707e5197e0c0865e848b060412245e1895e1782359c3091a550a0e64a86050c1a182c64942678a160a0a062c267018906be28681ae8d5f0c547394041808236ea347c3311a0e1c943474699866e3a5a347c4af0bc205842fc80ed088d19fe6bd83c7040d19be25787190e46341c392866d02c6344c10b8d828bc30cc432245cd836636d2143c4af1a0e1c940b082870c89147625384b889ef1bb425c4483857e0d3a144c7250c8e190c23482890d0911f617782e30411108e11a871a87af19346b143bf89723624322404d867201321acc2f505ca385217bc2270456019c70442e1862e317c13942dd86123102152c2ef05c615b410642978ae60d8214ac19b03ad09fe18f823103b60d1c170827f04390a0e01c82050351095e14b82dd0529031606285cc835f00fc211417d82b2056c27b40f582ea1fc202dc25b032d010e0048d70800f012c003804300b626ec0d7817d136e378407a417d800e05f20d7c007008626ec1d389be82fb010c1c789ba81eb)))) (q (q (ReplayFast.packedGroup 6 0x1dac3bf83e10ee5008e4e88ac3159a101c011801101c61de43a18755157a1dfc0bc8765066e387431c835c8eab0da45ea84e709b2127424d857d17c20ee42ec87cc880f2b3427384d906d21de43a18755080e04cc0698c8f0eba0b343b281790efe127424d87890afa1dac2ac8cb4959b1d0c5668abd0efe2b040bc8764959b127470e463989461364008801f1b020c6c31c83190eaa02343ae80d317962f840fc8b9295870da461680230022038c3bc8407179127461b48ac31a5a2b341b58ae5071a2742561c36b15ce0da475f436d86da0da474547a58eca05cc3a1436f893a188c1b6836f02ae2b0a3cdc79b0f9615643d2479b8aa2154c3cd4af986521a2a571c3371c212b8663d8c4f03f22e8256ac2ef040d1b9619a86e48a370f542a0851a80f307d403c4ac389661222382c33d1d2d146e28d8704957b39143bf4ab383e62e9a522ccb9072e0eb41d18ca0872b0e241ca8b649427284c52243a187422dca54cca99184529161b58369148a2abe5b1838716e129161b5836914870e4c1cf8c9e82df0cf40b74a4189363a8a51fc36b147e29145208387148529161b583871489290653d8a3f06da0dbc5208aad897612f42444a4186d62ab251fc36b06d229046168c21147e0e3c3e48c22955b0e6c54cc387185d1c1602982150e0a019254ac36b06d22a54610839118492a561c3839d186129ee1b58369148f30b41c38c3494270ea41b5836913970e6c1c78b60936b091c18b8e1883030b146f1417f82fe060435b49b18e4a016a3e4c4bd097634b22bcc3250695156e2ec87c88a8f05d441844f98a86151c115440589a613742bc419389f21bf46bc855b032618a412885f0880717ac705440188062efc2008bc4880710142018c28931f13e46cc497387d6259e1f883e5131d1f3e1f58d888dbb1264260469d893a39da30bcab90c2e2bf22aec5ab0ab9173e3138da68b5b1f3c2d98a988a6b0e4c1c389b48a231a744dc448593722b745468ad9083301242d643818b6608541ea8966850b0a1468e8381050a071c4dc83ab15a90e2e313862506d614d21c0c285038e0e4c4e083811b390bfe13380bc850b0a144b984190c4e121417f847b08e6060c1c589b506d2144436e89cb0c0a273c2e78d9c871725cc20c89b1139618444de8605139e0e2c21b89b893631b7414249738756106236ec6250c4609b44b94419850a072c4e08419073e2b0a20cc2850396270420c852d87262b5220cceaf050a072c53d89c1152a1064296804115f209ac509802b0ffa04c452344199d5e14b457c81e9009232fc54a428583aa0a144d886dd0a7614940c18505155611ec2408ec10a5e0e4c571841908851b760c1850515560a1475783930d3b0e7c55e42859d8626c40c189c10a0a2aac4dc82851d5e2ab44da42859352148402989ad05fa0bcc17c853b0a4a148c15089cf044e27246d28285042a1a744ae86dd0b0e0d92556caab070e26e2555c6270c4a0dac55944198832182457049b193622aac7578ec3155e14ec75e8ab8936326c4762838d15593b16313862503060dac7618aaf0a0a2aca761c53703a93b0675e8ae71d7f2b3c1c689d29d7b0bac17986231d770d5c32a49e98c4a27a275bc41d0bdd3ad633e882f1d67221c0b988d68c1b2ae43068b0e9d630e441ce8abc8c5717542a6862a9d5f189c312818306d214442774ead95aa2b0c1c689c09cef0c5473b4d9983ea36625cfc1f5173d3aae2868d0c9cd70c942488e6a9d5315b42e2458b812e162a53ec2b514f93a96259833702d932fe2d9867a970b2e141d48393197d2e165c2838f16f9066601a819894b3005452c4e958106082a4ccc33713313a0607883290d0d39de327863a9a1b126422c8d0c9ce708dc50a4e71859e39da735c3090a3a0efc37786f51a1619b44ee86090695382e12382c51c151c3e38789dc9ccf0c4c1014e63846e0d221b0c3150c9a0d82730c2ad0691397e3f983e90fd9179e1f287ec876315841d8456f8ade179c31f4a97860a2a5a366c1db0d9a13ea549c33102c926ee19783be92b30b2c54946ad8922256202dc32f137500ce019805a841b0bec003854d05d2083213fc6ad04fd396e1878e6084a712bc12942f7945e0bda72ac32b1ce1386e1928e1a9c8b1d440ba87428cdf0c843374d8b894e362c25c4b7f96c60e745bf4e41861e18ba6dacdb50ec138ae00980090119389622688849b8b03546e24e1d8ef217643c440878026002404345358a6a13ba5afcb5d07162d7a6f6ccb916c637b45bf4e0d863218fa704c4a71cad09ce17682e304e537be283834e818f031c07143f7830637ba07ac4b701e903661fb80d89bff15ac5294de987d61faa65ccde919560e3465c4def830e0822279c4f30ab537b61c58b709bd30e641d28c9e9bcb15340034dc587f637126f1c10b13e137866bd83770cc6143413b4ddd8a7635ba6edc5010a0a09ca6eac50306f9359619983351ac93746247848d11bd03d63ef80f50fa9099618b82649b9f0c64750863e877f129c1df43c989460f226e5c99b1d7136360c18d8c8493020401240d9849203626e2c2491bfd36ee2f682729b73124424788e49b6b05dc3a74d95892212344794d8d830a07326c4c8d102ee220233ec67d1b1221fc33ec1790cf936260ba88269aff14241bb499b860e0c2444f468789521a1c0b048138646) (q (ReplayFast.packedGroup 6 0x1a0c07c44d1891a12e2107c4b1041d01ae24d84c4808b151403583b480230044022448580222662240c0111b9d11ee008894488770044354409d8022027217bc01105ed107600886728133004404c441980223a9a1d6c0111ad10e66008855e8717004475043818022390a1b7c0111b550be60088d9e81d7004407542f3802213ba012c01100490bae6b884dd07690a861508b3d07122cea150c3a3072e308214cc491094e0a620d8c9b10e31022e6a485e0806700cc0454193802236344f540338c460a7c01982eb05e6064c29e8eba8327004414286270c4a36342778529039905ee1598a4e811700cc14281d680c30dbc44d4047850a2952019c033008e367429689c0808f00cc68e828503a100ce0e4829f0c4e0bf417982a10066149c01785bf0b4100ce019828505fa0bac23d82f308e6188c1c582270412011c03089c907522bc2030c28500c2297c53b89bd07022bb2030c2850b660ea44d489a5138a08540fa89370f260e62023ca91075226b2019c28505fa0bcc21b8439044e00cc5368a55154a28f4512808b135900ce17c82f308720aa431283ad02f62a0c51c8a21135216cc023802d024e0e7c0308a710ce2140c6ef86c51af217045038a7f006615040fa8193150905ee0d8817b149a2c244e7802d0e6d06c621c8a331436267c016839f0ffa28a409885030d8a28020bdc17b03622724525808b805a022a0d8c51f00a20a3c0d88421042a1ebc3d68aab0bf613c429e84d10b0625721d6c2f905e60aa41428a6714a229a450f82150b660a3c3d6895d073314f4555438183ea1062150c29f05420e042d485bf0b820e4c4d489ad1392146c4e2438185420bf417985cf044e0e4c4d489ad070227221c5c5c10b490a8653a86270c4626e45468049054213fc2e08cfd0aee2b740f48cbe85432a341428a5d0c4e2b640fa84850b7e369a14fc29f15ce0e4c4e9429f80220a84587829f0c4e189417982f907162bcc1cc83ad15fa149c21c85031bae28d40e484ef142e2a1c154800f13a60a3c1be812108b61d221d6c3ab13a50e66567839f13a50e2e150847b0902112c22382a1161e182c7108afc85430a8457e843715e614c436786270c4a1ba44e9850307462b3a150c9d3086e0eb4579429f853e2ae415089e9161e18243078b0d09d62bca150cab9050a1894175862305f22bf430b86130c1a2bcc5868603143a134c20e429f85422b9c14f8afd0c2e183421b8af2853f0a7c0c282a115ce0e2c4e982f305f2140c56783a315e610dc21c82a28543004414f81850c4e18941508afd0a5213bc2818ebe85430e644e9429f93a60bcc17c82a1053e1104573839708762bca275c2850c4a0bac31182f90a021f4c537441d9b6e1074138424987ea1164212407d802201f412444e189c22f9c59c8121177913865da8b19023e2caa26cc0110a1619ca0bec01102fa009a1ddcd8911c10dbe43b8175103d0db616c834a802300441dd436b80b634146c74369858a381a008ca1308ba00420a1c24701350046008873480470c1415c834a803f0c242f94019873e0e1c59e401189c21364008853f152a007c3bf801906de004400f877f028612c4011414380321952011c9d109361dcc1f383df0f95007e00884b70e86006432d8a7a802300443bf801f0e8629ea00fc0110efe006432b836d07d61daa008ca130022007c0a187c8803f0dac1b485108023004400f80bd00460db46b5808c8047006426c836b09d628fc3a884b3098a12642f7802317220e4c664436f86de1d423a1c0190e861d922e2c3330b891e6e25384fa8e7f33bc6358215190d1cf6631821b19051b362268e9e8ccf0c4c56945c58582387a2d6c5d91c81156e19786cc89cf0c5473c4407815202ea00cc01907771ea43bf42998cce18c2044c455097100664f984e709b20dac50982990ca2193c25e84bb003215dc520879b009634b456c8b0107aa16b200cc0190626284c14c84bb097a1944044854d000e34b427084d906d60da429f8ae481132e9c520808900ee34b200cc31314260a6425d84bd0c9e194427384d9174e020c2ba80770f92055c178801906ad01de17e8b5e80330a641a986510c9e139c26c8a13097a12ec5d380830aea27cc1b5836900322b346a987c9039201da00cc019003e2e4a14cc019003e0a641dd8e2315822e4a1ddce5d093a126426c84eb0bde27cc1b5849b09ce00441b4801f0afa02342e2879b198e2eac6738cb519d60f541dd855b0fa10a6672e849b093a126426c84eb0bde11b414c8ba1080d0a6627084eb06260d7419986030e7e1cf42fe8298880f27cc27384d90afa17143cd840719d514d61c883ab16c10a664f9836b19e60f54665414386d60da40a182988a2314d42884ba188ba284a4f9c7a90efe2e8424d89f3148216f472e4ba78032009c69682eb05fa0a141034ba18ee60f7c3b54b93816202ea5b8c0a912811f4e75b82708d6b0c4435a47cd8352075a3d4c3e50ee505be054816e8f4b0c8c739479b8f361f4c3d485550f991d463d2875096bf0a141044ae59d623ab2566c28505fa0bac10445078a0e0d2a3a1c1790e852b0e63486ee957b17f4000436d89460db23c4c64d0ad639f23bccd491a251ce62b587388ebb34a475c4755859a0d7a35ac2c11bf10e965af8399074a322a31cc3091a610d661ac86b4880f27440118499093e) (ReplayFast.packedGroup 6 0x2ff43af45a3846a168c68a47178ad60fda347c31b0e71160e19a813c85530ce415444cd8eae16243c043559c9e1b4213bc2c30b0509c656f8226848b12cc0b64189848a3704192878503121d0415f83090eea0d5426681730bfa1d3c74e875e848b1e140c4874106821c5c08d877a841f1b4468387250d15062639b875f041e17f40c4420f8e6e138c27686028313091439b875f056a1e1418f83410312060c629868f0e6a116c1fa80df04ee09c42ea83170ea6083c62584911b6a1c8c0fa8638841f138c00b877b1ae2083a39ac78509b613b43ba85ef0e691a3e26d84ed0be21d6c3478c9c848b1e1418487370ebe0c7c15a824501da04143a7873d0ef637043ba873f9c7a0b7239ec3411b6a12a42af42458f0a1cdc3af873f0ef61244168875b0e7a112c2fe82448e7f1cfc22e82d10e7b1cdc3af82b50f0a1d6c347823f1c4e03440a4473785961e1474e874f02161cf43ad87370ef61a3c184818501ee17e42f087291a1618bc39fc48b1d051cf60c2818903060b144f882e304e2037c4f64737892205dc18482bb0eba355239ac5d919391ba62548d908dab12444ee434784620d1a354c4551d3d1a2e4998a311a251a063a987410eae08c424186498da21c9402d876e8c5b113426845f79a1639fa2e7c4a908aa15de24884b886ab1dd46998784851306140c3833d0d5108560ed8589051107f629f81d08237115473540e1864a34e455f40ad86aa038419983350aee1eb43cb811b015a18a40fe84db09da17c4304830f030a060c6448c6d0b9e08543bc862c8aef02b431481fd01c20cd419984e309b613b430185f10aee1eac15885fd193a0d4c67a457789b613b405686290aee17c40fe80e10afb13b419984e30c0606142fe8cf50e7e0d4c2df8aca8aef02b431481fd01c20cd419984e909c6136c276859f0c0617c427484db0c5215dc2be87930f66154c55e457d830a17f439f45438922390208dc0e1066e1d3a056c0e1066e1d3c07080ad066a1d5a056c0e10666150c2fb80ad02360dac3e0411b80420ccc00b8337023613b42718603063a15f43a385fd01e22fb22bec153047e303c34587448a8717dc0a980e106660c742a186810afa13b426d86488d03136c27687bf0c931a7432785170be9150e3ad80e106660c742a1854b01c218261a98d8c8afb1e9c55d87c68a87054c2a18abb0af917de25780e106660c7439485f70f6e17f432485950f7117de0708333063a17dc304875f0d821ca425785fd0c92278c2ca874a8c13038419986090e5212bc070831d0d01182626d84ed0f8e1a7432785f508be131a2fbc729095e054c2fb8e4d0ebd17de3d185f70f8515f63d181750e89150e3e181750e91088611f855a83fb175407082e3030a060c2be81fd0f2a17743d084a10c760d4c0e641fd8baa15f407082e303fa088431f41fd8afa13b4070833309c6180c2a685d505c607f431d822189421d6c2ee877483fb0cdc19983350baa1a742a1831d09d2138c32683531b5e129c11087c50f6e1e343d6823309f60c2c0a981db03fa1ca2110c4a7030617f4726872d0d5608841588ab50c1108860c287ab0f7a076c119873d044118262fe830b0562395463a81eb18a5150e3c787c30f62150c3dd45f783b60c2c72a457d81c2182419b8333066a17dc2be46cf881e0f12319c5db0f1517de2ed875a8afb1efc3c887c70f6a150e1858153095e076c72a40e1806603821aac2cd1b190386070800f003a005c0c38189062a0c04013808d06c211d4003854d0c7e138c68f819081c303841aa857d06be0c442a145cf991207d4630454389b6003c01084ed030602b46d485f10a8618242fb85cf179607d45e645cf8b9e07d46038131169d173e609813116b5150e0c18c890a8631822bec35d06ab03840c3818906aa0c041aa83570afa055c0078017004202b41638da9023627fc3a0457d830628dc51d854383ea1d4a070c0071a7e03841aac3551b19038605685cf06be0c4427484db001e008427680e10c6617c43ad87410d1e0b1c36785430afa2f740988b8a8d9f1d7c3a080170042046c3a780f1166e04c45dd46338c660642354c0a9044918ce1af83110606136c0c284ed0a6e17c4163877b0eb61a3c35487850ebe124431984550e3e31b43348d568d5313a426d818503062e446448ceb18c231b401687fd0aee16ec67845cf8622136c0c2800f004213b40c181cd06aa36a42f881830b9d02b60c2818301591a3e2ed8784827b061c0c4831307ee379418041359b6a1dea095c12b026a049c0988bb6826b04ac58f811f166104ae09a813d02562c52341c6d109621a3a339c23100b60d4438d42a185422a62312c32519ba34a401146178c260e4c1cf8bce8c272c741c38b1a8c1b03b452b460b8d6e1b52304c7950bb61e9a2fbc7470bb61d322e7c5f70eb516ce409834e83f307e460181f3181907e60fc81f717fd169611f8af4833b06740e645a18bd638022c1c1b31b090bde1ca8b6080ef0a1417e8077040e16f417b455f8f3a05822a1c4b300d50ec60f283b08a5b0cf405481688a171564285452b9a12363a28fc2bf1d71146e118871a8a2314046b0450b861238e41a644d983ba1362277c1dd1ace13661128d3b09b2081a275c3190c75137619283be848b176c15d870e81f3019c01b801081d714ac6af854301d503060608281048a))) (q (ReplayFast.packedGroup 6 0x19940354735861e129c31646cb833633fa035c06b0d951b2603586c88ccb01ac3324727812203b439347338caa1312159c2cd0529079e15981e689ef115427b472395121bb2308c5950c211b9604886e48e2f310438acd491c991b76192823519f613ea36bc2bf09991b56192830700b608c467d462d9882356c31645778da21bb438c834b0aee185436a46818baa1c32145c33102a6341c392828b0d0919c612382c304a91926177809a82870ccc16081428c0f181c3174641864634ca304c337096a18245714171896a060c0b8461183b6005a305cac309710d8e28386c306c5182607c816c8c0714dc30f45f18de208c4649406b80d61df41f287708b770c2453e4531814a02840124113814a044a213c0d3084d0d8e39585e080d70d8c25885bb0ed201ac32885310f0516ee1ef87708b3f344c1ec893286c70d8c3b144db858e03da261c49d0c9e130a1b1c4b109b6126c298859f08b21e0c3bb8363098a192c3c3459f9c92136e26d87688a630f9c3b844278bba102a1b1c44f06c50126258804886eb04f40128375084d14ae2f58d3489df0dec12444db9b82136a276c4450a6209ea271c49d09c5136e26d844f0eed138e32584c289b71ddc25884db0f061c2c1b1878689b70f8c3b844858da22b5a240c2bf08cb0c2475c443b857e34ca204cd070d1a1b443978eb90c1e395a1b3c09101750d8e1b183670bb2125420482dc881b0c446d0440b88161194206419f833e14f40eb44198baa39021fbc45510c90eb619281db060e182a1ccc3390366089c10782f5055609521c5c6d710f50e0615a82b70562216a1a9c49d0c7d0c761838e6285e712446408e4c851b0ce41638e8485130ccc2e68e8903660bd42fc8641044d07f619283091cd612441a5860f0c2a2f7c70441bd8ada3562007c00f0379073e00784ee81f3003c07c40eb801e03aa03ec00f00f9004600780108323003c2424189801e2aaa0c3c00f09010616007843a8133003c04c4183801e106209ec00f075904d60078398815b003c1c54077801e0e02023c00f05e500960078024804305d4740401d80a2376200bc32f1a31003e0c28183002e003c056831303d20fdc0c38a3d182604f41a981cf0b8207f2007c0170042007400787610e461dec0c8859f0e820afc1a586d10e4a011c2cf8741057e0d2c3688725094e191c3408581145d011e0c88e4d0d020ce43af400f8ec2062400781fc803b00740238760801f192c00740478c12062200ec761002e00846c682ab05a200743bd875b060a0d541a5401d85961d7a007c191001e060c00e8c13180e061c0f981f51736310c2b4808c802f011c00b8191015a1d8200bc0170e65017e22f86dc802f011c3b080ad0626017c03b8211026a005c00e8b92826b06140c18135015a0cdc09e831315822b3402f85c103a104d63b0804786821c8c1a08021026a06443a9859f0e660a243ab82311d3a1d7c15a82890eae19241a44021804202b42954021864a1d840c881e9063a138c26d8185001e0084276813d1a060c4c1ab82c71b5217c40c3860314162a840238a6d154a096c14687b68a570c943b0444789661c2a20dc23103b60c8402d85951a2d06562958d82827f076c4fd40658e4a341c25781611c7e1782024c3f508b2111a015c02b18560e7c5a2402b968a00ac0328c3b1bae012460281cb186e307411d8615189101260328c3b027e30cc70b8048827f00ac0328c3b1bae0e5c61b4065805608ec6248065180a14bc20d813e80cb0194024413f8c2230da024c049181104de4c781f5032900ae5a2802b075630ea032cd1d072230ca015c503178e04dc60281c7181230440e58b45183a00ac03287fd188a33f46264137809230245a28e17072630ca032c13f026e30dc6eb8bc6809330445a28049073e30aa024c0490e2e30cc2dd8c3b0ce2019438a8c45005e2eb2338c02d0d2e35e4582898f17320f1c00045bb8b760ea461b45bb8e2e30cc281802d0d8a10e45e38bed0996048433887fd1af231146ef898f0b76000238bc39316891b5e4458cdd110913be0ac8381041901360ee804c837b0ce40ee8225037a188c18d84ef070216860ac8a8a89df0c6c311833903ba08346c384ee8b17116c2d04395872e0e522b7c2330b15092624c824888070c6420144fd894615ba0ccc4fd033118ce2578a92813b0bbc04e4045878601122e9c2b114f109fe36b827e8b0705dc66c4285865e2832134c28504d1141e19489e285fb0b444df409d85fa02721ebc33307ad093612685d2899b141c25c4271863615cc67241878ea6061c0c8c63303f9061e0c88753030e09c4189872284e31c8c03bc00f00421d5c37b833500ee160a0c3c1910ea61cd40c2818705c609c43ab41918ea606442668761046a1e02266c753099a18ce18d87168afb020c4e344cd83121d4c3b0819186260fdc266857d0b8206422bec31307ee13342b5856d0a9a2b041ae87850e6e0ccc3af87550f0a136c27685f11c7618cc2be47378e52342c3b384970c620c343aa875a899b0c4c266873580be1cca391c1890ec113a63118b06841f083c75c405f89d2136c0c38183040e017c1fb459f860e1d4a09ac1350b3e182624e8e8283fb138c26d8185030607f22cfc7610e9e05cc3a044cd899a1824311813d827a02b2266c31506ba331419984ed09c6180c274859f099a) (q (ReplayFast.packedGroup 6 0x1fc03d80a70b420092391c723097114763768d071b2223320c2c1850a3a1f4a420c3ef126114760ba84a9030a045c21386ed1a0e364428e8839919a204e1f488c68a3b05d4551442782ea12a430441858a3a045c0c28175084d061608b851d030a109e532888a830b12a428e848f0112045c25483350dda1bbc683872515b610546c8868b05ce079440988cf08aa19346fa82cd116606dc21381851191204e55181168faf12e41f087d68e2b39344884609891e022228ec1170a3a182422a848f094e3a7c25c86ef1a161bc473f88911c1e223a28ec609066a077422a851d0dda0f8456d88828a3b123c28e4401902620a208bc715114e045c200871510722aa44b348398802045c38a88e511ba016c3948d0b066e39fc68188b68803100438a882888031c54200881382ea2202406c17510f11c5638a87c28fa70fbc44447d193c205923c4c3e10fd91c5608b871515521f0430484008e2b1e2420087c10fa20f8447688970e2a231a3e8c1751d3a1d9a3c4c7c1022e10042f38609066e12d44f7816d021e1f4a304c1750ecd17fe3e88718894b0cbc55d440187d61fac4b983eb114e10041f58117094a2aa474e886f130211546dc8e9e894b23741b5888088030fac08b84a50bfe045c1f5832f0922203419b84b51d3a05b45718859021e016c2ca85310e52362c685844b1c82175405e86090076100421588de8bff0fac45385ff022e0fac1978789155226444378db910251e2641c848b10820dac493878911f921064c88789129120e619788dd06d616543df88388bff0fac08b8841094b213c4b084a5092218a422a84b91d3e1bb437789571a0e1c9468585ff14ae178473f80ed0bf217144aa4841822e0fac4208337096a3a740b68ae3021e14c4197849110b216546c580bd00fe200a42cc86d0d5225fa420c11707d620361978491101a20e449188138b2a1efa406c32f09220dac436845507a2173c4dd868712fe1bbc2fc80ed1a16171473f8976900b0f84454480388aa207a3fec45510551fde22a88408bff342c74e8e0f0bfd1f5e22a883a8fa701dc05e47d18e4a016c44147cb889a214a08dc11b11c908ee01f823a8ccb0cac33247c9862e394a09fc233027d1036199840c8b9f05d42e7475f82f21d7a3c2c3050f091d4e18d875284ef0ce413b4269859a15fa106cd4703ba0cd4106831304d109fe183827e8f8f0aec72d455f8646157a170cacd1271085e03f80bc822f1eec08b821705c205e40bb883885c30b8410b87c68f8b12443e244838922120a170c21705c116ce15f8097046216ca240c3e1091e115425484b90dea19b424088ec8ecf0f8444144838612133210bc7bb022e0f8410b817902ee20ea10bc3e111521f043dd83e1022e0c94247888308aa0afc3df8a5b0a3a085c6f741178f76045c3b38483022e1f1e3dd83251b721f243e3886d094e1b5a3e3c7c91b720c9425286d70f8d1f2618488e48f8f1294192884f10de0c244d885768f8b0c2436bc4550dad120e08b87bb09061d9e0bc88288907045c170c8dd0f760fa441488e3064a129445385950daa0afc3df889515d237446ff8766822f1eec1f082e1022e0f843dd87c1023623b208bc3e10f76045c170c1791055045e3e087bb07c20c9424787c308aa147437a866d0046147437a866d1d3e120c45488b9118e08c408b82e1112d1f0e1f783e111d51f061f0882a8e2b1c5437847bb8f7623423dfc4551b151ef618c80ad0c751eee1f088d28f7323641f488d28f6f15444ef442786e2109a170c56b048e1b2c0cd82c305de078417082a30c0202b23dac4a512111ece0ef81e107691ec6190823114291ebe53188ae8f5b0ad472683510a35060e0c1816c8a370c1c28d45f1861217c23d5c0771a5d1ea63f1836b0fd91e9e29384428f470a0c66747a1900a0fa4401479d8a7a011a31bce4d10c10f4e31b856307a51e5e02a8d6c8a6715b429947958bba24ba3c9c13d02a109a613482068f2311b46e4478f8e4a0cbc322470389ae353a11dc703047618fa2ffc90f1cfe24121fcc2f503c20a8c2ff8046849b0fe42ff824c8f1b07540e6850519f91e2e71084428f0f134c6fb4785861a236a3c1c44d11a91d263a486568b1712842c54199833230b239dc46f0e7506666bc81988a4b042c162814e885f1494217478187ea110c02e86768eff39344c1477d87d223e23bdc44d11e51de615a88ce8eef3a7446341878946061a3bac44d11cd1dce19284cc8ee3124446d476f891a2352276c105096a13b4625476985aa0e0460f4767860a22da33cc2d50702270a2a4c6790fdd01be2a4806f07690e063b483810ecd1dae22689288ed30e043b44119823204440124769857e0aec42c476790be0af44b64765931625d42ec89708ec70c94376880d0de91d862378e0488c3118461c475f864a008a3aec01b07f60f4a3adc10b06d11d5e168819b1d1d1d0e08487428ea715ac69d4751821205223a7c455089a21c23a6c24b09d11d2e226898c8e93066c3474747891a123c492474585e61f9a384c70918e51d0e07f80248e831fdc0ba87d68e7b177439cce4d0bfa0ac45d8473783623372332c5fd1b663932291c31504050116022848881cf005400480e68553148c1144241807a06a204dc09b0dd9063e12381bf055105560aa8241075906360c6818f0cc91b6636c86e68ccb) (ReplayFast.packedGroup 6 0xffc64646038e86028c05d43a5829e051c22584370cc60e9430f4383863e0a4c69e80ed0356053c0ea844b0c050b7e44d825112de097646586090bfa0c941828153095e178472a87290e561cc435d86c30cda0e0c1a480ed04ba1c4406885dd05be05222b2c21d0832197c2b288bd0b9b0b14123810b0b991596128824182160b2c0d98565028e073429e82408cbf22b432f889b0d4b268c347c51b0cff1b44392805b11d119f61b5894e8cf3028422381468cbf197c74e88868cbf226c2f8c0c111d107f647482bb03fa363a20cc5f111c10356168841901aa1f22324ca6311d117c62f888f48c8f16242578367002d18ae3928a631255182638288868be30f8c47445598b1208d4642419d85ea1922026c1b312b20134165819c88d30f8c4bd419d814e028c0ce80248833077420c431d85760c72211c2bb0845111e06a80db004910663ab87aa88030ac4234421d90520f7c4154051904e1f54414882f080201446e0821d10420c946b58833105a0b7438c8725105612ac373864715d6209210ecdc11ad620cc41682dd03ff1c640d8c72508310146200882f00a219844108051088e20ac419881f03621bc2028c81f060e20ac2a088330de21c646838725064a014425586e71042191c72b88250b0217e419c81b31c5e089c048881d05ea1f42060c1db046212bc30440518642207440f8153095e15640ed82310be21bc435987190e42341c39286a70d0a1a9472b81ff0bf601d405c80910c66087402880c085b70ad44fa87310cda1cb4355872b0d8617f421182db05b227ec39382928c13165404b80168c0f340c17786ca8b63066c1668d0308fa18ac139459b8646054c11f87c6830712d40c1425d9caa08fc12e454189621c2a1b6c2c70df10a4625783230bfa0ad43798e5701221cac39882290d8619b40d5836d052108e60ec8238883f35fc20f85c68433086436843f7892e0fda13fcd8f012e1a3413f451f855a2092285c31b0ae2140431f44f7818e1222279c27b017513660ee83390e990bde6f68a4505ed109e43082b510c9106602d882a880320a441883e310550fde11883210a150eee544883a86a312444ef4347916e034c46f42899a161062143c4550c1507f6684830706420d1a0d3c2351139066617a82e704e905c632f86c882370fa445c400f801e100208bc309064a129c73581fd0aee1b4c3928d0b0c0e382208ac35514f9003e00784f281130fa446e400f822e04b40d3800f0112046c19e80a902d204540878941096e0eec1fb82888113069c25b800f022e04b41dd865b1102046c0448679011e37440cc40898236069c00784b70cb6045c09683bb13ca05c436886ed01123744468808f050d05c608b81a7096e04b41dd8331094e341c392816302c21784323809101da17e42c08aa68237069c25b8117025a0eec08d88d0811312a4044400f822e12dc09681a70776003c0b880a912820a2646888c5112a0afc1838e4d06a215e20ccc4551d3e23120b8c00f096e045c09681a70776220427b85a10da2234444a83070a3d003e25b8117025a069c1dd81990ea6003c03f807b02e213da0ccc11703320cf40548169021e045414441999b72129c25b8117025a069c1dd8199011105c619e80a902e10eee20383ba83331bb40d384b70cae045c0968199084e1da2200c12d1051069e0d3812d12cd069e08b812d09b2069c0968400834f04b40d388288a3b17dc37741a7822e069c20384f289ef04b444083d1118913ce09687ea834f04b446e81a7110236e419884550f7e0f6452d44d9880e1faa240c30f0e2d109e4d5888087ef359c03b831b1a9a1362144c077016d04b6096878882df0b1c144412d825a12d40b7811687df129c19286d6825b04b43e0434f8b3628b211cc3391b41069e5328116825b04b42f341858146029c012412d825a061433e82390fa60fbc0d386f50cda222443f885b069e08dc43b43ef8cfa12a430484a90dda1bd428e8d070cda364446187a511210a1e1918023111e1e9445f4239830a04b408b8239050e12dc33e865b0cf20fdc1f7808f1a8611821fbc67d0dde069e253848f034d0fbe2478d0b108221fc3db8888850f12a425b867d0cb6109c1f78287183d0fbe3768d070e4a3644609868b1a26072461e85b1119908e608b81850cfa27943b341a787de1fdc25c412d830a04b4436812d0fa6061433e845507a2230c15f867e825b045c25b81850cfa06640c2867d0fa604b424784a70fae1bb437a87250cda1c543af887e825b045c0c2867d0fa61d24096875300fe15ac254848f0472069c6ff837f07ee0a1c25c83e10e9d0a1e3768287057e230a1fbcc190772305211cc1170ad61a3c31484a903d216a424782110702306460582390d621bf427b81e90b52341c392868b1a26071c2a084f3182d04b625b8657183e0fdc09686ec87ef12a424784b907c212041fb412d9a0e295c0968b468e93045c3e9818505aa0aac25b867d0332216415584550cfd06663a481988cff12a4247802109721bd433688c30af20c1c4484199982609442d4821103d207740cd831704721b2c603867f03321ac23e9c7d30ecd21b642c885b857e21fa42cc67d08aa129c24784b90dea19b443f83250696213e18388768fa7061433e8455022e12a424784b90dda16863928d0703661a2a007c6230672077418d8753001e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc0978b16833b00fc1bd419380161ffa0c0c27105de0c6c1ab417b8d96273423e81df00fe060a080c7b3091100ae0158e3703f103ae17782c5021637140c083f903820dba030c56b0d960b440c9835880a305ac6e285308057226c015811d01d6018418c8051141217542b48a5306c204044ce898900c20144075856906c200ac08e8101133a0c6450485d514a605ec46588ef08a2392c389866d0a360ffa0bdc0eb00a20d8401581011d6605ec0ce821482f703ac028836100560474080899d1d6605ea080c0eb00a20d8446b8e9d00a203ac1b0802b1d660c1c080802b057e221c192834b0da21684456410183da00ae44d802b00c20c644178e971b8a05ac17682fd0a6100ae02880eb06c2235c075805106c2018418c802b1d6a28242f185e90baa15a444388e9018222b42e680990c3a232c2e185fd0a6e186c2f0402b80c201440758569063228241b08221037221a40fe8987020225f42fe87051b8a05ac015895f0a62024436d8595050a02045cb81f7187d06e6110806102ba20bc0fe86090d4a22b20cec06101d60c6402880739412178c2f4856901320ec42e1853b030d0196683819d00ca24cc0dc809100fa01cc012422181d601441b088d700c203ac18c80511412178c2f4822111961a9444388ad01320a42110c061105e221c2e688ad06d623a2028c0511135087e3268e6480a3018407580510c9a1d52028c05111ad04060ed840712bd0146080811d00a23a744ce84070d1e22b20fece990206044c162867880a3235c028811d0201014602881fd1d6a288a10ac90b07a2256a0bdc2110daa0c1c10f817b125507f602882151d6a22b415f81fc842b01440f6c67f04620c1c15f871a80c3018444d41eb8496035c718406180c203ac62388bd11ae07ac0f6896f00c2097445641ed8d4a07ae0f5806101d6090445641eb9d3a235c2f88886820308f4470406181d607ac55481ed120604044a1893b06c208740308af883db07b407581eb06c20c543268aa9117a0cac10e830b0dee17f445681db042a221a0f6c101119507ae44d88bd11ae07ac08088cb133a0ffc18582190a3507ae46b81011d6a267416a8c0b03d624fc64d830b119608fc342848483d707b40f781eb172a30641338c00843f256c3398984820303ac1eb810083f30b7c4704101820207e45b88eb483f3235c0808b71020221740fe407580ea087c0fc41fd8366276c10788868203040474e8eb4821b0cec089810d02d1040646b8e9d115a04041c18914820304040fe421f80820f32075c0eb11e9085611f81530d72141a075c215043e0c5473c80ea843f03ac10a821f07ce253a10fc315115a2b1411981db0c8e221a075c215043e279c10f82151bfa03ac0308215043e0b34110882f11960adc2fe88ad0466162411cc70918e9088610a8e0f043f0af4203821e821b043411c421f842a03ac10f884b127624d40308337065e0ebc4a1823f055e12d40b680ed0bfa1a2210fc21f042a08840c8cae30142064404080bc844322f464d841d04420c7420c4221861620fc42a8863095e088210fc21f080e0af6075882f083a22f415e8419910e0cc468988cb156e1caa15ec587099e24aa10fc21f12960f8c4a7421f842a0c54569831d015e22b41198a9b119627d439484a5043d0aa62e98644843f11a44bc41bb83b608cc00b80911d1a1322075c21501d6279c0dd40eb8376087c34c81bb043e106407580fb815203ec296421f8376101c41781bb042a0cdc10f88cb063a17f419584b50c8605b439580ed0d86169445e421f905e085445e80af057a0c741638c1a81d703ac4af865b13ad07f633e89028377226c0dd81fd084603ac48f8e75121616241198e7513b106ee0fe8423088e0b4473a8419094603ac32d81bb0ce215844be87bd0bfa06dc37981d501220aa20fec42301d607f448f8315043e39e4485421f862a245411982d318162b4c158891a83fb108c0fe84e7042907f60fe88bd1196087c45641fd8846148c0fe4423910e107441783d11195107610a83af862a2b4a18ec5891591085607588d683fb03ac4af856f130d079e18f817303cd03ae47a889b01d608dc4ed88e9064a3444398866d057e3962080c8ad03fa221a075c215080e03aa07dc10101f608e603e80b283770c644fb40eb892608dc4ed832501d624ac68887310cda265c1a440eb89260c9410a83410832128c11b89db067224ac68887310cda0d24155831d122a06ec6a68d4b0cb60c640758d5f083a36120ddc493042a20fc19284191256161c688872d0cd61cc4336831d122a1ca46ae83190682188c32d81bb161608e210ac42313b6268c11b8e590da21c941d78725046e0854531898488473a7441784930832242c2c481db0846245431586a10e0e06ee1628319094608dc1a0865b1abe15342b085b914c21ef429b818b0375108e48589db0c561b4421145658bf21d6a249c341046e276c0ae83230926159475a86490e6219b41a486030c3b17344d1460386460c7445e456593b6206c47444938be222b2223c8ad0ade23a21ffc40711590ebe5318964874b08b40ef844687070dac4bd4193852a07842f1819285bf0f7c474423d843a197c2b282df0c12232c0a984af117a0c644d185fd0bc21cac39786c30cd20b442c588ef09260e0c11e82fd11d20ebc3638603029e0e94225861d1bc2) (ReplayFast.packedGroup 6 0x7842488a5b0972025c0a186ec84eb0cb425482750922296c25c8021012e0bf437641438e4a050c31b42fd8286231a162c27f00c90af61b587fc84ff09fc04b83f111d509fe254832d02c61a34397834c84eb0dac476426784ce0f9447f8919090224a2133c3e5125908f622984b8833f03e40a740b59c1e2472030c83510861cd441e401f847a09d403280b5001e007c13f806104ce179c1f082bd01370b1412383171b8a066c0cf82fd01350af6247845302ee12a425c86f50cda05dc46385bb11d9099e0bb848f07c2099c08b895284cf0fdc15e406180c205dc24783e104ce0c8213fc23d04ea019405a83cf08a636e413f43cf801e162c6e8817704fe0dac3a5427f82ee0cb452d809711b909d605a87ba847b02d400b827f016a005c032801f047a0f3c13a8d63022d0f3e445827584ea09fe3b38d8884eb003c2c582751a360f843b54275801e162c3a384a709721bb437a87250cda018413a423d802e21fa0f0c36b10e502d614480b502ee0dba05ac36f0512007c03284b7016a195c0f083ff04fe08f406f845b079d08f6206823c83c30c5c0f085e687ff0cb425483ff064210646c7824084ff09fc229841c84ff054c24888ed119e09fc44f441d9336160c2f980970462225a11ec32d0952365411e8583097208c404b86ef12a624f44a644199a0e1b443d8880287ff12a4248883311da16cc44f40b5896e097c1ff80b5081b0dac3ba43ff891a0dac47340b58b0602442f38321010602d2190c4a90b0612e404b86f50cda1ec444b42df88aa209a144c017045909d63d8805b11fd09c6248888a84db1134480422d87ca220a044c84f0c7901a62468884803f005c00f87b902ee22243dc817700d1007e032822d04da1ee400f825d11f1007e00f823507d20cb422584a9048223b43ba8491140a0fd406f86810111007e11a83e9003e23b2136c22d00ca1ee41f8826d08aa1134418858b11e109b6475826d012e238c247858284db23ac6c780971a0e160c368848d0f6223c4295889c84cf1dd42c587fc845b005c05bc88900d30fa44414065914201a400b8065016e0c442488879045a080c4518e3b04cb1ca468585b0845b21e41678311092208b406f888d0e3a340445182ed1c7609d41448728845b1c74455888d0902228a087c45b1a4503ae25b8e70816f005c05b80650922045c452406580d20194458821f07ad019600b8065016f21e40bb88a480cb01a403280b71161019600b8879116201a43f1858b01d612a425c8e9f0dda0c646e288a3048e0b1417e8065064103ae24688aa816f162c22688aa813703ac11687aa80db0d84007406980d22282032c33100c901a600b810f00d22084406800f06c221e416f88b10666091c160809b0b9d01a600b810f1042203413384b710f201a432986b505bd01a622a800f00d214ac2b98d3504e23a5413282ef04da0ffc16f40698c461064529854d0ac20b7c003840d00da01a405b441988aa0b7c199824705820ffe25488ab0136134216fc3d11145099e00788210f4221e43a082670b9e1bb40a1826708aa1244010880084cf0d84403410f802e1f8c00788a5096e3ad4087826704ba215a133c41910f1043e25b8eb505be229471b856914a60c940878267106e214c2468d8b0b060f6442842678ad2294c44688ab060e099a16fc4b705be197475a88a510420ffc20cc4a906461f1445843ff921e0afc60f87b50f8a0c7c161890685bf003c25b8eb505be020c2b989cc85bf12dc12f82de87af22bc1f488a885bf0b7c4524383911a08dc45742df821e0e0c16f84a909a21bd4336888d0f4a22ba1c1c90d07d2242200fc491003d043e22a87ca802f043c34c8016821f0ffc00b8337096a003c0b689ef021e0f5a00bc383002e22d21ffc3830fc90fe60d18dba87df21ac43385ad108d0f5e03e80bc869b016c1a64383802e279c1b743759b7a22721b7c3e511a50d4634888c6869b1e6c475433b91720fa445f4017802e0cbe1f288b8802f005c18e4321900a229a18ec3e511510b7e4b583e912c5005e00b85e681131f0c04442bd91ca0f84476405186820afc2134017802e07f40284297912a0f8444b4285918a0f84463405180a20f9444b87ad118d005e00782bd068212dc00b865b011e0a5c16f81a4802f003c00b82850579005e00782bd0ad2294c25382df103e20ac11881db0f5a165400b831d10490b7e253817905be123444c86d511cd0b7e0bc83210dae1efc1838595112d0af600782df057a020c19788331062129c27d87291a160d442a689cc865f0b7c1908179094e09043e2877c857b06944cd81a702f20af216fc341096e195c16f800f062e07862b68ea919d2171c0f08dd2863b024408642df93360b7c15e8231113e200c73542df82f23a7440f87ad10490af62538321069a1b44392805b0481069e11881a6850b15ac04189cc83f70c1c11881fa834b20ac1f4883080a30c5c0288e9700fe069456a4267891a0fba130c4911181097e18c85eb14d6023a12ec491022d090641587c511d908f64cd8d950c79062e12f8261031603440eb81510a6e112c31042218366152c73c82e7044108ce22d879284430b4c19a878d044d08561968e2883db08fc18586d303da1aec57741f9893e0dd20f6c6d10da61a146858a4883bf06e45bf41c185ca37c20dcc39b074e0ea45b2412f9782)) (q (ReplayFast.packedGroup 6 0x21fa023c047011202740104089815a023c044825d060e0454467408f815a02640108069011e05fc08b889e811f023c52984030b7a0a4444840ad804201a40238e7501be0b4404e88c30652116c2c5814d0ee203b42298686813b0b4412381b312b2041c0d080250146078a04cc02105a201a425480df08b6162c2e6814d01da0264191899b19f2341c368809d1ce615dc47c409d9a0e266c2bb889e8133008473a80690b1602742548098813b12a43768d0719f2058419488c2808f011c0448069013a341c3688dcb0042173405684910ef102b60348089008e027468386ed095212e44cd8408813b008416880df19f203b422d814a808f043c04484a9008e02663b8823c808f00842e6806907ea116c72f82d10112037c18883351bea026424584911b7210a446785fd0bca1bcc0488046813301a41fa802108b6027416880df015a026438c8e410baa2754215870d1af502b601085cd00d2116c168808901be02b4346872f0169026601082d100d2037c04c410f8dda341c010806908b60b4406f80ad8c1a052a04cc33506221c946838adb0d1606dc04c409d811205fc254809d09720084168806901be173422587fb0bfa370c076814c813b00842e68e510ff5026604e85e503310226010858b00d301cc044809900d200841368e9f0b9a23ea04cc089030e022444c848d00420cc41df8565021d02260df8073013201a40448e2500e60084056887f060e137408a85f904550226039809900d222240b8887f046e38940398088813307bc10f8307013211340c7409983de087c1838099031f04540c7409983de087c1918307095206fc24684d10b0613343768091055602643b18a890512231210fc1bf004202b43b7821e815b0c6416780ac83df08a4191802103de23c473986d10e4a39342f08565119108a6114817111a908a624680211cea087e010878306620efc74f86870bf2230c076836883df12342268323060e12a425c85f30b06133434386f5046e024415580ed0cda2a7453e88cc837f06fc6ca802103de39d408b889283df227c0dfc07303de06fa044c4a7064a02220f7c21f1b2a00841148e75061e12a40f7862d11a907be25484b90dde342c18786311c821bb46838153064617cc2c1848319f207bc04880ed0d0a0bf414080d8845312a425c86f50cda1bb468380211cea236c183858319f2024407682fd14fa233a10fcd9500421dec73a81170f0506fe44587351109061e226889882ff124444f41719cea008206cc5d9119102d67268810815b19346fa4073867a3a5c010c00f0042094400f85e703ba020c69740619b160efc52d89af0d0d00860078453015a12dc06c806100e600840b8865704a203ac00f80b5095212e43768d070662362c1df8a57126616042fc80ed012208bc68e8c3507ba21cc735886482e302b425b80d900c201cc010817101d60b04128801f09521c8a0b8c4b700e603ac05ace9f104902b610f8021103901ce1b0825e80c3008403980b5043e094400f8061095212e43778d0b015a0fbc05a84a909721bb4198899b099a1d8c1558a89104902d6248848d10e902b6039802101d6087c40e84a909721bb43928d0714ae24cc2f08d1301da17e42e283d9015901ce06c825100e6007a010c45502e205fc05a8e6b07a2094400f88c30672224c1288021003d05fe0b883d102fe05c419884a9016a0364128801f096e061c0df825f07ca09020dfc48d07a2063e33888c8830f0f4419884a914b6362c36b80910b02266c18383b10ad2224411481bf030d05fe05a84b702fe097c46d417f82e20cc405a80d904a2007c46d876f0ad21a1c6c583bf01da16042fc83b11186063c0c3417182e202d40bf422b84ee21f20bfc21f1cd621fa0b8c0b5043e05fc25b825f124209c40b8417f80d221fc0b8c325094e213c36b4021892212a425c86ed0e4a17842fd86ef1a1600841878e410532175c2a78170816b11547078251003e0cd405a822b0952124425c86ed0e4a178468986ef1a1600842fd88c71122163418785430bae05c63928d0702a60cc456d8a571a2617840ec80ef0a3205fc0b886848457383c05a8491043e1aa443e40b59c1e02d406c836107a2233a05ac0d906c2087c13884551d3e02d206cc00f08a60b1425b85e704a2007c2308c39168e02ec05380bd00fa036421c83931869079605d80bd014e01f20d1ccf70b3904d66f682f7148a0e541d0404786220d3c0238135013a0894115859905f217b40d18512813b0bd41fc809c808f0c442df86eb04520bd40f285291bb6011a039c31900e50bf61618a9c858b12dc32d82bd84a237f400f41439a9633f2056c6ed0e4a1dfc246814281330c642b48a090bd2178c04c83b10452170c29480ac84cb077418b8514843f179c096c251080e007a075c4911065007e00f80eb076e123c09687c3057a12a410f871d058a0f841a8826511d90b161f088ed112e12a437887190e4a0d4215ec0170ecd0a261f08143918e1dd474f410f91221b3444c40eb803e01940a180eb021e06061f288dc821f0d8416783110bce1c7468082ef19d2043c1f2889711da231c24088e681d7259c07585e7059e0a240c0889d07d2225a144c34d0e5a1aac14483e511d50a261b3813e82870a240a1817504eb0f9441541e187d220aa0a1c065003e0a2400782c506c20af419684a904ea) (q (ReplayFast.packedGroup 6 0x182036c0eb0c1620ca030c06d015a1e142f3806516e206cc116833100c21dc415c820e80db02b42f3804101d601b2056c5e703320194056836102c206fc05b416181c202b62f3806516e202b4032836f060a1d7c368872502e208b2070caa300c902b62f38095808209d2036c06d104d01d615c851e80db0c94182806509ba05846c585f9055616047434065863a01b4055806500ea06442f3407580da129c032801706de0c1415c8ae90b2a04543bb406d80ca005c034806d015a016c74e863680db01b4032806900ea01a40d2409387d20862044c491061a176c0ff862e80eb2aa4419406d80ca005c0368069094e0c14415859501c101b641380698082179a032c06510f20194047887b00da080c034406d80ca023c43d8069094e0194036887f060a0ae45748595110501b6032820d008201b405b406980ca0834020881c80cb0c741b58065041a023c10f81f9117101961068041011e0dac13f882b11da06641b584a902a60d842b48e3711721db44698897060a0ae40c78ae90112019404a80930b26163c121818d00ea01a210fc36b04330104415406d911601b440e420d8f521f7a101c491094e0a1a0cac235032907ee411817510f507e6441851d0b9d000e19b8002836f06dc41941ef83b61ada0f5c5731c05078e0418573063634ea0dfc0a9021906ee02084b71d6a0af443d41b782ea222a0d3c0830419067e047882283330104007418f89520c8c15d81771a55010602081819c6e0fac0c0418b8baa177431f84a111a9043e08781f8830f151c444412f825604ba0bfc4950bbd05560bb876282270c14089406d823a01b20a5c07f04c904f60ac84d8816705d437440ab823a003a04cc62307a50226118815480e705643ae406584620eb2020c0410295011e08188908083179c03282d3027a011c18580410bb60f9473f87190e3e341c39286bd0cd2062c05d8091118e0ccc56982e504a5010602080650a9619341f288ec808f007c197404180ca12dc04c806505a6011c00f831509422b4c6d180730082116c1fa815101561092039c1d7039a14a46b78057016614fc27e8e2a808f022444c8073008e0224032801f111e227c66e87190e4a38ec2f088910bf20b24199820302162ac2039c08902fe019418a80650112061c2ee873900e505fe00f888e808f011c43b80898112179a045c08b174607dc5cf408b98b22acc63e408980ca022422580bb017a0b4c045416b817a02ec045c19f02a10226032808905a606640b5810b06662b4c0a382e501a20a8c2fc817f011623cc2f085dd0e521cac20a866908160e7430c417f80ca0b4c0b5833302162b4c17282a30bf20c0c0cc8089031d05ae044806502fe05ac18582d31b2a176c317871f0d7a19a40c581a187ca231a0c5c2b1047e062a0ccc06505a60224023801f0332042c1998ad304420b9415185f9071621e438c84a70f1d066602382668117022c73f418f803e230445d808b188105fe044801f11820c3c45d8717116505ae479873d119d02260328c4700ca0c540b5817f00ca23c42ee8739011105fe0bf816b00ca0c540c7819915a623220ccc30b0952054c11f855b1cf222aa0c7c065062a2b4c2ee8739102505fe02380b682d7007c19d41638b1206ea0b0c4a70ee5044e18f8e6080cb01941b740fd81fa07aa032c16102d604f425480910646058c68386d102260194446836b112d01963d88ad700c9044e25480910646058c68386d1003e044c54b888e822712a419181631a0e1b4400f8a9709520c8c0b18d070da20c1c346872f022605c66898581073105ae02381770459058605d85e6829b341c392859e827b011c116410f82b6043a089ca7d1165043e24f8489076607e2023c04702d6116c1fa84ec820b05ac05280a1027a0412083c0ed02050416082845b0291040e158823f0cc902b62fb8728808f02b40238de8815b1a6474e8047080e007c0568285052e0d54185810707c2234c4548103118d041e18588a711a22314081c231055a1c6a056c8b707c222e2023c0470fde1a6405640fb8e8a1fd2056c047015a113474b82e31d3a007c3f287e701f60bcc3fa40fb9412175439c40ad8e0a02b2023c699008e03ec00b810311aa236c46987371149040e74e804701f6005c081810700b6239c4768897118e08c464a41078e62043c3368899020e2322087c7290e62342c3368cdd113e233c083c2ad0a35040e00b88b11156337438c8725021d011e07d801f020e348474c8113020611dc23c8091008e15a44d383c900fa010412580cf059634946eb81d6808f1ee419280470e5a1aac1eb8161034e05320b0c8eb027e225a0a6c59507d20dd2083c36f01f602ec0488107063a08c40a5c3e5112d043e72688a2820f0c942538017020e043c4488611118d043e18282ad04320d22083c017060a228c1568355069102b63dc8017064a011c398866d015a02d60d38382815b0c146a04047869a1ebc454401f857a007c0568d7d008d007e12880ad003e0af402384b7080e3ad2056c251016a005c20380ac816b094400f80b5015a37140f240b5857a1f3c02340ad808e094415e8d750e0a005a04cc6530a95023e128801e81132b4c466407395a62242034c7b10d2a07ea023c251003e011c0348073011221dc183808f04e2045c445408f8042100c08a887c8113011c01080731cea) (ReplayFast.packedGroup 6 0x342c16e80748297041c02488770296055633087e0829722340a5811d11260c94083804910ee192c44e800f028505362ec84950e1d052e44b814d113e041c02488770fc21984446811d112612cc02d87291a160b740a5414d809221dc08384b3093a13120a5c899093213120a1ce9d11210476447804910ee041c2598699103e050c44c851708b2194408e4143809221dc74e88910d32207c19b835b020e193c44f8d0f0956225a024c107009201d66e088988093041c0a18075113a192c44f814b1126012440f873f05ba224438c810b0e4a117474185e10bf21d8203ac0750092207c083849b1d05050e08380491c66207a03ac0751129012602488930296050c44e411d88ae04720a1c3e7112d047644e8539020e130c724889f0af622542a88ccd19ae225c2c3814319a501260b982bf0092223c1e88891023a22742d18671111904760b982bf0646041c0aa814d08b2192c44c8d33113d012625782b9060a05cc19181070046079c2af8ae90da2224407685811a0e1c9449985e1012217e40248899023a189444f864b113a1b74553888c823b0ff40b9811d02c2223c0728ad082c305842fe889102e617e415f814d113a168c13b888c82c3041c1918173057e34cc44f849d08a212bc70d8e6d0baa13ac447415582c222640a5889302e60c8c08382bf02aa266c341834a82ab0474083864b02a905860a5889302e60c8c08384b1057e34cc271889e82ab207c0a6c14b112605cc19181070962145c38588990876227a0a5c1070ca2145c0a5881f029a227c1b0889507be225a0a6c899020e1944227814d059e1be20a6c8990bb218a4083857f08ba336a0a5c1070ca204740a6889f095e052a0a6c541020d052e44c881f0c52176468788910d6a223c072857f1cdd046e6b981a2806f046c0ac82e902ae0614053802715a600dc03e86bf043a04fe4ff8a031342048450c411b85a6046a096c02702fa0bec17480070a9a08240d6411b866a0ba41ab41178a0614242e3402b899619d43804003800600aa08ac0031935044e00188868223000c41741078006226a081c00311c103f600188ee81f7000c3f840f58006264a077c00311d1038640580e081d723640b9888881c315245f140b98ace2c0a05bc8db02e6222a059c1dd15fe34ea056c5fd0a72317a055c00b0012052c058409f83360c5c69783a5013d02a600188ca812b000c47b4093800623d2047c0031159022600188ad119623dc20088bc810b000c46b407587c6225a036c0fd03c901ae71b86ac80d3000c45e406593561b42030c4af0f31017602e89130bb2245a02ec5db0f29011e02387a30506325c3078ce2808f1754370828319a2185464c402183be06e41d5839f1955007e18f830d069218e423381ec802f06cc54f400f846a0b6a001c021000605dc0bc80690bce20742038821001e06c4368400f8042000c0bc806902ee20742f38407104204b44118e9d00ea20940cc851b0226207c11a8831010615b415280b9010a02840c140038042000c034836f002e003c023801f080e07ea00fc199034e007a023c017001e101c010804702ea129c00b800f03320bcc73f887d0e321c940f2811102dd011e0078017080e207419884a7002e0bcc73f88250e321c943228d130bf21604146400f802e0cd401084b701ea055c02387e5003e07746a38e2305c214cc0074047804203d41288046802f008402e817500c2019400b81ba80cb01940358e9d05e6228a035c2f31cfe1c64392805b0eed0196010805d101a00840ba85ff1cfd0186010808f01ea011e3148e9d008d01764108089033d011e07d87e48083016402e8d268007008402087f50006236a020c04700820d8432680ab0332152c3ea4041808e008425b87e90082066416f8eb50ad204b474e84b5116a230c39c8103031603b4171816c808f011c3fa88db0042000e02081b7025a230474e8003020e233a023c7b91cbe011c203819903c6007c01083150082061c0fd8ad303c205d443e8e4d171a01aa023c3af00c2005c02380651199011e1d78061002e011c4518065820e000a023c1810f361cb43558ae300060244076813f008d01861d78041011e00840c381fb00c21e6c395866900ca05d443e806b855e17f422a85390c3d019602080210126061a030cd9b00430184034802080c301b4032806100d6101c43d406b80c20194056806d033222e405488c104c201044118759012a22d4059888f061e0cc40a984a708aa173c3df862d077e1a1c52d82990dda16442c685fb01de0f6c2ab806b07e611aa059c0830379025603080a9012902b6030833a8153018403680411046066403281e3111e02a445f8361116a0afc18388b90af20454368814d11662dc443d40a980c2046a04ac261022e2302036c7e500c3114c03680610bce019404a8161080e038204ac19900ca02541b08407016d02560b08065034208fc1578095067a02a40b480ed0cc90256032819903c621dc43f830b022901b603085e700da02541e88203119d025619884a90082019441280eb106612e46c58a5b061a1bb40aa858101220a2c41381d90dd501b62f3819900c20254036836107a220e2036c5e7012a018403686d10ebe0dba036cd07029a02cc46340618bce02b4030806c82c301040328407103901b625381990082019403681bf01c3080c445406181c2)))) (q (q (ReplayFast.packedGroup 6 0x3c605480f10225051e1f387d8827b023407780a900d2176c255830d031d043e04682931b6238ea083cb6d070e2dea080c38716f103fe2588a2681c70c3c00740d380b603ba065c8e71a6623b2064c7ef0c821fd2058c7ef0bb21fd203dc45b00f502ae22e8106813f0b4404f40a79c5a000a052c1a51c19028e24a80fc8143023c089819501dd026633b83f50f1501fe45f8359128d01ee1fa87810cee03fc087407781be0b3c0a84073806e195a00dc0a9022601a40468362802b05cc3f440119d3635c2006c00d1b82000a006c00d02e201fc010850b000635ac00885270a7d00460b8807f000607ac0088e83043900460b8801100fe0034001869d1ad636b40f581610541004603f800d004205c428580031ad614fc0f58e9b0336004400a8635170900560b880030636188c10484b102010046006814b0005003605d800302e2085c7418011002a029c0518003001a01fc0f58025027a006c16a8381028e10e40cc401b802a029c051802500ee01fc0f581710c4601cc00a81dd0636158c70a401180ee006c00a80a7039e028c0ee840700fe07ac00181710636188c03d80e5015611ec0128011018e12241da854506a6069c104407b800605c474140778962000a00dc45900050056001845900fe07ac0018d6b02e201dc00d80b100b2005434e8e8300f500560b8807f00ee005400d80b100b204bc285879f000635ac0f58e7b01420f2c03dc0990031005600a801b80f602f200ac077002a064c001817101621e7c02c801b0c9e397200dc33f003602941e580e302d10296001817100fe04bc2858d6b01433a6c29f409982c2087200dc17100fe0bc417681eb000635ac18d869d0c7e18ec25d833f017a026410281cd0596031c13c833f0596087430b80d307da0d1a00ac01b002a02c203bc07f03d6000c0b8831b0c46055c25980a1014a02f42628077019603241768167035a18fc2b18072828f051c10e838109c106b60b8831b0c6a082428781a71b26066c2fa41a788fe0ed4067826f09c903260ab800309d2032412240cb85de1ecc065407f817a069c18d807f02e2000c31f85710271069e28680bd010601fc1bd40d39b82034a00cc019034506960b8849d01f5068e59d8393184106860078ae103422e740fa8ba4834307cc0fb8c56833f101c07d41999d262d741c98c8a822f045c1be4191811e03bc20d800e817f02fc216418f86560aa20b9c1730fbd06361bd8eab06f1062e05d80fa802f0ce400b41878d5a35520bcc0fb0006152c3298179056605e42a585c10c0d05e6733800306260b4c6d18e37008a1ab4044412582f222fa066c4ad01dd02ce04280a901de0c2436c408d8bfa02a2038c2d107960a5402b8ddc808b00dc04a403980e20c0201bc00301f500360068651066a39ec18981dd1a8e00dc10381c51c6e02cc113403780660cd40ba8e7b001a19441898dfd1a8e0b4c6e080e5010600dc04684d70a9a001c10e81dd0602174412780c90a9a001c0068125097612f402240379a8e0b4c041821d00fe37046fe80e503ba0c4c006866102ea0cd41048acd038a089c112806f006e029c0c283011ada033401c408d843a19842a68575000e189c27c854514561e5c2e88039955a0492006c35f05a6063410e818b066a0d740ba81b5030e0b9c1af8e230cc202ec05180bd011a003401c818f039235dc1138de70c2e291c08f8131001e2cd459481f5164d063e05e80bb0146023401c81d11a3a04ba0c5c18b031b126c72e418b8092145c1bc4187866a0d6c28b80e48303176c0bfc5dd11e505f60938b2282ef0394091858482eb05d416386f902ed05e62ed85dd132905de19a81b3058e2a3c56982e71cd2352c67e81d482eb2a3c16381b300060cd41ab82e71cd207542df865282e31274001416f98e20e44637416d89de092401f8d0c80eb01d42d585af19bd058e29d879c815b058c00185a90cb2101c0564169858626d20b1c003012a101c2d486290ca62b04077800f011e12ac187855302c50586075815507c604ae095888082ab220c0b988d2829711bc6fd41399b820df2097c14b073a14d2090cbeb168604845e1412b82e62342092c12b025e0494090813917d1049659f81251649052e0a5839f070e2dca0a5cb650726328203acce700ea3382080c2fb0201050e2388dc6823b11c464841078ec23a0a069c8bf01a623c2076c4b108ba130a057c1f5001d02b6057808f0ab2021203ac5b51909012601d80bc801f01d408380ad009221dc259811d1126130c44f830d1d4a03b4007881f0bb63a74448832b0bfa16942e9864515f61b0208ec00f103e01d40248877020e0c9418282b9023a22743f08661016a0d2436887251a22225a08ec0ad00ea041c02488770966138c724889f112a125c74e87e111221984200888c801f02b403a8107009221dc2598cd511221c14446800f113e392444a84970801003e02488770d32224c382888d020e3354448832b015a12cc271800f113902b6083811d02c222640a58075009221dc08380d3015a2274328864b1126227c15c817f028502b603a844b009221dc0838e9d11220ac40568155111905866e081068297041c28b807504a2012443b810711323a7422e8891103e03942fe85dd01a62f942e48be2823b117440f4075823a052c44f88971126041c02488770fc21984446805b0e52) (q (ReplayFast.packedGroup 6 0x13403680bb017a068c02983930262049c5e780f917e1014e47183df012626cc5a48b6116aa2d440fa838f00a619ec5b18b69097a12ec037848916c20e3c5b180530a4210d42198b2d06ca041c36f84210039024628084ff0a06000c29e807900c2141402681a3011e0e4c09d8c8a811f2d245aa807f16b9021e0fa895080ff0d140fa825900fe024445f407989a614f400184f30fe500b629e8003005a1fca01ac39f168500b629e8003076e1414269808709e600b41c3839f09e22d5c5a581f5006a01e409b869304221bfc351855d16ed00b629e85030a0a000c1db84ff1d2a021c26984f309e2023c1c98c7718aa07d40168137131e084434986a30dfe1574652408f8126126c2698b5516922d840fa895107aa046c5b4408789fe140c269804189e60132001c08f07ce0fb440a80fb000618a428184ff0a7a1e4424d873307ce13fc28180fb09361e4400185050a02134c2608087028e02540308e211ae23474020843704921fe440b84af1a1e136c40740958bb62024166809184e6340a043ce8301f5000e1f3808701f6000c07a408787ce0fb4019850309fe1404269808f0fd61e4439d8df3079a121c1d988191a6a029404380bf101235c440b85dd00c1023e28184ff0a7a134c6a584f3011b01342db85ab18f20e7c5ac404d809a0e1c1c98b66809b328c1cf8b748027067414e84d3009a004c6b8408982561554007408596760e745a0407796420e4458e4073873e3092038cb81072632ea036c06d070e0e4c5b7406d96fa0e7c654406b873e2e1a034c17f118100e601c848880cb0e7c1d48cac80c30184653839316d501861cf810080b71104023404d89aa0dcc1da404582420114098811f166901160be8bb8806f149c279402399da02f200fc01708ba149200dc46d08de0a6c2214017808a00dc07d8017001e008c04d801b006e0114123801f022603bc75a804d06d60aac12a808e8047006c07d8003002e003c0228317006e007c04a80850126008c04f819b1d6a27f4050404580d2007c00d8085008a044475a82b9009b00dc00f811301de03ec0018095002e003c00d808506d61194032808e808b01a407d804d011e03bc0018095002e003c02d80450e51013601b80fb002e01340074037803601cc01b40459a1638dc0c340378036021407d8003012a02a400f8113056a0c8c059801b010a03ec0018095061202a4077801f022612b40f38111056a005c0078045011e025c11a8093006e0b440388bae808b006c04280fb0006025418480a901de007c08984ad03ce044400b800f01aa00de03480fb00060254054801f0226005c007806b14e5008e07780fb002e003c04183e30205007e74e80ef01f6101c047805b0e52342c05680930036021400180950612005c007801f033615f435686310a9a05ea00fc0fb080e000c04a8017001e01ac044401781f6005c034801f015200dc04e801700d2007c054803703fa044c00d8023010900de00d8037012a007c05481e9010a011475a840701de0644047809100b604343948c510205011600d8085008a101c04786d501dd011600d801700d2007c0548085022601141188671011d011600d8037136d005e00d8085008a044c00b8023811e030407740178036008c0228eb5003e02a4089810b00c21c643928d130b02005a030c01b0046011475a80fb0006025400f80a919ba1bc407e806d0205011600f8e9d0151008e00d80fb010a0c94022811100461b443928061080e034c0474061803602140228111064a008c36887251a0e007c05481131266344c0ab80910b0238bc04740458036021415d801b010a03ec0018095064a0c1c1a586d10da6341c6858cdd01fa0414089836700c1007e022801b010a0c1c03b8113003e044406681e6803f007c00d808500ee044c22d873f01f9007e00d8085056a03ec04680f105a202f405d80690102019c00f87430462052404780d103ca38d406b80a281e3006c04280770226040c2cd82d100d102360b580fa80ef006c04282b50036021407d8407011e08c418f827d0165007e00d80850bb6007a00dc1610152006c047832700ee0ac415b8069022200dc0bc89f9012a003c07181150226076c71d87290e5e1adc346828101f60d9c319407781f601dc089833702c2000c02280ef095602340bc81111a0604f2046c1610152006c047800f01c6076c68180690112119c72a407782c202a4087823f00d200dc04a82d9095e057434887291a16310407e808d01e2044422d8076811b0584054801b011e12bc087823f00d21a44397868d0e561b0c04682570c66084c10d82cd0eaa31cc5f78c75047216fc220816e821f0114257815302ba0584054801b011e0c9c04686910e521cac361829301e204440bc800f01c607ba00dc045021e006c38c872502c202a437380ee821f011419a816101520b5c16c830301c60d5c0bc82ab0222067c08980f1021d006e00d800f1a8e0aac0bc811102c202a4046832b033e044c0788e3b095e1cac39786c30d1a095c0b281ab0dc9006e00d811302c21a640888dfd0279006e19a81610152054c00d81111a0201a411f82b10bb635546cb84631c76395439481f11501006e0ae8dfd0036058674e8333022603ec0ba808f0cce003c0ed82c715a60b94077832d012e165402d872d0e5e1aac3468223142208520abc36b01dd) (ReplayFast.packedGroup 6 0x13600f814f021605440d7803f008e013406f8703009e0cd40e1404f9a8a1f32026c03f0e060dfa025c473012900ae167816b00360254050802a8087162c06f80cd02a20b3c021801b0ca90116058807a80870304081403b8076010c05081108087012c4738043009a012c01d88dd11a623b407885d9083e0dc41348cb6808701340258043008a112c1a082bf064a013c47680cb029a05542fe8776809f012c473404d80760694088404b807603da022c03b0159010e00d882a8077006c4158043007602cc0aa88d306120afc0778e9d11ce283c463403b8076010e05f88ec807700ec19280ef017e006c184804b1a66310402282ab057e014438c80431d3a0eea025c0ef11cd011618483251a66310415f80510cde3a7441d404390a225a421d89628037035400f80fd003603bc1bb8ced0172006c077801f1afe33b46bd805300dd006e00d801f0262017c6bb8e21003e1d440a782d11965006e00f80c107ea109400d80d5026210bc04c403b8166234a01ac5fd029900ae3f587ed07c61fca014c029023e00aa009c01307260eac6184017802e0212015c03500562cba01ac39307562fda00ec01d07260e7c5f8402d81a200b2018c18111761764460402b87222cca014c07700520e4c5eb4029875601da011c03b06fa10d46768439017600cc02a80f3078a034c1e3803b022e008a00ec0971659005e1d5807280272d041c88b3c802301241be400980120e1c1cf8b5680132d541c98c7680030024000804d0026375401d852f00220e4c07f4013802200041d480d100e100460048001009a012c5ba89c5071e01c4008801301ee022a009c0d3011602f4024840f078a37aa008c001009a00245ba8b8f0b2e2e241ea87ec801300040048b7507222e1a004c3ab07263302000c00900d60002004c0010a4e388413d8009002201fc20880bb073e00d459a815f171100461cf8b12801703440d4857f039a093416a400980020e7c5c740018016004402180170026002468e8c67009600ac00f8439086e2fe4000828f003a1a5c34d8d79070a035421880d10e020f142978bd91752316c362802909e2134c0cb8d7104a2039a015c3a9199900260098d770012043a009c011002e32c40098bd11c422fcc68e8c6500ca10dc015828f0001004e0088cb11aee005c032801f01a22962005c0110086005c025800b19623884018806480170354009811d001600246b882eb09a60ddc209811480872bdc5638503031100c600f805d0439005e0088b67170e140c293801700860dea00bc0a10a4e140c4e2804b1aee347413d80d500122d4c589837d01a2005c1e080a51622165c031804f171100461d58b6700220e9c5c04011887200441a1804500d10046068852f169a13d421c8b35086e000421880d5138a012c1e28b111a3a00c45a9801d0d2e35e40cb82510c0a2e2c6e680108027004c3314069803e087202ecbf3184e049c5b3402389a601e407b80691a9603dc09780230106017404740698a5e1414097405d80ea0e4402e8cdf18fe021c62e405d87220f54670405380a602f405480c1014233b2029c0530042050402f40538042041405685c10242014c10e8457006e04e2029c0ad0166029c083805f017603bc08d805309da006c048813700ba01a42ed80d90e7e22ea054c0d50151046e08d80ef0a22140406a85ef0b9608020a1c3f5012505062938078816f04ac0758551016d01ae1ce806a80bf017c09cca43155d005600a87d4816303543a1843f0271014e029801f05a238840a74053803e014c168815080a703bc00f80d501b6041c04a8445088606940a08511021e014c0b580b0821f140c087413d87ce1fca09cc0a102b634da049c0d500f2024c3d341378afe1d94048c09117060e7c6574131803e0082092c2a7008d03fe10581a0802f03fc00b41219be6005a08ec18d002d046e7168016822b05b400b411382ee005a088ce5d002d03b60768016821f04e400b410d8286005a083c14b002d041608e80168207384c00b410186da005a07ece49002d03ee357801681ef145c00b40f59b7e005a078c6f9002d03be6e0801681af1c2c00b40d58962005a069c4bb002d034622c8016819b117c00b40c18932005a05fc64b002d02ce3288016815b131c00b40ab898a005a054c4c1002d029625f8016814712f400b40a18936005a04ec09d1061027e202800d0f0d02761f3882a81370bfc0e84097870e2cba00dc01b1c66005a00dc01b003f117400b401b8216007c0a7801b012b3a0c00b405f8752272a00fc10b1a3a007c07b82c903821d84055814900be0084293809480bf017c32b865b141208ea00fc6011ae2007c04ac27b0315007e0858dc10292007c659409380063542048c3a907362daa02fc0170962017c00b845d0962007c723857e80df1fbc227806e811f2df403683ab1986022e0248dd480ff000c67e4079800614fa037c08b001d014e029806f16d60e245bc406f872e0e8c6534053995e32f41c68b828083134c279402d824a0182001c50309fe14f42698003005a238c3f9805307720102029c0030a7a141428184ff0a0201e403080531062068c026806f011e0e4c62a8c7700fe322a037c2d1117e01bc5a48b6104b60e3c58d814516c501be1d4839318aa327c12d8145179d014e27f8503000614f401687f300f200cc28280910392))) (q (ReplayFast.packedGroup 5 0x2f405d806700b200bc0018017087213cc68e80d10862137c26981d103aa00140128007013603940d485f50b860034018809c800f098c13580ce800700dc000c011003e000c04e800b00f2001c04f800f01f60004004803900310026008800300161bec03c8007013e0234004800f01f6003420380b511b1003e0298003001601e4003809f0df60044007808d0026195403c84df059a29bc016400f801e004400c400f803e000c04e8011001e02f2003c0bd003a004430b8011004200a401380330106008c04080a101aa014c00f854d0786001c09184f6804f0044004401d8022002401080330102020c050800b000601e400f809d0022035400c80bb0052047c00e8055077a01f41fd84890786008e05780008043002c00f8003013a00440e58019001f008c05d400b802204ba001c011025e004c05985c10022002400c80bd01760004033803d000600840cc81cb0016009c00781f5005300fc1c983871691009e23e8217030604aa005c0110026006405e80bb000600840cc81cb0b82000400485bf1c6e00ec0578028800701040298013017602f403385c10002004400c800901a202cc05f85bf0146000c00f821d1c6e1cec67b80810076009c0b184ab0016010c1a2819903960b0c015844b1092211401a884c8087014c068801101aa007c46d88671882176438c80610e4a144434884490232217a020c0130b82000405d80bd0022006400480b30b7e007c0e481c703320d14010821d1c6e00ec423802b83ea00a6015803e80470664010c13b025204cc00e80f90c25004e03680118022014c1a180490239004606a8033008a014c05e80bb00220f14010805703a203442974011808a02f41e3801f002602742e180bb0092014c20783fb002206142d34013817a03540198041008a004c0248053003e010c36783c50046031c01440438176007c20b80430041010602980d100820042022c05301a2022a021c055027d00ae1c9802a807f2d2c1cf8c54806300c401f811f17a60e745ed403f97f60e745fa403d87be00ea01cc0eb0112003405b402b87aa0e1c5b4402781c6266c46d402182b2009c03e812c803f007c010801b01ea069404a4021803e00ac010801b05a6007c04980790a520fec0a181cd0d3e0542010c2d30072010c01040398072007c0a7815101da15fc06180e9007e016c09a40398072007c0a781510186012c06a803d01ba011201ec0e9007e00f409a8d1d03a5008600f8151029e036c0258021009a02c40924039803e053c0858151009a04d42208047018a10f4084804b01aa030406f80dd0466056c027803906263a440eb404f803e013409a8d6503a9) (q (ReplayFast.packedGroup 2 0x400387f4800703540008003016603c400380ab018209a400d829f08ea0b34086811301c1000e06a800100120ad4003801b000608743ee80fd089617f40a680d10fb5000e00080070fea03bc00482b504fa001422880030299002600087e8800f035406b400580021fba001c6e3000300040088053003e) (ReplayFast.packedGroup 1 0x18001027a1fb2001c00100061f9c00081010fd2000400d87d50002006c003800502023a7419280ef002a002415f80010191002621d8884800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21216 : (runProg 6 (evenMask 217) (s21216,get4 s21216 0) p21216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h36 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21216 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4814 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1120,Z6172,Z1120,Z1120⟩,⟨Z2150,(R Z7400 u80 80),Z2150,Z2150⟩,(R u107 Z3045 107)⟩,⟨⟨Z286,(R (R Z5064 u14 14) u78 78),Z286,Z286⟩,⟨Z1363,Z6434,Z1363,Z1363⟩,⟨(R u109 Z2323 109),(R Z7680 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3422⟩,⟨⟨Z543,Z5215,Z543,Z543⟩,⟨(R u93 Z1499 93),Z6676,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2550 113),Z3821⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5678,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z6864 u68 68),Z1765,Z1765⟩,Z2787,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4907 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,Z6244,Z1172,Z1172⟩,⟨Z2180,(R Z7444 u80 80),Z2180,Z2180⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z328,(R (R Z5102 u14 14) u78 78),Z328,Z328⟩,⟨Z1408,(R Z6484 u88 88),Z1408,Z1408⟩,⟨(R u109 Z2361 109),Z7735,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3527⟩,⟨⟨Z567,Z5266,Z567,Z567⟩,⟨(R u29 Z1555 29),(R Z6758 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2591 49),Z3877⟩,⟨⟨(R u84 Z923 84),(R (R Z5970 u68 68) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u36 Z1832 36),(R Z6973 u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R Z2836 u103 103),Z4342⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4933,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1260 29),(R Z6312 u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u107 Z2235 107),(R Z7481 u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5125 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1440,Z6546,Z1440,Z1440⟩,⟨(R (R Z2483 u80 80) u104 104),Z7782,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3574⟩,⟨⟨Z594,Z5445,Z594,Z594⟩,⟨Z1606,(R (R Z6787 u68 68) u80 80),Z1606,Z1606⟩,(R u49 Z2682 49),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z982,(R Z6008 u68 68),Z982,Z982⟩,⟨Z1957,(R Z7195 u80 80),Z1957,Z1957⟩,Z2877,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4994 u103 103),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1330,Z6378,Z1330,Z1330⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7565 u64 64),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3319⟩,⟨⟨(R Z506 u78 78),(R (R Z5160 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6592,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2513 113),(R Z7839 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3704⟩,⟨⟨Z747,(R Z5551 u103 103),Z747,Z747⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6839 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2768,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2032 40),(R Z7286 u64 64),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2978,(R (R (R Z4753 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4830 u8 8) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),(R Z6186 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2157,(R Z7421 u80 80),Z2157,Z2157⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z295 u78 78),(R (R Z5069 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,(R Z6454 u88 88),Z1375,Z1375⟩,⟨(R u109 Z2328 109),(R (R Z7686 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨(R u107 Z547 107),(R Z5227 u103 103),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1504 29),Z6696,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2554 113),Z3829⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5733,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1820 36),(R Z6874 u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u63 Z2796 63),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4912 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1197 u88 88),Z6256,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,(R Z7450 u80 80),Z2185,Z2185⟩,Z3158⟩,⟨⟨Z334,(R (R (R Z5107 u14 14) u78 78) u103 103),Z334,Z334⟩,⟨Z1412,Z6494,Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R Z7740 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3538⟩,⟨⟨Z571,(R Z5285 u103 103),Z571,Z571⟩,⟨(R u29 Z1565 29),(R (R Z6767 u68 68) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨Z934,(R Z5980 u68 68),Z934,Z934⟩,⟨(R u40 (R u36 Z1836 36) 40),Z7022,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,Z2840,Z4364⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4959,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z6330 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2241 107),(R Z7486 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5131 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,Z6554,Z1445,Z1445⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7795 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3593⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z5473 u103 103),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R Z1628 u64 64),(R Z6796 u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2719 113),Z4074⟩,⟨⟨(R u84 Z1024 84),(R Z6016 u68 68),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1971 u104 104),(R (R Z7201 u64 64) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2921 113),Z4596⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,Z6396,Z1344,Z1344⟩,⟨(R u45 Z2305 45),Z7625,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3333⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),Z6630,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z7846,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩,⟨⟨(R Z771 u80 80),(R Z5564 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6844 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2774,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z1095,Z6106,Z1095,Z1095⟩,⟨(R u40 Z2038 40),(R Z7300 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2990,(R (R (R Z4757 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4847 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z6210,Z1148,Z1148⟩,⟨Z2166,(R (R Z7432 u80 80) u88 88),Z2166,Z2166⟩,(R u60 Z3066 60)⟩,⟨⟨Z300,(R (R Z5090 u14 14) u78 78),Z300,Z300⟩,⟨Z1382,(R Z6468 u88 88),Z1382,Z1382⟩,⟨(R u45 Z2332 45),Z7712,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3489⟩,⟨⟨(R u107 Z554 107),Z5235,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1527 93),(R Z6726 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨(R Z904 u20 20),(R Z5794 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z6882 u64 64) u68 68),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u63 Z2804 63),Z4246⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4917 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z6278,Z1203,Z1203⟩,⟨(R u107 Z2217 107),(R Z7455 u80 80),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z5113 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 Z1417 60),Z6514,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7754,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3546⟩,⟨⟨Z576,Z5308,Z576,Z576⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6772 u68 68),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2615 113),Z3886⟩,⟨⟨(R Z960 u20 20),(R Z5988 u68 68),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1905 109),Z7165,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2847,Z4402⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4971 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,Z6352,Z1307,Z1307⟩,⟨(R u60 Z2258 60),(R Z7505 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3310⟩,⟨⟨Z459,(R (R Z5139 u14 14) u78 78),Z459,Z459⟩,⟨(R u84 Z1453 84),Z6574,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2505 49),Z7821,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z5484 u103 103),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1632 u64 64),(R Z6808 u68 68),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2748,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z6026 u64 64) u68 68),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1975,Z7252,Z1975,Z1975⟩,(R u113 Z2939 113),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5029 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,Z6412,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R Z7637 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨Z518,(R (R Z5174 u14 14) u78 78),Z518,Z518⟩,⟨(R u93 Z1491 93),Z6640,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,(R Z7850 u64 64),Z2522,Z2522⟩,Z3762⟩,⟨⟨Z776,Z5601,Z776,Z776⟩,⟨(R u36 Z1723 36),(R Z6849 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2778,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨Z1102,Z6130,Z1102,Z1102⟩,⟨(R u40 (R u36 Z2047 36) 40),Z7353,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R Z2994 u124 124),(R (R (R Z4763 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4881 u8 8) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z6234 u80 80),Z1161,Z1161⟩,⟨Z2176,(R Z7439 u80 80),Z2176,Z2176⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z321 u8 8),(R (R Z5095 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1394,(R Z6476 u88 88),Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z7721,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩,⟨⟨(R u107 Z558 107),(R Z5250 u103 103),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1533 93),(R Z6753 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2586 49),Z3873⟩,⟨⟨Z908,(R Z5958 u68 68),Z908,Z908⟩,⟨(R u36 Z1828 36),(R Z6944 u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2817,Z4334⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4928,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z6300 u80 80),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u107 Z2224 107),(R (R Z7473 u64 64) u80 80),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3204⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z5119 u14 14) u78 78) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1425,(R Z6532 u64 64),Z1425,Z1425⟩,⟨(R Z2458 u64 64),Z7776,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3559⟩,⟨⟨Z580,Z5434,Z580,Z580⟩,⟨(R u93 Z1590 93),(R (R Z6782 u68 68) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u60 (R u36 Z2645 36) 60),(R Z3993 u8 8)⟩,⟨⟨(R u84 Z970 84),(R Z5996 u68 68),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1936 40),Z7183,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2862 u64 64),(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4979,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z6362,Z1322,Z1322⟩,⟨(R u107 Z2269 107),Z7547,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3314 u127 127)⟩,⟨⟨Z495,(R (R Z5144 u14 14) u78 78),Z495,Z495⟩,⟨(R u29 Z1469 29),Z6584,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),Z7830,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5524 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),(R (R Z6825 u68 68) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2754,(R (R Z4137 u14 14) u78 78)⟩,⟨⟨Z1042,Z6046,Z1042,Z1042⟩,⟨(R u40 Z1987 40),Z7278,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u60 Z2958 60),(R (R Z4743 u8 8) u103 103)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5059 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1358,Z6426,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z7648 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3373⟩,⟨⟨(R Z536 u43 43),(R (R Z5188 u14 14) u78 78),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u93 Z1495 93),Z6660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2529 49),Z3773⟩,⟨⟨Z796,Z5620,Z796,Z796⟩,⟨(R Z1760 u100 100),(R Z6853 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2783,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1114,Z6150,Z1114,Z1114⟩,⟨(R u109 (R u107 Z2121 107) 109),Z7383,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,Z2999,(R (R Z4776 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4818 u8 8) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1131,(R Z6174 u80 80),Z1131,Z1131⟩,⟨Z2151,(R Z7406 u80 80),Z2151,Z2151⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z289,(R (R (R Z5065 u14 14) u78 78) u103 103),Z289,Z289⟩,⟨Z1368,Z6436,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R Z7683 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3424⟩,⟨⟨Z544,Z5217,Z544,Z544⟩,⟨Z1500,Z6678,Z1500,Z1500⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5680 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u43 43),(R Z6866 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u63 Z2789 63),(R (R Z4175 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4908 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1174,(R Z6246 u88 88),Z1174,Z1174⟩,⟨Z2182,(R Z7446 u80 80),Z2182,Z2182⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z329,(R (R Z5103 u14 14) u78 78),Z329,Z329⟩,⟨Z1409,(R Z6486 u88 88),Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z7736,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3528⟩,⟨⟨Z568,(R Z5277 u103 103),Z568,Z568⟩,⟨(R u29 Z1556 29),(R Z6759 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨(R u84 Z924 84),(R Z5974 u68 68),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u36 Z1833 36),(R Z6975 u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2837 u103 103) u127 127),Z4350⟩⟩,⟨⟨⟨Z88,Z4935,Z88,Z88⟩,⟨(R u29 Z1261 29),(R Z6314 u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u107 Z2236 107),(R (R Z7482 u64 64) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5127 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z6548,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2484 u80 80),(R Z7786 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3575⟩,⟨⟨Z601,Z5449,Z601,Z601⟩,⟨Z1611,(R (R Z6788 u68 68) u80 80),Z1611,Z1611⟩,(R u113 Z2708 113),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z988,(R Z6010 u68 68),Z988,Z988⟩,⟨Z1960,(R Z7197 u80 80),Z1960,Z1960⟩,(R (R Z2889 u88 88) u104 104),Z4494⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4997,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z6382,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z7576 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3320⟩,⟨⟨(R Z507 u78 78),(R (R Z5161 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1484 93),Z6596,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z7840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩,⟨⟨Z748,(R Z5559 u103 103),Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6841 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2769,(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),Z6078,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2033 40),(R Z7291 u64 64),(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2979,(R (R (R Z4754 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4831 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),(R Z6188 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2160,(R (R Z7423 u80 80) u88 88),Z2160,Z2160⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z297 u78 78),(R (R Z5071 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1376,(R Z6458 u88 88),Z1376,Z1376⟩,⟨Z2329,Z7688,Z2329,Z2329⟩,Z3463⟩,⟨⟨(R u107 Z548 107),Z5230,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1505 29),(R Z6698 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨Z883,Z5736,Z883,Z883⟩,⟨(R u36 Z1821 36),(R Z6875 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2797,Z4202⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1198 u88 88),Z6258,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,(R Z7451 u80 80),Z2186,Z2186⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z347,(R (R Z5108 u14 14) u78 78),Z347,Z347⟩,⟨Z1413,Z6496,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7748,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3540⟩,⟨⟨Z572,(R Z5287 u103 103),Z572,Z572⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6768 u68 68),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2612 113),Z3883⟩,⟨⟨Z936,(R (R Z5982 u68 68) u88 88),Z936,Z936⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7030 u64 64),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u40 Z2843 40),Z4370⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4961,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z6336 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,(R (R Z7487 u64 64) u80 80),Z2242,Z2242⟩,Z3304⟩,⟨⟨(R u65 Z447 65),(R (R Z5133 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1447 84),Z6562,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2490 49),(R Z7796 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3595⟩,⟨⟨(R Z614 u80 80),Z5476,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1629 u64 64),(R Z6797 u68 68),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2731,(R Z4090 u103 103)⟩,⟨⟨(R u84 Z1030 84),(R Z6020 u68 68),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1972 u104 104),(R Z7214 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2927 113),Z4608⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5010,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R Z6402 u88 88),Z1347,Z1347⟩,⟨(R (R u45 Z2312 45) u61 61),Z7630,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3335⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),Z6634,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),(R Z7847 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩,⟨⟨(R Z772 u80 80),Z5568,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6845 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2775,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z1096,Z6118,Z1096,Z1096⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z7302 u80 80),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,Z2991,(R (R (R Z4759 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4851 u8 8) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z6212,Z1154,Z1154⟩,⟨Z2170,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2170,Z2170⟩,(R u60 Z3067 60)⟩,⟨⟨Z314,(R (R Z5091 u14 14) u78 78),Z314,Z314⟩,⟨Z1383,(R Z6470 u88 88),Z1383,Z1383⟩,⟨(R u45 Z2334 45),Z7715,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3491⟩,⟨⟨Z555,Z5240,Z555,Z555⟩,⟨(R u93 Z1528 93),(R Z6743 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2574,Z3864⟩,⟨⟨(R Z905 u20 20),(R Z5830 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6916 u64 64),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u63 Z2805 63),Z4314⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4919 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1205,Z6280,Z1205,Z1205⟩,⟨(R u107 Z2218 107),(R Z7459 u80 80),(R u107 Z2218 107),(R u107 Z2218 107)⟩,(R Z3183 u61 61)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5115 u14 14) u78 78),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1419,Z6518,Z1419,Z1419⟩,⟨(R u109 Z2412 109),Z7761,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3547⟩,⟨⟨Z577,Z5419,Z577,Z577⟩,⟨(R u93 Z1580 93),(R Z6773 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2616 113),(R (R (R Z3978 u8 8) u14 14) u78 78)⟩,⟨⟨(R u84 Z967 84),(R Z5990 u68 68),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 Z1906 109),(R Z7173 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u40 Z2850 40),Z4406⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4972,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1309,(R Z6354 u88 88),Z1309,Z1309⟩,⟨(R u60 (R u36 Z2259 36) 60),Z7520,(R u60 (R u36 Z2259 36) 60),(R u60 (R u36 Z2259 36) 60)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z475,(R (R (R Z5140 u14 14) u78 78) u103 103),Z475,Z475⟩,⟨(R u84 Z1456 84),Z6578,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2506 113),Z7823,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5486 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1639,(R Z6813 u68 68),Z1639,Z1639⟩,Z2749,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R (R Z6028 u64 64) u68 68),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1976 u104 104),Z7254,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2942,Z4716⟩⟩,⟨⟨⟨Z244,(R Z5034 u103 103),Z244,Z244⟩,⟨Z1355,Z6414,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R Z7639 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩,⟨⟨Z524,(R (R Z5176 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1492 93),(R Z6652 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),(R Z7851 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨Z783,Z5603,Z783,Z783⟩,⟨Z1755,(R Z6850 u68 68),Z1755,Z1755⟩,Z2780,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z1107,Z6134,Z1107,Z1107⟩,⟨(R Z2107 u43 43),Z7357,(R Z2107 u43 43),(R Z2107 u43 43)⟩,(R Z2995 u124 124),(R (R (R Z4764 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4887 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z6236 u80 80),Z1167,Z1167⟩,⟨Z2177,(R Z7440 u80 80),Z2177,Z2177⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z323 u8 8),(R (R Z5097 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1396,(R Z6477 u88 88),Z1396,Z1396⟩,⟨(R u109 Z2357 109),Z7725,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3503⟩,⟨⟨Z559,Z5253,Z559,Z559⟩,⟨(R u93 Z1535 93),(R Z6754 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2587 49),Z3874⟩,⟨⟨(R u84 Z920 84),(R Z5962 u68 68),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R Z6945 u64 64) u80 80),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,Z2820,Z4336⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4929 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z6302 u80 80) u88 88),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u107 Z2225 107),(R Z7477 u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3207⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z5120 u14 14) u78 78),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),Z6534,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2467,Z7777,Z2467,Z2467⟩,Z3564⟩,⟨⟨Z582,Z5438,Z582,Z582⟩,⟨(R u93 Z1591 93),(R (R Z6783 u68 68) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u84 Z2661 84),(R Z3995 u8 8)⟩,⟨⟨(R u84 Z971 84),(R Z6002 u68 68),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1937 40),Z7185,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2867,Z4450⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z6366,Z1327,Z1327⟩,⟨(R u107 Z2272 107),Z7552,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z5146 u14 14) u78 78),Z499,Z499⟩,⟨(R u29 Z1470 29),Z6586,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R Z7831 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),(R (R (R Z6828 u64 64) u68 68) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2756,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z6050,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1993,Z7280,Z1993,Z1993⟩,(R u60 Z2959 60),(R Z4744 u8 8)⟩⟩,⟨⟨⟨Z276,(R (R Z5060 u14 14) u78 78),Z276,Z276⟩,⟨Z1359,Z6428,Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R Z7655 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3375⟩,⟨⟨Z539,Z5210,Z539,Z539⟩,⟨(R u93 Z1496 93),Z6662,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2531 49),Z3774⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u100 100),(R Z6854 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2784,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨Z1116,Z6154,Z1116,Z1116⟩,⟨(R u109 (R u107 Z2122 107) 109),Z7385,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u63 (R u60 Z3000 60) 63),(R Z4801 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4822 u8 8),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1140,Z6178,Z1140,Z1140⟩,⟨Z2152,(R Z7409 u80 80),Z2152,Z2152⟩,(R u60 Z3054 60)⟩,⟨⟨Z292,(R (R Z5066 u14 14) u78 78),Z292,Z292⟩,⟨Z1369,Z6440,Z1369,Z1369⟩,⟨(R u109 Z2325 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3427⟩,⟨⟨(R u107 Z545 107),Z5222,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1501 29),Z6681,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2552 113),Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5682 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6868 u64 64) u68 68),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u63 Z2792 63),(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4909 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),(R Z6248 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,(R Z7447 u80 80),Z2183,Z2183⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z331,(R (R Z5104 u14 14) u78 78),Z331,Z331⟩,⟨Z1410,(R Z6488 u88 88),Z1410,Z1410⟩,⟨(R u45 Z2384 45),Z7737,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3531⟩,⟨⟨Z569,Z5278,Z569,Z569⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6764 u68 68) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨Z926,(R Z5976 u68 68),Z926,Z926⟩,⟨(R u36 Z1834 36),Z7004,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2838 u103 103) u127 127),Z4356⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4954,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,(R Z6316 u80 80),Z1278,Z1278⟩,⟨(R u107 Z2237 107),(R Z7484 u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5129 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1442,Z6550,Z1442,Z1442⟩,⟨(R (R Z2485 u80 80) u104 104),Z7789,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3589⟩,⟨⟨Z607,Z5450,Z607,Z607⟩,⟨Z1623,(R (R Z6791 u68 68) u80 80),Z1623,Z1623⟩,(R u113 Z2713 113),Z4062⟩,⟨⟨(R u84 Z1017 84),(R Z6012 u68 68),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1968,(R Z7199 u80 80),Z1968,Z1968⟩,(R (R Z2890 u88 88) u104 104),Z4498⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5004 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1342,Z6386,Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z7592,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3325⟩,⟨⟨(R Z508 u78 78),(R (R Z5163 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1485 93),(R Z6598 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z7844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨Z750,(R Z5561 u103 103),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6842 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2772,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),Z6082,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z7292 u64 64),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,Z2982,(R (R (R Z4755 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4836 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),Z6194,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2162,(R (R Z7429 u80 80) u88 88),Z2162,Z2162⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z298 u78 78),(R (R Z5088 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1378,(R Z6460 u88 88),Z1378,Z1378⟩,⟨(R u45 Z2330 45),Z7695,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨Z550,Z5231,Z550,Z550⟩,⟨(R u29 Z1507 29),(R Z6708 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2556 113),Z3854⟩,⟨⟨Z900,(R Z5789 u103 103),Z900,Z900⟩,⟨(R u36 Z1822 36),(R Z6876 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z2801 63),Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4914 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),Z6270,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,(R (R Z7452 u64 64) u80 80),Z2187,Z2187⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z350 u103 103),(R (R Z5110 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1414,Z6500,Z1414,Z1414⟩,⟨(R u45 Z2397 45),Z7749,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3542⟩,⟨⟨Z573,(R Z5290 u103 103),Z573,Z573⟩,⟨(R u29 Z1567 29),(R Z6769 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨(R Z957 u20 20),(R (R Z5984 u68 68) u88 88),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u36 Z1838 36),(R Z7080 u80 80),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2844,Z4374⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4964,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),(R Z6344 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2254 60),(R (R Z7488 u64 64) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3305⟩,⟨⟨(R u65 Z452 65),(R (R Z5134 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1450 84),(R Z6566 u64 64),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2492 49),Z7818,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3596⟩,⟨⟨(R Z615 u68 68),(R Z5481 u103 103),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1630 u64 64),(R Z6801 u68 68),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2734,Z4114⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z6022 u68 68),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z7237 u64 64) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2928 113),Z4616⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5021 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,(R Z6404 u88 88),Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R Z7631 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩,⟨⟨Z512,(R (R (R Z5170 u14 14) u78 78) u103 103),Z512,Z512⟩,⟨(R u93 Z1489 93),Z6636,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R Z7848 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3758⟩,⟨⟨(R Z773 u80 80),Z5587,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6846 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2776,(R (R (R Z4157 u14 14) u78 78) u103 103)⟩,⟨⟨Z1098,(R Z6122 u88 88),Z1098,Z1098⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z7305 u80 80),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,Z2992,(R (R (R (R Z4760 u8 8) u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4868 u8 8) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,Z6214,Z1155,Z1155⟩,⟨Z2171,(R Z7434 u80 80),Z2171,Z2171⟩,(R u60 Z3068 60)⟩,⟨⟨Z317,(R (R Z5093 u14 14) u78 78),Z317,Z317⟩,⟨Z1384,(R Z6472 u88 88),Z1384,Z1384⟩,⟨(R u45 Z2335 45),Z7716,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3498⟩,⟨⟨(R u107 Z556 107),Z5242,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1530 93),(R Z6748 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2575,Z3866⟩,⟨⟨(R Z906 u20 20),Z5848,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u36 Z1826 36),(R Z6935 u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u63 Z2807 63),Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4922,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,(R Z6292 u64 64),Z1210,Z1210⟩,⟨(R u107 Z2219 107),(R (R Z7460 u64 64) u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3195⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z5116 u14 14) u78 78),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u60 Z1420 60),Z6525,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7762 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3550⟩,⟨⟨Z578,Z5426,Z578,Z578⟩,⟨(R u93 Z1581 93),(R Z6774 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2617 113),(R (R (R Z3980 u8 8) u14 14) u78 78)⟩,⟨⟨(R u84 Z968 84),(R Z5992 u68 68),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1920 u103 103),Z7177,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2853,Z4414⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4974,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1316,(R Z6356 u88 88),Z1316,Z1316⟩,⟨(R u60 Z2261 60),Z7522,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z488,(R (R Z5141 u14 14) u78 78),Z488,Z488⟩,⟨(R Z1462 u124 124),Z6580,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2507 113),Z7825,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5512,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1645,(R (R Z6819 u68 68) u88 88),Z1645,Z1645⟩,Z2750,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z6030,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u40 Z1983 40),(R Z7256 u64 64),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2946,(R (R (R Z4733 u8 8) u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z5040,Z247,Z247⟩,⟨Z1356,Z6416,Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R Z7641 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3355⟩,⟨⟨Z533,(R (R Z5183 u14 14) u78 78),Z533,Z533⟩,⟨(R u93 Z1493 93),Z6654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R Z7852 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩,⟨⟨Z784,Z5606,Z784,Z784⟩,⟨Z1756,(R Z6851 u68 68),Z1756,Z1756⟩,Z2781,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z1108,Z6142,Z1108,Z1108⟩,⟨(R u109 (R u107 Z2110 107) 109),Z7359,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R Z2996 u124 124),(R (R (R Z4766 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4904 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1169,Z6238,Z1169,Z1169⟩,⟨Z2178,(R Z7442 u80 80),Z2178,Z2178⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z324 u8 8),(R (R Z5098 u14 14) u78 78),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1406,(R Z6478 u88 88),Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z7730,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3505⟩,⟨⟨Z565,Z5256,Z565,Z565⟩,⟨Z1553,(R Z6755 u68 68),Z1553,Z1553⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨(R u84 Z921 84),(R Z5966 u68 68),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6950,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R (R Z2834 u103 103) u127 127),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4930,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R Z6304 u80 80) u88 88),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R (R Z7478 u64 64) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3208⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z5122 u14 14) u78 78),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1429 60),Z6536,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2473,Z7779,Z2473,Z2473⟩,Z3566⟩,⟨⟨Z583,Z5439,Z583,Z583⟩,⟨(R u93 Z1593 93),(R (R Z6784 u68 68) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u84 Z2667 84),(R Z4004 u8 8)⟩,⟨⟨Z979,(R Z6004 u68 68),Z979,Z979⟩,⟨(R u40 Z1940 40),(R Z7191 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2868,Z4454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4986,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,Z6368,Z1328,Z1328⟩,⟨(R u107 Z2275 107),(R Z7556 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3316 u124 124)⟩,⟨⟨Z500,(R (R (R Z5157 u14 14) u78 78) u103 103),Z500,Z500⟩,⟨(R u29 Z1473 29),Z6588,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),Z7835,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨Z724,Z5528,Z724,Z724⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6829 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2757,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z6054 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1996,Z7284,Z1996,Z1996⟩,(R u60 Z2962 60),(R Z4749 u8 8)⟩⟩,⟨⟨⟨Z277,(R (R Z5061 u14 14) u78 78),Z277,Z277⟩,⟨Z1360,Z6430,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z7668 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3382⟩,⟨⟨Z541,Z5213,Z541,Z541⟩,⟨(R u93 Z1497 93),(R Z6672 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),Z3811⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5658,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u100 100),(R (R Z6855 u64 64) u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2785,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z1117,Z6156,Z1117,Z1117⟩,⟨Z2136,Z7390,Z2136,Z2136⟩,(R u63 (R u60 Z3006 60) 63),(R Z4804 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4824 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),Z6184,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,(R (R Z7410 u64 64) u80 80),Z2156,Z2156⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z5068 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1370,(R Z6448 u64 64),Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R Z7685 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨Z546,Z5223,Z546,Z546⟩,⟨(R u29 Z1502 29),Z6694,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),Z3826⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6869 u68 68),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u63 Z2795 63),(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4910 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1196 u88 88),Z6254,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,(R Z7448 u80 80),Z2184,Z2184⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z332,(R (R Z5106 u14 14) u78 78),Z332,Z332⟩,⟨Z1411,(R (R Z6490 u64 64) u88 88),Z1411,Z1411⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7738,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3536⟩,⟨⟨Z570,Z5283,Z570,Z570⟩,⟨(R u29 Z1564 29),(R Z6765 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨Z927,(R Z5978 u68 68),Z927,Z927⟩,⟨(R u40 (R u36 Z1835 36) 40),Z7017,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R (R Z2839 u103 103) u127 127),Z4362⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4955,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z6328 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2238 107),(R (R Z7485 u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),Z6552,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7790 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3591⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5460,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1627,(R (R (R Z6792 u64 64) u68 68) u80 80),Z1627,Z1627⟩,(R u113 Z2714 113),Z4070⟩,⟨⟨(R u84 Z1019 84),(R Z6014 u68 68),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1969,(R Z7200 u80 80),Z1969,Z1969⟩,(R (R Z2892 u88 88) u104 104),Z4506⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z6388,Z1343,Z1343⟩,⟨(R u45 Z2301 45),Z7618,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3331⟩,⟨⟨Z509,(R (R (R Z5165 u14 14) u78 78) u103 103),Z509,Z509⟩,⟨(R u93 Z1486 93),(R Z6600 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),(R Z7845 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨Z767,(R Z5562 u103 103),Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6843 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2773,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z1091,Z6086,Z1091,Z1091⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z7296 u80 80),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,Z2989,(R (R (R Z4756 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4841 u8 8) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),Z6198,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2164,(R (R Z7430 u80 80) u88 88),Z2164,Z2164⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z299 u78 78),(R (R Z5089 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1380,(R Z6466 u88 88),Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R Z7696 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩,⟨⟨(R u107 Z551 107),Z5233,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1509 29),(R Z6712 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2557 113),Z3860⟩,⟨⟨Z901,(R Z5792 u103 103),Z901,Z901⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z6877 u64 64) u68 68),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u63 Z2802 63),Z4234⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4916 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z6274,Z1200,Z1200⟩,⟨Z2188,(R Z7454 u80 80),Z2188,Z2188⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z351 u103 103),(R (R Z5111 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1416,Z6512,Z1416,Z1416⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7751,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3545⟩,⟨⟨Z574,Z5296,Z574,Z574⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6770 u68 68),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨(R Z959 u20 20),(R Z5986 u68 68),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),(R Z7127 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u40 Z2846 40),Z4375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4970,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,(R (R Z6346 u64 64) u80 80),Z1304,Z1304⟩,⟨(R u60 (R u36 Z2256 36) 60),(R Z7503 u88 88),(R u60 (R u36 Z2256 36) 60),(R u60 (R u36 Z2256 36) 60)⟩,Z3306⟩,⟨⟨Z455,(R (R Z5136 u14 14) u78 78),Z455,Z455⟩,⟨Z1451,(R Z6568 u64 64),Z1451,Z1451⟩,⟨(R u49 Z2497 49),Z7820,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3613⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z5483 u103 103),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1631 u64 64),(R (R Z6805 u64 64) u68 68),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2743,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z6024 u68 68),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1974 u104 104),Z7248,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2933 113),(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5027,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,Z6410,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z7634 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z513,(R (R Z5173 u14 14) u78 78),Z513,Z513⟩,⟨(R u93 Z1490 93),Z6638,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),Z7849,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩,⟨⟨(R Z774 u80 80),Z5593,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6847 u64 64) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2777,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z1099,Z6126,Z1099,Z1099⟩,⟨(R u40 Z2044 40),(R Z7332 u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2993 u124 124),(R (R (R Z4761 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4876 u8 8) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,(R Z6232 u64 64),Z1158,Z1158⟩,⟨Z2175,(R Z7438 u80 80),Z2175,Z2175⟩,(R u60 Z3072 60)⟩,⟨⟨Z320,(R (R (R Z5094 u14 14) u78 78) u103 103),Z320,Z320⟩,⟨Z1385,(R Z6474 u88 88),Z1385,Z1385⟩,⟨(R u45 Z2337 45),Z7720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3500⟩,⟨⟨(R u107 Z557 107),Z5245,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1531 93),(R (R Z6749 u68 68) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨(R Z907 u20 20),(R Z5954 u68 68),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u36 Z1827 36),(R Z6942 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2810,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4923,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1216,(R Z6294 u80 80),Z1216,Z1216⟩,⟨(R u107 Z2223 107),(R Z7472 u80 80),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3198⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z5118 u14 14) u78 78),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u60 Z1423 60),(R Z6530 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2435,(R Z7767 u64 64),Z2435,Z2435⟩,Z3555⟩,⟨⟨Z579,Z5427,Z579,Z579⟩,⟨(R u93 Z1582 93),(R Z6776 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2628,(R Z3990 u8 8)⟩,⟨⟨(R u84 Z969 84),(R Z5994 u68 68),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1924,Z7181,Z1924,Z1924⟩,(R u40 Z2856 40),Z4422⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4977,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,Z6358,Z1321,Z1321⟩,⟨(R u60 (R u36 Z2262 36) 60),Z7534,(R u60 (R u36 Z2262 36) 60),(R u60 (R u36 Z2262 36) 60)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z489,(R (R Z5143 u14 14) u78 78),Z489,Z489⟩,⟨(R u29 Z1468 29),Z6582,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R Z7826 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5523,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6820 u68 68) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2752,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z6034,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R u40 Z1984 40),Z7259,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u60 Z2957 60),(R Z4737 u8 8)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5058 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,Z6424,Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R Z7643 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3357⟩,⟨⟨(R Z534 u43 43),(R (R Z5185 u14 14) u78 78),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u93 Z1494 93),Z6656,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2528 49),Z3771⟩,⟨⟨Z787,(R Z5617 u103 103),Z787,Z787⟩,⟨(R Z1759 u100 100),(R Z6852 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2782,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨Z1111,Z6146,Z1111,Z1111⟩,⟨(R u109 Z2116 109),Z7364,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124),(R Z4770 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4906 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1170,Z6240,Z1170,Z1170⟩,⟨Z2179,(R (R Z7443 u64 64) u80 80),Z2179,Z2179⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z325 u8 8),(R (R Z5100 u14 14) u78 78),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1407,(R Z6482 u88 88),Z1407,Z1407⟩,⟨(R u109 Z2360 109),Z7734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩,⟨⟨Z566,Z5263,Z566,Z566⟩,⟨(R u29 Z1554 29),(R Z6757 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2590 49),Z3876⟩,⟨⟨(R u84 Z922 84),(R Z5968 u68 68),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6952,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R Z2835 u127 127),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4932,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z6310 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2231 107),(R Z7479 u80 80),(R u107 Z2231 107),(R u107 Z2231 107)⟩,Z3209⟩,⟨⟨(R u1 Z408 1),(R (R Z5123 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1432 60),Z6542,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2482 u104 104),(R Z7781 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3572⟩,⟨⟨Z585,Z5443,Z585,Z585⟩,⟨(R Z1604 u127 127),(R (R Z6786 u68 68) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2675 u100 100) u124 124),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z980,(R Z6006 u68 68),Z980,Z980⟩,⟨Z1943,(R Z7192 u80 80),Z1943,Z1943⟩,Z2871,Z4462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4991,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z6376,Z1329,Z1329⟩,⟨Z2281,Z7559,Z2281,Z2281⟩,Z3317⟩,⟨⟨Z501,(R (R Z5158 u14 14) u78 78),Z501,Z501⟩,⟨(R u29 Z1477 29),Z6590,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),(R Z7836 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩,⟨⟨Z729,Z5537,Z729,Z729⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6830 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2763,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z7285,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,Z2965,(R (R (R Z4751 u8 8) u14 14) u78 78)⟩⟩,⟨⟨⟨Z285,(R (R Z5062 u14 14) u78 78),Z285,Z285⟩,⟨Z1362,Z6432,Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R (R Z7677 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3385⟩,⟨⟨(R u107 Z542 107),(R Z5214 u103 103),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1498 93),Z6674,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2549 113),Z3813⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R Z6863 u68 68),Z1763,Z1763⟩,Z2786,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z1119,Z6170,Z1119,Z1119⟩,⟨Z2144,(R (R Z7399 u80 80) u88 88),Z2144,Z2144⟩,(R u107 Z3041 107),(R (R Z4805 u8 8) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21216 ok21216)
