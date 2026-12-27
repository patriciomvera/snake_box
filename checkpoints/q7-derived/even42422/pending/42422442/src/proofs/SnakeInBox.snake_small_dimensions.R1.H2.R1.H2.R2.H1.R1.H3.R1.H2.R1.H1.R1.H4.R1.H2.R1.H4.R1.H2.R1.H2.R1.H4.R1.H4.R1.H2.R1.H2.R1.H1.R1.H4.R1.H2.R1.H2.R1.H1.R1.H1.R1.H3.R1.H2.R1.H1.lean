import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 57349) (lf 57349)) (node (lf 128104984289447) (lf 92369446043676) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 1062926485121253388) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1153052358839484472) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 810740302842593320) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 9371810772940340330536) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886871749) (lf 1071986461069115406) (lf 130305886871749) (lf 130305886871749)) (lf 131407344877742)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 7822338317239982850094) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 891820483057057824) (lf 117112149942421) (lf 117112149942421)) (lf 2089211)) (node (node (lf 120958896808084) (lf 9371900831738748370960) (lf 120958896808084) (lf 120958896808084)) (node (lf 1548349) (lf 9371900858127027437632) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1044931881714122790) (lf 15101304989) (lf 15101304989)) (lf 3359023))) (node (node (node (lf 1597579) (lf 3309943) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 7379508363183486566428) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 1153012773467504652) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 8781587036667273412678) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 11543273516) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 6376005647) (lf 891795194289324054) (lf 6376005647) (lf 6376005647)) (lf 16577880275)) (node (node (lf 117108525670533) (lf 1143997877900525584) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7822284277342989189172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1108015258624950304) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249067201)) (node (node (lf 1368227) (lf 819747501359153192) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 9371909871923351961676) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 9076843010646034153510) (lf 2089183) (lf 2089183)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 954870333050617872) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 7896071240443822080028) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 1153051256375050252) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 9076861061328427384936) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154239499) (lf 963875884313002048) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864357) (lf 105564659515436) (lf 64325255864357) (lf 64325255864357)) (node (lf 663569) (lf 828752495148040224) (lf 663569) (lf 663569)) (lf 69826975031351)) (node (node (lf 118207768879251) (lf 7527028265980833103888) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639145) (lf 123157382692916) (lf 12416639145) (lf 12416639145)) (node (lf 189121772027976) (lf 936845490522816548) (lf 189121772027976) (lf 189121772027976)) (lf 3260681)) (node (node (lf 8412526040113556504708) (lf 11678187566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010401) (lf 138004682096672) (lf 35738222010401) (lf 35738222010401)) (node (lf 827427) (lf 140750643134532) (lf 827427) (lf 827427)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 116559172534356) (lf 13355901063) (lf 13355901063)) (node (lf 34637770711055) (lf 123155772080156) (lf 34637770711055) (lf 34637770711055)) (node (lf 630859) (lf 130849265942542) (lf 630859) (lf 630859)) (lf 130307497500845)) (node (node (lf 114361021636748) (lf 13691543628) (lf 114361021636748) (lf 114361021636748)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 140748628738080) (lf 1728595) (lf 1728595)) (lf 16577896633)) (node (node (lf 101165338640532) (lf 7822239221555506102288) (lf 101165338640532) (lf 101165338640532)) (node (lf 516147) (lf 9371900852629469298742) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 7674737337554715590692) (lf 1827027) (lf 1827027)) (lf 3473693)) (node (node (lf 8486322024707295297670) (lf 1008916277895102536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 140749837393976) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 140753327489132) (lf 1990851) (lf 1990851)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 7084324429206577840156) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 1153003977374351372) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 8781541999571487998020) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 954870334661230632) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318524493969) (lf 109962437656616) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912724033677) (lf 738671705165398036) (lf 114912724033677) (lf 114912724033677)) (lf 7449976937)) (node (node (lf 99516071190675) (lf 17046683715) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 116559910174766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 1044943972181000224) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544902529118)) (node (node (lf 1818774) (lf 756690509506084892) (lf 1818774) (lf 1818774)) (node (lf 4094074925) (lf 139650862661696) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 140749300875302) (lf 1826911) (lf 1826911)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 8264952078723155656732) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 1044931879969292300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 8781713137456840015942) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 11678277678) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405331) (lf 7896017206044386557996) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054918) (lf 7674584207470803320854) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1675403390463279156)) (node (node (lf 7822122132367603810436) (lf 6715317483540607893520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 9371810779537410097204) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 1108019656671526944) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 29140078370853) (lf 954855490180513832) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9371909876321398472788) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600452128) (lf 1153051258119880742) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440961))) (node (node (node (lf 882795696851353733) (lf 9664225296) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 663625) (lf 1153056753933271052) (lf 663625) (lf 663625)) (node (lf 16040960235) (lf 1153056760375722092) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973581) (lf 13087801408) (lf 1140973581) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 7822338316140471222316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 1107975676205760544) (lf 5436448785) (lf 5436448785)) (lf 13798732086115580952630)) (node (node (lf 118207768879239) (lf 7084324422609508073488) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526453) (lf 7822284278442500816950) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1098975077108449316) (lf 761931) (lf 761931)) (lf 3260687)) (node (node (lf 88858040197222780681601030) (lf 900818891721736244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702560) (lf 138000521789476) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892581) (lf 140750777352262) (lf 1892581) (lf 1892581)) (lf 3457357))) (node (node (node (lf 4899086343) (lf 1597592) (lf 4899086343) (lf 4899086343)) (node (lf 11142328850567594852366) (lf 7895981175048344272936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 936838887815544846) (lf 1679437) (lf 1679437)) (lf 130307833036972)) (node (node (lf 5570207763) (lf 963886881576763476) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 8264961095818015064110) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 114361021104160) (lf 14295916691) (lf 14295916691)) (lf 17248985321)) (node (node (lf 221203) (lf 7527136352371890192400) (lf 221203) (lf 221203)) (node (lf 352283) (lf 9371954895824997842998) (lf 352283) (lf 352283)) (node (lf 2056403) (lf 8781587017975575740452) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 57727112241189) (lf 13691453516) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 1071971067906097179) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 8781532985775163473976) (lf 7315726437) (lf 7315726437)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 9371720694350722990108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412670170696942895236) (lf 1062926485121400844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8560226106682844512324) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 1144021519011135528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 116559507521576) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 1107966880112705556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 202317522370640)) (node (node (lf 117110136283283) (lf 774702708455473168) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 123156980039726) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1062963868517138464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 35736342732817) (lf 819740904289386524) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953559213) (lf 117661166649416) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 8781478932684030279718) (lf 778327) (lf 778327)) (lf 3178809))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (node (lf 11068316684945203691532) (lf 7822239228152575868956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528773) (lf 7305793435686459179020) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 8781713142954398154832) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 1008905283517022260) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 891809493309505558) (lf 5436448841) (lf 5436448841)) (lf 16443662549)) (node (node (lf 7822230220957885309060) (lf 7822122127965194256400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405154423445291048) (lf 7896125296833490157620) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1108007568553951382) (lf 7674593222366639472676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 918828892184739884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 139652339056726) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 936849889374634040) (lf 123709958095056) (lf 123709958095056)) (lf 3547567))) (node (node (node (lf 319495) (lf 107212853936156) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 8265060165114212745244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 91262015504398) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610)) (node (node (lf 44532435656719) (lf 963880284506996808) (lf 44532435656719) (lf 44532435656719)) (node (lf 99517816152213) (lf 9371864818334892130348) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 882796790993436704) (lf 114912724066449) (lf 114912724066449)) (lf 17114783927)) (node (node (lf 12282159239) (lf 7379481334988652527632) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 8265042165009354391606) (lf 106115288604825) (lf 106115288604825)) (node (lf 778267) (lf 7674674287159932289060) (lf 778267) (lf 778267)) (lf 3522835)) (node (node (lf 96218610196615) (lf 963870386016665654) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115557171377) (lf 140754334040102) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 140751448440912) (lf 1876131) (lf 1876131)) (lf 3457359))) (node (node (node (lf 9740205152083120275460) (lf 864780749122306076) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 131403519221927) (lf 98967321215016) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132727140365) (lf 114361021104142) (lf 51132727140365) (lf 51132727140365)) (lf 1040495)) (node (node (lf 12013723795) (lf 1144030866671910996) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7527136368864564609070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 882806686598234144) (lf 1744981) (lf 1744981)) (lf 140753999134952)) (node (node (lf 33537050976269) (lf 8265042144118633463824) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548459) (lf 109964048269376) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9076843009546522525732) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 3825541157) (lf 1144031963297857622) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 1108015258624950299) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 8781587028970692018232) (lf 7852630117) (lf 7852630117)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 7895990175650529263644) (lf 3154485291) (lf 3154485291)) (node (lf 5839052807) (lf 6789140486433576091660) (lf 5839052807) (lf 5839052807)) (node (lf 7047274535) (lf 9076861041537218084932) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 95118293049483) (lf 95118293049483)) (node (lf 797232803100295312) (lf 9371954888128416448552) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854107422429315212) (lf 9002758786880050085908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111830139851395719213236274)) (node (node (lf 99516071190661) (lf 918817896531591184) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667591) (lf 140751447654432) (lf 7986667591) (lf 7986667591)) (lf 9445881521099733975230)) (node (node (lf 1297089471455658000) (lf 963856092365504540) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12684992669) (lf 7896161338824648720460) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 8781541983078813581350) (lf 17114603743) (lf 17114603743)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 9371765730346996776988) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 598087) (lf 1153030365653811212) (lf 598087) (lf 598087)) (node (lf 7047028777) (lf 1153052360450097232) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980976582794) (lf 963877534855512118) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638579237) (lf 9371765739143089799212) (lf 31339638579237) (lf 31339638579237)) (node (lf 663625) (lf 1153035863883120662) (lf 663625) (lf 663625)) (lf 16443416757)) (node (node (lf 10256777044238822162438) (lf 6346436645261274316816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 116560312827956) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839167561) (lf 1153012775078117412) (lf 5839167561) (lf 5839167561)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 11543969836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564847) (lf 11812167712) (lf 1564847) (lf 1564847)) (node (lf 140752589652176) (lf 891820490170613828) (lf 140752589652176) (lf 140752589652176)) (lf 3260741))) (node (node (node (lf 2617434119) (lf 105564056256576) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114362699792580) (lf 108856349032462) (lf 114362699792580) (lf 114362699792580)) (lf 7315693613)) (node (node (lf 10035389081661512728588) (lf 13423370312) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 103916265447573) (lf 8265105209906579554348) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912656949392) (lf 1062940778772611104) (lf 114912656949392) (lf 114912656949392)) (lf 140204310192311)) (node (node (lf 101715094462613) (lf 7084360451406527102992) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084382990303170461848) (lf 8265060179407863906358) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827037) (lf 1153022670682914852) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 6715398561535624495238) (lf 954868684320047168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 869299194305118384) (lf 138004279984232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1108013063494090856) (lf 1892515) (lf 1892515)) (lf 3178841))) (node (node (node (lf 1006739467) (lf 1008895937198424092) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082866342) (lf 100066832859176) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 100344827939109294114947084) (lf 936849882931986446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773485231)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 105564793733166) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 1062950674377408544) (lf 7852433477) (lf 7852433477)) (lf 140753999036600)) (node (node (lf 85837127663780156267462668) (lf 8265060158517142978576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 112163071557696) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1153052357497307172) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 97318121824421) (lf 6715371533333206204444) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042086981) (lf 1130538762373087342) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 8781713129760258621496) (lf 7852564517) (lf 7852564517)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 128105521160359) (lf 9371702679952213475356) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 1071933684510212108) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1153055657374416952) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 819747502097350696) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751783085) (lf 7527172394363048755240) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 1108015258624950286) (lf 112713566560397) (lf 112713566560397)) (lf 139654017663150)) (node (node (lf 10182981059645083369476) (lf 15033983072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 112161863598126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 1044942872669356064) (lf 134704470319253) (lf 134704470319253)) (lf 2056435)) (node (node (lf 120958896808076) (lf 117657408552976) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362575925) (lf 117660629778496) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1062946280223637542) (lf 14832804045) (lf 14832804045)) (lf 3408175))) (node (node (node (lf 1335443) (lf 3342711) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 7527082315773431414812) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 828759097855115276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 9002947965552190685254) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 13087637548) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 936831191234117654) (lf 7449747471) (lf 7449747471)) (lf 16577880243)) (node (node (lf 117110136348821) (lf 6198808649475800924176) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7896071253637961613364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 140753326932000) (lf 135804116164807) (lf 135804116164807)) (lf 17248821441)) (node (node (lf 1400995) (lf 864783497632940072) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 123158993305676) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1153049059096592422) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 963877532305375248) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 598085) (lf 1153052355886694412) (lf 598085) (lf 598085)) (node (lf 15638241449) (lf 9076870070726705397868) (lf 15638241449) (lf 15638241449))) (node (node (lf 3154239495) (lf 1008911880586788928) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 882795691481792544) (lf 5436448841) (lf 5436448841)) (lf 13798732086116386390070)) (node (node (lf 10268893319) (lf 92368640737296) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 9371954894725486215220) (lf 12416639129) (lf 12416639129)) (node (lf 189122443133000) (lf 1044931881579905060) (lf 189122443133000) (lf 189122443133000)) (lf 3293449)) (node (node (lf 1368103) (lf 1144009973065302062) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568160) (lf 135247849324571) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 936857585956028486) (lf 942183) (lf 942183)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 123158389784672) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 135247849324558) (lf 15772262603) (lf 15772262603)) (lf 130307833233612)) (node (node (lf 13960085649) (lf 13690830915) (lf 13960085649) (lf 13960085649)) (node (lf 134702859460773) (lf 7084369475098456277038) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 101166881374240) (lf 5839167571) (lf 5839167571)) (lf 17249001705)) (node (node (lf 12349284502) (lf 100065222246416) (lf 12349284502) (lf 12349284502)) (node (lf 516139) (lf 117659958689846) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1153030367264423972) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 1384489) (lf 13423018056) (lf 1384489) (lf 1384489)) (node (lf 1153027620096901296) (lf 140754334187576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990819) (lf 140753461706862) (lf 1990819) (lf 1990819)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 7822194192156302082076) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172896167502018) (lf 96766418747404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 9002902928456405270596) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 963877533915988008) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783057) (lf 7896125290236420390952) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323533) (lf 747678904554356756) (lf 130306155323533) (lf 130306155323533)) (lf 7449976913)) (node (node (lf 117108257235091) (lf 17047249022) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 9371900848231422787630) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 1107994367903711264) (lf 990909030104334484) (lf 990909030104334484)) (lf 14093884496544902529086)) (node (node (lf 14899724438) (lf 774704908015599644) (lf 14899724438) (lf 14899724438)) (node (lf 4094074909) (lf 112163608428616) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 7231952430489609371686) (lf 6510338135) (lf 6510338135)) (lf 3391797))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 59926403964965) (lf 98966515908636) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 1062946278478807052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 9076861042636729712710) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 13087653934) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054862) (lf 8560027923010472411158) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1675403390463148084)) (node (node (lf 7822230220957885309074) (lf 7084252365015470014480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813353) (lf 109963242962996) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 140753998102560) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 29139809902597) (lf 963862689435271208) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575607) (lf 123159530176596) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 1153052357631524902) (lf 141302345490641) (lf 141302345490641)) (lf 3473729))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 9371846795140289593372) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047094345) (lf 81366008102926) (lf 7047094345) (lf 7047094345)) (node (lf 15906726059) (lf 1153055660998295662) (lf 15906726059) (lf 15906726059))) (node (node (lf 18143082831885) (lf 1144019869408149568) (lf 18143082831885) (lf 18143082831885)) (node (lf 93091568025198314593337364) (lf 7896125292435443646508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 140748494503968) (lf 6510223433) (lf 6510223433)) (lf 16577880279)) (node (node (lf 118209782161559) (lf 7822194185559232315408) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973658265) (lf 8265006136212335362102) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007709) (lf 1107982276363206692) (lf 1007709) (lf 1007709)) (lf 3375377)) (node (node (lf 88859811084653856798556166) (lf 963869286505037876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047669792) (lf 1130517866685792292) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925349) (lf 1044949474571255888) (lf 1925349) (lf 1925349)) (lf 3490125))) (node (node (node (lf 4899282961) (lf 139648178307139) (lf 4899282961) (lf 4899282961)) (node (lf 11142328850567594819598) (lf 94569274638376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921869) (lf 96768163627022) (lf 44535388921869) (lf 44535388921869)) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 14228414548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 100067235512366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 130853695766560) (lf 16309215443) (lf 16309215443)) (lf 17248985273)) (node (node (lf 221195) (lf 105562780467216) (lf 221195) (lf 221195)) (node (lf 94905178124558540946620442) (lf 139650191573046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 9002947946860493013028) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 3825541159) (lf 1144026465739718732) (lf 3825541159) (lf 3825541159)) (node (lf 680003) (lf 1071971068778758224) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1153029269094957112) (lf 7852597349) (lf 7852597349)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 1044936280432255142) (lf 6715398554930970476572) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8412670172895966150788) (lf 1107962482066194444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8781587035567761784900) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 783720904101576748) (lf 86321394720907) (lf 86321394720907)) (node (lf 106114751733905) (lf 9371900844932887904296) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117504253868195217548) (lf 792723704303091732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 202317522337872)) (node (node (lf 86321931657349) (lf 810731505474502672) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 9371954891426951331886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 1071971067906097184) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304358887615)) (node (node (lf 53328528777233) (lf 864776900563173404) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953559197) (lf 123158724870216) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 1153022670817132582) (lf 8523604055) (lf 8523604055)) (lf 3211577))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 7896026204447548293148) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416071) (lf 9076680866765797359628) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 9076861048134287851600) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 12080930868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 7896026213243641315372) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 1107982275423682582) (lf 6510223437) (lf 6510223437)) (lf 16443662517)) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 1405158271937331240) (lf 112162266251316) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1108003719927611542) (lf 8560036937906308562980) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3350935)) (node (node (lf 99517413531813) (lf 954857689203769388) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 139653010145376) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 1044936280431722552) (lf 140752589668572) (lf 140752589668572)) (lf 3178821))) (node (node (node (lf 581639) (lf 92369916723240) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 112160655638556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 11811422222) (lf 128107132035271) (lf 128107132035271)) (lf 1941613)) (node (node (lf 2214731789) (lf 1008916278633300040) (lf 2214731789) (lf 2214731789)) (node (lf 134702322573477) (lf 7896161321232462676012) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 891803990382395424) (lf 123709085556881) (lf 123709085556881)) (lf 16577781975)) (node (node (lf 14429642887) (lf 7822203192758487072784) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 109963377180726) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 8560118002699601379364) (lf 680011) (lf 680011)) (lf 3195157)) (node (node (lf 127005338443943) (lf 12215058486) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 101166881374235) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 1062977067220303976) (lf 1925351) (lf 1925351)) (lf 3490127))) (node (node (node (lf 1188989886728814596) (lf 918820090991370268) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 131404458762415) (lf 7084369471799921393704) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 130853695766542) (lf 59928551661581) (lf 59928551661581)) (lf 8523735087)) (node (node (lf 14161207443) (lf 1008923975214694486) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 891813885987192864) (lf 5704933445) (lf 5704933445)) (lf 1153056760913526968)) (node (node (lf 85835946946058649289785356) (lf 109960827043856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2056381) (lf 9371846814931498893376) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1153049058962374692) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 57728185999397) (lf 15033630816) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 1108015258960576620) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9076734934150581715000) (lf 7315693637) (lf 7315693637)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 3020251147) (lf 95667980976156) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 7674584201973245181964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 1153052359644790852) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 963864889196724268) (lf 112710479093899) (lf 112710479093899)) (node (lf 864788446912544912) (lf 139649252048936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 1153022669609173012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691)) (node (node (lf 117108257235077) (lf 954846693550620688) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 100067638165556) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 1062977062656868384) (lf 5839052823) (lf 5839052823)) (lf 9445881521099197104318)) (node (node (lf 303139) (lf 10470227996) (lf 303139) (lf 303139)) (node (lf 864795044384964764) (lf 116561923440716) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843423) (lf 1153030367398641702) (lf 1843423) (lf 1843423)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 107212585435152) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 7379562406379015110684) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 8707800028486463782924) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 1153055658985029712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046286980775231620) (lf 1008906383028650038) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 7527136367765052981292) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 9076861016248450646038) (lf 5436416017) (lf 5436416017)) (lf 134705544077493)) (node (node (lf 1252047979033059334) (lf 6715371526736136437776) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12416639157) (lf 9371900851529957670964) (lf 12416639157) (lf 12416639157)) (node (lf 6510272585) (lf 828759099465728036) (lf 6510272585) (lf 6510272585)) (lf 3178761)) (node (node (lf 8412526040113757855906) (lf 1144008873553674284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 101163324604448) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1044942877501489220) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 107215269855296) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 9371900838335818137628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127556839325892) (lf 114354578259982) (lf 127556839325892) (lf 127556839325892)) (lf 7315497005)) (node (node (lf 114910844559501) (lf 954875276826345539) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734800) (lf 1071947978161569824) (lf 123159329734800) (lf 123159329734800)) (lf 9372058511608756486326)) (node (node (lf 101165338640532) (lf 98965710602256) (lf 101165338640532) (lf 101165338640532)) (node (lf 516157) (lf 112162400469046) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 7305793448880598712356) (lf 1810643) (lf 1810643)) (lf 3326231)) (node (node (lf 8486322024707362447522) (lf 963875883574804544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9445602264933595545776) (lf 130853695766555) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 140753059053672) (lf 1990891) (lf 1990891)) (lf 3211609))) (node (node (node (lf 11476770955) (lf 10940022812) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731410602) (lf 7527136365566029725736) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 114912724082885) (lf 140749836845070) (lf 114912724082885) (lf 114912724082885)) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 1144031966183538774) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 9371810776238875213870) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 1098979471933243424) (lf 5704818709) (lf 5704818709)) (lf 140753864818872)) (node (node (lf 103914386137229) (lf 112159850332176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 9371864829330008408128) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 828759099599945766) (lf 6241755165) (lf 6241755165)) (lf 3375405)) (node (node (lf 101716168335525) (lf 7084306414808068325404) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926090784102505085681668) (lf 140754334629998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 9076861034940148318264) (lf 6778560549) (lf 6778560549)) (lf 3309923))))) (node (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (node (lf 101716705222821) (lf 6641602571436743295004) (lf 101716705222821) (lf 101716705222821)) (node (lf 112713432342661) (lf 6789068428839538032652) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 7674737355146901635140) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 878301994170105896) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524526737) (lf 7822320299542938452008) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 140753326931982) (lf 121510062301381) (lf 121510062301381)) (lf 139654017630382)) (node (node (lf 10182981059645553156100) (lf 1144037461594194016) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855638) (lf 9371864819434403758126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1107993268392067104) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 990895282651824268) (lf 123154966773776) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575917) (lf 9371909865326282195008) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1071953479478394918) (lf 14832803997) (lf 14832803997)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 7822230220953321111580) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 891809492638416908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 1153035867104346182) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 1144008874291871788) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187603) (lf 7527082324569524437036) (lf 3557187603) (lf 3557187603)) (node (lf 7449698375) (lf 1107967979624333334) (lf 7449698375) (lf 7449698375)) (lf 9224480056519836713138)) (node (node (lf 117110136283269) (lf 6346382602065745772560) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8265006135112823734324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1108016358136594464) (lf 118211661586583) (lf 118211661586583)) (lf 141304291655872)) (node (node (lf 1466531) (lf 900812294651969576) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 139651667968076) (lf 4228309039) (lf 4228309039)) (node (lf 6510321697) (lf 8781713119864653971494) (lf 6510321697) (lf 6510321697)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 1008895936393117712) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 9371810766343270563868) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 9076897039547911536652) (lf 7047028805) (lf 7047028805)) (node (lf 15638012073) (lf 1153052362329145452) (lf 15638012073) (lf 15638012073))) (node (node (lf 9961448974183116652550) (lf 12886237248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325524299813) (lf 7822320301741961707564) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510223437) (lf 936838887815544864) (lf 6510223437) (lf 6510223437)) (lf 13798732086116386258998)) (node (node (lf 12282175639) (lf 9371702673355143708688) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703145) (lf 139650057355316) (lf 106115288703145) (lf 106115288703145)) (node (lf 189122443116616) (lf 1062946280089419812) (lf 189122443116616) (lf 189122443116616)) (lf 3326217)) (node (node (lf 30239724216359) (lf 819754098428919860) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 135248185573408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 1044943977013116998) (lf 942187) (lf 942187)) (lf 3342663))) (node (node (node (lf 108862792450183) (lf 1335448) (lf 108862792450183) (lf 108862792450183)) (node (lf 11142328850567594852390) (lf 6715389554328785485864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980235) (lf 17180131342) (lf 13758980235) (lf 13758980235)) (lf 130307833233580)) (node (node (lf 114361021636748) (lf 13691805772) (lf 114361021636748) (lf 114361021636748)) (node (lf 134702859460757) (lf 7822239238048180518958) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933395) (lf 107763951239200) (lf 5704933395) (lf 5704933395)) (lf 17249001657)) (node (node (lf 12349284500) (lf 9371765723749927010320) (lf 12349284500) (lf 12349284500)) (node (lf 516123) (lf 9371909859828724056118) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 8560226089090658467876) (lf 2056415) (lf 2056415)) (lf 3244321)) (node (node (lf 31338833174565) (lf 1144024266716463176) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 1130512371275055172) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 140753998577782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 828759099802173604) (lf 7895981168451274506268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7822338331541218279556) (lf 891789696731185164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 9076689904751377694788) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 11275624488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766697) (lf 112161460944936) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306960629957) (lf 828743699054985236) (lf 130306960629957) (lf 130306960629957)) (lf 7449944145)) (node (node (lf 99516339626131) (lf 702645114417414160) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 117659421818926) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 140750776483872) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902398014)) (node (node (lf 1818814) (lf 783712107270357020) (lf 1818814) (lf 1818814)) (node (lf 4094009373) (lf 116561655005256) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 8560118003799113007142) (lf 794719) (lf 794719)) (lf 3359031))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 59926403964941) (lf 9371756723147742019612) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 140749300662284) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1153055658313941062) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 864790095440904244) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407022094) (lf 8560036930209727168534) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 13724904574675183108148)) (node (node (lf 7822230218758660702340) (lf 7379400270195359711248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 9371846808334429126708) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 792724804888477732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 11275534376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 882806693846089784) (lf 141302345474257) (lf 141302345474257)) (lf 3506497))) (node (node (node (lf 122887) (lf 1143993478645571600) (lf 122887) (lf 122887)) (node (lf 130304812884133) (lf 7822338307344378200092) (lf 130304812884133) (lf 130304812884133)) (node (lf 860233) (lf 82465519747086) (lf 860233) (lf 860233)) (lf 16040943819)) (node (node (lf 2214731791) (lf 918844280247222339) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 8265060173910305767468) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 96768163627040) (lf 6510223377) (lf 6510223377)) (lf 16577880247)) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 12416622761) (lf 105565330604086) (lf 12416622761) (lf 12416622761)) (node (lf 761883) (lf 140749300858916) (lf 761883) (lf 761883)) (lf 3457297)) (node (node (lf 88859811120682653817520134) (lf 12080840756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187618913452064) (lf 140754334023716) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990885) (lf 1062963873080770640) (lf 1990885) (lf 1990885)) (lf 3359055))) (node (node (node (lf 1188972292932157444) (lf 756694358065217564) (lf 1188972292932157444) (lf 1188972292932157444)) (node (lf 97318524510375) (lf 9371720700947792756776) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 101166881374222) (lf 59928820162629) (lf 59928820162629)) (lf 130307430383788)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 9371765740242601426990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 135251742343200) (lf 14430134419) (lf 14430134419)) (lf 16443580601)) (node (node (lf 1286173) (lf 9371810759746200797200) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 7822320312737077985344) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 9076734923155465437220) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3260709)) (node (node (lf 57728185999399) (lf 14228324436) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 140751447654427) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7674737348549831868472) (lf 7047258181) (lf 7047258181)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 1044936280432255140) (lf 7084333436405832597532) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1630279) (lf 140746883858444) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1153035866970128452) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 810742501865848876) (lf 95117487743115) (lf 95117487743115)) (node (lf 7084346957107568115856) (lf 117659019165736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707800064226900869260) (lf 7674584206371291693076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 202317388120144)) (node (node (lf 99516339658901) (lf 864774701003046928) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 139649654702126) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1098992666072973344) (lf 1761367) (lf 1761367)) (lf 140204310388959)) (node (node (lf 53330676293661) (lf 900805697582202908) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058221) (lf 9371954905720602493000) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 7305793449980110340134) (lf 1040479) (lf 1040479)) (lf 3277113))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 8264961085922410414108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416071) (lf 1153029266142167052) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 1153051260938453072) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 13087703092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 8264961094718503436332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663629) (lf 1153022669743390742) (lf 663629) (lf 663629)) (lf 16443547861)) (node (node (lf 1252030384766599174) (lf 85771570872336) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1405158271937314856) (lf 9371864822732938641460) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1108007568553853078) (lf 8707610890496253411364) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3449251)) (node (node (lf 95119098552453) (lf 963864888458526764) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564855) (lf 140754333827084) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 1062950678941237304) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 98966986489908) (lf 2617368583) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 9371864809538799108124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 101158828113934) (lf 128107132035269) (lf 128107132035269)) (lf 7315742765)) (node (node (lf 5435957261) (lf 13423108168) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573461) (lf 116559775957036) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085524113) (lf 936839987327189024) (lf 123709085524113) (lf 123709085524113)) (lf 16577781943)) (node (node (lf 14429905047) (lf 95667175669776) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 7822338321638029361206) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 8707691955289546227748) (lf 614427) (lf 614427)) (lf 3277077)) (node (node (lf 100617059360903) (lf 900825488791502912) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728433) (lf 101166881923128) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 1071984266475061352) (lf 1990887) (lf 1990887)) (lf 3539279))) (node (node (node (lf 1188989886728896518) (lf 963859940924637212) (lf 1188989886728896518) (lf 1188989886728896518)) (node (lf 855780697969082534) (lf 7379517376979811090472) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 100344827939109294114947140) (lf 135251742343182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909359)) (node (node (lf 14161436819) (lf 14362632278) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 7896071250339426730030) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433491) (lf 936849882931986464) (lf 7852433491) (lf 7852433491)) (lf 140753999134904)) (node (node (lf 85837127663781805736280084) (lf 9371846788543219826704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564851) (lf 7822338327135587500096) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9076861023945032040484) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 7046766629) (lf 17046896766) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 1130538762238869612) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153035866164822072) (lf 7315693605) (lf 7315693605)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 9371729701549977747484) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 1153011673955860492) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1153055658179723332) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 963877534184423468) (lf 112711552835723) (lf 112711552835723)) (node (lf 864788446912512144) (lf 7084333445201925619756) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 7449747527) (lf 1153035863748902932) (lf 7449747527) (lf 7449747527)) (lf 16443662547)) (node (node (lf 117110136316053) (lf 963853892805378064) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 9371765743541136310324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 1108013059601661984) (lf 7986667543) (lf 7986667543)) (lf 9408965512754617893054)) (node (node (lf 319523) (lf 1144000077460652060) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9371900864724097204300) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 8781587019075087368230) (lf 17114587351) (lf 17114587351)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 864780748316999696) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 7527136358968959959068) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 8781587004781436207116) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 1153056758496673872) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980976582788) (lf 12215148598) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33538930286629) (lf 7822284272944942678060) (lf 33538930286629) (lf 33538930286629)) (node (lf 794705) (lf 747687700647411744) (lf 794705) (lf 794705)) (lf 1103514964915290292)) (node (node (lf 10268893331) (lf 7084306408210998558736) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 117659824472116) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256201) (lf 882802294994272292) (lf 6510256201) (lf 6510256201)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 864786796167823406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2089151) (lf 138002668584992) (lf 2089151) (lf 2089151)) (node (lf 942181) (lf 1062957276011003972) (lf 942181) (lf 942181)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 109961363914819) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 127557309112518) (lf 127550328406030) (lf 127557309112518) (lf 127557309112518)) (lf 13429720636300764741676)) (node (node (lf 11812348044) (lf 963882476215304259) (lf 11812348044) (lf 11812348044)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329702032) (lf 1098969576328445984) (lf 123159329702032) (lf 123159329702032)) (lf 17249001717)) (node (node (lf 10268885140) (lf 9371756716550672252944) (lf 10268885140) (lf 10268885140)) (node (lf 499763) (lf 7896161326730020814902) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 7674728330355460833316) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 8486285992611741450374) (lf 12886147136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 130853695873134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1071986465498316908) (lf 1925315) (lf 1925315)) (lf 3277145))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176731410598) (lf 7822284270745919422504) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130306155323595) (lf 1062963868517138446) (lf 130306155323595) (lf 130306155323595)) (lf 139654017663206)) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258023) (lf 109962840309806) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852433429) (lf 1107986671322202144) (lf 7852433429) (lf 7852433429)) (lf 1040507)) (node (node (lf 103364630315148) (lf 9371864802941729341456) (lf 103364630315148) (lf 103364630315148)) (node (lf 2056363) (lf 7896161332227578953792) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 882802295128490022) (lf 15101305045) (lf 15101305045)) (lf 3391789)) (node (node (lf 128104447402149) (lf 7527028272577902870556) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 76967961542668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1153051259327840312) (lf 15906709733) (lf 15906709733)) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 128104984289445) (lf 6715389547731715719196) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377247941) (lf 8559955859918876213260) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 8560181070686570725444) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 864783498371137576) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783081) (lf 7896107275837910876200) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323589) (lf 140753461166094) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983726)) (node (node (lf 86321931657363) (lf 17046986878) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104703966975552176150) (lf 7896161322331974303790) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 936857579513495584) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 1556630) (lf 139647641436176) (lf 1556630) (lf 1556630)) (node (lf 4362575901) (lf 123158187999296) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1098975077242667046) (lf 14832738461) (lf 14832738461)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 936845488912203788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 8781695123058330501190) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 864786796906020910) (lf 112710479126669) (lf 112710479126669)) (node (lf 7717953587) (lf 7822230229749414133804) (lf 7717953587) (lf 7717953587)) (node (lf 7449665551) (lf 792723704437309462) (lf 7449665551) (lf 7449665551)) (lf 1675403390463279188)) (node (node (lf 6641530511650192507012) (lf 6641530507245635469328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 140753461166112) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 1351717) (lf 918826693161484328) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 6510223393) (lf 9076861025044543668262) (lf 6510223393) (lf 6510223393)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 7896107269240841109532) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094345) (lf 1153055654421626892) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 9076897092324469669996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 1098968476816801824) (lf 53331750395921) (lf 53331750395921)) (lf 13798700558169410289718)) (node (node (lf 14429659287) (lf 6641602564839673528336) (lf 14429659287) (lf 14429659287)) (node (lf 106115288703129) (lf 7527136373262611120182) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1071953479344177188) (lf 778333) (lf 778333)) (lf 3195149)) (node (node (lf 56628003282983) (lf 864790094702706740) (lf 56628003282983) (lf 56628003282983)) (node (lf 11806208975238779568160) (lf 138005219033120) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 1107994371796418630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821))) (node (node (node (lf 2751602695) (lf 1245251) (lf 2751602695) (lf 2751602695)) (node (lf 11142328842320922066958) (lf 7527046293573482151976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1053954476615417994) (lf 96768029392910) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1067481769849749676)) (node (node (lf 1543675923) (lf 1144026463994478659) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 7896026214343152943150) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 108863462883360) (lf 14430150867) (lf 14430150867)) (lf 16577798329)) (node (node (lf 237595) (lf 7379562399781945344016) (lf 237595) (lf 237595)) (node (lf 417835) (lf 123157516910646) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 8707800041680603316260) (lf 1728715) (lf 1728715)) (lf 3277089)) (node (node (lf 2751782949) (lf 954875281389813836) (lf 2751782949) (lf 2751782949)) (node (lf 581699) (lf 1130534361642156102) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 7305793459875714990136) (lf 1876069) (lf 1876069)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 94568469331996) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412634141899923931268) (lf 936825693675978764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1153030369411907652) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 13087604776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390276241) (lf 7896161319033439420456) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886822541) (lf 1098959680723746836) (lf 130305886822541) (lf 130305886822541)) (lf 7315726417)) (node (node (lf 117108525670547) (lf 756688309945958416) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 9371909855430677545006) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1044949469739221024) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544365527102)) (node (node (lf 14899724438) (lf 810733705034629148) (lf 14899724438) (lf 14899724438)) (node (lf 12953559221) (lf 8265105225299742343240) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 8707691956389057855526) (lf 8523620447) (lf 8523620447)) (lf 3424567))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 59926403915789) (lf 7084369465202851627036) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1153022669072302092) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 1153049061915164752) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 963877534721294388) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 7084369473998944649260) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 828759098526203926) (lf 1712209) (lf 1712209)) (lf 1675403389523623988)) (node (node (lf 7822230220957683957892) (lf 7526974222785304559632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 7822338320538517733428) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 6789149506826970382372) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 88255274378863047984037892) (lf 864785696656195628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 123159664394326) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 891813893100847160) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881))) (node (node (node (lf 188423) (lf 89620667891740) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 90162369658894) (lf 114912455614661) (lf 114912455614661)) (lf 16040943787)) (node (node (lf 5435957263) (lf 954873085252239432) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 112161729380396) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 828753594659684384) (lf 123709085556937) (lf 123709085556937)) (lf 17114783959)) (node (node (lf 14429642899) (lf 7084333429808762830864) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 9371810780636921724982) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 7231952429390097743908) (lf 778315) (lf 778315)) (lf 3424531)) (node (node (lf 100617059377319) (lf 864791194214334518) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744817) (lf 138000521805862) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1071971072335528016) (lf 1876163) (lf 1876163)) (lf 3408207))) (node (node (node (lf 1188989885118201860) (lf 810737553593761820) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 105015240155303) (lf 8264925063722461151272) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 108863462883342) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 14161191059) (lf 14228676692) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7379562416274619760686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 17181311008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248886969)) (node (node (lf 18143888187405) (lf 7527172381168909221904) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548467) (lf 7896107289032050409536) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1153035864822644772) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 7046766631) (lf 14362542166) (lf 7046766631) (lf 7046766631)) (node (lf 1630403) (lf 140754334384208) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1153030368606601272) (lf 7047258149) (lf 7047258149)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7822203199355556839452) (lf 1400875) (lf 1400875)) (node (lf 5839069255) (lf 792723703766220812) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 1153049061109858372) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 819749701120606252) (lf 112709673787531) (lf 112709673787531)) (node (lf 864788446912544936) (lf 123156577386536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854109071898132620) (lf 7231871355800711905300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986913395)) (node (node (lf 117108525703317) (lf 900803498022076432) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 7822239241346715402292) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151175) (lf 1107999865461932064) (lf 5839151175) (lf 5839151175)) (lf 140204310388927)) (node (node (lf 53330676293649) (lf 918820096091717660) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058205) (lf 139651399532616) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1153029267886997542) (lf 15101321431) (lf 15101321431)) (lf 3309881))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 100066027552796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7047028807) (lf 9002902897670079692812) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 9076870055333542608976) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 864791194952532022) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1153029266813255702) (lf 5436448785) (lf 5436448785)) (lf 16443547829)) (node (node (lf 1252047976952643590) (lf 9371648630159615164432) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 106115288719541) (lf 7896161325630509187124) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272597) (lf 8781397866791225835556) (lf 6510272597) (lf 6510272597)) (lf 3482023)) (node (node (lf 125906229502117) (lf 1008900884732313644) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 17181925390) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668560) (lf 140749837828152) (lf 140752589668560) (lf 140752589668560)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 100066498117686) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 7896161312436369653788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747652) (lf 107756703186958) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 59930564993069)) (node (node (lf 5436088337) (lf 13422362691) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 9371900847131911159852) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1044926379994693664) (lf 123159329734856) (lf 123159329734856)) (lf 16577650871)) (node (node (lf 7896026202252887867526) (lf 9371729694952907980816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 7896125297933001785398) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608356753915930) (lf 9002839860469435924516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162391)) (node (node (lf 127005875364007) (lf 918839887301017664) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197695665) (lf 138001058758712) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 1099005864239333480) (lf 1892547) (lf 1892547)) (lf 3424599))) (node (node (node (lf 1188989886728896516) (lf 963877533110681628) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 8781505959783715651750) (lf 8264961092519480180776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 17181310990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735087)) (node (node (lf 945853788350218387) (lf 14362001475) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772698647) (lf 8265006131814288850990) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933397) (lf 1044936275599491104) (lf 5704933397) (lf 5704933397)) (lf 135256306679992)) (node (node (lf 85837127663781805736280076) (lf 7822338300747308433424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564843) (lf 7896125303430559924288) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1153051257985663012) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 7046897705) (lf 6346436651858344083484) (lf 7046897705) (lf 7046897705)) (node (lf 46734412161093) (lf 140754334613612) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1153049060304551992) (lf 7852564549) (lf 7852564549)) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 7084360458003596869660) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 792724803277864972) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 8560226107782356140102) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 11544059948) (lf 86321394720901) (lf 86321394720901)) (node (lf 864788446778294416) (lf 7822203208151649861676) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436399631) (lf 9076861015148939018260) (lf 5436399631) (lf 5436399631)) (lf 16443662515)) (node (node (lf 99516339626117) (lf 10201726992) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7527136372163099492404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 140753058463776) (lf 65426781003847) (lf 65426781003847)) (lf 17249067233)) (node (node (lf 1351843) (lf 810740302104395816) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 117661435084876) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1153035864956862502) (lf 1827031) (lf 1827031)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 900799095143686160) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 7822284264148849655836) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416069) (lf 9076861010750892507148) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 8781713156148537688168) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154255887) (lf 13087719478) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 7896071249239915102252) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 96768029392928) (lf 6510223377) (lf 6510223377)) (lf 2023543)) (node (node (lf 100615582834835) (lf 7379454313390888255504) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 9371909858729212428340) (lf 12953526455) (lf 12953526455)) (node (lf 189122443133012) (lf 891809494249029668) (lf 189122443133012) (lf 189122443133012)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 963865987970154542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 130849265942555) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 1071964475265761348) (lf 827459) (lf 827459)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 112160387203139) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 9371909845535072895004) (lf 25841409253391) (lf 25841409253391)) (node (lf 127557309112516) (lf 129749620097038) (lf 127557309112516) (lf 127557309112516)) (lf 130307900154029)) (node (node (lf 13959831692) (lf 963882483530252364) (lf 13959831692) (lf 13959831692)) (node (lf 134702591025301) (lf 139649520484396) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 1107976775717404704) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577896681)) (node (node (lf 101165338640532) (lf 7084369458605781860368) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 116560447045686) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 1153029267752779812) (lf 2056413) (lf 2056413)) (lf 3391773)) (node (node (lf 8486322021408760414342) (lf 1144019868669952064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151792) (lf 140749836845083) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 1108015262517346412) (lf 1925283) (lf 1925283)) (lf 3293529))) (node (node (node (lf 111062084059275) (lf 13087506460) (lf 111062084059275) (lf 111062084059275)) (node (lf 1071961176664260774) (lf 7896071247040891846696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 1098992666072973326) (lf 114912724082829) (lf 114912724082829)) (lf 1144045712696983726)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 9371846805035894243374) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 140749836845088) (lf 64327135043605) (lf 64327135043605)) (lf 1007731)) (node (node (lf 120956816359564) (lf 116557896908816) (lf 120956816359564) (lf 120956816359564)) (node (lf 1126004373065187498) (lf 116561118134336) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305037) (lf 936845490657034278) (lf 15101305037) (lf 15101305037)) (lf 3457325)) (node (node (lf 101716705222823) (lf 7822176177757792567324) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 96766418599948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 9076870042139403075640) (lf 16443580645) (lf 16443580645)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p27544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dbe10c82689edb183c0e04f6b8a0215b27b4c36d1ecf166c0c64f658afe3cf27b1c5811e793d861d9831c9ebf17242e5867e9ebb181c247866c9cd709a437e8e6a9eb7064c4cd4f538f4620123becf530ef93d663038eac835f066c019822f035d3d5e3388de28d473a4c1bf86a30569373e2b2837e9b9b37346e786891b953d561468391075e3cfa7a9c82b10613a1e743856c9ea315640c64f41821e3d027a7c1a11e9b18cc0f04f4b8e4616da630c3ad18c116e61f685b89e930ebc1ec45b98afa15fc20945b78b7215642db4f4790721e861b587b10f413d161828f4390661e3e412878e9e8316140c04f3f86a60f6279ec59b0b61205e41488169e77068c10f80269e730be40e64f37875a0f6279ac0190bc93cce1f3805d08353cc63b6881990122062797c2ab06fd3cb60d0862f0bc93cae0e68f298d0a1cea793c0710ed71dac792c8290e793c8e34287fc9e431efc413873a9e3f087413a4f1d808a104278dc36b0f4a20bc3cc4f1987420f1278bc3e507f93c5641387be9e27066c0d74f1182de248a34ec7030d3a15b2782c2bf0bde00dc0d84efb8bda110431d4ef381da04a2762c4610ae611da759c1470e37167c0c740bd8b420ef438d40b98172003405e4e71876a39c266cc5830802124a668c5a907921fcc3fa87ac98c30874141827a87c712f4098c6711c7104ae095800f02610f861f1836d07c11cae022840c8e530024395872898bf01f423f80b6885701842154c5d8b521c3c62cce610fdd315e1418e9a88570fbc295863108550eee1dd871c98a318042054c4d8c0607f43234c4b83420c4410181de80d301dc2a08ee70e810016029804d01a6001462c40678bde06ba002c0d3009e01340028c4c800f0684625400587de034c06a8051009a012c002806719d23354003863518ae3b22033c00501a6019c0348051009a012c629800718be336c3168eb31dc6113c668400798a209c4630400581a603540268c5b01a6019c0348051009a012c77d8005000e3ba466b4007834218d462e84530402001c7824c5f80963b2431a83ef18af055421540059df6034c0338069018e0144026800519b1312e0ff831103bd001631a804b000a3b8a003cef303bd00160d0844f18ae00147628007189e11cc62581f918be010c122860903793c3e31481de9e1b0684314820103b93c2e27884109e131b1c2de863a9e0f160c24b4f0587de114c31384289e0701140964f01808a141c09642e38c16011c12082e303811f7677787928e5b1cb43ee85409dff08a414d4efd81da055a779c14b13493bae1c28e5a8e3b1c0438e479590121e52759c04b1dd2335c1f780c71d66336c316842b0a563bac30a8cde99b33acc62b844f1de61a2466c4eb380963ba466b861307de031c775842b0b92174c3188cdf1d6611a4239800519b232f412286669dd7012c7748cd70bda14542958eeb19bd3bee069804d18a53bae75984691dd618ea77cc4e70ad93bde22887709deb181c24684129de7121c26c481b9de618ea3a9c8290ea51cc6398881a9de73bbc3ff4ef18c1e011c2074eef90521daa776c5150a81267e194899e9dd7200439684db0fba168c2a14ee988a61dc63138ee2800b184c2f6800500023b1431d8087100a06bc399c7330ee1001e27d800684db09bc136837e800f001c00085ed0c2618ec75883fe9dcf20243ee4ee587de1092771c3ef084d09de316863504ed3b7e1f78ede9cd30b4c306869f0d791f4673487d09dc3192433e4eb38c2a3aca76fc635084d3b7631981de9db706840f04ed9899e16c276bc5811ca53b561cc83ca9da7048408780269da3042c08d8026879716141e54ecf8b06142a766c3ef08553b2e1f7863508553b260d0863503c13b1e38f8721170d3b163098eb28f9b20bc3e6475590121d52403c81d100d3b0e41487b49d8318d40ef4ebf8ebe1fc239bc7370fa11f5e415877c8e6b1cd43eb4ebd8b0e3aee1c981829d731eec3f6876e9d6f191422f4eb58f6a20a43ed4e558b0e3952759c007000217b41fe863b1d631ed441487fe9d5f3a94756c6490cc93aae1438e989d3f3a7c348482d8c5619f23c4c82d105e1e22754c21d04ed3a9e2ea85db0cf93a962e485cb0cf93a8e33887091d431a4c74fc82d105e202a74ec1250812144a407c737101d1c2637e85950ce21c2274dc39107b13a661a883d89cbf0d1c72f4e9786f609fa74ac0ad03053a4e0d181a506fd3a4610e82569cb71bf43388e5a9d1f11942b64e75873e39d2746c7a70ebf20ac3af448b872a087414081b31d16122c1294e8b83660e541284e89870a2b1a743c0f303151e2e415878a9d0b0fc41f9856c9d0701842134e81855639f273fc387149139f610e839506fd39ee1cb8e79822a06024cac9170322265273bc18302fe0e5c0964e7585460c12739c11d02c939c60a2818a9cdf082c14e4e6d8c1610423fcc7690d0b209c3b946838d06174c34247af90720f1439cc7390f5d1e1e39c87868e4f1c9c3fc85c69cd739943874e69902220d2733c2691ccb20d43c2c8110f091e0641787809cc7139c286469583ee1a52730c82f10590d161a28e5f871e0f6272ec39504a5396e1d185950e1e39661e48e57905a20bc3d24e558162394e1cc81829ca312f41e6c58d0b510f2e08b818086b70f341ad83ca9c9f059c2ba8387032a05d2726c4630921) (ReplayFast.packedGroup 6 0x1d663198fc88c3b18143248662884f3d4c3a244118f2e01ca034c61d00d210b46b2862707de1d642088d650dce35b421382ff0c3e067402c86ed1ad61a5c28e86c7103e20243ba81cd03c618743138069085a110c6ae86010c8d1e662168ee28eb33a0c654452387de01842958428884f359430e862707de01a421684271a61108e2c1850c88231d646988d510c3a0fbc034842d1aca01440f587990016018465482f7084635b430f851d08863eec7c28d5d1ad6325430085070821108e3cc80190016359430e862707de01a42168bcb088635743008411081e160c21185230a4e1b2c2b684630bc9108e30e83ef1aca01a421684229f7707ac028861f1f951e6630e8069085a1dc46b247599aca187431383ef00d210b4213471787de109e03184268e2b188c323461d9ac210e40344535905e1e641b543fd8eb220243a040699aca01a402583fd00c601846988ca90a6a1b9c3768d6d1ad60bfc30f851d0d2e1b1c41187a30eb604ea29ac0631a62067463480611952012c6a881eb05ee14d40e48773104e1cec30e80008a6b01840318d311aa2012c6348ca90a6a187c6b6861b1ad2097434187150e2e063a211c627084514d60f5861d1f750ff66b2806907fa14d27d9c4fd0a8114d66a88d61009614d469881eb0cce32a4634861d1ac218841f3804b00021d143a187a30fda1f143bb841b1f7a14541798fa10d0d199e28d86668a6b354402f8ca918d218746b085351f653f862fe80749fbf176c340466787ce199a7eec3af030d199e0f586668a6b0bec29a46678c42199c7edc2f71f793f660d08ec09f9701dc34b86c71f961de2787c6d70645144e0d08f0e8a1f143c2ad85129faf0e441284fd58eb61e8c3f04fd38dae14ca7e8c3ed0821199e333841a9f9f16140bf4fc18b961a027dac39302f93ebe413875680d33e7c0344fa78b8216ec795c2f7039917c61f680410be10b6616c82cf06fd3c960268c6880ef067403b4f1d85f20bdc7928d6c8f6b1ed427d88290fb6151260dc0e70271199e7d387c28c3b033466245f1891e103a034cd6500d2199c2f8861d1acd17c633385f11ad61bb46a88fc118363582333c5c10b763ebc6b686671a623c7402882f91e55199e7da86671ac13f360a581628ccf18a42f386670c8e11446b78d5d0dd217dc6b54f39890215b2034cd651e7201a27dbc4510c8d18767db8f1c8a6b187429a4fb78bfa078c0f58d310c52191c634804d183635842288fb71ab93f2e3d188228f7706840ef47318e621eea79ccf391f8331a40268fb71dee35727dbc03100de1cf441487b51f3a3f2a79ccd611e3a306e0f58d311f82350229ac05307ce146c20d87bf0f82209c404873b0eb201bc001813880d335940348fb71e3a17f4000873d0e8a1d0c41487a30fda1ed43f087771e7234c40ce80510a6a35ac36f80771ad914d63138c1b08a235741f280310a69306e1f7842918363bb27e5cd6b0dd235ba60dc4f118353ce6000873d10521ed431385fd0cce191c2288d5d006235bc1f283ff09f21ba46b546678402350203bc61f1e7101d63248666800301d400080769f930c4c0ef4fc58c921a0277ec1591df901a66b28fb700d234c478e80510c4e0fbc03a873d0e8620a43f687b50eee3f2417b82f9195235b42958fc49f9306740e6861f1f653c962958ca880d301a478ecd5107fb1bbc6b740698342359c31383ef07fa3b043218645085214540348001005200c403a8d5d0e8a10443d184f10fc21502034c06909e235bc3748d6b183713e427e8d5d1e3a3252364c22506fd0ff60d0862707de0bcc3648ca9062e0c641fe8d5d08a2109a1fec03107fa01dc3cbcf250f690ff65e583e500620ffc1fe84fb00ee13c42398c950e86306c07687ed007a1e5c013833100f60adc1bf8fc782f604ba364c2f3009e01d439e873b1052209c3da87571f8e35b428e813a8d8b1b242e186c49f8f189c1f786d71f8b1b7c2148d6b08a235747e1c0311f393ede7db8d649f833eb47dfcd69094e31a27dec19d0c420732625c62918953eee0ce82f71e573cac03a4fb9868626aa7dbcd611f6b014c03a87450f461f147d88fb39f5e35b27d8c3e70c3a146420d4faf8dc635ba7d6c2711e193eae1de85a103153ea6401863a848f091c11e837e9f4f1fb43bb4fa58ac612427d1c5e90c751a1e0ce862108720f9c6348cc5031a03342d080750e8a1d0c3d187ed0f8a1ddc20d81cb094e146412e86869f43017c69880611ac2188421c83e718d2054c02583b9077a331406680750e8a1e8c3e2841b094e1464343cd691ada18ac36d85db0d0d3e7e66280cd18d13e761f285f70a6b13e41ff45338a66158429a4edf80c63b7a7cdc4e70a613e6634d860b0bc93e5e27d83fe9cdb0fb47364f95809e04e400180729f130bfc7c44f93805e00ac60d42f187ce106c09b82f10f813e467b980531f1f200c7c6c073064b1fb43a1432386460dd41924f0583363c127c4c19d1f113e2e0ce81eb03963ca40394f898c3201640e64f8787de108a7c2c19d01ce0bdc0e681390eea0bc6404875885df0bc41b782ee9f07165c2d84ec180c63b027c0c1470b3e14c27bfc4cf1ee93df61c1838515553dee0cf803f03713de6195832f139d3dde07681269eeb15f42d8466d803a026c73b46698cda172c334477f90221dfa7b9c6170c753dc66b786dd1ad5)) (q (ReplayFast.packedGroup 6 0x1d8a3cec7f50f391f4e3fa87f28f971fd43e947a38fea1f2a3a2c7a30e8900263f680088fbf1fb43ef47c990221f223a6c8110e991cbe412872e8f3720ac3cd474f90561d3a3e3c82b0f8d1e7e417879e8f1b20bc3c6476790121d9a3b2c81d0ec91d1e41487468d33205434c45c78ff6171a2abc7eb0aad1f8e3f385568f3f1f8c2ab479d8fd2155a3cdc7e50aad0dae3ce836a8ea31e7c1b5474f8f360daa075c75101d51cbe3a780ea80131cbc004481f8c5a3e1a402c05d1f791f0e0cf8f6c835f17d40d747bf83e63c12395c3ed0e551de61d68c5685c7067c171477387da3142003c05f000d1d6e3148c4c8d4b1c0c35242278346089a38cc7010e3107760d081dc83b706840ed446787e2119a0e0c19f038106fe0cf81be8377067c0dd41bd833e06f20ecc1a103b110361f6840c88270fb420946518e0a1942214c3ef08510ad60d282b489df0fcc27741b9833e06e2207c3ed081d102e1f6840a80d3017c03445238c62148a3acc05f189502f638080bc8eaf018c764474387da3bc2362c489081d1b0e1bd8377063d0bc601385d703b90b5609e8026839b1104178413b8c32067409d81cc84b70b541bf425584aa0dc412d466d9f3a3ad42a2442587de145421241e1807207822f8c01d016514ae3168ee2883f181c2f843bb87663a0218dc1ed1e550c561dc818c86270c341bf42f180723bec75881e085bf163c62e413b9e4618ea034c1a106363b72025c0690096078c0fb8d510276014c40f8d60827701a402581ef1a6206840fb8d5103c6350416f879700c618d47608ca900ee07741798d6d04e235a428e813b05e21d6a17dcfd502710bc63d1867110461b1216fc0691ac2012c0f78d31034207dc6a881e31a823efc0348d610876185c1f38ca918d2146c20d87bf198a209c066873b05e2000c037424984de061a0efc1a103be0774186826c826f161c336407783421d62025c069089a0c4c698805100d20c4c698861905be0fbc02583bb192a01dc65485250a520bec7ae806880ef01dc1898d3100d218646a08f5d1aba04dc31d8fa30bd6359c6b582491f260c540394137809614543fe8803104e1fb43ab874300e6000c09b43bb809601dc28a8f9f0e8a1e8c3f08fb31f090c563a187ed0eee3e243708d6c86270b7c03b804b0a2a35040ff831283c30f942f68f9680ef3c9416f83ef00d2012c03b81e10a4a14ac2948d6d0c2a3d7417dcd5d1fca01140348bcb0c763e8c2f385eb1ace35ac28384131dea3ce20f0cd5105be01a4025863719520bec6b681e1083e018c69882111e3a1b5c53a41e1809601a46a882df19520bec6b683150c6235047f28e830c2618646b48d3104e2078436c8682862b35440348637034234c41088f1d0dae220a03bcd5105be01a402585151a8232547cf87450e861e8c3f687e1100a208c3bb85430b460c54295852900c235b430a80771e1218ec7d18d3105e616f46b381a11fb218d40f086c3050e0eec3928d6e862b012c28a8c951f3e1cec41387571952039c09b42df80d2012c28a86371ac211741f3861700a6106c7ae87c30f7e35743f6882710061cec31d8fa300e6179c6b385f11f25012e6a080690ee63dc40258d6d0c2a0c540ac80ed1e1601843438efd1a620bcc0ce8051039a1de43d1880505bd0c560258d6d1ee21dcc6a08c95062a35843438d3100a2012c6b68c9500d218543b98f9f0e8a1e8c780468783fe1e5a18ac0531f623c847cf404b9ee21dcc18a8f95192a3bf4025806100be3e846b086871a613e563b98f711a8201a47ca8d610c62018437080071ad634c42f586191f73014431d84271f3d3e5601680691f2217ac7dc4f7199521dcc7ca8d311fc63dc27f5ce8d07853f8e03486190e8a1d0c3d187ed100a1ddc31d8f890bd635b47dcc6e11ad53e563b98d4100d218dc0ff8fb91ac2117428d8a869ea70f9c7a9477380d218dc6a88f951a62084430c87731fd635b23b9c05100d218646a0807705f21de43b987a3104e201439d87911f4601cc00083331ace3e4c0638fe29fd73a0c7f2c8030fda1d0c7b84f5d80623e3c77d46c3834209c432481e10cfe0bcc38386c28d3b1a742b680f309dd09261248f5c9fc70efc124829e85f7147417d4f959e163b2e0318eca9ed703bc2b64f4d8a0a3daa741c0691d0618ea785c0690c6e358422e80531f2a32a47858d6d1e9a34c47f18f709e17014c03486171f6214643e187bf11a21fb441388030e761f6431d8efb00e615042f38d5d00523c2a7a6cd611e9a35027cacd610a363f9217dc2fb1f2a3c2630a8f089fd313fc1ffc3e507fd3f9e0ce81cc9e57067430c8f2a9fcb01a430b83e700a6106c3df88270e7601cc00182f09f7f0c4402f8fbf03b13f8e0ce80690c2e1d143a187a30fda20143bb81cb04ba3e8c6b386751ad218ac7e24fcb819201c27a6cfbf00be068418d8f4c9f7f09c47df4fc9904e1d5c09a4f09900a208c784431380d211340d08ec10f2e0bcc1898ca91f2b1e8c3a2875b1f293c06402863b0bd63e12189c823100a01a417983131ada185478442df9df618ec6ae85eb1ad60b7c780479783421e5a7dcc1a11d820c4c6b6851d1f713e7e01680729f0b35ac3758d6e9ee33e7c0004f538a36106a741c5eb1ee1207e028881f034234c26b2c1a106263b0240fc051009e34c4654879786223b023bac5eb1ee5) (ReplayFast.packedGroup 6 0xac41582011b4e186c64180c904c6072c3bb832500d93ca603087709d8b17ec78b4a838c3600ac0648f28905709241258ec51c6620ac54186011c8612747ed4f118bf206c2541ce33187e386424a843f15053b167628f111c3218047cc8fbe9e23092c61f802b1cde0924208882b049630fc0158f9d1c8e17fc7cc864690573c446ba8fed085a092c61f802b1cde092472180d500e21cf4761882b1fc63862415c5fb10553c467cc86030c8e3c447f6ce3308a638ac7cacf951c853c467f68e191e22092c61f802b1cde092406a846f00e21cf47618f170bee3fbe72486e91c8d3fb63018e431f323efc71986471fc7114424e8e2a9f7f11543234f999c86189c7cb4f118c063f8a328c4630ca126a6155832084973fc41258029005e3e646ba424b9fe239bc1248e431352369c30d8f110e7601cc216824b1c56189c3238c830c06098c6ba8fed03953c46721861b1cde09243428fee935326a46fd8f111fe239bc1248e430c52320c7df80730e821e542538e2b08a63f643ad864705e635d42ff83310582391a7dfc629085a092c3ad86471c5635d42f385ff1fb2391c17982c103621f763ee83309cdf013464149a99fe23c4476282491fe6327c73789a508aa386427d89a90dda143a762cfe308863ec2737cff3193e00b47888ff101b609241aa8e6f053e08a41218ec51aea09bc6d38c831a4201447df80cd00d93b167f98c9f1fe23c4406d83551cde0a7c11e8ec519761d6413f4ff988863862762c2431aea08a4016824901ce1bb472385f909fa0b1c7898ec502053fce7888ff104923fca7fbc61b03953fce06d8d211fe605641aa8e6f1feb0ee40c34ff3921e03346414ff19c8608046d3861b00a2081c6ba82491fda3fbe0e5826319053fb60178777064a3fa4036424b849610c40208e189fd310d46414eff9dfe06b27f2c3d71c913c467888e329f7f00bc39e8eef1e2617e47df4fb18c023862788cf111c853db630d8051019e3ca613180711e52072a124ce4304923ec4720800b1ed93efe3768e469f77034c6904f6d9906129c7b68e2a9f6300a400581f51aea011c021803f1c32327c61f8f970bda11140fa8d751bbe07dc6fd81ef1b4e078c5fa86351906077c02680c904820b5c03781bb0e7a18347618fe91c8d09260f18e4317ea092461f8fb11f7e35d47f28e4103de07dc21d8da71bf6377c7dd8e2a9fcb3efc6ba860303c63f8e21684391fb738ac7eac6270c8d3efe21681f503ce39046d384391c56018c3b84fbd9f66077c2e481bf037a0b3411d826d06fe0c3c0ec4fb18056078c5fa8f951c56320c02680c900de1cf43a38fb11c8207bc0fb81f51b4e37ec6ef8d751f77018c31a81df1f67090416b81b89f63032403c8fb11aea079c6d380631edb128c7b64fb18c4e00ac0f18603037a08a404884691f4e38642378e3308a6191a7d3c451081d3e863778e489ea718d40ee4f0d837e06f416b8ef184760dfa21ac0cd1a41092e216843508623d4a124c24b1aea079c6d38ddf03ea39040f88dfb0eb2390c1248f0d1906018c778424b83c63e9c6fd824b1b4e07bc7d04fa783c607dc7d0cddf1c823e661218f848497078c5fa824b1bbd3e5e7158f95894e320a125c24b048606f47bd85c90b960b340ef826d002a076c113830f06fd092e16b824a950711bc5414f9380720afc0d84f9180b20bdc7f34f8b8c1a06fa7c4c5c91dc53e1630181bc9ee300ec2fd8f5d057e1ef439981b09edb3ba47194f5d89f60ffa125c24b03713d4e7198e190c021b1279cc5fb1e263ae41ff4f2b8c52180c792c7bb03ba06fc1dd81bc9e47183c0df4f2187220f6478ec37704ad3c462518c829e17183c0de4f098b4e1512782c68d1c651f0612181bc8e5b016c28d872d0f81032e61f8c9f1a4205f40658f109e033b747154efd836235d277ac229048635d40f4806690371efc2f7881a826b0bdc09a4ef1894e38aa76ec49f1c653b2624f8e2a9d8b1d543b64ec1822a0e5c2c381809d3b35d42f7863a9d2b18640f781ca893701440f78f9e892b12542ae849a9ad300e46b4413581ce04d202dc05b1ea53a1619e83d89d071a346a34e81844a17923b3c6b90d6e104a3a4c7670e9139d628384129cdb174c3314d6f8c9e01ec1134d6d8d7214226b5c6231f8935a627d83fa9acf3b9c3e04c4d9f6214646264d619d4e1b6a6aec37103051ed602c831a83c31ed40f04d518c5a3b326a0c57d0a1534c63728d4c998b1b746a64ca9877a32562d0818c98d3044407b4c5d8bd618ea62bc5f707fd314628e8d4a989b1f047738542902b205469d4c4b8ac616c25e5c59b031129d62838e6c905f119403f482b88de3c5a414c5fd0c8d1a6e37d869b0df1209e0498026904b1c8c1f048238e3e16da40ec58102fd20566a181ed1a592046138862f03b910a631a84289013189c214469d9d0a1a720efc1ff03bd1fee0288f8a8feb10ec7c8466780ba199a362c3ed0d891dd621b87748fe70be47dd47ed80b23e9a3f5c3ed1f31066e02e8fda80cf066c03347e989663b123f3c5831d3905d60b381748fcb161c74a41ad833606b20d8c19b036105de0b3817682f3059c0bc417382ce05ca1fdc3e507f51ec61948e74839306740e4441b87ce106a0e5c19d03951c2e37e870a8e231bf4388470d8dfa1c32387c6fd0e1d078622081e081d71ec407547638f62))) (q (q (ReplayFast.packedGroup 6 0x5bc03c808d011e08a4234831b08260ca423541718496369c74e8dfb03d6327c0168c83009a032c063806d064a200c77d41358e763ebc09a40cb990610d46ef8c9f019605c41df8e9d1bf6092c6d381eb005a320c026806d0e820c943ca880308e235d418d8e19066a0adc1618e470c1a06ec1038e410943186477d431b808e0c6c3e144718e821e5415f833488d713c4082431b856e0cd2065c171193e3a746fd824b1b4e07ac0168c83009a08a41c88ddf051a10d4036873d1dde3bd46ba8243019505c664f8e9d1bf6092c6d381eb005a320c026831b0b7616fc3cc8e33019e01b439e873b1dde1a140e58fe71bbe097412f826105ea0a6c11480e91dea35d2074cc9f005a092c6d38e9d1bf607ac641804d019e01b439e8747033a2fc45f98229048630fc03c8091011a1ca4235847102e203a43d084a10aad1e6618d85bf0b76327c74e8dfb0496369c0f5802d033a320c0268bf117e6377c3cc80730ff61cf439d825d04be09843a38eef0d0a0a7414d8fe704520bd477a8d75048606cc61f807901920234394817102de03ec29a89590f4a0f2277ac2bf03591e666ef8c9f0636179c74e8dfb0496369c0f5802d19060924216844d1c82188c7e086470e7a1cec1038eef0d0a35d477e82bf04ba3bfa18dcc9f1d3a37ec1258da703d600b4641804d1f76092c6d38ef51c82186464f8e9d1bf607ac0168c83009a1cec192868510060c6c65d87990fea38aa3ccc2490c5a01843cc863a9deb3bd47198ddf193e3a746fd824b1b4e07ac0168c831f821cf439d8eef0d0a3e8412e8efc9f8301347ddc43500d93bf61258da703d6320c02681cb0392188417b8e2b1976114c7944ef59bbe112474e8dfb0496369c0f58c9f005a320c02680cf00da1cec342873d1dde3bd47208fa104ba072412486231d86127c7158f5d1c321804228864712ce081c1948efc9f430a7414d820704523c4c6ba4ef5993e00b41258da71d3a37ec0f58c83009a033c036832510061864225863a9d3b327c016824b1b4e320c0268fa11c8207bc6ef844d09361cf439d8eef0d0a3a5412e8e4907ae3eec6ef8e4907ae3f041258da71906013464f8fa11c8218640f7844d09361cec3428e9504ba0c94401873d1dde377c01680df1dea3a727e0cc9f005a3e847208ddf0496369c226849b0e7a3bbc641804d0e761a1474a825d1fd218640f7832510061d1c6908fc11f76036c61f807902de02341148e9d852e081474e4fc19fca377a7ddc29d0536081411480671ae93ec631d8fad8bce17bc2f58d751c8e011c8004f958c1e3ffa125c24b1bbd3cbe02182089e4b167c0c64f0188a21154780469f8d3e0ad2786c03d07da141c0138413013604ba76ec82b1fdd3b262288ec89cdf00f47e34e438c1e011c792471780be0c443dd464f8086183417381be887714a476644258c1e011c20943338f4e0f1a125c24b049209c43178fc1049209c431781e303ba002c0ed8bf5066639040fb81f51bf635d4187830d1e190cce0f1824917ea3e846fd81f11aea06f40df824104760aac1bf83b70d05092e12482710c5e320c1258e411f5a0804005806300be076c7158cbb087610943a087950e2e1a04341864f076e0ccc6fd83430a66146c4d5433385e60c9c190833306de0aac1df81bf052e0a7412c80db1db91c5e7e08248887710b42188fb10c8d092e124862f1906092c212842d08761c5c7154425809a3c1461f84251aea00bc7fe442583f2090c01f81bd0c1e38641e8c03100e5092e12482710c5e2fd41258d7503f207740ed800b0d061a041db85cb0c9e06f40df82411e5d092e124862f0bde0f4471580630f320924138862f0bde00bc39e8eef03620adc1258dfb1056391c1e88e2b00c61d0477382491d9a1a0428a85db0b96150427886bc87a30c94401843b1ee5092e39e8eef005e019c114824904e218bc5fa81ff03b60c3c1868681052e193c1e8837e8493092c7f98e6f187e09244018325000a09247378c3f1fe6200c1928f948497390c1248ff3049639042128d750bde184c31d4f9580563e527cbcfa91e0b00ac0268fca85b703b416d812c884b390c2128da700a23eec39d86850496390433a8e94884b3eec7828cbb04963904721805f0d1a38cc2128f969f773fcc7378c3f04923eec002c00500013eee7f98e6f187e00ac1248f959f7601c2782cff31cde30fc0158249009e01cc721824b1c823c1439d8f150d0a3fec6ba804f1fe6390c1258e410c26016c7158f95084b400c70c844f0849400e19288031c86092c720861304923bea212c7411dce183c02384251fa1400610282dd037d10962788ff3084a15027ffc0471fa13fee1258e410bde013c7f98e6f187e00ac7ff4ff3849611347204f958496390472180631b4e3fec6414e6f849639042268e6f049639047f98d750bde3e547ffce430c2609240398fa9864a3ea27f9cc831bbe01347ca82491fe63ff621a80709fe7013401f824b1c82390c39d83250d0a200c7f98da71ff7098c74a4f959c86092c7208f951c5600c470c802f1aea183c78286c5889e1b127f9ce43049639043098249048607e40de85e70c75092e1258dde9fe3180422a86c49fdb011453a46c580821b127f1cef71c313cae0fe8f2a9fb718047d342098412180c7ccc2db037d3c460318ef690570b04788424b8492390c737824b187e) (ReplayFast.packedGroup 6 0x413675f85a88473159c2b18530846b08e41af8234a0970e340418176a09338542258e16a08f0a240715045822a0bba821c3851ff1410630681c084fb1b3c2ce871884f309f41bb8278a04b045c7e7501f872e407a191c1cf06451b6636c9024a07f196c7f3503d8cb640ee25a8fe6a073160473d50378cee09a281ac0a702fd40ce144827a9ccf19dc7338710a06318cc0ed4eab875a3aaa817cff30b6e15fc26c502d86aa1c8c1ee500986aa4022815c38f068e0f72814c2190cb6022c11b502784320714132502582960c82811c5990b6540861d6828b07b1407e08a817ca03b131474f501b8c1206f23c3c2690f0e12aa7fdc3ad1ff51a8607786a109dd40661c783dca02f3d0c388501586920f72809c05f03b1404626b8e34a01f18240dd500d87263902805c3a71d0940261c983dca00f1e041345005814e3af2801c67304c93ffe1d3870c9ffb15cc32d84c51fd13fee1458e5e9ff3086411b4ff38b321c7c2d94fef8dca14ca7f4c46108f13f9e1d186711fcb165474f4fe3878a3f7e3d28e611d093d860ea8f609f3b0e8c3864e9d865e3c62742c5951f390eae1d58e84904b0d54412454f9d3e1a442a78e9d10193f2e20a852c8143134c2bf85b0812b028404a4fc7865e0f127e0c1b305d1025604a80269f7719c474f4fb79e861c327d8c11d0a193eb631781da9f2f0e647cb4fa78b3216c27d0c1e71b013e76338870e9f2f16043ca4f7186aa0f62780c35102c53bfe08a82ec9dfb06cc1754303838a0c0a776c46109553b7608e82ec9d9319cc74f4eb986aa0f8274fce9f0e1d3a763e384789ac318ac6b04e4987560cfc1ec4e478b3639c23a8c2a3038a1d443c2826499071bf436082a3190539061d5833f07b938ce1dc8f669c5718c47c34e198fa212a26fdc59508c2369a6efc6770e1d369e38787d1095535d61bd82529adf139c2844d2186ee094a65dc12303011e8e3d18836993f1e7441b4c839e8e1c4262bc6c10e1930fe3918bf08fc7165c2d944778fc611da5fac3890aee022c5f9c10102f12fc62be85b294eb0d4414983e08f0f1e1c3ea47e38f921d823ccc60d03751e5605281828ea7010c0dc472f839e09d22dfc603037514160dd81b90b92002c0ee45038b02060a250c0611dc911c63008fb688d720ac16087dc886b3e4c3b58000882300ec4158eb91f390dae2ad85030d390cd631081ca86371dbc1928005800a01ca171c38905460b4e1d2821905531d3c3c18268849700c42088f9c81d313fc62b40cb8e6e1f8a046c24b1b4e023406581e701d2010c6ba4249864a200c082c6190c75032e1258da7019638640828c83009a00c47f48071064a200c2508e410e7a3b0c7ce8fee841300f4737812f1d26209a082cff90197023402280cb01d302341258da703ce07ac0f78d751bf6082472040cb819630fc64181051c823fc471980cf089203a2082cc83089a10d4074c0010496369c641804d0e760c9434288030492390430c844d01d23f9c6ef8fad020a37ea124c7411dce032c61f808d008a320c12486230c023fc47198449093e38ac2288fd109e23bb47c340e9864a200c1258da70c32113431d40cb811a01141258da71906032c72081ef0c3203a453a8e470bd611347cb40e98496369c0658e410c32320c0f7842d1e0a1cec342804d1fce0c94401810501d237ea0b8c5d51fbd04161258da70c3207bc046804505ee32ec31d80ed0bce17bc2f58d751c8e0b9c28381c1084a395409740e98496369c64180cb1c8218640f78f051bbe0c944018fb08197320c780808d019638ac21c824b1b4e18841f386010492188c64180c900f200ac02280f9033a01345f88bf3081e11a432381e31e0a1cf439d87470e521a1478a8091011e072c402805b08360e3412f82610552145c397836a8197180404682490c4601142288fd10a02032c2b187711f0e018429840cb811a180402284511fa214147d382490c4602045fa84971e9a191c7c3859d0b2e1a0c26e82891bbd02361258da71906013464f802d1d3a37ec0f580cb018e01b439e81351d8632ec04685bb0c4218647158e4100c23f8c01684431eb90236641804d0496369c64f802d1d3a37ec0f580cb018e01b439d86850e7a1d4c76181cb1fce377c12f826105ea05c4720808d1c320f940828e33087e3dc47ae8d691aea179c237820701d230fc0b7c03f0379041601680db1a4230fc0b78fef09fe0b0c082408d8496369c74e8dfb03d6327c0168c83009a032c063806d0e761a146ef81711c823f9c39e8eef011a3b746ba408d8c0209243118207011a191c7648e3282e3092c6d38e9d1bf6320c0268c9f005a07ac06580c700da1cec3428fe705ea072c130825f1bbe0c9440187410f2a1cf477787bf1aea05c470c80470c1e0234719844b05a60cd431d82b70b7e03a40e042d39906327c74e8dfb0496369c0f580cb009a00b4063806d0e761a147f38ddf0e7a3bbc3df8d7502e238640468e330896183c02382f50396098412f825d064a200c124866f17e22fd45f9863b0b7e17ac72480e91c8e070417182d3063602046b78d2106fe0f0438987510e9e1dfc41882310e162b7a18dcc83193e3a746fd824b1b4e07ac065804d005a031c036873b0d0a3f9c6ef873d1dde1efc6ba81711c32037c046c60f008e00b402680c700da1d043ca873d0ea61d1c06d8d21187e)) (q (ReplayFast.packedGroup 6 0x20443c28265178243c288cd103170e32561d78c9499b7440c5c3911322320ebc1ca83d9170e0ebc141880b1d8e336c0ec805f030d336e5888bb30ce61a0c66d5119875e0e541ee5113a2062e1c14683af06894436216863aa2070efc87fc0b113e543f627c8deaa18f0ee473e43bb8cee0eea860c6d702aa0c82801c585218d3cc61e487a51cc2377a1ddc0bf04d5074615590e707761c0c0e84eff870e396a745cf310d593a0639290c09017440c5b341d78b2641c20d3c6831a4d02c688783a311fe240c8898397022a02c456e8385221a0d3c40582ab1dfe0ba435b86b3034e3a2c58883b303ae1c142e98e809d170864801877b0461202e887911301622b7408a834f070a2d9c1d183c922321e92058c34f2226045487e8397120623fc05882ab21fd074615583bb07661c140eb40b1869e444c08a839701622e8c48188ff221e1c1c0638b670e4a132488d81b305d20dd41bd82ad10162c441408dd11d16137c04c80ab0c8a0744013480b81622e8c264890311fe19cc88c880b0d22194c12c80990156009c0a18186a233398462b9119175d446e08a839701622e8c2648b67069e031c54b832d09b637d288cc14702bd43de35c90f6a0071e0418e81c32005445e35c811d05dd44568568baaa22729841c38e5b221d444631586daa21f32a45d9510d8102021c0c285871745442e07c811d02ea15e45d55109a1f20d82883c4c101b144161bb8258a2072a5c0e28b109bbf16546ef50c3a18620e2880c55b0ace126273cc3951cf2156418a50ff876a051419086cd21e71c1487950e7872a06dc35b82ea85fb0bf413242d582860b52058c0b121cd43f60db86b705dd43ee0e28cce8eff1dfc3b041dd80be0772086c10d023e009a87cce8d079143362c190cca1ef0bbc785850ea1eb1eec13f50f384420dfa878c21706fd43be1bd83711d0107460e88210a1db0dec1b882eaa1d71174243845a8d4b0abc35250e985d60bb402181bc8de71adc37950e78b0e0612872c11d20f1438e0868026a1c30b6428650df844609fa86dc18121b6060a740ce931d020dfa86ec03f1f09436e01e80b6a1b30abc1bf50d786fe3a4c11085e4a1ab010420950d3803a055a3fcc7f90361434626d8d18a19f136c2608dd0a19b100424850cb853e33ba864c2cd06fd1c762d083bd0e39431e09181848cf719ec2f250c5896e3fa2328c2210ca1430e39c83c6a1830a0467750bf8e720f22854c3b904fd1f0601f87c099770e5c65d509f823a143a83cc4010a1d41de32286fa83af179436681d7063d1b5612a8259043a0a72366c6cd0daa17927dec397030104d60d9821480b3016409a4ec987523b221b5c56706d53c363058f0c950707ec7de42df8dfa0b7a081c03702050c6e0289078806700cc18d405580aa2a0a0f0c44103c104de0068136a0e30ea46ef5065875e42a236cc5f9213d0ede1db86d8a0af12cc8324fbf8b2a415a7aec02d20ed3bfe1cb8efe800b00ac0024efd872a3bf224dc44d09353bd601b8ef49e7318047df46ff80763ce20b4c0391eb903ae0b480ea8d331bfc34c4ec5871a41c262bc3a718ad20a601d8ec4866b0804414405d80ba0cd2839c60d20e53f0e2218fc281d300e4074443b8c5a10ea3cac3990f2932ee2c28cba9f6708147d950bd875e3d9a85dc3930795093e304824e9ceb182c73a4f0b808e3c2a214c06308511f0e02387c2a1730ebc75950b78ae642d626285a8a0e315ec83850b38b3616ca858c57b078e3a348384fbb8b1e12f47dd41218242061262bc59318ad42be1c283c2a15b15e482543618af60d8217ece610e1e1c2c2a882fd0a6942ae0a28faaa1530a441ef4c5998b21c32397c3b30e5d1c662d083bd0e31155e23085770aad3ec62ac85610d723ec218ec145076a0c726bac3951aea0baa853c58703050d860428176849f00fc12781c086131204246856c860f0c241b08306a14b00bc2f787f4820713f416381029d2b014474a4e75808a39d2851c03b0bf60ffa850cedb05121eea84fc2c7036142760058ee2a137100422f50998cfa1b3c71550978152198a84ac03b0bf63c4a841c1fd21053cd600d8f34a0fb115483e4f8d9f263e343b744358bf610d27c9c5fb1f25244e48981011219424e2f68f16a123113c83e508f889e121c3a15083807e420a846c0432035422e023901a9f8b18bc1388fc4a107182412781bca037091480d50018c1a4002283c507210511c63138470a113180c10386469e4f3c9c7894f5380c63d4a834c77f0f552506367852c8ccf10e433348298c5220a249cc9231282022c49c40fd9d861ca407e83fa9087010c8344841908614dc42050858c0e4212843c0451eed42162438074a1070b9c09750818c923cb283fc3ed07de116a83ec607090e103a83dc1f100e541e60f580728cd7174c335431b863606ba83bc04f00d9306e0278c1aa0eb18a40ee4e438c6a018c721507385ba06ea838c08b02ed41be2cf86d702aa14c23d4c39f06020f1c3c787a88c9b1c14326856ca0db053c0a98026a0d7163c37e81670aea1e6a834c2e72081419e111827aa0cb15cc7f45057843202fc82b5063876a167c0aa818aa0c3162c2c78b84a0bf117c22c86271d9941762ba81932095416e1da8145030d41662cf81470311415e1d486771cd541561da8151030d414e25f858d20a315d40c9904fa096) (ReplayFast.packedGroup 6 0x2d9c5d7816719062c441438a9703520cac7914c838432320a87dc9f3219f0cf4865c14502c503665d980b116823dc406c8b8682e705cc15a41218b0a0e64055812081b303641c889f306aa449a806c0c7219d336e1d38710936f0cac87d40d981b2457c06383bf21951e663cc900f1ef61f0c3a98cda81b3442406c8b8722ea40348ad8ab5065633fc1aa89b6a2b7457c05881a922e6020475e915aa2eb457c54b40d995ba457c06c81a9016244c48b9cc151ef6332a8b8c67304321d428afc1e322bd45be1318d8885970e0c1654f578d063d5a8afd15f176545b6056817ea2bf02c45a08f7122bd45ae3d28e610cf545a62b1818ca2cf08648a3516584320e243a751638cee12da8b0c8430421457e06c8b8707260ebc1a983dca2b719a469191539746196c56e40d9995203622a8c5830932154424b510981622d02861c15903151e0e3678f9a8aa3100426e426984d21e1c3c185510e9d036606c8a96a15f0e8c8615017874e405c185478985461e22740c50b0a1a1ad420747ab89ba34623d4c281043a1cba3c4c3290f5103663c487ab1d02036279fc5d90bbe19f23c4c7ab1e7e0362164c7890591426e322909a9e7f0eb41c882811e7d1c462c98710a0970e1c88447ab96221eac5d94f718706396a3d5c7ab034d3d562cf8f9a9d332c443398e6f8d06378a3d5c7ab152d2c4e1d78f70896f118425b84aa8ff719c433a8b128f573d5406c474d875e3a622f8c2b10641152e26084a8843710e431087fa82e73a9c13f40ff807a17c473740fb8c8a084a06ccadd22b62e1c5309131152e454c1c68167120223f40588b4122be2d9c1518329073e42bc3d287a70f561e343af874d209605cc2a580f901f603fc29a89f30432086c1ab84c101b201340b0800902661ddc18087b10c3e072a8afc38d06821b448af83c9074227cc58881450645457e1c687a70ebe05cc07c89f3028a05828a9cb87071a454a857c39f215d456e54b8a61016245745b3915b0e422ecc8af8b11050e27cc85c8baf0d8219c46768d6119d5457e5a0838b02ce2b7410c89f3190642e45d7515b86a6457c8ad8b10a2bf2b740588b410716059c10c89f321722ebc8878c83874a19cc2c98c82a2bb416c4f9423186ce0ae41184f45874e1b047a28c56a2b70a1c1f0426b8c0606fa133c26b06c6099a8acc6d702963c3c7a98532a2af3d842b38cd8a2770e2c2bc810102e944863af87a722953c8e6178f7b1ab12d2e31286da964b011c79146af8d5e2c641978b4a8d5f0cac1968b248d571ad42f245bd8d5e16f4355467b87463a1233cc6790cf54366176804305d5347e00a800b016d1fe60108013016502c60588d1f19521fe2763c409024a3b3a68fc3490161336e2c184990ace1442058d13b01620ee41df838f07ba3b1c058838f07720f645d98cdb074e2d9c155912113e5336e5d986710b2a130466d8add1d0a3a7c32d8ba31a3e3b044f94d1f90621d7c058838f07720f641438cdb15ba298486c89f282df04540b7901e8ff302c412e8cdb056e031c392913d053e07fc105820503c6338468f8ccb1d2a17bc01787f8a2ab175c31590df004d44861d98145063a448413651539cb62eca8a8c49f18f5453e20e845ca29b088c04d882ea2970e7c1e1514989ce3d862008ece82a305447b051458e4a36da302c6050cc9445602f8278a187430c387460d85d218340de47118d821c42364c7050d913f9633884c11fc9442e27391078b06100428450f78ba6199286cc38d19b6445488590f69df305440a68026984f1d2c02f827495ef1c0c86c474b84f609d4317c62f0f7502c661380b113e50d2e2c18ef881631d2c66d80c701620d2c14a8af6984f0d243a54bff97fe03240678c26a1c70e141e4474b8e9644ea7deccbb072e161c76087e5026e3ef23a5d0e30e421d2a871cb11228a441a7ded0e31f7945167df8bb2a1830ed486050ff8d7216148a2416f8c1a05bc174474ba2921d2c87f460d85d2183417651498e962e1a8a3c3a9017e19dc2ca84b708c21e1a3a5c74b072e449a8a2c1231cc5450e78584989ccf0bac30490e88eff165473342378efe08da17ec3a90f020bf28a0c21904610ec61d8872120551d2e3a5913ba27627ca89fc29b227b1c94677513b81622e1a81bc3a9017e40da89cc46d105144de1d7818c8e9732543a551358b0612423a5ca611622441c10c808317660ea4339913504d21e043a55135817e2c42883ccdb15b91d2e3a59106a2670ebc72f41f383e63602898cadd0106298266bccd7199e07bc67b512f843a0a04129454f89920ea4339854e95ef2bdc05f8c529f4344bc7d08d42a25f07bc0fa8d2c9b4f16546d3512d9bc63eb46c4512b85560ecc1bf4d219a420f6a894cd8903ce3532893c3af07b944962cf8153031d448e2b1809900fd1a9627586cb0d661a92890c565031d447e034871c98e315840c54bff97fe03546384bd797ae07ac5e7511d819230ba65ec1f103d632f266bc1eb03ee335a88dc2d106fd1c2e1d4870aa233364c0f88d388e1719dc38588350f0a0eea0d3c6730e4a069a881c6450421336e8818b870692336a889c78f060d43c602f8810836f06dc6ba4cdba206336c5c383951e91336e1ca9103170e0ebc66d82ab21e6444c48188ff0506418c5888baf22322ecc1d486730b26439c366907106420c7c41a81510386)))) (q (q (q (ReplayFast.packedGroup 6 0x197423484c508e6390461780db09bd1b466ab84f91a9d16f62f38b2b0b7a2a2419686d116a516f67018deb1ab2209401d85bd0e620ffa368c6d105de0aac4f18b9701f2439c82283a318b629246908e471725362e71986809a43393c0ca90f899ef1d7c3f88e5091a315fc7f94825a1fa380a1fbc58309310f768bd8f9c87b733dc37186df0dce190430185fd0c02190c8e088d1123e0f7467b86370dc6189436f86e70b9a190430185fd0c02190c8e083db11a2363c4c183f7130a132c41243f787ba33dc31b86e30c4a1b7c37385cd0c82180c2fe86010c8647041ed88d1237e34843f1897f0afe25ec1fb8d8b03ce353a6c7c53b0a7226148df897e87bb33dc31b86e30c4a1b7c37385cd0c82180c2fe86010c8647041ed88d11b1e26148df83dd12fe256c29c832b13061b5c4b14d8f8a7a14ec4bf8983123e445c36b895b0656258a690c06902c533de31b86e30c4a1b7c37385cd0c82180c2fe86010c86470403583da904b13746fa43db904a34841ed8ac7228a2caa412c8d113c620948988ac6904b25cc1148299075a402452483dd165606a41148d8f02c6196c0348b8b104a2e4c0c98cbd19ed23468e191c5158e0f841458afd07ba2cac4f18d8f0cb62e2c8028fa5226a29245c988d102ce1b5c3678b5322e22e5a8e5c393201947262b3855d0a11449e89383e107220a621edc38f233a0f6a6c7c16300d234d66c781f103d634d26c7cd5503ce363a8cfc58f233d44d62c185090ace44d406d8498a38f160c2844fa589a63e928e2c4431abe07c46f551c3852234824b7c4cb099a25ba720c04b1c760b046fa466d89f219b2412cfa509a615fc4128299237e47143f185b3075a39042b19009093203fc0b24d2187223482720cff31c821b6a1eec38f233a0f728e0c6df0dc6190c30086411512470c8e051c5a33a40aa8e1c9ad237e2a4429c90b9152935be2be8d6ea37f15f48df51c195122a5c29d8a95217226b27d2c57f1f4a16ba8dfc5090ac216ca8dec57d1cc546ee006800b22c53b7615583391db90eae1468391075546e61d18fe2a36f0ca41e251b58c4e3e1a8d9d0631251115e31e84569e8f1bf410c8f4720e142961c58174a0ef0d5c83b4ddf83ea429236cc3a91bbd00de01b86d8a0cb0e44832443b80c210ea07ec3e501f91d461d28750a3630e9c5714feb870e3faa0dbc5ff036d3f4e1d183a1073e2bb25c8c57510fd2e360a58fd291a323445c885371719234629d853d174d233e8d888d10a6e233a88bc34f222d46c629d853d11d10bc60d082f09fd73fac0bb4d7d9afa07ac6d651af8c16104a8d6c7f10b5146ae29b8b6ea353005400580b2a34f2c248d2c5371619468e5bf85371705181e2478606951f01a42964a85951e2a1429b8a86951f14f429d8a8ea3430e1c668517ba2f620da8cfcc590b5146761ba836d05d5466e08a8164a333163c1d18cd0a32f007400780b684a7067c1294f3787460b7a306c38f1e6d0ab62ba89348223003c15681110c19400e1cb900298d313a46345195821a06028c9c38702ed094e0d182528e571d0c205872b0c160bba8c8c5ff0c060baa8c4d1890819463e3008fd09f6f0e9c7db830aa31b276429b89daa31727b429b89ee949b15d42b98571149942c61c690b0a3130e5c08f804102f9461e0cf81a1042136360cf8d8ca30b103c00885e4a307028c0134c69855a31a2335c5c90cd5435e2ba857314a5259e86b8967032628ea86bc197032a24b249ed0d7127a064c4fd50d7832e065449150d5872a435a864c5750ae2296207bc37501ed36360d0820c9aa71d7c76246078c0e435262dc387070a283a5fecbfd019e03246074bfd98b603545fe4c5398a6033c6744d3385ae4322697cd331aa607d46974d5383ee34ca697c1ef1a5d34ce69981f103ce3632699cd5303d634ca6c0d1831af607dc6c0518383de07ac6d95181864e058a8bfc1470a5d45f61c2889ea2f71f4c2d450a7814e429a8bcc5730ae22e6a869c01521a545de2c28794a2eb005c005812e8d571ac435551739d8a3a34871477d9ff21df48384cf7998216fc67b5171874e0e2437e9170a2db086413251639da205928a2c1a91a9944b61519164a23b3dec3a9817c9f1b00c47c6500d8b0a060a361c341039e1b0c3974f57822a3d0e1a781649e4716142854e798156044c0be4dfba23a31ea605cc0b0192314a6e8c1c1008605925f9ca6103222e1a06ccca901b22eca5f6c6751bc528d62ca80bf22c51c461d18fe486070e9c36087111e860c0a245c38b091528a61ab8162891715e45f940d98dfa03640638f2309160c9c5c38191074629844f98a291caa3b545d18bab099215dc51a83b91d66136c2ca8e8508c22ebc5f6883109c61e6a51acb110ce60d0c1ab829d101644b2514c3a315ba1abe1c28fe289173c8c06c80c713e62e1c0c883a314c228a42608e851fca20e439c8a351caa122c73c84db152e37d482d86ae946b2b748a983851d820f145a0832920b62d9a514c0d91e462e1c0c88a610746031c58886731eae39545d184c9017e37ea245c0d903220a048a2900d1caa1ea42608a351ba20ca42458a28a2bf161c089916ca2b71ebc62b4f5785363d5a791cf2306aa27ca791cf2322630e4489351099cca099a87dc6b91db93c8e4f9835521f627cc1d7902b21720f741f0838107262b745a08a612262) (ReplayFast.packedGroup 6 0x19c45e045ab87e20fcc2d585ad0ad9201e22188069393135479e49418772062a449c28f03660952412c3ef07e6250223bc08508ed20661f783ed0c8a116a40bc3a3078d201e1f783ed089210e47024313861e0c4a3f6c6490c9609ea3dbc0c900d901c602680cf089601c2223c04f088d1ece029802f1e4d111e017907a806b17cc01a4437886e328428e8d0a886f146c28c8ca4886710cc68784371a0d10ce22384331a111e4e20e852c88e72f9c28c8bf8806b00d4239479180a63e7a3b6c0431f311da65c2867715e9093e173824e85b7010c16d47338bd21fd2283c0470a0d1cc63388afe88e711cc78b43d1888a0f42381c44308722f9237fc56506f20632356cf95099e1092336c65b12f5170e3018207048a06ea2dec3d7052d149e0c88360893b19cc16f403b8076170a235c59b075e062a1ffc0310be60ffa163c3951cfa43cc34042c388720b1a014c66d0dc600a416184431b2e08046e042c38dc61b7c002866d0052078c2168625088638746e090890872357c707802f0a4611ac17b8cb680531b8c24e80290892367c78885008053127437185010dc61b7c24e86ad0e6200a421685230e0619b40f1800509be1894224804b033e3e543a184f106620b0c64e8f8707da1b2c29386ff0bc90cc617b83310f2216f434287ec8e63112471d4029800a1b8c24e842d0a461c0c17b866d03c6137c16085f900523f4427883310b7b1e4c3c888170d0a16f2381c44919711bfe2318f4c805300a423546ad893a1b8c2248bee893b0fb421684df0c4a1b8c7f8849d0dfe1ab41bc83730e060df43828bb7213217948c28bfb033e06842438259179a2f4413f8bf7045e098c44946ad885a1274356849d085a189484e46ff893a3fc437186ff1e22308237fcff10dc60014216849d0a46302436f8c47176a19b40f182f70d5a00a4023846b18391ab635484df0dbe18947e8840f090a11ec7a686ac8d53149c71546a78dc6353224ec6e31fe21ccc33686ff0e621b8c36f86a70cda0014015805103c610e424e806d01a6343224ec02b03c61cf4777882b093a081c3544733887230e2398c4391b351bfe10086a988723722353c4391c5919b621684df0b871894323450188721124712449d8872358a21ec1eb22310aee15d8e25087a383a163c4431c1d0aee20a84330b8500de2318496800b137c3128005085a191c002842d05761b9c36f86e31c06137c0f182c7008a011c0208c9b1ab200dc21c876f1bde0c942918dfb1eba32d2163c1e3085a189422484391bea37bc3629091185e37ec6fe8c7b00560134036873d1dde06bc37f400585761b8c37386250cda32d4027849d185e00ac163806f000a03540f18f391be90b1e37186e70cda32d41638def0a360aec36f8e0309be1d0477386a90a81127637186e7058e37bc35382ba858f1b8c37382bb058e37ec7f8849d1be90b1e37186e705761b7c3368cb508a20b1c7ed8469009e137c31285011bea1b148488c2f1bfa31ec015807900de1cf43a38091045e1bfe6ac90891b6d140637186250dbe1b9c26f82bb0cda11441638fdb095e1bfc7e88be30a02120c3998f4c8a030aec26f84510dc61b7c373866d058e3f443128fdb0dfe14042c18be30e620c24399c5271f0d1cc626f8625092e38ac3b884630d963cd237fc2c71fa2160c356ce631f0d0b1e7018045008e0bbc0b08c9b1ab20b1c4e4466d85761b9c371866d1bde1144291466d85761b9c36f86e31c06137c33686a989e213f464d80451fa21154354466d8dc61b9c02982bb0cda1f843a28cff0cba30bc353cff10d5119b637186e70d4e19b46c946a78dce1b8c03482011b6d19b615d86e70dc619b439e873b1dde1a143538c2f1fe237d47848cfe8d4f1b9c3718db705761b8c37386250d4e078c79c86a9a2a237d2353c05d04ba31ec24f84a71bea380422a8d6b211237f40d78d588cdb014c3368cfe85a7081c169466d8a8a169c6fa8ff1185e197601580d300dd0aee37386e3057636da2e2c51b0a810aee37186e71bd61b7c7018fc30f7a1d1401885c50cba37d415d8cb5009e01bc24ec0cf18f50b4e12190dc85771b8c373865d1bea37ac36f8e031f861ef439987450f661a142e2882509be0aec2158458857718942918def0c8e014c01885f717c22f7c0f18207040201c46ac8d93019e1bfc0d8880500ba0e2415d849d05a5197637186e71bd61b7c7018fc30f7a1d1401885c509be189432e864703c608046c9805100e5197637186e71bd61b7c7018fc30f723b9c2e2882508a619146f7854100a63f0c3de87450f661a1428d8cb500d2364c310865d1ab200c403780c70cda0a7c14c85bf075a4062336c2431bf5197601881e70dfe072c038822904ba031c14c45e78c423cca2e2c6e70dc6110c6f545c39c2a10bc71245bd8d5a170c7c844df89be00ec32186010c0619042f386e70dbe1b8c21c84431abe38746f5802f058206c423587690eda0bcc34288190d52170c70785231fb2365c7c88cb689bf1b8c37386030c02471401d43db9982079c66741ab8886379a01dc3db0c822dc4321864115121b8c36f86e70c82180c30086430b7a0cbc6ac86e30dbe1b9c2f386410c0617f430086430b7a00ec19781ab0c021b9c36f86e31c0619b46f5403b865e168c7018deb1bfa35646db8825007606a41ff87b70f72201c40c86a70b8a)) (q (ReplayFast.packedGroup 6 0x17943528f869077010c795482783f2390a40cc99513a9205e14387248ff31ce4398c32922951c5e599865b15551b5e37482ea8da3014c21c8c4c8bc345943d345dd8cea19c458745d78cea1cc2077c0ef1d0e12961b68180879b12fc1e6447389be191a11ac1a904690fbe009809723050fb6009809f104d0d6e0098609210106ae1c18fc6802732740d5801310fd06ae2eb83ee8027004c434885111f1004e1f781ab08e60fb42c5801311b2129440c88b506b6223a25bc4bf19a10fbe43484b71206214436888f887db12dc4818869195221442f085dd0bae2fec36b88fb11be12cc23983ef07da233c22d86710cf618dc75046d7995217742eb84730dae14dc33d88f08daf32a42ee85d7106a203c36b83ef07da116c25e86370a6e23c433886928daf21a442885dd0bae233a2f0cc2f08e5177623984b71206065443f4323843a0c8a2ebcbf910d1173e73086d888e7004c46443f787720eae10e828504f50c8e1dc827a85e31b5c19142558b3e0c5202ac387102d00960f88f8c80270bc40d5802500aa004c1488391096e09541d783d910760fbc1f688d90dde116a12ac05500260a442ee85cf014a40146018fb50cc6224c790876d04a90bc602a8391002608f61488b12804b12dc48184bd004a08f425b8903002616341d7805505220e441ec8b910b520d4c3f787171cc21b644554025875e0154009829107220f642ee85cf200a0fdc012423d9952242a012c663075e0154009829107220f642e780a518063ed412a88930ed9004e4258869096e240c0128ca90026064c43f401398e6015400987f9096e240c2668b911216006c4554025995201541c883af16263d4402a90b9075e31cc00987f90722175c1f780250bc239ec75d8187047a051436d82b506fe23e4239890b0ce622aa010c58f20e1006e1d4849c802701546398c6100aa175c012801b0026008476d83ab05e1205663b916f1bc51fe61d682831d51098e66f8d2504c6318a1fbc3af014a1e547da855921850fc61438c3880ab015443443db83ce07d46d141f3917e332a05bc815194207940f94055a19e01545f784b70bba173c05b8bf90ff219941f884da816f12dc48183f7217222141aa83db00aa21040c980b70da314dc47740b78026173c0de85e107da22e44748877016e1af4457889d06561b42442c88b0a6e22221edcca90026173c1fb81bd20b6175c00d87bb21720d542eb85e10db60f6c6608cc9197a22121edc5d70bc21b6c1ed8cfd19be079444743db87b6221205bc013004202da620cd271a1a129c6324be187523d1a1fbc81900aa2fbc25b84dc80ab015440c8be080ab33fc02a83d700360094009802105160bc45f785cf037a17742eb8665111e34bc69a864709a20fda02acca920b62fbc67f80db00360094009802105160bc457f83550b9e06f42eb85e100aa42e436d86f480ab31cc2ee85cf0bc2199435e83f103560fdc6428e451b52310469a805495ff0e3c57f4cff97de2f8426883f70bba173c3328ca918e6242c3388ddc8e2f0ebc63985d704f63f7413c83710e2e0f6265cc3931e9132de32d8ec8996b079c6cf4891875219dc05f8da6910b224444586c1110932866bd81e91b65327625b8902913b222c45781a9113923961d382de91470e4458943f79146196c47243f187e20fb41fb4c9b9caa136a640c3a1079131ee21f904898e717742eb8c49995219f25dbc283176d30e61c983d886470d041914c2f832e212a1f9c0f902c90d6e0d588d907e60cbc1ad87a70f5a1d7c3e98e4f216e03e47b088e492df13144b74c21882e12a260ecd530fe109f61de827c816f3b0405b901e93530ed40a289a898131ae484f4bf9822e2fe2428c3ef07e62142601c02500260e640529177025a05f2600c4b51fd12fee2ee85cf07e20fb42c380a709321e543324bf987da0fcc79142ed871e0bb25f2c3bd1d65218e2c3903490b70d540b248518b3e45fa19bce8d02e90bb6155833705d920ee42888630326065441d906510b52bfe1d79014917f079c67043db997a0f6a403c32f06b513de25e85a8894b06ac2d183ef11b2232457f88ef0a6e21a447c8819069e201c5c6888f117e0cb4252887f022a13dc3928c9a89ef0fbc434853711f22e3445f81ab11b22064447832d07da13ec67844a58a6e23e4403890b0746163c37e83ef10d22e3445f81ab11b22064447832d0ae20fb40b3838722961e943d38e610ebe1c3c72784f709f61e7c2528de695ff0fb435c850f023a21a2409c58f1f391f2e06980cd180516ae0698c00896f32a42ee85d70cfa2f9431b81ab17de12bc5fc88d91216239426a85950ce2212c25b8aff0b5512de0668693096e1f2c4094bf987e20fcc2bf859b17ef1bfc2b64bef87de0fb422c8be097cf38c4714849f190116ae2d58d26817b1c7c6c580bc97cb41fc5f04be3987214646244be183562362297c5970a5d2f7e1d78f2497a31a0433a80bf18e52f361a3860c976f0eb478f47f38b3616042d94703822e1af22fcc3b91d6506ae1f683ef104a1c0c21685d70b9e10e42218647176e06ac16180290dd2383470589030d2e078c221843907de0fb429d853d0fe636540fe8d5b005e17e441582c11d152ede1f683ef104a1bbc1614825887211342218e06900f16744124703900e0fb41f787030b560b0a5dac6711a252bfe2ee85d70cfa) (ReplayFast.packedGroup 6 0x1f5637f8d328f0f0d3c87d437d86fa222a255c3a10a8e152425587870faa0d7c85f48b3a22e3c2c604434182660d02389c6751a4d09ce1398d27075e0ef439280bd118909ce13987131e7d09ce67785df0bb209cc34042c5858a008a458c575070e4662452c3292161226e1c38d20912f15d482748958ebe1fc485b488387160d820f2c1a1033e305c60f81e518451276266849c910319cc2628f3690f30d0c8ac48758bbe174472a866290df0f5c670486d91fe02f605e886490c3068c0d28bc106fd02f612f834f017a21560a38162817b21542ef85d901792156432885511ea067c12f911711d60c9c0d08e47117a0cb444685392206235242ac25f0bbe17642f18865069e23d44838e471c661b6c45e88a90cfe1b043398dfe863b06840d283430639214e5fc8864909f163c38743df8e020ef47494023875e008a0f4c8310db1008e011837307be213c1a980230dde07a4446484f80460dcc1ec41e98342067c5ec8bc903d22f3a1e9c3d3113d0f861a483d887a7196c470402380460f841a98eb90342067c89488528047068c0d2837f07a60e3c0d081a5033e213c05b87210dc60c7c43281630266008c44a8897114a0cac1518f452172226a011c19f116622f40d4832b1a7500660088023025e00640b28860909f0f4c6c6888c908b35240f38d868fe71b8c18f471983d634b2162c1a3034a0e441bf401984be0b1400c885510de22c40ca885b115900663f9886506aa006429b815d028e23040ca887480330d541a185d9003221e445d88c305460644422884f02ba04cc0a388f30e323b341a188bb0ba20044436845d09a2104a38cc3270dde1b9c38c8f45120921b622c845b095e18dc37786e70e3224143608ea2909f234c0ae81470a7223ca3f9c16510c913fe194834185463d12162c2c5068213fc1ab87f310a913fe16283410ba20684008819f042219147e8886d109e33ec27f8cf0909f0afc427486d998e13fc66143418682067c43684fd198d21b60d084fd03ce33721a0c881020221b2162c1a1033e32246458c8f11960d04429888110da0b04162913b191a1d7c1a18c4d0f4e452c4414341833e32246478341064e0b04427c16510a90d06647819f191232341ab835306822154427885910ae0b14890913a9197079c64447f38202213a3c5c59b187d1af62bf84d31e790b2e72b8f1884bf219412f82cb0fe621ea165c71f0e460b2c46288b3120e14d61c183a322d63f1a12fc5350e3e241c29a872304be3bfc462425f8a6a1c7c39182cb04be1af40638191115a232c2cd8e47116e2654151878b07720a745e8478b9d66062c46081331e8914d616586bd0f16064429a88c48f1706840cf81f28a6b0d5461742cb911a097e5e98c9706ae1af42ef85d90ba200447238c85116622f4454838306520a8c1cf83c50f4a1e9c3c5825f10f6160472a8ed507323fcc20988eb0302241c33f80f90ce60b2c27c8de884bf22a40d0816703222eec667853504be31525eac5df0ba239541cc866304a52f4e64b83570bbe17443328c651c8e3df40cf88b3113e22f41cf8329054636d469d83c517a62f541158f1a98cb0d5c0d0819f04221af40638c6505360d5c0d181a50c8a058c0b286ff0772051c1bf839b022e235447a853911d5325e63288c497a3229c2ef85d917a132161ab82811b1931de38f902e98cb0d5c3918c2f82ca30bc85945ab819a16aa35ec6bd14e931361ab8355110d30be0088023185d29d62ec85d10342067c46288470e460d547a58a7509aa22343238d2e8d7b17440d080110046178c45983831c8e38cc45e88a906520e7c62685b90afa160435e88eb025e21ec0808c65038a2234639c35702c9319664c84f9192d31367f98fe3120d30be2be8581025d30360d0819f180734ec0f38d7a97f7173c78c4bf986ae36325f7c57d1fe52e462be85ae932b0cac19788b69217052c7874903906e3a12199c74f06651e0e2ce878291f7133c2db47dd899e3d8a3dfc2bf0fba1efa158c3b3043a09ec1cc837f05620acc1ad80990156009a47cc4b51dd919b6336894c91e330243a1911691d3005400588e891df04748de44bb8b2212ec20b84ac849b1c7c12648e98b360b540c443f186a60fc246fc4ed029e14c21adc21d04ea3a441ad825080ab0e1c19b80548a13143484385088b9f173c3d2424d8b02408a11fc23f049a0dfa124c5ed00a207bc12483d091b30634467c36d030523261c79020917f192431685e49173013401587b6916b345c0678c628b6b15fc26985b48027004c8dd48af80264652455c01321a922760099162821b004c08646ab80261aaa449c0131df10b5600982d48cf3004c33c488f80263ef2445c01321dd074600981d09113004c84046cd80261b32442c01320d921fe0098ed090ef004c76942098026082204ac013012921a60098f3a90a3004c79645e580261792013c013004d212e21f91389083186402881f1005e01cc2f78fa889073b8c2e984668867159c3a18f95164a10cc739811d05ba108a219c43310821d0c2418c0d08f6341c06a844901be245a219c74308f6158c0238f95164a183c428876d023a21a4219884b134921a63a1847b09061bfc7218cd701be2ff448748519f2a1d0c2b38b250d72108a425c6ff1a1207dc0f78ce719e6334c541805f03112106009874308c62c94307819f0c4e))) (q (q (ReplayFast.packedGroup 6 0x342a02dc75919fa18a40ee805b0066016420a8c6308b201b202cc0650c5200cc682805908a6342c21b80530eb2077467e805b049604a202cc0650a2a10a4314843703ba016463141fd806634143768fc31a5107e63768d2880cb01940edc6ef1a5501b668b80cf0066341421f893f01c60cd4138808d0d163492032cc6300da33f431480591ea6076c685806503e233240d7d08919d901960198d0508622a1c43c89a480b30164032406d99fa10b40368d0b00c63d4c41d805b199200cc6828411025334a43748d2a80db18a4036907520aa076a036c05918c5016e5e381f1199233b40218f8504d609bc1688e7c80b3129c692827119d900ce0198d1d00b2329402d8d0b00c23bda02dcc6300b633240198d1d094e34943118ced040e04a202cc0590066347402d8cc91e5e33f4099816300da342c3338cdf107607f42198cec80db01640198d1d00b63324797813302c633f4300804508a23bdc7888fdb1fda3f4400b8cdf1a5213c40f58331056e1f0c72a812680b701640198d1d00b6342c7888cdf19da079c2288fed1a52189c01781af1a2e3ce4036820b058233f20d7c0590066347402d8d0b1e22337c676805103ce11447f68d29005e1124039873d1dde11c4415820b19f9016e0198d1d00b6078c0f38cdf0c52318c094cf39120904161008cec80b701640198d1d087201140828d171fe241f4609808d0bea08bc3d980c918c500ce02d8cdf083e342c0198ddf199100ce019868700b6337c20f8d0b0c2e10b40fc842500be13c43968ca4806700cc68b805b19be107c6858105893e318a019c687085a12242438c13011a041466481f50065041624284890d0e100c200805b19be016402281f90e66005c02f81631cee04a202dc687085a016430c81ef0a0e1c5439e873b1dde3c540828401040a113c24484871a16304c046805b035e329416d8cc8840b1a1c08284030a0e016424782051991123e68b81050e2a1cec3428e9504ba1cf4777850703de00bc0338ced04521a3c695808d07ae123c06f829a820b1c54192880303de1a1c21680591cea34a42f581048e2b01440f78687085a1c54664802f00e51c56283871500b10816102876c8a0f07bc343842d19fa21046768cc90a0e1e4460982430f861efc24480db084a32ec05c47bf885a22d400045078c321a1c21680590e760c9434288030f6a31746528d2901da39d44218e550a0d1e46015842d063507e60fc8cec8e6707ec3b641f980b201140fc81f703ea33f44458cc883f3107c68580591bbe332430781f90f824234609808d00561cca20fc687089e345c3c8841e8f6f078c4088cec8f231a1c2278d1719da3f1447946878d0e0c9c31b80591fda1bda343c05919fa1a1c66487158b7608161028cec8d0f33f4343879119be07fc67646878f22337c3db86870e291ede6ef83431fb2342a3c8c02f0d0e01647f68d290bd601442268f8f02091c5622689a48d0f01640f181f719fa16ec0fa8cc88b77183c3b6441f8d1a349202ccced00b23474648844d083e342c2dd8cfd0e2a1a1c66480472002209c6948cdf0bd607bc7dc468780b23474676841f1a1616ec67e8715089a32442f781f50d0e3ee466f468780b234740fa8ced083e342c2dd8cfd089a1a1c03181ff02ba20444d28d25089e1a3468b47158c32184c66f8d2500c607fc40845bb883e342c02c8d1d089a33b464881f70b763324420881b0f7e337c30982f31a4a09c43ab45bb80b234740fb841f1a1611346768c91104e337c30c849b064a200c7d1808d048a423c68b868d0b75107e64880591a3a11340168ced0c2e107c67e81f70f22206c39d87f519921a142f4808d211609140fc8cdf00ba19d42ddcf591a49107e02c8d1d0c2e3244226802d19da377c6648047200234a42f584fd0fea1cb40f78ca519be017c44541ad9dbe337a032cedf1a1501666768c6319220134016805900ca078c1058207040233f40b28cc9057e01b468b88b5089201bc24f873d1a163bbc22881b1122e17d420f80de80db337c631804d1fe2304c3db873d0e763bbc34281ad036206bc11485bb011a072c842826280cb318c300806508aa1c542388d25094e342a032cc631a2e127c47a40599922318c0058059194a01846858065120a180422a8715094e3492032c439009a078c10582071f3e127c67e8cc90e7a345c7778ff120fa3bd4609822f01190166648802d18c60134099815d00ca078c105820119fa337c02c88b900da304c7f888b480cb10cc664890b19be01940f3862708a2269479c84491a2d242e631862900c63ce46858905893e345a219c00b18c60b4c60980c90866019429984370c52247479c80de88670b4c80d84150c4e11447ed8f391f2a10cc78348f59dee342a20fc41f011923ce347808c80531bd401486fa919f06240c38559119d0b7616e8f8a91d7035c000424b8886092a470c00f0016055a46fccf7227505ee194805481ff05ec07f423f8dfe08fa1f8c3ad07e1209e37f882690771bfc41d436b8ac20daa46ac6ff1e55234e1a1890a9197167c46f42db82b20b6a293c3870a4d0df61bb837c8ca3197c32848c18c66455217ec6fd05f903f601c80fc91770e2464148af872e22ba3c4c3830f1108c61ae823087770ea41dd41d1867607423bfc3a90efd10d60f8843491171bfc54145fd997646220dbc5fd036d) (ReplayFast.packedGroup 6 0x8c03a8bd7058901960088023075e0ed403a402380323034047401f80320684047819f016e1b8c0cd40118336023c00c81a1034a067c0d780b7003e0db43f9808f0046004419688bc8047006404781af1819007e0cd8011017a0efc03840118032177c2e88011003e039c0118065212e094a073c0e700320684047819f035e02dc0cd88ad0dd2023c00c81a1033e303442282c10e31039e00f80190342023c0cf81af016e066c0d286d6803f0db400c8373058a2312008c0e7035e004400c88a31189004604780190022007c0118899016620f4438808303c906be0cd808f003206b60d0819f0dde3e8203ac08f00ea21620d1c5191b9106763768d488337023c00c81a1033e44a20b4c38323310416367871c81fb0ea473540e781ce2312074c5811f05039e00c8bd50045023e446801910a5019600c81a3033e3f5c011405d872e429a00cc0650bbe17642e881a1033e0174145829305221a0400c80fd011e039c332864701d20f4c34584d1196a012a07ec06500ba0a4c446401980ca0174148829307ae0f541e7888d0ba2177c33285d9034206940cf8d2f1a6a3a4c32386e907a615ac175900509a2433400c405d99522194032805d020a03f44614105818e29d207ec05d120e19c479f81a10b4612f4082831d114e22dc36c8835101e1a4c31b80fd110e07143928daa80bb0174483887b070e21b4094c1951cb50176032805d017a3cfc082829706ae1c94094831d0bb2178c0b186f5028e1b6a094c5d10bc605948cd870280bb21d402e41058342068c8544103a09231ec2228e2e80bb068c0cf80a500b903f61ab918681d710f46c981e71ab103a60d0819f1b52079c6bb40e78342067c6d581e71af1023e1ed8d3903de35ca046c3a9093901d6196885680cb32a403288470bbe17642e885e3034a241c046808f115219fc33980751782349c13988ab04be1c9203ac0751189023e2ef85d90342068c1dc867d04fd023603288c5108e45f446289071cb601d60cb886c80cb211c04788ff00ea019444f8299075a414c073406587220ebc03240759952211c04788ff051a0a1c1d780e9011a0f541c9807481d3064c073c87b07260192047c72315fe097a046c9070bbe1764454867f0ce609cc430407590f6004400f889f0166020c60a407187be1c92036c7c7101a1a42032c6ff1d2501761cc825880b72e941b08a6280b3161443b8e6280733f64547403586320c5c1bf403388a23fb2012c0251a3a00cc6828441007200cc012845b006900e667680251a3a00e430886190c26337c692827100c61d5c8318ecc8073318c0128d1d007200cc68285ed1f5200e40128d1d0066341402683d0806b00d401ccbc703c6009468e8ced03ee33f40f78cdf03ea332401c808d0d1234ac69287b704e23eb400585bd061a0c3c7d98ef080731824122901b0376003400582d7059a077c13685d3044e0c4c0ec4035806a00cc6828031004a3474401832500b200e468b405980b2304c0128d1d0066341401887ff1d86424c2348ced01b6136202cc803064a3c14631403980e2318a01ac0331a0a009468e85ed1ee618ec68580251a3a18640d6402580da009466f80331a0a00c401c80350eee0c9418d4039807233240198d05085a10c46858627035d00d60128cdf00663414018803500ba1ef201ac039199200cc682803100b2342c01a8ca500c23ba47e18d171a5201942f9808d00b60b9c6488ced1ad20b4c2378c1280cb00cc6828f1702d211b42378c91011a093c6094035807233240128cdf03d601440198d0505ee3e440e4861b04ba34946b5808d006a304c1698cec80b3009466f80331a0a00c402c87c500bb1d1418d4059804a337c0f5880505ea017412e819b0bce01640468d6b0cea349202cc05100663414018819d0be60ffc78b80590e7a0c6a02dc5c319d901662c880331a0a0f945e18bc507f205a404787290182318a01cc02519be07ac02880331a0a00c42fd803900b21cf439d8ec31dde42540d8882b04520ae415e805b1a2e34a42ff822900663414414846921463c54342802519be33b42fd819d07ca2f0c5e28c6300ca01d404680350456195c60980db1a3e3ba4685862100ba179c393826109c61e8434c408f89ca03ac2ab406599be34941318ff680b700cc682882908d2009466f8031109602347f08d251eda318a02cc02519be00cc682803900620c6a01cc03308863412012c1050066341402c8c9100723324631804d00b633f4221802480b700e4664805919221d640fe86ed194a1ee469480e70eaa040a01ccced00720b4c63180c9182500e602d80331a0a016464880390c5233b4631804d00ca1cf43a08ec31dde3b9c0fe8cfd011e3324844842d08a6342c27d85c5094e32948788d24811f07c47c9406580663414221806e80b733b402c8c910066341468b843f116a016c67e8435199200e41698c631826013403c846f00de1cf476187471e2e023c2e080fc80b71d64652804f0066341421f8059192200e4037873d1d8603a40fc405980b2345c0198d05006210fc02d8ca5009e0194664864f1a5222d42fb806f0e7a3b0c78b846d08de02348418c1280cb016c65280591a2e0194036c1db19f901960198d050bf610fc01881f1088e1cf47618eef10963c5c789808d08d208a47f08d250946318a02dc0650a2a18a402f805b1d9a)) (q (ReplayFast.packedGroup 6 0x17d632686508be7139c0d682730bcf101c8e345e590d220ba2f1c0ab011d177e2ae807e8bb30e0c398414182920502249c099092517062b885c08ba315cc5d245c78652274a2e2ce550a0e168c266872521a1170e14e8ce88b8315cc5ce45bd803e16d634186508283050400c4599896625f22aac7cd08ed141e5ef85068a970fe44f445078a0e416448f450b813201fc2ae8e528a0f416427dc19713b913a61fc89d689cb00841c18329059512ae7ad891e894f19dc88486d88947133c2008458893b03c413a44938156006223cc65b08f10f2e27483ca891f19d47b744778b1a02fc33a88f888db1fdc1c187f8888f18cc36d44419d4e0ad2214c3b9043a10f47fa81a1224606320f2c1e5085242f45c1442988522b6c2238a5d071a260c0c88440888f079485e842915b627bc0f29039167a2e0c7238b63073e0ca412686af176110d632d869083cb2ebc214898319522ec42c7843514ba064c0f24435930627bc2148adb175e32a45d88fbf161a163c2668447086a2e7c82d86710cb62d8c1d38e9e888f10a456d8b83070a2ebc4c18197088332a4223442993de10a4236844088df0714133446d87220ebc816444ba22620ca220c4291c662e0c4c18b0d19522ec42208a5d03220e1c223ce5b1761110672a83f9173d05de1c58176885311042148283114627ba214cbaf130610a42208e5514ba064c2ba84cd161a006c64a8bb0888310a45d78983099a27bc5c181971caa29742ba838723322ec42c68cd1073e42ac5b14429930627bc5cf844107220aa45cf8b0d130632a42144441975e2e0c0cb857319520f3c5d8403b8dea00a401d86fa851b0e44146874c887f071438543ff87460ffa21ec3991cf110de75e915f01360684780426b85062f32004c00904d510d675e915f013606847fa443387220aa61418b1284831554154423b847609041bf4431822602ac7da442987f22ec220fc3a3073e2d92208c29d04ad09ae13585c6801309ac00444038afe133c7d343ff87422c3a131c67504c50fe651a87d10db10fbe75e87e5013606947fa42b38e422bfa128ccbb2315092e25f824a83cb29740f28ada847f3a44128835b056608fa1f6c1331fb90fae0ec805f1fb90fa60d4832b1ab10f9e045904287cb0e8c35743df876a3d9a1e8c3a31cb241c2078c0f107a10f6e1d183851e610f4e1d08cd087a3017c0ab43cf897a19c479b43cb821e3d821dbcc1d216d0cc61a4860c8573101482f426b99520ae413583eb07d224242c6906b0f9e0cc211ec39104790dce1488eb886170c140f6830a86c310ac7d542738da61b2c00f426b84d609cc48043398b3e023c0c743358d724392139c87d04e623b429b886720b223da17ac4bd235902b604d80ad003109ce13982f48667100426891c9092509ce43390bb04e6231a18bc863014e161c18b43318ce20f9c1f484bd09510c7e1e5902506da027c04981a1030d0c5e8af810703060db40c388d902860c5c0d0431b8796457c18d431d8e72438a18dd025013606841b6818680e341541da8585030e06340a6856303a208ac0384273897a09ca038c0711f9d0c6639280d8862f158c11542b9920209ae85e826b118d0ac603a80190812142a135c2b9063209ac15883170b321c7c2da8bf1119a236c5f2853911b90c5e13582b1062e15fc466831b11cd0c6615c826b10be134c2bf82b110ba3e9c18c431b897209ca18cc4b904e621aa18bcf3d04d612bc269827311cd0ae618b82b118ee0ae218bc2b1107e12e463b884d04e716541f383e904e50c4e7c38ee50b92002c207430f80c23b8a17ec00b1f110af617e877a84d709ac158887d11ae130c15e88a10cb63f9c17acca912110af62cd8f97031a21241de82b9857a2422135c57b02ce32a448483a30dfa0fac1f4859504d50ac62cd826f0562135479e82b10b360c5417a868309aa0ae42b7858112121bf41f583e90b2a19c433d88310f36059c5f484b510e50c360a38f810dca058a17ac2c50563212415c82bd05ea133c47182b905ea12bc1588909049a21f217ac2f51ec621f217ac84905720bd47b288e285eb132415842e78556430215ec3a31d0a1f4415e42db85560ce41db42d781f20b56040915685a312d46d342c589aa208a15ec59507ce0fa4338854a857342f446342b187ca0fa4293857b08ed09ce33d86711c3109be2bf8ed884db0c9c0b2426b8f3a240a131c0bf074212fc0cb858d095633441e6835f200e1fba130c08d1379097e1d186fd04320e1419942599bee07ac6d142539516196c534424f88f63dac781424b811a1524448422f9d7e220a115c1d11aba01fa113c10703a106de31f81b31cba06dc6ba82210d66007a077c0ef0ad904b61c29198824f0064093812d01324032105c1f11a6d081e021826a840b087413f420186ea3a5a0fec7df104107e674284c11d410796266889680b3112c4754011802201620efc01111d1077600888be83b7004415841d180220fb20e4c01107dd004e00880128363004445741af80222272086c011021906b600886aa834b004444941a180220b520cfc0111181066e008867881cf004444740bd8022074204ac0110d99023e008888480eb004443f4071802221da032c0110129009e0088f0c804700443f5401f8022179200cc02700230064047819b035a007c008808f003206840d28065063e) (ReplayFast.packedGroup 6 0x55417846aba0162aba1b1c4db1c6904162cf8315020908de1c2917306c608da236c46d216d1a960d48d448757021c32d90c4847f0ecc1cc821d014a0a1411f83aa81f7073c07d4699844a19f2343c39323963d040e84681874a409a331c7a320ad04165ef81048cc3064c48f42379d8a022c11b46418cee344a31dc3a90dfa44b2310c391052239222fdc65b13710d161498344886b12d421a426190d20982199c583066506de1a681b685c30b8431041278706049a2efc1b303c90dae2b4836a896f065c25b45498322412a103c3a10746255a0cdc4bf0b3105c625f8918820b12f4082410f8ae62202082c9dd0bf6177c0828b03021e2b3c1ed8ba4821f163408781710b521fbc73086d9174905c686b917722f104162ef8b030bbe27742fd81710b1a0e842cf8acf070a18c466887a50d9e04142a491790f9a19bc2738fcb095105c61de85df13ba17ec087819b0732047c7d5810520c6053c0b8862d040d066e2c690d70336294a2efc9c10bbe17ec4ee85730b1a42d43fb87390c6226e22efc5fb13ba18ec0878ca90bbe270231dc58d138215cc0cd899a8c630e8487146258cf6287221ac675086917ee4e089dd195217140cb891f0bbf418c08f89d3139a27d4194838317f517164ee85c3832a266a2dec3851e31047e2cf811f013e024c222c08f0311047e2cf811f119e1114047411f872e047c0be4445831a0ddc2ef88d88493111412445318dca14c22dac1f51a99149e25e801a8a17132c00d41db86a2084a0eac283176e07540ed4507843e01fa275c1651cea116a239c6d308e5096612c863b03de364a249c5590ac61262220c5c91cd907ae67a81eb19a90b9e7ea853285b715cc4f442c7875a0e446308bb7058e3a9c75286c910a10b1e1d6821d0e96318400b844084fb117422c84df082509ce371845a84c30064249807e8443087c28541b397be043a093c38b1485043e0d9896b021e0b1c293410f84aa06cc4b585a30a0e043c09381b304e60b6c13e90c90d061944130822109d50b6e139862484c309844ef42c78b8a049a0d9c1b305ce0ee4759891e83bb168c25e87aa836706cc09385a303ba16f427585b5044107765f285bc8367141c2fd85a3024e16f40ee810f05ce0ab428381b311e20b1a0eec2db0e4906ce28381270b7a168c26d84bd0b860d3c0d9864508ba077409a42c792de2f9416346258a0e17ee2d184db097a34622dec10f05ce0ab42838ca9079e2482139c5a30b3908861a7822104e61adc26f86fa89d73e0427581470a660d3c39286f50df21adc31385bc859f18c4312845c858f0b3c29e82c68bcf1aec2f345e389ce14b40308f9a8b8b167c35c84e70846160c8e387e70dfe3d342fa864085cf095428385c50aea16341c3812705ce32a47e984b68b8b095408782631435149e28384bf0b46136c2f14127824e25ac2fd85c509ce043c09382ad0a0e41bc29387f70e7217644b145fb824e256a2e2c5c50a0e043c09389350bf61fc43fb875f0e7244ec2ec906312c117ee08781270a0e17961568e508b8b049c0878507055a0f3c654895c8a4f141c7284127824e198427385e50a4e043c283858d0bf615d41e687ef0fe239843af8883214a03e48a489d71f021afc8378ca9168e3ffc2e246618a0e149c2f285fb0aea0f343f8875f22762dfa2fdc10f0a4e290a2f9ca2f201629122f2cb270a4f12fc2f28127021e141c2f98575079a1fc43fb875f0e72149c72785d901f217ec273914920de2d6a2fdc575079a1fc43af8ca902d217ea2f9c127021e19842b7859f2192435c273910b0bea17cc3c981ac8cc3141c08785e5079a1fdc39c85d920c628da2f2c5e50a0e15d41e687f10ebe393c07c85270fde39842cf8127021e27340a38ca90cc2139c7cd8f610d7e204c59a46618aea0f343f8875f0fde398433d85fa8bcb043c51541278bca25ac25e810f0bca141c4ad8661055a16342d487f10fee1d7c39c8e4f0bb21d7c89d812709ce41bc4b14127824e19e44b04661855a249c2c685a90fee1ce42ec91b28c8311940478f550be71b4c2f945fb968a2eb489d8a6287bb163c1ee45e5897e168c26e85070bc7167468c45db8e4a34622e2cb7b1652220c522459d99521c92208c38712690b3e4c0801b12a50b1e4a8801b12e90886367872483370e1c1e941418bca027400c41279226246a090c38307a5045e22c845d0c82104a087c5c50732066c2c281210f06043c08b814101320612087c7830d9e1674273852d00c2161487f812107320884087812684430e640c042078d9e1674110419b83362f942e241dd8eae084414e419b8b8a1b3c2ce871d03363eac2f181530a5607720cdc5c507323eac2f1819b02f905c60b885fb0d01066e2e286cf0e3a16741de85a31f5608843168c9b0bc6232c38083991caa066c73a8f03008a3f6c37b82cf058d066e367871d08be1914320819b0bb61a9433182070da908862f181dd8cc214b20cdc45f1d6e190430681dd03360884208467f8f5a1f4c85b42b5856a17543dd4679971a3b7c46942e786760b9a2e2d0590b89199e25989768b8b171448f46618ab6394a32bc41308b51936330865f003d17962f280188c7707dc12c46218dfe446a30dc58f18b20f32309c3a3075246c22f1c0990bc518460da80488c1b18f4320801e8c1313ac29845fb856a43ca2fbc4830ad9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efe07c815c8f7b163c339865b20391cbe4e6810f821e045439787bf13820dd43988ca90f7a286429b8a168f7f4164082472f821e045439790590f7e017450c85370e62285a3dfcca920b21ef63418195077e168c3928d270bba1cc429b81950aea0f3c58547b9832a15d41e78b148e5f2704087cca9021d05360a68c6884c706548d04129870e04a210fc387032a098a087c10f022a087c0ca872f077e168c3928375072a41640ad85e48e5f087c0ca811f0229087e1df85a30e4a1a0c38941a7843e20ba087c115021e069c0ca837520b21cc42f2ca5d0b7b14dc52c41a7832a047e4cd811f04a1043e08a810f034e0dd673d901f013e024c39741a786ea2b7c1df85a3034d0dd608783a107b6298c44d80f91e85043e08a8375072e429c08783db13e90dd61ba8a0f07b6298a1bacc5b04c715d4131410f9362043c4dd42638b1a1ee208ac263032e16f408a895b032a065c1a780ab126905be19687aa822b098c0cb895b0b7a098c2f28e7b0ab20e5c08a834f031a0dd4639816e8bcb065c0ca8934892b1314360919e84c716f4131895b0b7a1254131c5e50bbe0d3c055858b04c6255449a82ad070e1ee625e83d284c71e1c2c5826314362bac1cf87a38aea0e1c25b45e59eae17944aa8aa120a6286a2f2c3a11eae316c1e487ad0fa6098c2f2479394c62b7c82e89868f0f0e541a783b5055626a487390f30129056e1a786b90f0e3b7437d86f5055e2d2a055c115203e02ac04c81a102b51df60cb891e8c87396c4e145bd923e098c4e0450587463eea24ac26315c10d461e689648563173c2de42a79eee00f406e42a59fea411c1e0813d0392135c32284eb0ded076e1a881db041a190c6e8423382ca210c37d40c1875e416c0608b1281fb160c15840c186e21b3a044c393223900265a08ca9092a0a4c1458089200a0a443fd8add071223f45308b11152e2ecc0b3821903520ea42ca86d901fa2f8441888350182030c15382a50fae1e141199141001245b224ac495170d04fe09f85f0866710041998cd8892b2d0424a832922ba2d9a24ac38319521df2199c463092a181419940898a0a02241498a968a0b1414044829115b91df68dc8bb28a0b32a4114866922a602241458505168208a48a98669035235dc3bd83d70656095c8658b668a0b078c0dd8f5f0ff614123bdcd7707ae3552282c1e30b7e141471f81ef1b491de6224844d0ef11d96022840e8e7f23847bb472f834215640c446c39cca1a0224bcd8920623792222c59f0889042e0e4810a81c30ed482a8187092e038232ccf7b01b90fce1f981788cab12bc06f45898c7620c480544c3871a40a224bc14d0391073e14481cf0e5e1b0c13c822510590ef626880de8733058c15ec42b0ded09865dc83bd1775042e24a84970812119400c406f885a01ba03ac10b00ea0724417417f870a1e4a083ccdb0fa212c2044c1071745002632c865501120022083cb87221e095c08381b722a640ea083d10f0e0e1c9412b817f014a041c53083872372416c3d14107851e1c1c74c40a58f2a0e6421e80a50aba05f408380a5119e050c130417fa21e1c1c39282570cd2454c3bd8d2303c605fc62d8a6116222b7404582bd0efa2d9c2c48e7082ff454c33480c702da06643b2873f000210b426190108227044c0bf47b78352351a3d9c6fd09c6327c66d47ab8746456a1f3c32d23710af63398219057a196c1f341c78ce6378a004c1c7001104d61a7828f026906de10e82851fea416c1dc813d02861b3c03283c0826b06dc09a47a396ce0cb454b477b852e3782398c34f1ce50f0614480dc877b0d5c14b43778212046400c425784ae42f44f9435d93160644488425793d227744f9825706ba3d9c1dc89c086bb0ef44fa83f9123d095e3d189f30e6238cc65489c107be27d41ae8f971ece3da45e5837702a6053c032867b096a3f9c41c899b0ca61ce41c382571e320a3c3bd435d8b3619d44fa8f671ed22f2c1ba89ef13a63e5c0eb835d106a3dd439b84d50962278a1aec1330a2a075c36088e1106620e4779878f0e721ec43d5835d07823d123d5cf19139a0c9c7e0877a85a3118433882d08a9f13242a747a393d227742fd8ca9207627d23c9c7931ff11e864ee85fb20751e4e83485bc8963164423084b118411e464e986c113dd1e0e3c1832d133d1e0e4d0832f138914362be850c8ef726b419689d28eab0dc411190da8e331d547c345e187420ca415185e10e31097e19482a304bd1cbe144872e8a9f3b242a3854e8ef3110c7084777888636ea3b6c99313b204044e347558c5a3b7c13c474d8d062fb2398c9f3217a1cc2399c733010e02144c54733921a022c488473199521cc21dec3bd1ecd1cc64fa873113e61ccc4ee8f970e991cce39989e88e9b3bac4dc4733923e38cc1fc89c08e6327d44ee8eff13351cb60828b9e8e530b84393c22300311c661c283a107851c5635c86fa8e1317a409d467f8b1a19fa381c22322551c0618a90551fea15642b1814d045606c236bc3a116291b564a48ec5125519ae3358ee08da71a0c5da451f872639221b2c6fd08c219c43848e850952147c1b2879a83f70a2c1d78391043a1de46308bb70d9e3a9c752888903f644ba367cc271fe91aee35d897c8d9b15d41e746c9899a414235dd05315a11ade4d8891920a2265a357c087181d08de32d823685e3) (ReplayFast.packedGroup 6 0x1a13dc9a50a7626aa112c11102fa0adc0468623029e0ee435c833b02ae168c0a687250de238ac6b08c4082fb32a415b808d0c461ae40888151051205341dc85a302ae1c9401d415788021cbc8e3415199520adc04681110b46053489e41258b06102409288e118e214420a7c17d029d05361a488c882230444082817103ca162c35b8cbb0c4504463118cbb0c46168c0a68111053e0d342ce411199520adc04686230b460d2438e837d0d720534143838f02220bb41dc91371fea158c86981570166017c2a88e6706f617320a6c6230d720adc04683b90b460cc40a6833b069a1f9c7fa837d21a606342da80b30ac2158c11285e70cca15420a6c6230d720adc04683b90b461c7413d82ab029a05447fa8ca900321c9411186f304ea01a437a427b8b46188c15b808d04f60dc42ce85b484f70adc04686230b461c741be827b0b3b1674379c1dd0c8a1c5213dc6b907723fd4654843704f61c9487486c30de50df61dc859f0dfe0df41a5471d8d721f9a176c38f07720aac0a882ed05d643643944331856e0cc4046471b846e26d224ecca909391ade16d85a90fe21f1c35b87330bf6415a0e9c1d30c7e084a34cc21d0b69188e15b808d04aa462a2dac3b90d9d09e61dc827904ea188c34c41538b6a376a0a7c3b90e36054c0a7833903920fb213dc2ef21d20dec157911104f51c5e22386f88d874644874464b85061c922e6ceaf04fd13d63e889de89d328044a1905314d5130e393874a8347068c6f2449d85b627d41e789dc82e313140b8446f9276315c4a2443786f612721bec46506710d6e1dc83239d9609e413a8ea71d4a18b41be40a987720a1410e8395064602a457b835a88631fb4302420b80c2082a1f6c223105d05f62738ec6821b04340be42ef8b9a172436d4123a006048c12182ee877715d44cd43618c96199219ac4cd12c5094e3228214823f0ea4361884e821f15c4584408d811a043c57090590e62469a087c08d1381042e7ca90ec811b32a408f8b45021e094c046811f021608f41d487c48217047c046810f04a612f42c790b9075e3b2459e86530a6e14ec7ee818d16722cac09e81430ab21344085410f823e043c5934259906220d483587370985023608f895b1952047c5a282590366094c087811f066a07942c5835506c2168c25f8ec90ca60eec1f690d7011a064c51543ed875e45a42a880af013a06840b143bba192023429b819314490d861298259021e047c0d98221066b2ca483084cd00420cd441b8a1f0fa615d40c985a8844310c411081a11fb90cd672a83f9163d096608f895b1952094c12c90b9023e07942c5833506c2064c5028fbf14590d8625f8a2b0aea41440468aac866b168c17086690e2e12fc26d8c7d019a344217ccd1101a630ea170c355197210dc14c4259823e043c5948fbf1545094e08f89cc81d703ac2df825884170d846a8871c823f32a408f41ed90de333208fc10f023e0cd40f6820b21721cc45d885371759082e1d4858f075e416c1a290b90e62082c3868253106a1e1429b8b5f075e397c14883450a6e2b5433b86811521094e2c783a90e1a20d43c285dd16c62a540e2826506ce0fb480b420b8e62416c10586c10a6e2d7a105c3af0d06416c1a283eb217217745b184bd068e0ebc1d4858f0e1e20d43c28e5f05221cc41a290b9077619a417c8d9104ca369410b825302ca0b8410542f985f207141298df887770d1c1dd8df105f236721ddc3af1cbe0d141a390b909a2036c5428fdd02ca07140a1837704ca085c41741ed83da41645c287310a6e2e020f6c5a30e4a07b21bac3a914121ef451e41ed8d0612f482c873106ea11bc2ba867702ce41841a781ed09d2008441888350e6e0eea274c6770dfa41845bb8b7d0db2118441b879d02ca13d427981191c9646bc70d41ed8cee13a471c84d103d913a65be8e3909a214f45b7446f948214dc51f43bb8a6e2dd42598516866b043c08f833509d20eec4c383bb217207943fc828d0f0e1cc42c581930aea13342d487ef0f0214dc5b08a93017e19d423747f9877642e40f2858b099a414456f43bb877642e40f2834f1ce61fce29b897e89d3047c0878b89066a0eec4b542cf859e1b6a1ddc19304950cd619a84e914c613a43f990b90f0e0a340f287f5077614dc49843bb804220d43c283ba8feb0d1c73943bb8a6e0eec51881c513fd1fce27490b903ca0d1c49a8e730a6e3efc50544e9868e466a19acf57148a24ac27481b30f0e29045178c57106a1cdc19a8a3514790cd63c38a2f18ae20d439b8677017e14dc25d8a3f066a28ea274cfbf141107b629b853b16d9047e0f6811f09d11fae1d487bc89d307b408787eb1326277c48a84e9122a39547df89ae8fd727d44cd8bdf123e32ec0f287eb07f214dc4f347eb997639547df853713651cbe2b0818c8a2f118483584c38a2e12a20f6c10f0e5e27741d7838f06921a0c1ec829113ea1b6441887d703da27a426189b883db1b6441a880f0f0a19dc1d4838f075e0d241ec8291068a26b44dc916d097a1a4c0f686391be213444f147d198ae273a397c91f0326092c4fa41158cb63eea087c115021e2b8208acca902291c4e513853b1441045608a872f021e1c4c3418b450cee087c1df85a30e4a28ac05286690e2e39123e2c7171f751c4e08a872f062e043c1df85a30e4a28ac34181950e25)) (q (ReplayFast.packedGroup 6 0x1745a244e18a6e13ec37e858f09e6416c02e851102ce14d42709059157d1386309858f02ce2fd43ae87631cc21c3442786bf0b1e1bf43b4855709c23e0229acb471576162457844f380ba14440b385f916ee2afc0458bf508c21d743b0879f0f9213cc3f44511811a17e459144fb8a6e41645c24117a0b60174051811709ea42e429b8a3314be293c5068a19074e1ef227ac3af093b0c547fa828b0aca050c09e80dd0412216a237d0b914b9045e82d846f022d11d682c8a0c88df028c2fc853714be29045278a0d089712cc81f4251811a17e429b8a268147028c128819312fe028c128819308962f9429b8982889709440c980a312fe0cd60ca819302ce017429b898320c642e42fc895f06fa25244ac8589129d094652c80a304a242e4197c53703c9030e83180c284a3028c49a81971485028e65480a304a20ae61978335175a433c0b390b900ba2e9c0f9808d0a760ae445d8b5e857342e4562835502ca13448ba8163057204f40974335865e07cc04690b9219e16340b38335075214dc2ee870f10622d8c31d8ada866b14dc5d8432f83e62c240f990b923490946051822da17217920f9cff50516050c09e81c901b9028e11680a317ca06548d140a3814608b40ca81f283d309440f4427f82ce09fc04642bb96fa22ec5a4427f8db220c431d8b4c83e7416c0f9422da0b6028c654811683e7023482c822d03e6059c01088310ebe09442458081077a06c2128cabd0c762d22116cb810a6e2e120f9c38b02ce2bec5718a9d15e61bf430982a3097a19c48058831106a1d7c3a7880f091608b43484117811a030c5058a3f14b628c450b86d9070a3f4c19487ae8187030c29b90591481030e2c6808d1fa6045c0f1825103e620d441c8785101e1ce41c183c50652284c5038673091e12f4764821904ca1a4c061853d0e11094629b905914bd045e1c18fd3052e045c0f988390e720f14197832913f107ce36c8624822f1a0c5088a031472287433a821917ba2f6c3a840a380ba17e46548ff520b6048c0998143027a06840e480a30782045c0ca81b1164229f45c08b7d16920a8c1958f44836314f48d5411780ba045c3898a85147e14d452d41098fde042473085f2822f14f429b8a4682131fbc3fb8e610e7219ec5018a39145a0e7c0d5405d8212169412881f3021213ec02e81f3123d01760f9805d056e02341288109195212f408b87010b86264c4eb89df135e022c338806d8cb601b46004117856e07cc04683150ab2158402e84bd19520414128811713b6275c4d784f508c2196c41885370f8e276423a83f51ad9045e08482b703e602347fa805d020a434c47083150ab232a412885a30b860e5c65d81b103060184392827f0576036c08b42bb80c2017c88a82791d4a195a13fc5fd09ae0aec4f140a381460ef202ec109056e07cc0468251062a15642b0825500ba170c8c68d6d04fe10044ea427f8a76276a12dc6ab158507ce2d181f3056e02341a78ff5027a050c18a856520b632a41dc8eb304a21c940b2811906ee088c12d86f51ac2067c83390a104fd07ce0f98e7b0ab20adc18a808c83e70adc04681f302120adc04683b91d660cd221bc7970eb2116a1bec37d126e06544b6437d8326065c5224251856e02340a682508677112c62b425186760df45ef825087631fbc7308c5713a50df619d84ab02110d261d38671109d0d1e505819312950cee1a3919b071e042415b83af011a3acc755814d11660cd60f285bd03261fca198ca0f03262532084c2b702120232176c9650d9228e2172d0b7159509f62c781d387461e8a0a8cfd90f7618a422e4103895e040c22f84cd127d042600385a3077204247598ca920b63fd40a1834f02a20a240e98ecd02ca0ddc8338d610549054600381090e620d3c7fa8143027a0c542b2856320b632a41dc81510b46059408c83770986088c091807f04b6036c392803b0dea10ac13e410999520422155c29f0e950426003905b000e0ee40a8834f0b4604240b2816302320684111818d0aca096c392907703b9096e172825a8213001c1dc8151069e05940b181090232050c14f84c2850306341118dce82af16a43fb87390fe21d7c3f78e6108de055c5368c5714c909ee10a8211102e1c5a112cb5f18ae2eb20f9c3b91f6206320f5c6d512d1055e82e89f913f627dc50183a721c50546003905b000e0ec400383472336001c7fd90b90fea43240ab8151146e001c7fd90b903ca05f62c58963066a414455b4157800e3fec3fa90c9217207942c584bd0b521fc43af879282a307940a7c6c1074e12f48cf41238446119404b807e8223134407140f18b0e04dc0d84007800e0adc0468623043a03c435c83b9031a15842ac856521c103c615b808d0c46001c0a781110d72048c00382b7011a188c0a78111050a177c2c581710502041405e83b90b4604946548187031a16a426d88e121a615943f780b51cfa39845fe80f103d611ba088c0bd02220d3434c4111820a02f435c8110829f0adc04680070c46053c05486b90772168c654818d0c96158488381dc829f0adc04680070152188c0d986b9017a0874088834d0b69044610e83b9030e16d421b8efc800f0adc0468111029a001c24e41258aea15cc4cb400799520adc04683b90c461ae4088814f02fa0cec09281510512055c11286ef1f0a09ec0f98ff50c52) (ReplayFast.packedGroup 6 0x416c04b411586560c0a084cafb21722c3a04bc0a303e604240468317012e04540e886d91062076c0b382090c762d8c85c8b4c84132b6c85c8ac083b711bc52141d183a22ec208ac05d1efa3f4c10486d910721ce478c83c90652065451b40978146042434181f3011a0c5c1128097022a1b6433b84bd106a14ec4078b530d261004268863708bd04563608c571062045408f81670c7619dc25e853b03b62b1a08fca0f0cee22ec08f8bdb0526280208acac1022a290a04bc3170146042404681f3044a2e241aa853b172e1344199801302c6025c0d0422580ba3df41048557043e28da104c21f14c507ce0848aeb062e042450d8b150d061ee425e867115f242e458686c10a762bf40edc40109a2117c1f186e31c6d04a650c8b0f02522bd2096c21f147104560b388ba821f0e0c2ab4109862a3fd40918561028604f407e40a39952028c104811503e62eb458483f91f7e2b22051c22b03e6028c104811502120b8411284bf032e076c125810f025908ae08a8bac844b2bcc7df8abc841307cc0848115014617e40f28ad503a62e6c0438461097e45e4089822510621f1c23c41f3821204544bf41d3a2be3fd48a681a083a342e45c4417b8fde261c2aa8ba482eb41640f24115821241641974113828a3fd2084c10915aa028c0848113062e2eb41d487bd1735044e82d80c3062e2c2c54f8b0115ca0e9c08a41098146030c82c83170a6e2ec429a8b9e81870c547fa85590ac6050c09e81d10456044c00c40a39952028c85c817b0212030c0f9827d0411028e0e9817b0212028c061820903e615d402e9053079a2b4c55387ef0fe20e2c730875f18ae05d455880f9028a0cf40af4209a0a62af2061c109018625fa0e9c0c303a607920edc24b153d074e2c5817b0212076c0e981f3a0a62b5a0edc1090186028c4a58eeb130105ee08480c31416296c498817b0bf216720bdc10914b6295c0618931014605ec86483cc82f71fbc7308c5720b628c2084c0c3014615c4084817b11be0cbc02e90b912b2414c551417b8212030c051817b011a44ec3af87f1020215c41e68207113505ee08485710186028c0ed81f30ae201740bd81b10ebe1e9c3f883cd0a6e079440382f11289076e2b881db03e7163c0f9913b0ebe0bd20f9c3a30b1e1e8c02e8eeb128d07a61d1831d0fed076e2b8805d02f61d7c3d387f1036217641a841b180ba25748298aac82f744ec4ae90ad1559042608480c302d3298c2e18a0e822f173452241098bf20cbc061cca920b6045c0b38109011a030c051816921722eb40bd8b5d15a61624583417b8186042408b8bad02f62e6c259825882f7028c0618109022e05a415c811682d3059c046816902f62e040f48af282f73acc1ce814702f501560a385750f7e01520bdc7bf113505a6046816702d22e0457982bb157905a60b3816917522d74569825f160d05a60b4817b15620f6c572417b98ae395c2ec4169843e2c2a08bc0c30212285c52d8a0b01460f6c1168a3e8213030c051805d077217e418a8ff520b616342b28133028604f40848575022e07cc145816901c6037425780810b523afc0bb41178aea163402e811702d205ec5ae8b9915a62df420f88a482f715d40bd8b8107e62dd20bdc57500ba05ec1d181b10b5212bc06f8081041209b47f541b18fde1fc4730875f18ae464c558808b16a905ee56b8b61173a0e7c4524169962e2cec59b8b2f074e125208bc5750b1a072406f84af0b521fbc3fb8e610e7205a41c39199022e2cea0b4cb8106922d2208bc5d902d22d82084ca2514b628c452b82a30d823d147db83290656070c51f89ff0516076a061c0a30ae2042404680c322760e2c3af87a70a6e05ec08b84e1217213ec29a8510822f14dc04681b1022d05ee051810901860ae4046913b0ebe1e9c1c5817b20c606c457c8ac104fe2e220d8ceb3073a051c8c083c682f7023489d875f0a6e1e9c1c58b83022f0ffc1e38117064e432a08bc5d915ce18c455940c3845a042405185370186290450c8a5f07b62832084c57101461634084811705161274071913b095e413208bc1091fea04f40a185f90b1a416c2b880a300ba045c270817b0a6e06c444a913a836301741db8aa882f715c429b8ba116622d5c080817a822f16342b8805d03920ef406f84af0b5206c43f882630ebe0e8c1cf913b1639042602e84f51fea04f40a185f90b1a416c2b880a300ba04241288537148228cc2368a4e8213163402e81c901be0f0425781090b51028e08b8335068e028c05c85a30b4a064c4bb86670116136c334866d1875169652c8335866a2f942d24335822e0cd452c819312fd16767df8a16866b045c19a81170b3a16f429b846f06fa24ac2e6ca091f7e28522e1c9351f7e286a2dec5f90b4b045c197459d822e0efc1be8117032e2494051844b125d045e65480a300ba045c2ce81950b4a16f42e190b917322b4c27a87eb160d170e82c8b7c8b7b2e0485c8ba88b4b16740ca81170146293402e8bad17360fcc2d384f504b3162c2308b090db219dc12c43f382ce01745908abd01160fcc57988bb20b62d221f9c38b1fea416c0998b490546315c7a28831064e1d7c1f9459d822e29622abc3290f55045e0518a4d00ba045c0ca84e1217214dc27d851109ea14d658687eb15b5144685c8b9e89f742e45d8449d875e017424e808c89e7))) (q (q (ReplayFast.packedGroup 6 0x24d400985a90fe200a45074013801e004c02a90d7126a0d5401d8a6318ae20c419880298f8e0eac5294013801e015425e85a309b602e42c580b70026064c8288c0f010a1aec04b8aba802702dc2ba800f00aa12f42d184db0b160304009807b0b5205143f88ca30ebe3fd428e81eb07ba00a2060c4bd0b46136c05c819506fa25a44a4808b0cb603aa05bc00f00aa12f42d184db017202dc06080fd032e176a07eca3d1412196c04380eb8ce230ec3358c3c818302e41be8a110d5e295205bc937124a24ac81f892e801f028c18d800e812f1334458402992da087c4ab400fa0b600a4007805502f901ee2ba807b012e15d436483cf155d025e1e7895e80f70bb455c402980f600a40078097028a01542d18ff5227d025e51c8a071dd628ba014c02900f70d54007803ba19628da014c00f00aa009c0cb8a2f0226045a013d05b1251004e2c58013004e12fc2ba82f320a216a43f787f71cc21ce40f9825a804f004c2ba858b09ee1fbc3fb8e610e72315c0f9896c802715d40a781b0801f0bcc02a80a300ba00a41aa801300760304820800f0802009c14c83eb224e1ba405b84e8804f1914108875708b5003e060805500520ebc01d9169011a168c051800f0aea0bcc02e84bd012e3f741aa80132082137402586ff0d6a0e2c1d78515027a0684250869f004e020403d81791d720afc36e8df30a3237b203dc38b010201ec0bc837f057e0f546fa40c180520d540608162818710ac13940c1814601540148355002606841d7803b22d20234007838b075e15d42d184bd012e06342b08423238e03e420381790102009a04bc5750b161d7c8d681930eba398462b89868077168c051802906aa004c1d782f30a2a01747fa8143027a068411183ed031a02042b0856500761ac482080fd012e030475c84c30dd209ea060c05506aa3fd40a182f300ba0a1c1ea86f9018618f43dd80eb09d1025e0cf86da80770d541d780a3001e15d4179858b00aa017421191c701f2100425e803b16260e040bc875f0fe216a40c9853b12e500ee143803b07aa025a014c00f00aa168c392802905360302014c3b9030e017405180290736168c392800f0aea0bcc2c5805501fa1024009835720e61bb414f8153020624f40ab4029801e01542d1802905361c94060c68319de378c0ca837d032619dc4a740298146030417980550b460ee47fa81430342088c39282ab20ee0d5c0ee802912cd030e28a85a309ba12f42508e250a3238f204bc37f056a05ca007c055001e05a2013c55106c220ba007ca0f0b46028c02a800f06aa004c1dc809705e6160c28a805d02c605940a1813d0342088c1f68465031a158406186b10d6a410407e80270212124426e811b0b6a28041ea83e88237191413d41098c0a10c475685d3050e43d2061c1330546145402e91c70f86100424484bd0942012c06182c118f23d1467a80cd126d030e68a8e2318fe10e4066892c801f0bcc02e80c30736003c7fa80fd877204f40d0869f0501003e05183b9001a003c005872f01f9030e7fa80a301820ee402a809705460bcc09981430342088c1f682ab031a0d5c25e8561238e100424480c31e8a0df467a40c3865214ec51d40c182361024287409780ba28aa02acca9012e028c2d1805520b6030c08f812d02122d6c06087eb03d1030612a80c0821301540968097035e0422096d05b156d042605180550211047e82d831f16ca42e412a8b4f025a2bb2061d05b00aa2adc04b80550186047c28a905b0b4606bc0608b5b0fd62baa060d05b01822d320d7c19520b608dc5ad411f8146042682d831f146d030e1158055812e030c08481af041207442c7811f032a0ca40f980550f5a1f4c17241d181460c7c23a41af818604242c7811f05460e240d7816703a2076c5f081e9961a42e457c41db85e6025c2d1825501822ddc1a4808b0cb6198a0e8c575074e163c0ca83291fd607a404086550b5106be06180a3063e076c04b80c30212047c0518329035e0ac40e841af863e06ba0e8c31f143506be12a844b149d047e02e808d04aa2cf2084cadf014606bc11681d100ba030c08f822504aa0422116c0a3018606bc02e811f012e06541cf832921622e8412a822d1609047e0468255167d030e04b80a3063e030c1288c57106220d439b811f141e2b3c33b84b304b3162c28b411f81460c7c06183a504ba0234151825118ae20c437e916502ce0e242ab809706ea1a0c08f425195be028c18f80c3035e074604b8ba5086a0744406422d82ce09741df8195065209842f041af863e298a061c22d01862a8411680c3143608b462b80c310621f1c04b825f1605030e12882a318ae20cc3c788310ebe1b041d382f30146162c28a80970b460ee418a8ff50186158c09981430f620c147db83270656070c0608165035e03e4111807f04ea02041448a7b13f615cc1c5817884a3315c41c8739106e1f4c41887c7074e0bcc2c58515012e01742d1808d018603041288a0515462a940ca90b684a3094412c8b1f04bf022c7fe4259832a438a128ca230896287a116c51509e60894115d05b16d5089658a82f3012e168c06180c1044a2b0c5688a11032a19fc0f942258186298c17985a3018207445c487a703e503067fa814307720a2c1aa8b1301820c8c1b882a51ac240ca0f9c1950bb107462ba87c7174a022c32d8c00812f) (ReplayFast.packedGroup 6 0x25aa007c0130496003c0be817b0362247a0bdc00f02fa066a007c01302f6003c01080791caa27741ed89b8801f177c007417b811205ea007cca9001e24441ed891482f7004c2c7808d02f6066e65486830026168c26d84bd0c8105ee0d880bb122904a66548a62802705ec654801313ea023465480290042177c2c5812907420e0c0cd8c810f4e1d7c29d8a63172e15d4131889b02ee12bc16b419b8742177c2c581cf038e066a094c02903ba0a348678ca9153602341f58b6b025207140f641dd99522e220cdcca902a714dc4c04013811a05ec0cd81dd195201e4082899d13d624840a98012833707746548079011a00a42ef858b033616a43f8875f03d2298c1c5805a83d332a44c341dd995215d42b98a5482f732a40bd81c113e905ee0bd8ca91caa003c4fa417b9952170403c810503ca162c0cd817b0b51076e6548b14839f32a42ba857114b5071e1c184b682bb0dbc0ae41c19daa00a20d8ce550051041608281b3005106be014805d1399067e01490531371061601489c082fb401403c40fb850e03ea0aec0ad0305054e2c5858f13e105367bd8753030904a65b589b7153502561a180950df1049605f848e824702fc10c824104d10486250818681c306840c440a98aa612a2044c021003602344e6807180f202a402e401b9952145403c8021003640144ee89f5021e274c038918a803700844fa80e101120adc03c802113360eec25e86711ca2006c47287f11382274c3af8123062a0a2c7fa913b0ac20a9c0d289ed08123b3a070c089004227744fa83bb079d022601089f501120adc28a80790042169c29d899b2316278c0b384d102420c547fa80e10ac21cfc7b0412180f2100426880210ce21bf428a89c10d060ea436c83e3106204843c88e370dc6117a090c7d709a2188419f89b9066637c48b280810461038614580e081d7134484d40c18b9e05f205dc38307a101e60608079051602ec0754079995200840a9858d00f2053c4e085a90fde398436c89f48183030409083150ab21e546548128824300844ee8021011a01e41c1814f0b1a054c1e989c08183008403c80070242273401089dd00420414060812513321c6c3964125818200844f480211336162c1db89b881830ee40108125043a0a1413a81c301823eac2c68153026616a43c487f70e72274c3d488071359030601083f70cde0302090c079011a0484096c02113b9048601081250b1a054c09089c08183049406084b313d1030679b89f480f301e40608ca9004227a4010829102a61634145812d13810306654807901820a14094c02113d21e844fa40c1995203ac0468089004245dc03880c1012101e603c80eb804204148c540c1818227d203cc07901d602ee0108ca91fea02ec8bb8cbb23961a1c04f911500be3a9413c81c1041e3e844d640bb804202ec0a689cc81773fd401081050252057447090d3017603720aec02119520adc0948669039e19644dc89e90bf61a944d64129995218840fd40eb80f200846548ff50266022465d8071139a041407540898042171203cc021011a046c09483af02a6163403c9177187244dc2d0868306a602244e0812d13d619dc4d887b7134d04b64dc8cb713e901e66548021020a04b44fa89ef0042054c4cd807913d104b601089c0825332a401085a30e4a1a0c4fa81c7138103ae4e989f513ba13fc4f740c19372274c4ee83850aad024608289ee80f319dc0d84021805208f401080c101d5008665480c1004241648d140218b4600a40cf872501821634142868302ba04a425e857509e22be401085a9171210b40cf84bd025204b406386771c72036c6438c43009a00ac03c865d0e7a1d043a38ee7012206c42a0415d80520a1465485a309ae12f43418af90e4a19d471c40c1833e03042c6815c8183416c01480c1050a0e840d7415d825215d40148263113612bc07c815d028604f403280de833f00a40db8ca9033d06be09481950aea3944094838b035e0e7c57541b18362075a0cfc19f15f2168c0e8c7250e9900863f78e6100422e220d8c831106a1cdc12c419fa0b604a401480c107163f4c0cf81af825206543f887f70ebe1ce472783c701f209b20d3c61315f60e945a7419f8b1a04a40ca85750b5212bc071417d87063a72094c029047a04a208ac2a3022904a601480a5148632a401480a5036e030482c905b0252298c0b9c10f146d04a60948a3309ca297a0b8c6c1067503c665d80f082d31bfc11d415782e2095a0a9c4bd04ad053e16d8256825b08a4014411f813a069a08dc2b70119045e14182c68213121412741038ce207e207ec675143903ae6548029036e168c5c487250d060f8c2688b710a7641645c1407b870601ea060c1b7011901d6071807509ad02de263904c8147196c0438234812f3f647d0407b873e46da009c4c7002501568808ece805332a4007c00f00aa05d2009c22f0b51003e02a80a30b46003c00990bb0cd21c9401484db099a34640cb8ac1099a38d432d84cd1a32065c5bc40298026028c85d85a30e4a003c0148055014619b433490bb0b4601ec262836280f714144b4402980aa028c33690bb0b461c94334859906c5004e0078055097a168c26d80b90b16004c014819320a2303c0428ace8053015400784bd0b46136c33480b90cda30ec68880130662022c4bd4013801e435c02a84bd0b16)) (q (ReplayFast.packedGroup 6 0x6e21680728027004c0078e47049a258c08789868027003c85e896a801f2614003c007001e065400d8027005201544cc8255131a173c003800f032a015400d8021004e2664009898f20c601ec4c84055804201e42c380a7004e006c4f7859f11b100a600d805a804f0224010c01b000e1df4007401b800e003c0cb8195004224d40148429011a001c0078197004200a40d98983032a015400d810f004d006e0078ca9077e168c392801a80ab001c0078197004200a40d98983032a32a449b8ed502a5006e01080291952168c72a84bd0d06136c098400f801e006c02a808900ba2f7c4f7405d8036277202ac661000d006e01480550036023202ac02900aa006e219801a80ab003c00d8029051a001c0c980210366260c654898712aa250c33981150077416c4b1401b800e003c0c9817a801f001c00d80c7001e01542558a43005210cc0638007095642e40f28029051a280450d808d0ce60d5408a803a80ab031c03689dd17be079403889c100aa395402e89cd07e226b407d8ff50336274a02ac071138219c45ef84cd195227a48c58cbb239644dc1f880810aca01544dc81d5022d01c62a58e551f7e26e2036c0290442031c01481b31daa468a02ac57300d900d61b6818a8037006c49a80211335006e00d817d123e05f401490bb03660cbc4bf401b825a25aa007c00f018e32a42d18b8914c627d40e384cd036242ec5ef8b150d0617445d28bad09b616340f2867508ee138c5f5846117d2032a007cca9001e07a2009c0710235003e5c4817d14c5001e01a80550d9a006c02e8007004206cc0c2800f04d60e540098ca90b4614dc392815b14b1015601a801b00ba001c0078787030a09ac02a85750122053c5a6409180360174003800f004209ac4b5405580360174003800f04d6004c52140358036001c0c2858b004232a40488575006a0e1c04a839f00a9025600d805d000e1e1c6548b6a80ab12dc4c3403580360174003800f04d6077200dc0350042006c007808904aa272a01ac01b139a041402a801b006a02542ba801b079e256204ac27d164d015600d80131455006e05b80550aea00840078ca913ea163c04a89e30a76132c4f785a90fde398480590630035025603c8575004202ec2c184f1195227d421684d1080203ac04489ef0a82452488580950fb612f432781ad1d8619c40258e4d0c92428c70940bb8042004c67b81ea816f0154010814c812b107422b405580aa025405b891f0176177c0cf40bb923e15d42c7800f0d9209f426689b913ba16a414183910fde398462b8e4913a502de02a814c812b015402dcca913e9015601480bb024e015402d827d0aea06142c5800f099a16a43f78e6118ae044c5a6405b8052003c2198575079e05ea02ac05b024e15d40c2853b0a6e162c007802919522eb45cb8987080213342d487f10fee1d7c39c8177214a020407c907900aa1ad4358865f0c1a10cc65485a30e4a0254094405b824e0e2c2ba81850b16004c6548ba5130e02dc02d4127812200a400784330026049c72d8a42829f0e9c360861a8037008400d825513a10536009899a825332a45c485d916d5041601480bb87220aa40074091802604a201acca91689004e05d8105029e06bc05d81cf002607042668091029e277406389b913a60e241518035039e004c05d89d3074e163c4ee8393001e0eb437e800707621b0462b85370a7616a441889ed13c615343a791370796009410b85650d4502460a68090829f004c0e080c70bbe073c05d84cd1caa05362c7814f076216a2009c0bb002604160828f71039d041600389cc802702ec4ee8013001e03ee1c983ee806b2f7c0f24013839e02ec00381c1029e004c05d89dd067e0e4c0ed80fb0b0a02ec0a781cf0b1e070406381570b521fc43f787cd1cc204140f2800f0766001c2d1913709b60fc43aa81870aca0d9467a814d006a32f44d341db801e02ec4ee82830a3d03ee05d814f039e070400380fb13ba004e00989cc81f702ec0e7858f03820cfc0ed81af067e053c06381570b521fc43eb800f13d227b44dc85fb010e14f411a89e301f626b20edc00f050632e20e7cca9017627d20e3c433005107060e781c70b1e07040108007001e27341c18eeb0ce226e4857823f0b8d071e0e381c102fa0084007825513b5073e0e08021001e32a40e3825513e1071e04481c1923e02ee00784290051003e00780bb030a26fc5ef808d001e02ec0c289bd070632a43214185805200842ef40bb801e27040c280bb0112162c007808d038e070425f8355039e15d42d487ef0fe239843af8c57214a03e40af814515d5073e0078a1a8383003c4aa41858112003c65485a30d06070433884bd1a26136c72a8184838302ec0078ca9138642ec0e740bb8382003c65480bb0f72286a0e0c00f011a32a40ed81c103e6270a0edc00f011a076c0f681b103e73dc44de41ed83b6022425e85a309b632a436941db801e32a40e7c5371615071e00781da83370cac1a040bb801e2be2009c58f0746071a007c0130496004c00780bb039e066c2c786d9106e1f4c27b808d003615d45ef899883d7266c89d89ec839f0084009800f03370ab429340bb8026092c0468013001e066c04680130b1e02ea0cdc3a9056e05ec48a89930cee1b6403c857505be20c428584af0ebe2754852817701f20b543b6417b8042) (ReplayFast.packedGroup 6 0x41644788026818301ec09a8ca901821af40ef8e471c66041c3bb812703b21d0c7d04135a17a01ca03dc0eb1ece32a41ce83b50d7a42f45b88b971716015c36c88390e7240f481d8b53158e194c03d8f97165639fc1e2832d031604d4544415f83be166c2c0822711b103060608637020f077c7238e3306ae31cc42a86bd1dca20943a182111cea3d3c37b40c1818218e4083812795361af402b8a8d0cf620d439b86750962416454a41079c8e42f402b8675150229cc35e8a7b020e416453f40c1a17a2dc471985d71c8e077c0ec868300ae2a247238b53172e0cb40e28d9101820d3c595405780ae031635e818a80af05e47198b150d7a057c71980571c8e2baa02bc1791c661a0c02b90bd0351015e23085950ce212d41d3819b0aee031c33d82d1106a1cdc82c84a900ae06ac3d9816702d62efc0938749018906ae7198b0c835319c425a819b1c6606a482c8af4835311842ca8577020e1ecc57784d517d1066e0bc8e471c661af40cd857d20b20c7c3c589c911e2009c5718af115f619c4577810715e9066e7198b0882f305e471982c515f905e6719817917de2c220bccbe51c6614e4586415f9c662c0a01fc177050606ac05981ad012a01c40cd803f05160a0c0af8179030600840b9813f03520e24041832b183202e4260804b0912353c151872101220e9c805810302f60b220bcc1230336432a0afc19b007e060c03883d505161c84091911702e602440968083071a15e42fc905b03ca04fc26086c118ae0e9c751883110661d7c3c7817901f2057c174813305420c2a0d6c1ab017502ce059817683370a2c0cd403f851600fc0cdc3d7020301c4007403f850600fc059807107aa44740cd809501761d4c2df8f7b004205fc0b98799010604b40808c0703ee30120cdc0b3050600fc7bd900f0b7e02ec2d58cf903ee346a059c28b001d00fe145800f035a0e3c1418f0b05160eb40c1819b035e1bfc8d4803f0f8202cc2e485cb1952088c381867d21e906be249818c833705fc05c819a835b42340b2812283570a1c85e8176834f15fc859419f8b9243da0c1cbdf0305066e06384db09820be20ccc0bf0229065672a818a8307060c0f28013217a048a0c1cfdd0306024c04f81a10329065e071828b0d06001c0bf866917cd0656802818a83070e4c0c18559226d064e7ae83fd1835001e00387fa8013001c004418b800e095a0c2c0070da105fe003915282fb001c405417b800e07820bbc007162105d60038ba282e7001c530416f800e25e20aec0070a7d056e003854282af001c2a24153800e2ba20a7c007163105360038b58828b001c5a8413f800e2d9a098c00716d104b60038baa8253001c5c74127800e0662092c0071685048e00389f28237001c4f04117800e2b3208ac00714dd044e0038a76821f001c5284105800e24ca07dc007153103ae0038b9281bb001c5ca40a1800e25c2039c0a101d62e0c06e80728143001c5c3859b01422de47198af901d62e0c06e8b710afa19d42588737106a075c7f98b8881d741644ee40e18b2e09ba06ec9dd000e2e1c26a85b701ba156c1868b831c8e2d347198af90b02290c0b3857d16fe15fc5bc856f08c219d42c887b3058a2e2206ec00713922e1a06cc0d913ee021c4fe40d98106021453340d186da3c72058c007051a032c058800717e5032e06380788177001c54b40b7800e2e1c051cca9014502ae0038ab50d822b62051c0270e4a001c00480a3000e06dc7fa813d028603740e491530cd23782051c0070ff639ba013cca90156028c05b8b4520b638cc35e8b6b162a009c5d240b78156028c05b8b3d20b638cc35e8b63161a2e7c013c3290116009a05bc0b7021e1af482d903d16b502de35e903d166502ae05b8bb115b638cc2ee8b3d0b2a02ac1d1870f10721ce40d58a94816f02dc56f80b720b6077c71986bd0d0602ac0ec8a9b162a2dac5d281c50cea12d46ce84d5179612845cb84171b3102de05180b720b602ec0878ab681770e8c74288390e7206ac087905b015629e205bcaab20b60e1c58d816f14e202ae0ef8c73051e28a4076806501b9028e52e905b14c605cc5154099800e0c6204ac00715b902460038bb2811b31b46d880d119c502260038b111766202c385407982ea004e7ab801280db25cc29c897e802701b4719801280e72dc429c8b7e80db0084003806d00260e4c7558079223a0eb41aa8c39130a074c0394079802610cc0364073800e2b7454b81a9174619a48a984c901461dec3eb880d0d2901c600380d880db001c02e87070632261202ec007221d00a60038b86802700a481c801315c20174014824d2072004c02a8b451f7e2aaa02ec0292072004c4ad4029800e2c44014834f015632a40038ec1130a2e8c56e9167176500a60098021800e2d02009c0130042391c85e824d15d62be40878b148043001c58880138026008472390bd049a3d8c257802907060e8402a829b0d0601740878fbf156d017656f8b6b0cea0a8c5ee812280ab166c76b843d01320382014c1a717122d3462b88350f0a1cdc51a8b791caa049456040278cb605fa010c007002632a45d9802115ba08640138587017e1dfc35f86c116ce0ed40a28343064204fc82a815c804f001c0098ca91766008456e91671745008600385930dfa395476a8ba31756138c2bb8a35228e11843e783690f35)))) (q (q (q (ReplayFast.packedGroup 6 0x126c0d9c32510061dd40d8c6e11a9106be0cd81ab1a7a014c0d78455035906be6a684150dc602c20d6cd430c2e056c6b3816a8357066c20a83f508b61b7c6a481a989f23f0c75a8156834b1b8c038419b830a352a011c6490045066602c8cbe832f035c65f4187826201ec6a181251a79046e004802706ae046a0bec0d7019e313a0bcc59b001d008e315802282eb15f4740415b885a056a0b8c42d07f505be2168f1682af10b40ab416b885a106a000c42d000101ee221807a82a718e403d406b80d601ea0a7c44900f5051629c807a827710e403d4135885e01ea098c44d00f5007600b801c80eb0ed403a412f889a055a039c07312d504a685e8008824f164c3d940c18f0603044d141258c021d92032c29700ca0a72090c34306ae1eea08dc4d502c60594058811988be39d415e41158d961822089c51b0a3232ca088c4d1099e003a087ccb10a3a371a07ec67101f9041625d807a8177373408280ba821b14942948308820b3734346868f1bb903ee338867512ad03c63bc845f00f503ae765827481b7105c03d40b58772041489287188163117406d807a814301846a84087904a01ee03d90bd010e1c8c075407b96e201ec05880a1172d02c61d180b514923f7c05840dd8a8e0f42058c387074602c41e440b581ba395405a40dd81ba292403d80790315037603d83a312e615245c540b59d12396c058c07b016241644f140b193c607940098a49032225ca050cc7701d5021e03d8071014101b6036814700da1d64058845d0a52021c188805f062a3b6a058c75901623b7c06d40b19dbe046c036859f0162049c29640b19952070c09983270d7e02c4183878f106627941d385950e1902c61888b52810f01b43ac914f0c6a18cc06d859f0a5a156c2cf85b10235007600e839701e2465c086406d9d961d6418881c302660c9c043845d00da02c4094814502e20372058c087016242f47b1875908ba01ec188881906ae38cc80940b19ec6021c3ac845d00da0c440e18133064e2d4c0588a4b1e962dcc1cf838707861e943c6830105462cb41a789e4816301ec0b881e480db0c4402f806d0c5e447a036c75908ba021c18881ff06ae2384869807b03ca046c2d0845d0e3e3e9c7b18b910afe02d45ff806c811338cc00440878eb2036a003c10f0e420e44154823d001e0a3404380072172079407d81130d820222003c087047a003c14680fb022a0ea485c81e50b260bcc0cc8007094e13047f281030db217a441a8737097612b420c813a810f433c1c882a9195208f400780870262054c05f83a9094e07bc0814087851a0fac65480b107220cac08881c506aa001c04340b1821e1c84058814f047a42e40f2800f07220494360843f022300fc58940b1847a42e40f29133007e02c40eb80910e42043a058c3af106a1e1482d8e5f047a003c159826b0222001c11e800f007e02c4135817d04cd044605f803e821f01c41b9800e810f1a0c6c84085818e02140438116821736bc28d8cae820b09dc77140df9d06350a05dcdd30d163752055c009001d021e043816f01160412043c0870106043a042c085010e283a02ec6fd0121015e1c38191066e3202021c40108b5002665480570052024402e8009008602ac04a903d022205d2055c1b702450176004805702ee32a40e8400980ba015c383872500ca0024055834d020e048c01390590c8a1a6c37c8233088e0842055c0ab0167041c09f40ab80ca015c05d8029012a0e141f34057818e32a40488671020e04fc02b8065052602cc04a80bb0d021e1441a900a80af32a402180ab020e04fc04883af00ae0084151818302e60e2c2ca816706a6191406f8253012a1f0c5f0817704aa0d6c22d40ab9952024437e8107027e0e9c0c1817302ce0ebc02b802105460e2c80588310e9e085c41a87850b2a19c405d86cf02fa1a0c0bb83eb22da02aa083d05b0245037e0328e9a81570ebc0e28d8504ca01941b38bdf030e02ac099901681b7112422684391c3d019606d80650245036e03280c481831e0c7bc89c681470db4882407f8b923b32032c0c1004e13542db807f1f2e0a440ef89c90ab6019418680a300e501961a7816502c603b41bb80650a0d0306004828f050a0a4482d834f02c632a48098725000e1a0c0be8daa816f19c433a8b04814b19c433a8afa80ff15746254075834a17c400c4057871e0f82021c123004f32a482c807b004e015c1d78121014a010c7ee813d02860ebc72f8291068a0e3c1aa816506ee06342ac856300ea037c03f84d706f602dc1758e67228502de3748fed104901d614881c901b6065a021c02700ae0ebc82d835500f604840c1800916260dc405b8c73145203b40a180c1008601d40974043808a010c412820d0c7e3b6a060c3c1208e072426b40b780120ebc36780070d060fac0be8d84814b40ac0048eb880af01ec013872500ae02dc052831702fe19a426b84b91c69015e013872500f60d3c02b81651ce6058c0768119028612840d081c9058620bc7f6810a80af009c392834f00f6135c28084a102c5009e03d813500ae32a471986830d7a077c08380c120b23b947b4816b01b6140c013834f0e56110c33a84391c1105ae82c8f670d7a041c2db8f63004e0d3c39580df0ef20b4c374919c824f156c79e40c1826a1af408381df00f603043b88773088610e46dc4107863e) (ReplayFast.packedGroup 6 0x414021812c812b01bc003809481270ebc0374085830601ba02ec06f000e05fc334805d0042031c0b3816d010a02e4615803f182202442a780cd0ce6024c1718116805302cc04888bb0129008604f8071004200a406087210121030604f80290246001c899803f1f7e025204fc3bf00dd026e3b5801a8133053c6e54083826201ec70b408180f63392020c6450081003e007808101063af40b94093820e0532037cca9013100d633d86711d4100b6089810e803b00d400e8123062e01e200ec03500de01e401a85871e7a00d472a806f0126007465d80e70b0e3da43f28503013603b462f84cf09122f2c2cd85b30ada023c03084ef010e1bbc0164093806a39540c1806f0b0e3da43f285031c660a5407683df0b360d647b18c5f099e122407780ad1796018406080c8806b062c06f859b0b0201e40af881d0302027c04981a1006903b61bc8f6681cb16042cd80ad01da12940c6404b88f601147a6918e80133d8c0048183001e032c025809880ab395402a80df8316002403c405580aa065206bc07b0276340206ac13b00f6383a064cdad026a36ba062c07b0276381205fc0d31849029e2d68bf680df009c26980a701c900562e4806f002a3b8a044cc5b1cb501de65581e7195900e62cb8fd9007214ba013c027018a0022013c0270252022403280090b3609bc03b40978012134c26a8027031501de322811a80df172c203846680db082c7d54059824611ac02c812903c9016602c87230245016602c818b025223ec08040598316036c02c8129034e040202cc723025212840a784dd00b61c843388e210d06097401f8dc2809f11ec7a6404b824623440c54041a0ee0d5c37c8163085613aa019c427003500b615786b30d85004e00981e4805701f423f84668047053c09d8dc280070104653804f004634ec0168d43042a04c400182f305ee34b47ec8d3f0a3606b2001c0231a7600b46a181f702620104653804f0006006c39d87410d0a3b9c3da815b1a5a145428d8ecb1a7d000e0168d4302620104653804f000600ac0188c171a7a00cc28d8d3f089e012c02c812f09e2181c3478d4480b3013c7e487d880670bec0ad402d8082329c02786a71a9631440c28d3f005a056c22884530fc234f402587450062065c037402d8d4e352c0c28d3f004601ec69e8edf041a11c2011c0230262350c37380230262350c03d8d3d029e012c7f88c1718ce03240198c930082329c6a58c51005a078c101819305fe34b2016c0230262350c03d8d3d00da11c469f402380da34fc05f8033192600b40368d3f0082329c0278d4302f634f4227804b00b2314404b801b0e823b9c0ab84fd0d1e037c6a480231a8901660198c93005a01b469f8041194e013c0ad87d90fc23ebc3a28c1b00ee006a019c06d1a7e010465380331a8604c402c844f1a7a00c42f682491a5a018c31a80d518a2056c3ed8ec302de11a4090818a81ab00cc6a1806d1a7e04c402c844f1a7a06a40d84059809634c402c409783c606ba02cc0331a8604c40368d3f0082329c628815b0fb21f847d7874500b101de17981e3012d016665f8d430262013c06b805900de078c7d0800300c63f6403b82f318a204e2019c06d1a7e010465386ff01aa053c03d8187009634f43008033008a11ec6a48f111fa234b42788f4d0d52352c62886970c3e0bfc0ae81fd0d8d03560368d3f017f114469e81a9033901b60208ca7009e04ec28d818502b6352c3ec8f1502d6185c0d5404181aa34fc05f806d1a7a01ec22c80411a8606140c58d4b099e069408840d580da34f403d80411a86114c02580d5006201ec633817d009a01ba06ac06d1a7a01ec0208d4308a601843a08ee702b6145482f406d8082350c03680411a86114469f8455033501b609d8f291a7d010631b804103c63e840fb80691a76352c3cb81851a7d010606a804100da200c1928159029501b606a806d0262010420086370dfe44342f585e91a9235148758487021a1204246804b0d3a10ec06f406d826218dc30b86190c2a34fc6968d4b089e01b410a806882b300ac60b84890332012a0a5c7df064a04c40a58d2d02b6006c28a8ecb00a634fa0a5c13100a2006a06ac04108d204c469e80d5036600c42f68efb1d6205ba020c1310c6e010469e845b01aa06cc0e68c9302960924696414b8c6e056410a8fd90316052c76541b3826218dc0f18fa103ee10dc69d40d58c6e04c422d86150856352a020c1310c6e06cc0c580bf1a7e113c02580411a5a3e8406a81c0808304c40d9818b017e34fc227804b0c1618dc0368d3b042a07dc0348d4b0c2a010488680d58bd2037c30e8d44808307dc098818b017e34fc227804b1002200c7738325025e000427880d50826010460b41b3826218dc6a485eb036634fc2278061009606dc69d821503ee062c0e08d2d02a218d40a58ecc838304c430c910d10060c940cc41b7836634fc098844f0c6e01b46968fa10c32443440183250936324c0acc159031506ce05f818a82e3055c75a8170835f35947d040bf817e04ea0d5c6e71a8502fe05f819b8096127c63340bf835634f422a81af0a36329c0cd80531a86185c0d98d3b042a07dc0348d2d036e1ff44018685064a072c00080bf18cd06de3ba8cc51a9106ce0298d43035e146c653819b02b2324c01681b703c606cc00d41b79926350c0348d2d1f42)) (q (ReplayFast.packedGroup 6 0x124026860d018e011c04880510ca21a0c138802d816200bc0f18037005a02f4592405183c605bc7858036809b1bbc09a4049829a006c0bc813e808f052c00dc0390036038c023863700d6245402d814f0069011e0358017003600e405884af01c624540a9803500b500e60488039010a043a01cc01b00b10086048810e8037024400d8020805b00a40f282cf005900a60b5809e804300a400b81e30072078c03786030eb6191c023802101a9011e077806e80732c943988f94806f000c0f8810a8053060c01b80e3002e078c06f80290072011c0f286790292144c06f80d501060082023c03701be005c014803901b601ec6ad81f103ce379c3ac8d94807302440bd8162805302440bd80df03c61804323862901de00a201bc0170162037c0f1800f022e05d200fc9dd0e22247a00cc091003e193401b401782aa045c07180390032005c0248edf03c63604023829f048a090c249808309422502024c1e30072006400b8047009201340288083008e087405a405183760bf40dc404d808e1bfc0f182cd218e0a7c07540498dfe3b7c772881f1f0e1c6400582010b920a7c86381be808f078c03280ea8073006476f80e30072006400b80490032005c07540199dbe078c8da86270c8e180c041803e802f078c23880e3002e006201cce2b0942079409880768033006408b81e31dbe01941dc81248067024408940198032121c0194019802e02ec00c81e31dbe360436280390236011c0de82dd0b7603440ac81230ac212840c740399dbe3e8200ccedf0c1e3e8200bc0170b9618b462440178a56002c00b881f01da1bfc7e88019069500ce0988098805f1164062401381a630a2000c63701c6004c01c813100a203a4078804d00ce000c7d085ef005e00040198052800325ec00089230e7a0c94777880300c5019e5928047084a0d3c3b3811d027201fc0b040638bde00bc88680670c3208a404580b9183d0136026801280a735fc0678c6a80a3004c098844f009a00e4029862d088201443448dbf04923612029c01320b23b34030810680a336f41248d82809b3f6403186351d9604847e6403982aa04c2019c61900a200cc886401b81be03fa009c013003621540a38fee8037004c5c680ed0a2a18dc007806f00360d3c59280030bde056c3ef8803009a3e8401c855b0165013688686171b91006e31b800f0162037c0b440138c6e02c40378013164a1cc408d4013800607d40018637001e004c1148053005e019c3b783250036013463740538c6e003c01780530136019a009c0e30026000c31b800f0162037c05c80d91bbe3092080c171095e060a03fc06101fe01fc080407780ee14746d081e71ae1065e23d856d009e1a820cacaf917122de41fc807283270244055416989d61bea012c025019a31d20afc0eb1bae06a46dd413b826204ec684415581ce04fa006c0f1001a02c208ac091016503962ea830f0229020e048810f03c602140ba404983c6020c0948ca90dfe0244087806f010a3b7c03280e50bf2009e013829f1caa019410e80ed12820ee40ca90df067205540c980af06b21f5402440e58dee148c083408383c6009c072806f01063b7c04286eb00ca0a7c697864f02be39a41dc816881cb1bb437480e51e5203520cac12f0d05064e16c812a830f0314078816300c2202206cc0d9127103a6074801282330d5c3228c73016204640b14183812203fa0c0c9a3003a06444c4401988c6119400f84210031027e076809e824b0a7c10280648097012c0924097812e13620bfc47d090505f61c390ae81c7025c01380e282f7039c37780b2801f04ec00740eb826201ec6dd4015826201ec681400d82ee0c4c37f84e701da03ac2b68015081e1d94005800c82ef1dcc205840d0b92427405840c5829e0312077c0ef0c7e05d6097806481df021401380ef02bb057426c40e588e60394173416b8dc614ca006c0eb02d600342fb417381223a3a0b8c4b5098225ea0afc4e702bd05be013829e82db04ec71340e58bfe137c37a400781ca001a053c0a7000d00e601c800682d705d4003415f9a82001a0aec1a7000d0386070800682b3143400340e981d2001a0abcbef000d053635e80068297100c003413f84de001a09cc8ef000d04d647d8006825f38cc003412d8fba001a094cd6f000d048e8de800682371ab40034117a17a001a089cf83000d04462818006821f1f8c003410d9fe6001a083cbcb000d041640e800682073dfc00341018b72001a07fcf3d000d03de7ba800681df3d2c00340ed8b2e001a075c57d000d039e2cd800681bf133c00340c98e3e001a060c5b7000d02ce2d98006815716c4003409f8b5e001a04ac5ad000d024e2c08006812315fc003408780320ce404780f6810b1c8c0034071800e15942b585690abe029c2d9406f88b6021a02ec4a3000d010e03d813b1b7100fe89486ef0053000c0f88c0280431bbc03d8d7c800f001c055400f82623712003c123020e01bc003802100e2031c042817302ce003c01f8721217200a40f2400f80de01c4390809300de0d54042817300ba0f64021800f0121010e234806f06aa001c01082b7018e03346298c0b09ba12246728165006205c427880fe801f031c037808502e6017404a800f06aa024c1ec837100423efc3388177027e42e41d3900b03ca03ac0818831106a18dc3af87370916) (ReplayFast.packedGroup 5 0x165401340338066008c33d8e5b106a0d7c3c29037025e286a01bc0e3020100ce08b8a42804f002c0b188550266009c0f2402f8046034c61640138026008a016c6d7004615245314029974a294c08b8b7900460e1c06e80568047045c03980e3025e2554071802312f611840c5802920b2260c4bf802f126a15ec0b3802d0cea049c0f4402981c6008c0c58157130e00b4398895b065200bc014867b059604bc4aa402f81c601e2016c0e30075008e01780228053038c208402381c6261c01980e701c600b4011818912c6038c33d88350e6e20cc39a8029123d00ce07381030066039c071813f0016215448f403381c6260c0168155025e081c07d80330b261c3c41988350e6a1cdc07380e31306051448d8189004600a44b0403381c6260c0a28980805f0244086402d822e01ca014c0e30ce2165409981471306009e360814f01b602a4290402381ce0ed40c64021835201ea00fc0711779006e09a804080233d34209400f8002372a005c12f001e002c010805b0e0e19c4341813102d9003e0058021022e0d5c032800e8017002c006c4a1020d002e0058021001a00cc005c0e300460d341ab84d900361b9437586ff0022002c09580270052007c2b3846508fe08e40308611010d007e011835306ae00b432980e3003e016a016c0e300460d5c00d86e50dfe0d3426c86eb0022009c0148091093202bc04e84448053038c26c84870912046c0518f24804f008c005835706a60c9c071805b13ba0f941ae80888017038c0118357069a136400d86e50dd61bfc0088137004e002c222402781c6006c37f84d901da008c1ab80171caa3b8c0cf80270a6213b40569100804f038c26c80ed01221494053847f11b1004604880ed09ce3d542f1817300221422011d05901c6008c01486ff0dd602146548021064e000c76f84d9005a04a401380ea805b038c26c86ff010a03b400b80e300b6243c4d189890b2a19c40c0817c8007038c07680e500061362014c0ed03260084006402381da008408a80e309b20032010c0e30dde0574060401b8042025a00cc0e70086003c0258022802f12240888105072e013c0844003802e006c06f80b100720124063802f0c0218f40488003006e04d43778019013a011c30686510d06101402e80e7077217d401681e5011e00a2016c0b10c1a1c1428a84ef01e603d4123802c806f02c401781e302de3c2c01f400380360124063800301c20792001c1e3002e00e400d80df016200bc024804d080a00dc02f88d500a205bc00181f10119014600d81e301be017c0a88017016218f4034802f0c0201342028019013a01d201bc0170072006c06f80b1005e))) (q (q (ReplayFast.packedGroup 4 0x39c008400b8046009428c80cd18dd001e011802f00261b8c0128519017d0016073818901c6001c1ab8117028e07940ba80048013311c0108c34800b0d5c193800100121b940028dda8013005400181a30dde37140c28dd8800f039c005813f0315000e08380e700c2000c005813f006e045c0c5814706ae3b3431e812f00ca00040078ddb089e1bac0af4003820e008c07380610856000c0658055003a00240c580071dd204fc08286f71dbe4582001c0e70046018421581170006062c42a800d014201b476685d30c7a05941cc86f91cea0dac0788071012a15b4015812f002f1f2c07e81910149000e07380e30046018408b8091027e02ac37f8edf09421dc40a38525000605cc2b68181011e05fc23f8213002e04bc14d401781ce06d4051818c802b009c01180e301ce024c05580cb006e007c08b8055031604b400b808101ae005414d8f291281009e0138029022e0772014c0e7004e00cc09f805b005233bc064812f0d0600b405b8cea8053039c09f8117025e01941ab801b02ca032407c802d00522c12019c00b00b6039c42a800d006e007c01c81650276035c048804b0155009e0198eff004d00e6073818b012e215407b8177030d009e08b89dd01ce045c338870720b62d348058833106a1cd439b8027027e04bc0ca402781c6) (ReplayFast.packedGroup 3 0x50c42a81170dfe00e400c8091016602ac0048007007a04bc0a0829a8013039c04886e3032e01ba003c0e301ce0244059816502c6215408b8007025e068408f829a800f038c0f28045001601ba000c00502ca045c00a800300021bfc0ba80188003038c002816510aa079400a80030002011401e806f000e0024005c6e90046034c00585191862008461b400b988a008461940098046034c5f14007802a000c037816301861b7c011801501a60022000c0e701c604fc0b2811710aa07940b1905b000604bc0d0806520260004003818d00fa32a41bc868300161afc177800d018637046db84971b922054018821a801b)) (q (ReplayFast.packedGroup 1 0x58c82d80cb002a000c08b81650002001c09f801b02321914064807109d601bc37b804505de358409781a1001a01f400b400781ce038c0b28163027a) (ReplayFast.packedGroup 0 0x80e700b6045c0c5813f006e277409880348003039c011800510aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27544 : (runProg 6 (evenMask 217) (s27544,get4 s27544 0) p27544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h4 h12 h24 h39 h44 h56 h62 h64 h68 h71 h79 h80 h103 h108 h120 h124 h126
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1022,(R (R Z5086 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1749,(R Z6896 u71 71),Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z7729 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨Z1228,Z5372,Z1228,Z1228⟩,⟨Z1956,(R Z7163 u71 71),Z1956,Z1956⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z478,(R (R Z4703 u62 62) u126 126),Z478,Z478⟩,⟨Z1381,Z5552,Z1381,Z1381⟩,⟨Z2171,(R Z7444 u80 80),Z2171,Z2171⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4888,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z7572 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3856,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z5117,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,(R Z6970 u64 64),Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z7772,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,(R (R Z4363 u62 62) u126 126),Z285,Z285⟩,⟨Z1254,(R (R Z5429 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u39 Z1986 39),(R Z7298 u80 80),(R u39 Z1986 39),(R u39 Z1986 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z503,(R Z4750 u12 12),Z503,Z503⟩,⟨Z1409,Z5601,Z1409,Z1409⟩,⟨Z2215,(R Z7481 u80 80),Z2215,Z2215⟩,(R u124 Z3297 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4940 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5806,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7621,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,Z5142,Z1132,Z1132⟩,⟨(R u44 Z1832 44),(R Z7030 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2668 124),Z7835,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 Z316 39),Z4530,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1322,(R (R Z5462 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z7400 u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,Z3018⟩,⟨⟨Z542,Z4790,Z542,Z542⟩,⟨(R u124 Z1448 124),(R (R Z5645 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z7504 u24 24),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,Z3355⟩,⟨⟨Z934,(R (R (R Z4977 u12 12) u62 62) u126 126),Z934,Z934⟩,⟨Z1618,(R Z6336 u80 80),Z1618,Z1618⟩,⟨(R u49 Z2494 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4094 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1165,(R (R Z5185 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7078 u71 71) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2779⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R (R Z4614 u62 62) u126 126),(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,⟨Z1350,(R (R Z5519 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2083,(R (R Z7422 u64 64) u80 80),Z2083,Z2083⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4842,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1473 29),Z5692,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z7531,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3455⟩,⟨⟨Z988,(R Z5016 u12 12),Z988,Z988⟩,⟨(R Z1657 u80 80),(R Z6531 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,Z5091,Z1030,Z1030⟩,⟨Z1756,(R Z6931 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7737,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z264,Z4288,Z264,Z264⟩,⟨Z1233,(R (R Z5380 u62 62) u126 126),Z1233,Z1233⟩,⟨Z1963,(R Z7188 u80 80),Z1963,Z1963⟩,(R u56 Z2841 56)⟩,⟨⟨Z488,(R (R Z4731 u62 62) u126 126),Z488,Z488⟩,⟨Z1385,(R (R Z5570 u62 62) u126 126),Z1385,Z1385⟩,⟨(R Z2183 u108 108),(R Z7455 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80),(R Z4905 u12 12),(R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80),(R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z7577 u24 24) u64 64),Z2382,Z2382⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1095,Z5122,Z1095,Z1095⟩,⟨Z1815,(R Z6976 u24 24),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z7787,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,(R (R Z4414 u62 62) u126 126),Z289,Z289⟩,⟨(R u29 Z1266 29),Z5437,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1998 39),Z7312,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z507,Z4756,Z507,Z507⟩,⟨Z1414,Z5607,Z1414,Z1414⟩,⟨Z2233,(R Z7486 u80 80),Z2233,Z2233⟩,Z3319⟩,⟨⟨Z894,(R Z4945 u12 12),Z894,Z894⟩,⟨(R u29 Z1568 29),Z5842,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2459 u64 64),(R Z7626 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4043 u62 62) u126 126),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1137,(R (R Z5155 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z7036 u64 64),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u113 Z2708 113),(R Z7848 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u4 Z354 4),(R (R Z4548 u62 62) u126 126),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1328,Z5474,Z1328,Z1328⟩,⟨(R u56 Z2046 56),(R Z7409 u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z3024 u60 60)⟩,⟨⟨Z547,Z4802,Z547,Z547⟩,⟨(R u124 Z1452 124),Z5656,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),(R Z7509 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3386⟩,⟨⟨Z957,(R Z4981 u12 12),Z957,Z957⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6356 u24 24),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z4116 u12 12) u62 62) u126 126),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1172 u24 24),Z5321,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R Z7087 u71 71),Z1924,Z1924⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u1 Z415 1),Z4652,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,Z5527,Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R (R Z7426 u24 24) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4850,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1480 29),Z5701,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2323 109),Z7542,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨Z993,(R (R (R Z5027 u12 12) u62 62) u126 126),Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6613,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z7693,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u68 68),Z5101,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1762,(R Z6941 u80 80),Z1762,Z1762⟩,⟨Z2575,Z7742,Z2575,Z2575⟩⟩,⟨⟨Z270,Z4312,Z270,Z270⟩,⟨Z1241,(R (R Z5401 u62 62) u126 126),Z1241,Z1241⟩,⟨Z1971,(R Z7200 u80 80),Z1971,Z1971⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z495,(R Z4736 u12 12),Z495,Z495⟩,⟨Z1394,(R (R Z5579 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2187,(R Z7463 u80 80),Z2187,Z2187⟩,Z3237⟩,⟨⟨Z791,(R Z4909 u12 12),Z791,Z791⟩,⟨(R u93 Z1528 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7584,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1116 u24 24),Z5131,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u4 Z1822 4),Z6992,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2615 113),Z7808,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z4450,Z293,Z293⟩,⟨(R u93 Z1292 93),Z5447,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2031 39),(R Z7334 u24 24),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z511,Z4761,Z511,Z511⟩,⟨(R (R Z1437 u12 12) u60 60),Z5619,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2238 u108 108),Z7493,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩,⟨⟨Z907,(R Z4957 u12 12),Z907,Z907⟩,⟨(R u93 Z1583 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7635 u24 24),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4052 u12 12),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1142,Z5160,Z1142,Z1142⟩,⟨Z1847,(R (R Z7069 u71 71) u80 80),Z1847,Z1847⟩,Z2731⟩,⟨⟨Z362,Z4568,Z362,Z362⟩,⟨Z1341,Z5480,Z1341,Z1341⟩,⟨Z2069,(R Z7413 u80 80),Z2069,Z2069⟩,(R u124 Z3032 124)⟩,⟨⟨(R u79 Z555 79),Z4816,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,Z5667,Z1456,Z1456⟩,⟨(R u45 Z2305 45),Z7514,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3410⟩,⟨⟨Z968,(R Z4996 u12 12),Z968,Z968⟩,⟨Z1643,(R Z6448 u64 64),Z1643,Z1643⟩,⟨(R u113 Z2510 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z164 4),Z4146,(R u4 Z164 4),(R u4 Z164 4)⟩,⟨Z1181,(R (R Z5350 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1939,(R (R Z7110 u24 24) u71 71),Z1939,Z1939⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨(R u65 Z446 65),Z4672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5533,Z1359,Z1359⟩,⟨Z2136,(R Z7434 u80 80),Z2136,Z2136⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z688,Z4863,Z688,Z688⟩,⟨(R u93 Z1486 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z7555,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨(R u4 Z1003 4),(R Z5046 u12 12),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6681,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z7708,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5109,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1783 39),Z6948,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2579 49),Z7761,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z4326,Z281,Z281⟩,⟨(R Z1250 u120 120),Z5411,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1975,Z7224,Z1975,Z1975⟩,Z2916⟩,⟨⟨Z499,(R Z4742 u12 12),Z499,Z499⟩,⟨Z1403,Z5593,Z1403,Z1403⟩,⟨(R u44 Z2197 44),(R (R Z7467 u64 64) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3260⟩,⟨⟨(R (R Z799 u12 12) u15 15),(R Z4915 u12 12),(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,⟨(R u93 Z1534 93),Z5796,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z7601,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),Z5137,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z7008 u64 64),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u56 Z2647 56),(R Z7814 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z297,Z4492,Z297,Z297⟩,⟨Z1309,Z5453,Z1309,Z1309⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7376 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z536 u12 12),Z4784,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1442,(R (R Z5636 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u44 Z2244 44),(R Z7500 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3339⟩,⟨⟨Z930,(R (R (R Z4964 u12 12) u62 62) u126 126),Z930,Z930⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z6303 u24 24) u80 80),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7643 u24 24),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4078 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z5176 u62 62) u126 126),Z1146,Z1146⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z7073 u71 71) u80 80),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u56 Z2747 56)⟩,⟨⟨(R Z377 u24 24),(R (R Z4584 u62 62) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1345,Z5494,Z1345,Z1345⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7418 u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3044⟩,⟨⟨Z594,Z4827,Z594,Z594⟩,⟨Z1460,Z5675,Z1460,Z1460⟩,⟨(R u109 Z2313 109),(R Z7521 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨Z983,(R Z5005 u12 12),Z983,Z983⟩,⟨(R Z1653 u80 80),(R Z6472 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),(R Z7676 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4170,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u71 71),(R (R Z5361 u62 62) u126 126),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z1948,(R Z7120 u71 71),Z1948,Z1948⟩,Z2828⟩,⟨⟨Z459,(R (R Z4688 u62 62) u126 126),Z459,Z459⟩,⟨Z1369,(R (R Z5540 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u44 Z2150 44),(R Z7439 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z696,Z4871,Z696,Z696⟩,⟨(R u93 Z1492 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z7563 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3506⟩,⟨⟨Z1016,Z5076,Z1016,Z1016⟩,⟨Z1729,Z6696,Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z7723,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1024,Z5087,Z1024,Z1024⟩,⟨Z1750,(R Z6897 u71 71),Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R Z7731 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z4266,Z261,Z261⟩,⟨Z1229,Z5373,Z1229,Z1229⟩,⟨Z1957,(R Z7165 u71 71),Z1957,Z1957⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R Z483 u12 12),(R (R Z4704 u62 62) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1382,(R (R Z5557 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2172,(R Z7447 u80 80),Z2172,Z2172⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4892 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z7573 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z5118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),(R Z6971 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z7773,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R (R Z4364 u62 62) u126 126),Z286,Z286⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),(R Z7299 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z504,Z4752,Z504,Z504⟩,⟨Z1410,Z5602,Z1410,Z1410⟩,⟨Z2229,(R (R Z7482 u64 64) u80 80),Z2229,Z2229⟩,(R u124 Z3309 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4941 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R Z7622 u64 64),Z2435,Z2435⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R (R Z5146 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z7033 u64 64),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u124 Z2669 124),Z7844,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u39 Z319 39),Z4534,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨(R u56 Z2042 56),(R Z7401 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u79 Z543 79),(R (R Z4797 u62 62) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1449 124),Z5646,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R Z7506 u24 24),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,Z3357⟩,⟨⟨Z936,(R Z4978 u12 12),Z936,Z936⟩,⟨(R Z1627 u24 24),(R Z6341 u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2496 49),(R Z7652 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z5192 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z7080 u71 71) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R (R (R Z404 u68 68) u71 71) u80 80),(R (R Z4615 u62 62) u126 126),(R (R (R Z404 u68 68) u71 71) u80 80),(R (R (R Z404 u68 68) u71 71) u80 80)⟩,⟨Z1351,Z5521,Z1351,Z1351⟩,⟨(R u45 Z2084 45),(R (R Z7423 u24 24) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4847 u62 62) u126 126),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R Z7538 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨Z989,(R (R (R Z5019 u12 12) u62 62) u126 126),Z989,Z989⟩,⟨(R Z1658 u80 80),(R Z6532 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,Z5095,Z1033,Z1033⟩,⟨Z1759,(R (R Z6934 u24 24) u80 80),Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z7738,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z4292,Z267,Z267⟩,⟨Z1235,Z5384,Z1235,Z1235⟩,⟨Z1966,(R Z7189 u80 80),Z1966,Z1966⟩,(R u56 Z2843 56)⟩,⟨⟨Z489,(R (R Z4732 u62 62) u126 126),Z489,Z489⟩,⟨Z1386,Z5571,Z1386,Z1386⟩,⟨(R Z2184 u108 108),(R Z7459 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4906 u12 12),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z7578,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,(R (R Z5125 u62 62) u126 126),Z1102,Z1102⟩,⟨(R Z1817 u103 103),(R Z6977 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z7789,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,(R (R Z4416 u62 62) u126 126),Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2001 39),Z7314,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z508,Z4757,Z508,Z508⟩,⟨Z1415,(R (R Z5615 u62 62) u126 126),Z1415,Z1415⟩,⟨Z2235,(R (R Z7488 u64 64) u80 80),Z2235,Z2235⟩,Z3320⟩,⟨⟨Z897,(R Z4946 u12 12),Z897,Z897⟩,⟨(R u93 Z1580 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,(R Z7629 u64 64),Z2469,Z2469⟩,Z3617⟩⟩,⟨⟨⟨Z88,(R (R Z4044 u62 62) u126 126),Z88,Z88⟩,⟨Z1138,Z5156,Z1138,Z1138⟩,⟨(R u4 Z1837 4),(R (R Z7038 u71 71) u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2714 113),(R Z7850 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z355,Z4550,Z355,Z355⟩,⟨Z1330,Z5475,Z1330,Z1330⟩,⟨(R u56 Z2047 56),(R (R Z7410 u64 64) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3028 124)⟩,⟨⟨Z548,Z4806,Z548,Z548⟩,⟨Z1453,Z5658,Z1453,Z1453⟩,⟨(R u45 Z2300 45),(R Z7510 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3392⟩,⟨⟨Z959,(R Z4985 u12 12),Z959,Z959⟩,⟨(R (R Z1631 u24 24) u64 64),Z6372,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7661 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4119 u12 12),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1173 u24 24),(R (R Z5325 u62 62) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1928,(R (R Z7095 u24 24) u71 71),Z1928,Z1928⟩,(R Z2785 u126 126)⟩,⟨⟨Z429,(R (R Z4666 u62 62) u126 126),Z429,Z429⟩,⟨Z1355,(R (R Z5530 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z7430 u24 24) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4857 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z7543,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨(R u4 Z997 4),(R Z5028 u12 12),(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7696 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u68 68),Z5103,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1763,(R Z6944 u80 80),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z7744,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,Z4314,Z275,Z275⟩,⟨Z1244,Z5402,Z1244,Z1244⟩,⟨Z1972,(R Z7203 u24 24),Z1972,Z1972⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z496,(R Z4738 u12 12),Z496,Z496⟩,⟨Z1395,Z5580,Z1395,Z1395⟩,⟨(R Z2188 u108 108),(R Z7464 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3246⟩,⟨⟨Z792,(R Z4910 u12 12),Z792,Z792⟩,⟨(R u93 Z1529 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),(R Z7587 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),Z5132,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1823 44),Z6999,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z7810,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,(R (R Z4462 u62 62) u126 126),Z294,Z294⟩,⟨(R u93 Z1293 93),Z5448,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2032 39),(R Z7341 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z512,Z4763,Z512,Z512⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5623 u62 62) u126 126),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R Z2239 u108 108),Z7495,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3328⟩,⟨⟨Z920,(R Z4959 u12 12),Z920,Z920⟩,⟨(R u93 Z1590 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7637 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4058 u12 12),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1143,(R (R Z5163 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1850,(R (R (R Z7070 u24 24) u71 71) u80 80),Z1850,Z1850⟩,Z2734⟩,⟨⟨(R u4 Z364 4),Z4570,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1342,Z5488,Z1342,Z1342⟩,⟨Z2071,(R Z7414 u80 80),Z2071,Z2071⟩,(R u124 Z3033 124)⟩,⟨⟨(R u79 Z556 79),Z4819,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1457 124),(R (R Z5670 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z7516,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3413⟩,⟨⟨Z969,(R (R (R Z5000 u12 12) u62 62) u126 126),Z969,Z969⟩,⟨Z1645,(R Z6449 u24 24),Z1645,Z1645⟩,⟨(R u113 Z2511 113),(R Z7673 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3686⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u12 12),Z4155,(R (R u4 Z165 4) u12 12),(R (R u4 Z165 4) u12 12)⟩,⟨Z1183,Z5352,Z1183,Z1183⟩,⟨Z1943,(R (R Z7114 u24 24) u71 71),Z1943,Z1943⟩,(R u56 Z2796 56)⟩,⟨⟨(R u65 Z447 65),Z4674,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨(R u44 Z2138 44),(R Z7435 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3100 124)⟩,⟨⟨Z692,(R (R Z4866 u62 62) u126 126),Z692,Z692⟩,⟨(R u93 Z1488 93),Z5716,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z7556 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩,⟨⟨Z1004,(R (R (R Z5049 u12 12) u62 62) u126 126),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6683,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z7710,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,Z6951,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z7765 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z4346,Z282,Z282⟩,⟨(R Z1251 u120 120),(R (R Z5417 u62 62) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1976,(R Z7247 u64 64),Z1976,Z1976⟩,(R u113 Z2921 113)⟩,⟨⟨Z500,(R Z4744 u12 12),Z500,Z500⟩,⟨Z1406,(R (R Z5596 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u44 Z2198 44),(R Z7474 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4919 u12 12) u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u126 126),(R (R Z5800 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7604 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1122,Z5138,Z1122,Z1122⟩,⟨(R u4 Z1828 4),Z7011,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2652 u60 60),(R Z7816 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z298,Z4494,Z298,Z298⟩,⟨Z1316,Z5455,Z1316,Z1316⟩,⟨(R u39 Z2037 39),Z7390,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2992⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4787,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u124 Z1443 124),Z5637,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2247 44),(R Z7501 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3351⟩,⟨⟨Z931,(R Z4965 u12 12),Z931,Z931⟩,⟨(R u93 Z1594 93),(R Z6307 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z7646 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4080 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,Z5177,Z1147,Z1147⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7074 u71 71) u80 80),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u56 Z2750 56)⟩,⟨⟨Z395,Z4595,Z395,Z395⟩,⟨Z1347,(R (R Z5497 u62 62) u126 126),Z1347,Z1347⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7419 u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3051⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4836 u62 62) u126 126),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5678 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z7522,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3430⟩,⟨⟨Z984,(R Z5006 u12 12),Z984,Z984⟩,⟨Z1654,(R Z6477 u24 24),Z1654,Z1654⟩,⟨(R u113 Z2515 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4182 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u71 71),Z5364,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z1951,(R (R Z7127 u64 64) u71 71),Z1951,Z1951⟩,Z2831⟩,⟨⟨Z465,Z4692,Z465,Z465⟩,⟨Z1370,Z5541,Z1370,Z1370⟩,⟨(R u44 Z2151 44),(R Z7441 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z714,(R (R Z4874 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1493 93),Z5724,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R Z7567 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3527⟩,⟨⟨Z1017,Z5077,Z1017,Z1017⟩,⟨Z1734,(R Z6700 u64 64),Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z7725,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1026,Z5089,Z1026,Z1026⟩,⟨Z1751,Z6906,Z1751,Z1751⟩,⟨(R u113 Z2553 113),Z7733,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z4268,Z262,Z262⟩,⟨Z1230,Z5375,Z1230,Z1230⟩,⟨Z1961,(R (R Z7166 u64 64) u71 71),Z1961,Z1961⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R Z485 u12 12),Z4706,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1383,Z5558,Z1383,Z1383⟩,⟨Z2180,(R Z7451 u80 80),Z2180,Z2180⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z722 u77 77),(R (R Z4896 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1502 29),Z5742,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z7574 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5120,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),(R Z6973 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7775 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z4366,Z287,Z287⟩,⟨(R u29 Z1260 29),Z5434,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1989 39),(R Z7305 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2942⟩,⟨⟨Z505,Z4753,Z505,Z505⟩,⟨Z1411,Z5603,Z1411,Z1411⟩,⟨Z2230,(R Z7484 u80 80),Z2230,Z2230⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4942 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2448 44),Z7623,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨(R u4 Z1834 4),Z7034,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2674 124),(R Z7845 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4546 u62 62) u126 126),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1325,Z5466,Z1325,Z1325⟩,⟨(R u56 Z2044 56),(R Z7403 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u79 Z544 79),Z4798,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1450,(R (R Z5652 u62 62) u126 126),Z1450,Z1450⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z7507 u24 24),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,Z3359⟩,⟨⟨Z941,(R Z4979 u12 12),Z941,Z941⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6343 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2499 49),(R Z7654 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R (R Z4114 u12 12) u62 62) u126 126),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1170 u24 24),Z5315,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z7081 u64 64) u71 71) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z4616 u62 62) u126 126),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1352,Z5525,Z1352,Z1352⟩,⟨(R u45 Z2090 45),(R (R Z7424 u24 24) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4848,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1475 29),Z5697,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),Z7540,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3471⟩,⟨⟨Z991,(R Z5020 u12 12),Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u68 68),Z5096,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1760,(R Z6937 u80 80),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z7739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z268,(R (R Z4306 u62 62) u126 126),Z268,Z268⟩,⟨Z1238,(R (R Z5388 u62 62) u126 126),Z1238,Z1238⟩,⟨Z1967,(R Z7191 u80 80),Z1967,Z1967⟩,(R u56 Z2846 56)⟩,⟨⟨Z491,(R Z4733 u12 12),Z491,Z491⟩,⟨Z1388,(R (R Z5575 u62 62) u126 126),Z1388,Z1388⟩,⟨(R Z2185 u108 108),(R (R Z7460 u64 64) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80),(R Z4907 u12 12),(R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80),(R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7582,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z5126,Z1105,Z1105⟩,⟨Z1818,(R (R Z6981 u24 24) u64 64),Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z7795 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4426,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2002 39),Z7326,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z509,Z4758,Z509,Z509⟩,⟨Z1418,Z5616,Z1418,Z1418⟩,⟨(R Z2236 u108 108),(R Z7489 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨Z904,(R (R (R Z4950 u12 12) u62 62) u126 126),Z904,Z904⟩,⟨(R u93 Z1581 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,(R Z7633 u24 24),Z2475,Z2475⟩,Z3618⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4047,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1139,Z5158,Z1139,Z1139⟩,⟨(R u44 (R u4 Z1838 4) 44),(R (R Z7053 u71 71) u80 80),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u4 Z358 4),Z4555,(R u4 Z358 4),(R u4 Z358 4)⟩,⟨Z1335,Z5476,Z1335,Z1335⟩,⟨(R u56 Z2050 56),(R (R Z7411 u24 24) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u79 Z550 79),(R (R Z4811 u62 62) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1454 124),(R (R Z5661 u62 62) u126 126),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2301 45),(R (R Z7511 u24 24) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3395⟩,⟨⟨Z960,(R (R (R Z4989 u12 12) u62 62) u126 126),Z960,Z960⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6400 u64 64),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7662 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u12 12),Z4126,(R (R u4 Z162 4) u12 12),(R (R u4 Z162 4) u12 12)⟩,⟨Z1175,Z5326,Z1175,Z1175⟩,⟨Z1936,(R (R Z7107 u24 24) u71 71),Z1936,Z1936⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4667 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5531,Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z7432 u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z671,Z4858,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5710,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7544,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3493⟩,⟨⟨Z998,(R (R (R Z5040 u12 12) u62 62) u126 126),Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6625 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z7697,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u68 68),Z5104,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1765,(R (R Z6945 u64 64) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z7747 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z4318,Z276,Z276⟩,⟨Z1248,(R (R Z5406 u62 62) u126 126),Z1248,Z1248⟩,⟨Z1973,Z7207,Z1973,Z1973⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z497,(R Z4740 u12 12),Z497,Z497⟩,⟨Z1396,(R (R Z5586 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2189,(R Z7465 u80 80),Z2189,Z2189⟩,Z3254⟩,⟨⟨Z793,(R Z4911 u12 12),Z793,Z793⟩,⟨(R u93 Z1531 93),Z5782,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7588,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),Z5133,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u4 Z1825 4),(R Z7000 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2617 113),(R Z7811 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,(R (R Z4464 u62 62) u126 126),Z295,Z295⟩,⟨Z1304,Z5449,Z1304,Z1304⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7352 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4766 u62 62) u126 126),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5624,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R Z2240 u108 108),Z7496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3333⟩,⟨⟨Z921,(R Z4960 u12 12),Z921,Z921⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6100 u64 64),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2485 u80 80),(R Z7638 u24 24),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4070 u12 12),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1144,Z5164,Z1144,Z1144⟩,⟨Z1856,(R (R Z7071 u71 71) u80 80),Z1856,Z1856⟩,(R u56 Z2738 56)⟩,⟨⟨(R u4 Z366 4),(R (R Z4582 u62 62) u126 126),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1343,(R (R Z5492 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2074,(R Z7415 u80 80),Z2074,Z2074⟩,(R u124 Z3034 124)⟩,⟨⟨(R u79 Z557 79),(R (R Z4824 u62 62) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1458 124),Z5673,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2310 45),Z7517,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3417⟩,⟨⟨Z979,(R Z5002 u12 12),Z979,Z979⟩,⟨Z1647,(R Z6451 u24 24),Z1647,Z1647⟩,⟨(R u113 Z2512 113),(R Z7674 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u12 12),Z4166,(R (R u4 Z166 4) u12 12),(R (R u4 Z166 4) u12 12)⟩,⟨(R Z1195 u71 71),Z5353,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z1945,(R (R Z7116 u24 24) u71 71),Z1945,Z1945⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R u65 Z452 65),(R (R Z4686 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5536,Z1362,Z1362⟩,⟨(R u44 Z2139 44),(R Z7436 u80 80),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z694,Z4867,Z694,Z694⟩,⟨(R u93 Z1489 93),Z5718,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z7559,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3503⟩,⟨⟨(R u4 Z1005 4),(R (R (R Z5056 u12 12) u62 62) u126 126),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1712,Z6684,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z7711 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5114,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,(R Z6958 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z7767 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z4348,Z283,Z283⟩,⟨(R Z1252 u120 120),Z5420,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z1983 39),(R Z7271 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z501,(R Z4745 u12 12),Z501,Z501⟩,⟨Z1407,Z5597,Z1407,Z1407⟩,⟨(R u44 Z2199 44),(R Z7477 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4920 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5801,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z7608,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5139,Z1124,Z1124⟩,⟨(R u44 Z1829 44),Z7012,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2662 124),(R Z7817 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z299,(R (R Z4506 u62 62) u126 126),Z299,Z299⟩,⟨Z1318,Z5457,Z1318,Z1318⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7398 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u79 Z539 79),Z4788,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1445,(R (R Z5641 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u44 Z2253 44),(R Z7502 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3352⟩,⟨⟨Z932,(R Z4968 u12 12),Z932,Z932⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6320 u80 80),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2492 49),(R Z7647 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4083 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z5181 u62 62) u126 126),Z1148,Z1148⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z7076 u71 71) u80 80),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R Z2759 u62 62)⟩,⟨⟨(R (R (R Z400 u68 68) u71 71) u80 80),Z4599,(R (R (R Z400 u68 68) u71 71) u80 80),(R (R (R Z400 u68 68) u71 71) u80 80)⟩,⟨Z1348,(R (R Z5501 u62 62) u126 126),Z1348,Z1348⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7420 u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4837,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z5687,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z7523,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨Z985,(R (R (R Z5010 u12 12) u62 62) u126 126),Z985,Z985⟩,⟨(R Z1655 u80 80),(R Z6479 u24 24),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R Z7678 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4183 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u71 71),Z5366,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1953,(R Z7147 u71 71),Z1953,Z1953⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z466,(R (R Z4701 u62 62) u126 126),Z466,Z466⟩,⟨Z1375,(R (R Z5549 u62 62) u126 126),Z1375,Z1375⟩,⟨(R u44 Z2152 44),(R Z7442 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4875,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1497 93),Z5732,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z7568 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3528⟩,⟨⟨Z1019,Z5079,Z1019,Z1019⟩,⟨Z1735,(R (R Z6886 u71 71) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z7726 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1028,Z5090,Z1028,Z1028⟩,⟨Z1755,Z6911,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z7735,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z4270,Z263,Z263⟩,⟨Z1232,Z5376,Z1232,Z1232⟩,⟨Z1962,(R (R Z7169 u64 64) u71 71),Z1962,Z1962⟩,(R Z2839 u103 103)⟩,⟨⟨Z486,(R (R Z4730 u62 62) u126 126),Z486,Z486⟩,⟨Z1384,Z5566,Z1384,Z1384⟩,⟨Z2182,(R Z7453 u80 80),Z2182,Z2182⟩,Z3211⟩,⟨⟨(R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80),(R (R Z4903 u62 62) u126 126),(R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80),(R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R Z7575 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,Z5121,Z1091,Z1091⟩,⟨(R Z1814 u103 103),(R Z6974 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z7783,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z4378,Z288,Z288⟩,⟨(R u29 Z1261 29),Z5436,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1996 39),(R Z7308 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z506,Z4755,Z506,Z506⟩,⟨Z1413,(R (R Z5606 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2232,(R (R Z7485 u64 64) u80 80),Z2232,Z2232⟩,Z3318⟩,⟨⟨Z883,(R Z4943 u12 12),Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2453 44),Z7625,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4042 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,Z5151,Z1135,Z1135⟩,⟨(R u44 Z1835 44),(R Z7035 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2677 u120 120),Z7846,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z353,(R (R Z4547 u62 62) u126 126),Z353,Z353⟩,⟨Z1327,(R (R Z5471 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2045,(R Z7408 u80 80),Z2045,Z2045⟩,(R Z3023 u60 60)⟩,⟨⟨(R u79 Z545 79),Z4800,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1451,Z5654,Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R Z7508 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3373⟩,⟨⟨Z943,(R Z4980 u12 12),Z943,Z943⟩,⟨(R Z1629 u64 64),(R Z6344 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2505 49),(R Z7658 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4115 u12 12) u62 62) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1171 u24 24),Z5318,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z7083 u24 24) u71 71),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4619,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5526,Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R (R Z7425 u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4849,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z7541,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3472⟩,⟨⟨(R u4 Z992 4),(R Z5022 u12 12),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z7688,Z2522,Z2522⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u68 68),(R (R Z5100 u62 62) u126 126),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1761,(R Z6938 u80 80),Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z7740 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z269,(R (R Z4308 u62 62) u126 126),Z269,Z269⟩,⟨Z1239,Z5397,Z1239,Z1239⟩,⟨Z1969,(R Z7199 u80 80),Z1969,Z1969⟩,(R u56 Z2852 56)⟩,⟨⟨Z492,(R Z4735 u12 12),Z492,Z492⟩,⟨Z1391,Z5576,Z1391,Z1391⟩,⟨(R Z2186 u108 108),(R Z7462 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 (R (R Z776 u71 71) u77 77) 79),(R Z4908 u12 12),(R u79 (R (R Z776 u71 71) u77 77) 79),(R u79 (R (R Z776 u71 71) u77 77) 79)⟩,⟨(R u93 Z1527 93),Z5774,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z7583,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨(R u44 Z1820 44),(R Z6991 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),(R Z7807 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4448,Z292,Z292⟩,⟨(R u93 Z1287 93),Z5443,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R Z7332 u24 24),Z2030,Z2030⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z510,Z4759,Z510,Z510⟩,⟨Z1424,Z5618,Z1424,Z1424⟩,⟨(R Z2237 u108 108),Z7490,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨Z906,(R Z4955 u12 12),Z906,Z906⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5855 u62 62) u126 126),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2482 u108 108),(R Z7634 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4050 u12 12),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨Z1845,(R (R Z7068 u71 71) u80 80),Z1845,Z1845⟩,(R u113 Z2720 113)⟩,⟨⟨(R u4 Z360 4),Z4564,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1336,(R (R Z5479 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2067,(R Z7412 u80 80),Z2067,Z2067⟩,(R u124 Z3031 124)⟩,⟨⟨(R u79 Z551 79),Z4815,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1455 124),Z5662,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2303 45),Z7512,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3405⟩,⟨⟨Z967,(R Z4991 u12 12),Z967,Z967⟩,⟨Z1641,(R Z6404 u24 24),Z1641,Z1641⟩,⟨(R u113 Z2509 113),(R Z7663 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3682⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),Z4138,(R (R u4 Z163 4) u12 12),(R (R u4 Z163 4) u12 12)⟩,⟨Z1179,Z5335,Z1179,Z1179⟩,⟨Z1937,(R (R Z7109 u24 24) u71 71),Z1937,Z1937⟩,Z2787⟩,⟨⟨(R u65 Z441 65),(R (R Z4668 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z5532,Z1357,Z1357⟩,⟨Z2133,(R (R (R Z7433 u24 24) u64 64) u80 80),Z2133,Z2133⟩,(R u124 Z3096 124)⟩,⟨⟨Z682,Z4859,Z682,Z682⟩,⟨(R u93 Z1485 93),Z5711,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z7545 u64 64),Z2329,Z2329⟩,Z3495⟩,⟨⟨(R u4 Z999 4),(R (R (R Z5045 u12 12) u62 62) u126 126),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6628 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7704 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5108,Z1042,Z1042⟩,⟨(R u39 Z1770 39),(R Z6947 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R Z7758 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z4322,Z277,Z277⟩,⟨(R Z1249 u120 120),(R (R Z5410 u62 62) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1974,Z7217,Z1974,Z1974⟩,(R u49 Z2895 49)⟩,⟨⟨Z498,(R Z4741 u12 12),Z498,Z498⟩,⟨Z1400,Z5591,Z1400,Z1400⟩,⟨(R u44 Z2191 44),(R Z7466 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3255⟩,⟨⟨Z797,(R Z4912 u12 12),Z797,Z797⟩,⟨(R u93 Z1532 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R Z7596 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),(R (R Z5136 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1826 44),Z7006,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z7813,Z2628,Z2628⟩⟩,⟨⟨Z296,Z4470,Z296,Z296⟩,⟨Z1307,(R (R Z5452 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u39 Z2034 39),(R Z7361 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4767,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1440,Z5632,Z1440,Z1440⟩,⟨(R u44 Z2243 44),Z7497,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3335⟩,⟨⟨Z927,(R Z4961 u12 12),Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R Z6168 u64 64) u71 71),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7642 u24 24) u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4074 u12 12),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,Z5172,Z1145,Z1145⟩,⟨(R Z1865 u108 108),(R (R Z7072 u71 71) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2744⟩,⟨⟨(R u4 Z371 4),(R (R Z4583 u62 62) u126 126),(R u4 Z371 4),(R u4 Z371 4)⟩,⟨Z1344,Z5493,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7417 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3035 124)⟩,⟨⟨Z562,Z4825,Z562,Z562⟩,⟨(R u124 Z1459 124),Z5674,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2312 45),Z7519,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3422⟩,⟨⟨Z980,(R Z5003 u12 12),Z980,Z980⟩,⟨Z1650,(R Z6452 u24 24),Z1650,Z1650⟩,⟨(R u113 Z2513 113),(R Z7675 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3719⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u12 12),Z4168,(R (R u4 Z167 4) u12 12),(R (R u4 Z167 4) u12 12)⟩,⟨Z1196,Z5358,Z1196,Z1196⟩,⟨Z1946,(R (R (R Z7117 u24 24) u64 64) u71 71),Z1946,Z1946⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z455 u77 77),(R (R Z4687 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1368,Z5537,Z1368,Z1368⟩,⟨(R u44 Z2140 44),(R Z7438 u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z695,Z4869,Z695,Z695⟩,⟨(R u93 Z1490 93),Z5719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z7560 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3505⟩,⟨⟨(R u4 Z1009 4),Z5073,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1723,(R Z6688 u64 64),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R Z7722 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5116,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R Z6959 u24 24),Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z7770,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,(R (R Z4362 u62 62) u126 126),Z284,Z284⟩,⟨(R Z1253 u120 120),Z5424,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 Z1984 39),Z7285,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z502,(R (R (R Z4749 u12 12) u62 62) u126 126),Z502,Z502⟩,⟨Z1408,Z5599,Z1408,Z1408⟩,⟨Z2203,(R (R Z7478 u64 64) u80 80),Z2203,Z2203⟩,(R u124 Z3296 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4939 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7611 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5141,Z1128,Z1128⟩,⟨(R u4 Z1831 4),Z7029,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2663 124),Z7833,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4508 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1321,Z5458,Z1321,Z1321⟩,⟨(R u39 Z2039 39),(R (R Z7399 u24 24) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2999⟩,⟨⟨Z541,Z4789,Z541,Z541⟩,⟨(R u124 Z1446 124),Z5642,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R Z7503 u24 24),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,Z3353⟩,⟨⟨Z933,(R Z4973 u12 12),Z933,Z933⟩,⟨Z1606,(R Z6333 u80 80),Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R Z7648 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4087 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z5182,Z1160,Z1160⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z7077 u71 71) u80 80),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2770⟩,⟨⟨(R (R (R Z401 u68 68) u71 71) u80 80),Z4600,(R (R (R Z401 u68 68) u71 71) u80 80),(R (R (R Z401 u68 68) u71 71) u80 80)⟩,⟨Z1349,(R (R Z5508 u62 62) u126 126),Z1349,Z1349⟩,⟨(R Z2082 u120 120),(R Z7421 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4838,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R (R Z5691 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),(R Z7530 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3452⟩,⟨⟨Z986,(R Z5011 u12 12),Z986,Z986⟩,⟨(R Z1656 u80 80),(R Z6529 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),(R Z7680 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),(R (R Z4184 u62 62) u126 126),(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨(R Z1200 u71 71),Z5367,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1954,(R Z7149 u71 71),Z1954,Z1954⟩,(R Z2835 u120 120)⟩,⟨⟨Z476,(R (R Z4702 u62 62) u126 126),Z476,Z476⟩,⟨Z1380,Z5550,Z1380,Z1380⟩,⟨Z2156,(R (R Z7443 u64 64) u80 80),Z2156,Z2156⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4887 u62 62) u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5736 u62 62) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2357 109),(R Z7570 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3531⟩,⟨⟨Z1020,Z5081,Z1020,Z1020⟩,⟨Z1736,(R (R Z6889 u24 24) u71 71),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z7728,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27544 ok27544)
