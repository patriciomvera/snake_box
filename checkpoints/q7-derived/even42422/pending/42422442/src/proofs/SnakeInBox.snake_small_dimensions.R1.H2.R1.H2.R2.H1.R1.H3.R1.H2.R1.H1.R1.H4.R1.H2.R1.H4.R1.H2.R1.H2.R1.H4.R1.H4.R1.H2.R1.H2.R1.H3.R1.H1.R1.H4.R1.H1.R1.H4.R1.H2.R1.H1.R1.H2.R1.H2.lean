import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s34401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 136347495546908) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1144050653250650208) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056519836713138) (lf 891794095449096212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13355901063) (lf 783720896249823267) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764670996) (lf 810742495222071340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003847) (lf 138001058545686) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956299961) (lf 140748494864420) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 945853788350218387) (lf 107214598307894) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056381) (lf 900815588220796974) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 1130537660177088582) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 7969885260326791331908) (lf 3473693) (lf 3473693))) (node (node (lf 8412526040113757855906) (lf 136352529055840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 9076536751577721241612) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 1597575) (lf 98960543219740) (lf 1597575) (lf 1597575)) (node (lf 1062952877763625100) (lf 783718698434543656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232238784527) (lf 1130533257969762312) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528440377431) (lf 1153030366324899862) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 9597722763) (lf 94564442988588) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 94564442964012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1130533259848810532) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 7305793449980110340134) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12282159239) (lf 117660831105088) (lf 12282159239) (lf 12282159239)) (node (lf 4094009373) (lf 1116988373153349678) (lf 4094009373) (lf 4094009373)) (node (lf 876579) (lf 1130538762238869612) (lf 876579) (lf 876579)) (node (lf 3391789) (lf 8781623065464292442182) (lf 3391789) (lf 3391789))) (node (node (lf 96218610196615) (lf 963864884028997660) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 1144024264971190336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 9076861010750892507148) (lf 15906726059) (lf 15906726059)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 117653516083228) (lf 4630683653) (lf 4630683653)) (node (lf 131404458746023) (lf 963862685005905960) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 113039213253971786519593014) (lf 891802890870849572) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 11610988677) (lf 95668451147822) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 1116987273641574444) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 16845832240) (lf 8120967257) (lf 8120967257)) (node (lf 3187075) (lf 108857020432432) (lf 3187075) (lf 3187075))) (node (node (lf 1279055281468424212) (lf 963880277192015939) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17114325167) (lf 1144013269854847028) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 747672308155727880) (lf 1990819) (lf 1990819)) (lf 3506487)) (node (node (lf 3288670247) (lf 900818886352863260) (lf 3288670247) (lf 3288670247)) (node (lf 48933166948361) (lf 918844280381472840) (lf 48933166948361) (lf 48933166948361)) (node (lf 1067481769849749676) (lf 7969741115451901263886) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 900812295390167080) (lf 2617319431) (lf 2617319431)) (node (lf 3691405331) (lf 1144006672785195048) (lf 3691405331) (lf 3691405331)) (node (lf 14832836757) (lf 1130538755930636302) (lf 14832836757) (lf 14832836757)) (node (lf 9372063017957968363734) (lf 882795692287361060) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1433743) (lf 107214463942708) (lf 1433743) (lf 1433743)) (node (lf 136901614280873) (lf 9371756733043346669614) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827027) (lf 138004682702958) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1098986073566904388) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 1144026463994478659) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9150548929844295155764) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845)) (lf 3227973)) (node (node (lf 101166412497032) (lf 117653516058652) (lf 101166412497032) (lf 101166412497032)) (node (lf 1663051) (lf 1144026463994495052) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 675621311187435540) (lf 140203773452463) (lf 140203773452463)) (lf 3277175)))) (node (node (node (node (lf 548871) (lf 95668450910254) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651596) (lf 1144031961552699420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 138005219033115) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121131061) (lf 828752501456273430) (lf 8121131061) (lf 8121131061))) (node (node (lf 2751537159) (lf 819749693805658147) (lf 2751537159) (lf 2751537159)) (node (lf 134702322573477) (lf 9150395803058917769260) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 1130522263792844822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 9076861023945032040484) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3557007381) (lf 109955995164736) (lf 3557007381) (lf 3557007381)) (node (lf 1466539) (lf 918829986730311726) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 138004547862608) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 1153030369411907652) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 92363272028188) (lf 1368103) (lf 1368103)) (node (lf 56630687883271) (lf 100062001217590) (lf 56630687883271) (lf 56630687883271)) (node (lf 1108016365720617126) (lf 1062926485121531916) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359063))) (node (node (node (lf 1335443) (lf 107214597963804) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 783718700582027304) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 140754333794312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69827109511223) (lf 747687701318516772) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 909820592747806859) (lf 1144008874291871788) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 30239992635415) (lf 900814488709169196) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 140754334023716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563509310) (lf 1153040263003439142) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1543675913) (lf 13087014976) (lf 1543675913) (lf 1543675913)) (node (lf 12685050028) (lf 7379517383576880857140) (lf 12685050028) (lf 12685050028)) (node (lf 1925349) (lf 140754334629998) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 1098997064119550032) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 810743593928343580) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1117004865827602496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 738668407435853838) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 6442999836) (lf 11074084997) (lf 11074084997)) (node (lf 1071952929991475342) (lf 900812289685913640) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761491) (lf 1130485979371716622) (lf 1761491) (lf 1761491)) (node (lf 136905775538359) (lf 1071946878650023972) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 918828891447050372) (lf 1144009971319816227) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 9371909854331165917228) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 138003205521456) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 135247849717808) (lf 3260675) (lf 3260675))) (node (node (lf 1826967) (lf 1117002671837872200) (lf 1826967) (lf 1826967)) (node (lf 175926223028284) (lf 9150485879449511854132) (lf 175926223028284) (lf 175926223028284)) (node (lf 958565) (lf 101164196954120) (lf 958565) (lf 958565)) (lf 3506491)) (node (node (lf 2751766537) (lf 1116991671687872540) (lf 2751766537) (lf 2751766537)) (node (lf 5436416009) (lf 9371864833728054919240) (lf 5436416009) (lf 5436416009)) (node (lf 69826438291535) (lf 1062927584633159694) (lf 69826438291535) (lf 69826438291535)) (lf 3244399))) (node (node (node (lf 4764852231) (lf 918841537642201128) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 1116985074618466344) (lf 12148170899) (lf 12148170899)) (node (lf 14832672917) (lf 137998641790996) (lf 14832672917) (lf 14832672917)) (node (lf 9372063017957162926262) (lf 891802891542118436) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1171597) (lf 98966986031156) (lf 1171597) (lf 1171597)) (node (lf 136351858458792) (lf 7896026214343152943150) (lf 136351858458792) (lf 136351858458792)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 140750777417798) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414894044026257412) (lf 6443089955) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 9372062981116543303732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9076861008551869251592) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 90068884478223274941366282) (lf 918844280247222300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 1117004865827766348) (lf 15772246155) (lf 15772246155)) (node (lf 1949932) (lf 828752501322055700) (lf 1949932) (lf 1949932)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 136350381572163) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 6420241649148895789096) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1130493675550572552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662517) (lf 101165136478230) (lf 16443662517) (lf 16443662517))) (node (node (lf 13490004103) (lf 900814494413422636) (lf 13490004103) (lf 13490004103)) (node (lf 101716973625493) (lf 819749695416352812) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130494776941264932) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 91264834207782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 112163272884288) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 9371864819434403758126) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 17181925456) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 1098986069003206724) (lf 3326245) (lf 3326245))) (node (node (lf 30239724199943) (lf 92365419511836) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 9371909859828724056118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843396968488) (lf 1062950676525318156) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3277145))) (node (node (node (lf 872488965) (lf 109955995164700) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 810740298346299432) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 1130493675819008012) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975260759) (lf 747687703466000420) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 24740957888517) (lf 95661806960675) (lf 24740957888517) (lf 24740957888517)) (node (lf 11437260579116744491030) (lf 9371846803936382615596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348809) (lf 1130512369261789222) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358953183) (lf 118759604551728) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 153933104447496) (lf 139648916504640) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523358271) (lf 9150404814656219037748) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 666607514862911496) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 1153052360986968152) (lf 3277107) (lf 3277107))) (node (node (lf 8486322024707362447522) (lf 918829986595848220) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 136347495546944) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 738668409583337486) (lf 7315693613) (lf 7315693613)) (lf 3260771))) (node (node (node (lf 13221601413) (lf 136352529055772) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 9371846801737359360040) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 138001058480142) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440087) (lf 882806693040783396) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1215997189164187654) (lf 98960341893155) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653869361651925158) (lf 6715425586424339398702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 138005219033136) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 140751984590896) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 112163272900684) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 918833286473154612) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 101164197216264) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 92919941079177) (lf 100060793061404) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 9150548940839411433544) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538450182222) (lf 7305793436785970806798) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 963862690173468712) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 7379481350381815316524) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269854691476) (lf 137998642053140) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528440393817) (lf 9002902910864219226148) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1204243) (lf 1144013269854748707) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 900815587818078254) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 1071975470918910040) (lf 3260687) (lf 3260687))) (node (node (lf 99517145063557) (lf 136352529055822) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 100062001102902) (lf 125907840344261) (lf 125907840344261)) (node (lf 843815) (lf 6125057699778824273932) (lf 843815) (lf 843815)) (lf 3293511)) (node (node (lf 11745452171) (lf 1144024264971190300) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 1117010363385823310) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 747678905225494548) (lf 1990771) (lf 1990771)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 107213926793244) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674276) (lf 7895981175048344272936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806795) (lf 1130511267736879112) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443547829) (lf 140749837615126) (lf 16443547829) (lf 16443547829))) (node (node (lf 900812293645844612) (lf 94568939372588) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322458773) (lf 9371765739143089799212) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 891802890870751259) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 140748628820006) (lf 2056435) (lf 2056435))) (node (node (lf 47832446984211) (lf 13086867520) (lf 47832446984211) (lf 47832446984211)) (node (lf 532541) (lf 1144009971320078382) (lf 532541) (lf 532541)) (node (lf 827427) (lf 1130538760896692312) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 9076861041537218084932) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 819749693805658140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 109956397858880) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843262521384) (lf 891789697402585100) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 10939383836) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169894) (lf 819747497601056808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292552) (lf 1130511268005314572) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826975162423) (lf 9076545771971115532324) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9887797121270128132100) (lf 918841538044854318) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512784544503480342) (lf 9150503889449974857772) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401673) (lf 1130534359494672422) (lf 5973401673) (lf 5973401673)) (node (lf 9408965512754617893054) (lf 17181376560) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 237595) (lf 918844288233209928) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 98961281515572) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 738665108900970504) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 1384489) (lf 1116988373152940060) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 1144031961552699456) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 9002749776382260445198) (lf 15906726061) (lf 15906726061)) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 774711505823563816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369121227842879528) (lf 9371864816135868874792) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14564352149) (lf 1130522263255973902) (lf 14564352149) (lf 14564352149)) (node (lf 140204310421687) (lf 1062950678135930916) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171595) (lf 900827139937992756) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 810743595673223214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 138001998348358) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 140753998102576) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 112161125564492) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 98962489589812) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 7969876220142187741192) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 101166412513444) (lf 1144014369366392860) (lf 101166412513444) (lf 101166412513444)) (node (lf 110514207752328) (lf 9372062992111659581512) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 8781623034677966864398) (lf 16040943791) (lf 16040943791)) (lf 3277173))) (node (node (node (lf 10134610055) (lf 107213658783784) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 783720899605282860) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 140754333892628) (lf 1761367) (lf 1761367)) (node (lf 141303956300021) (lf 1062939679261327396) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10134659219) (lf 100066497511478) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455200006170) (lf 95663954591790) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054863) (lf 138001997496390) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 1108015263054217324) (lf 3490073) (lf 3490073))) (node (node (lf 125906229502117) (lf 117660831187030) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 7896107283534492270646) (lf 15369609413) (lf 15369609413)) (node (lf 7986798663) (lf 7305649320498383061004) (lf 7986798663) (lf 7986798663)) (lf 3359055)) (node (node (lf 1417261) (lf 1117004865827602460) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1144050653250650190) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 140747420860436) (lf 7986896979) (lf 7986896979)) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 59926672416781) (lf 139646433083420) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 16844718107) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 9076861015148939018260) (lf 2007157) (lf 2007157))) (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 7379508371979579588652) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 1130511268676403222) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 8707836070477622345764) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 7896107279136445759534) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1130538759688732742) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 8707755023276515573828) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 139646433230915) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 918834385984782390) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 747674507178983436) (lf 16577781959) (lf 16577781959)) (lf 3162451))) (node (node (node (lf 1204363) (lf 107214463729692) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 1130534357481406472) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528440377399) (lf 1153040261929697302) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11476770955) (lf 107213927219244) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 1116987273641459756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 882796791798988838) (lf 2089087) (lf 2089087))) (node (node (lf 14429642887) (lf 6442975267) (lf 14429642887) (lf 14429642887)) (node (lf 499757) (lf 1144009971320225838) (lf 499757) (lf 499757)) (node (lf 942147) (lf 140754334613612) (lf 942147) (lf 942147)) (node (lf 3457325) (lf 1153040265150922822) (lf 3457325) (lf 3457325))) (node (node (lf 127005338443943) (lf 94564442800156) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 112155421147200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 6051198666989325418510) (lf 16040943819) (lf 16040943819)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 117660831105052) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 92365419708456) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 1130537656284774412) (lf 7718232147) (lf 7718232147)) (node (lf 113038991888536552793096246) (lf 90165322580004) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13758472325) (lf 95663954616366) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 1144008871808450604) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 138001863180336) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 972886377069330480) (lf 3195139) (lf 3195139))) (node (node (lf 1279055281468424204) (lf 963880284506996808) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 2089151) (lf 7527172400960118521908) (lf 2089151) (lf 2089151)) (node (lf 8929278100447367282850) (lf 828753600028393480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 2751782921) (lf 98961281417244) (lf 2751782921) (lf 2751782921)) (node (lf 4899512329) (lf 7896125307828606435400) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 101164599607310) (lf 1957999) (lf 1957999)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 900812289283219496) (lf 4764803079) (lf 4764803079)) (node (lf 7717969971) (lf 963862685677174824) (lf 7717969971) (lf 7717969971)) (node (lf 16443449541) (lf 140754333843470) (lf 16443449541) (lf 16443449541)) (node (lf 9372063017957968363702) (lf 7969876235535350530084) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11745222795) (lf 963869282075574307) (lf 11745222795) (lf 11745222795)) (node (lf 101717040857256) (lf 819750793988456494) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827019) (lf 138005085356148) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 140750643200068) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608610) (lf 1144026468625399884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 9371909858729212428340) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 972852292208951304) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 1400875) (lf 6442975260) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 963882476886474828) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696983726) (lf 828744804740546580) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342711)))) (node (node (node (node (lf 155659) (lf 10939293760) (lf 155659) (lf 155659)) (node (lf 90673421238057828838834188) (lf 136347495694364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724918087124272316468) (lf 7231862349700968775702) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 4899282953) (lf 94562295316515) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 1130534358420930582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956054201) (lf 9076870031144286797860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12147925139) (lf 112155286831139) (lf 12147925139) (lf 12147925139)) (node (lf 2056371) (lf 7896125293534955274286) (lf 2056371) (lf 2056371)) (node (lf 193520556818520) (lf 138004682096720) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227941) (lf 972885277557784644) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 900812289282998300) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848834) (lf 1144014369366589494) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016361) (lf 1107962482066325516) (lf 8121016361) (lf 8121016361)) (lf 3408215))) (node (node (node (lf 1597587) (lf 10939269148) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 9150368779262130241576) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 1130481581190922252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528440279127) (lf 828753601907441700) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1155085) (lf 1144021519279570988) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 7896107278036934131756) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 137999849750566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884026638398) (lf 9076861025044543668262) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5972877333) (lf 136350381572160) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130538762775740532) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 140751984590928) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 819750793317302300) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 1144026463994478656) (lf 4899528773) (lf 4899528773)) (node (lf 7315742797) (lf 828752500919402510) (lf 7315742797) (lf 7315742797)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 13087014940) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 7896107275837910876200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990867) (lf 1130493675953225742) (lf 1990867) (lf 1990867)) (node (lf 140204444672231) (lf 1098968476816900132) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171471) (lf 1144009973803499566) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 1116987273641721900) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043081) (lf 138004547862576) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293443) (lf 17180524592) (lf 3293443) (lf 3293443))) (node (node (lf 122058542596238) (lf 1144024269602144328) (lf 122058542596238) (lf 122058542596238)) (node (lf 1441187619047702576) (lf 9371846808334429126708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 827461) (lf 972852292208689160) (lf 827461) (lf 827461)) (lf 3522875)) (node (node (lf 3288670217) (lf 1144013269854748700) (lf 3288670217) (lf 3288670217)) (node (lf 5973286921) (lf 963880277192065096) (lf 5973286921) (lf 5973286921)) (node (lf 69826438291503) (lf 140747018207246) (lf 69826438291503) (lf 69826438291503)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 92364211552291) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 1144006672785342504) (lf 16308936883) (lf 16308936883)) (node (lf 16443285653) (lf 138001058529300) (lf 16443285653) (lf 16443285653)) (node (lf 9372058511608756486326) (lf 7969885242734605287460) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1171593) (lf 98962489499700) (lf 1171593) (lf 1171593)) (node (lf 516157) (lf 819750796135940142) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 138001863278660) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 118759604551760) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 6443089987) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 918834384642506806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909415) (lf 1153056753664835592) (lf 909415) (lf 909415)) (lf 3211591)) (node (node (lf 11745468587) (lf 109956397858844) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1144026463994642508) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17181819116) (lf 7231862348601457147924) (lf 17181819116) (lf 17181819116)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 92369915805724) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 7379472340983537303592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 1130494775062216712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712114405) (lf 972859988790083606) (lf 16712114405) (lf 16712114405))) (node (node (lf 11342520453) (lf 900814488306475052) (lf 11342520453) (lf 11342520453)) (node (lf 134702591025317) (lf 7896026213243641315372) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 137999715532836) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 972868784883105830) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691175943) (lf 5235015715) (lf 3691175943) (lf 3691175943)) (node (lf 4362575925) (lf 963865983540903982) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1130533263338471512) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 1107993268392165444) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 1144006672784883740) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1116992771199860790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621351947657871400) (lf 140749837533196) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 109964249595932) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 9371756729744811786280) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1130494775330652172) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975260727) (lf 7969741127546529169444) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 42333143932933) (lf 95668450885678) (lf 42333143932933) (lf 42333143932933)) (node (lf 11437512784544503578662) (lf 918828887218683948) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 137999850012710) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445881521099734106302) (lf 129754720993328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 153937533648916) (lf 139646432993344) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228309039) (lf 9371765743541136310324) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 828743704423596040) (lf 1990887) (lf 1990887)) (node (lf 3309875) (lf 1153056759033544792) (lf 3309875) (lf 3309875))) (node (node (lf 8486285992611741450374) (lf 95662746484764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 139646433083456) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 7969732108252646506510) (lf 7315497005) (lf 7315497005)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 139648916504604) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 918826688195428392) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 1130511268139532302) (lf 16309182611) (lf 16309182611)) (node (lf 136905775440055) (lf 891813892295540772) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1216014781350232070) (lf 98966985769012) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9076653869361651925142) (lf 810743594733699118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 17180262427) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1108015258624950320) (lf 3416479) (lf 3416479))) (node (node (lf 352291) (lf 963882476215304227) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9150503893848021368884) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 972878683709308936) (lf 7315693605) (lf 7315693605)) (lf 3440961)) (node (node (lf 101716168335497) (lf 963870381587218460) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 9371909869724328706120) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538450182190) (lf 882783597659455502) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3178869))) (node (node (node (lf 10134560903) (lf 92365419511843) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 7527055302971760164908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098997070428668052) (lf 1130533258775068692) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147481) (lf 9076689887159191650340) (lf 8121147481) (lf 8121147481))) (node (node (lf 1543675923) (lf 1144013272338382900) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 918829986595995694) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1130537660042870852) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 1098997068683182168) (lf 3277079) (lf 3277079))) (node (node (lf 125906229469349) (lf 139646433083459) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 1116992771199598646) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 738667307924226060) (lf 7986864231) (lf 7986864231)) (lf 3342663)) (node (node (lf 15772016811) (lf 112155421147164) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1144031961552699470) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 101165002260500) (lf 7986913395) (lf 7986913395)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 95668450738204) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 774711501327269928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139599) (lf 1130512367248523272) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117027414004498612) (lf 7305793441184017317910) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1138699) (lf 107213927071788) (lf 1138699) (lf 1138699)) (node (lf 6936804533563976614036) (lf 918828887084367916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1130512369127571492) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 882806693175001126) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238822162438) (lf 117653516058659) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 963865984212058158) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 140754334449752) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 972886377069412422) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120682653817520134) (lf 94562295316508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 963880277192015936) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 972854491232206860) (lf 7449976939) (lf 7449976939)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 5235040284) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 900812289283194920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010252525640) (lf 1130512367516958732) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826975031351) (lf 1153012775078117412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11610988683) (lf 107214061289518) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730988573316399126) (lf 9371864818334892130348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901719) (lf 1130537658029604902) (lf 8120901719) (lf 8120901719)) (node (lf 17249067257) (lf 891820483057057840) (lf 17249067257) (lf 17249067257))) (node (node (lf 33537050976269) (lf 109956397858851) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 963869282075672628) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 828752500516749320) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 26940786663461) (lf 1144009971319816220) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416069) (lf 136347495694400) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 9076536752677232869390) (lf 15906676941) (lf 15906676941)) (lf 3228009))) (node (node (node (lf 1105927) (lf 783718705078321192) (lf 1105927) (lf 1105927)) (node (lf 1369129474381414440) (lf 963862685006020648) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14161584277) (lf 1130533258372415502) (lf 14161584277) (lf 14161584277)) (node (lf 140204310323415) (lf 1071957877390688292) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745222795) (lf 918833290969448500) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 7896017207143898185774) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 16845832272) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 112156629106755) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1116991671688085556) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 92919873962120) (lf 109955995140124) (lf 92919873962120) (lf 92919873962120)) (node (lf 972888033719779464) (lf 963882476215320652) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718439) (lf 9076770939857856561166) (lf 17114718439) (lf 17114718439)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 1116999921246863400) (lf 11208351879) (lf 11208351879)) (node (lf 11363464594523139899412) (lf 9150368781461153497132) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254343) (lf 1130493676490096662) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 1071946878650286116) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013707411) (lf 100060793167926) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 1116988373153087534) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1130522267014070342) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 1108019661100728436) (lf 3375389) (lf 3375389))) (node (node (lf 125905692565637) (lf 1117010363385823299) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 900819987475267638) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 738667310071709708) (lf 6912794663) (lf 6912794663)) (lf 3457359)) (node (node (lf 59926403964965) (lf 1144026463994478620) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386436) (lf 1117010363385905238) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577896691) (lf 972878684514615316) (lf 16577896691) (lf 16577896691)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 117654187327516) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 138004682096667) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121131123) (lf 6125057705276382412822) (lf 8121131123) (lf 8121131123))) (node (node (lf 7305658333200028598407) (lf 810742501865848876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 810742496161595436) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1130512368188047382) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956283609) (lf 8781623046772594769956) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946329107) (lf 1116992771199623222) (lf 1946329107) (lf 1946329107)) (node (lf 1564843) (lf 900815589428756526) (lf 1564843) (lf 1564843)) (node (lf 53332690018385) (lf 140754334302278) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 8781541999571487998020) (lf 3522845) (lf 3522845))) (node (node (lf 8412526037914533249156) (lf 139651063988320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 9150503894947532996662) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 101164465389580) (lf 16577781927) (lf 16577781927)) (lf 3277139))) (node (node (node (lf 1335435) (lf 100066497314844) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 7527055300772736909352) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 1130537656016338952) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827109511271) (lf 9076861016248450646038) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 13624254603) (lf 1116987276527599660) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 1144008871808335916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1130537657895387172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640414) (lf 140748629082150) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14429905047) (lf 10939531328) (lf 14429905047) (lf 14429905047)) (node (lf 499741) (lf 9372062977818008420398) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 1130537662861443182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 9076861042636729712710) (lf 3359023) (lf 3359023))) (node (node (lf 100616656707719) (lf 1116987273641295900) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 963882476215304256) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 6051207674188580175886) (lf 16040943787) (lf 16040943787)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 6442737692) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 1144006672785080360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151123) (lf 1130538755796418572) (lf 5839151123) (lf 5839151123)) (node (lf 140204444672243) (lf 972867685371478052) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13758734477) (lf 107214061436974) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669463) (lf 963864884700430380) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987498056) (lf 138001997414448) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3219847) (lf 118753162035248) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 109957605818403) (lf 1237135) (lf 1237135)) (node (lf 1441187619047702576) (lf 900818886755680308) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 26940786647049) (lf 963869282075574300) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973352521) (lf 918844281589432392) (lf 5973352521) (lf 5973352521)) (node (lf 69826438324303) (lf 882783596853985294) (lf 69826438324303) (lf 69826438324303)) (lf 3309933))) (node (node (node (lf 1543626759) (lf 900827139132686376) (lf 1543626759) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 9150548923247225389096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564237461) (lf 1130493676355878932) (lf 14564237461) (lf 14564237461)) (node (lf 9372063017957968232630) (lf 8781532974780047196196) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11745222791) (lf 963869287243235380) (lf 11745222791) (lf 11745222791)) (node (lf 136351858475188) (lf 7527091332868290822190) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056415) (lf 138005219573878) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 108863999836230) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 117653516173379) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755778) (lf 1116991671688233012) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15369543845) (lf 140746615816200) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 3154485291) (lf 136347495432220) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 9150548943038434689100) (lf 15772262603) (lf 15772262603)) (node (lf 17248936173) (lf 6125057704176870785044) (lf 17248936173) (lf 17248936173)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 109964249595939) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 139646433230876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 1130481580922486792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712114419) (lf 7305649325995941199894) (lf 16712114419) (lf 16712114419))) (node (node (lf 9740205152082650513412) (lf 94568939257900) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 819749694476828716) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1130538756467507222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284696) (lf 1153052357497307172) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12147925125) (lf 112161125400640) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 918829987938271278) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 138005084799056) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260709) (lf 1062957271447371844) (lf 3260709) (lf 3260709))) (node (node (lf 56628003282983) (lf 92364211552284) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 963870382258569270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120770601) (lf 140746883989516) (lf 8120770601) (lf 8120770601)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 4496818204) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9371729708147047514152) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 1130484879725854732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440279095) (lf 7231871364596804927524) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 24740957888523) (lf 810743593928343587) (lf 24740957888523) (lf 24740957888523)) (node (lf 65425170161703) (lf 900814489917128748) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 138001058676774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884494345342271550) (lf 108863999754288) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5972877321) (lf 136347495456832) (lf 5972877321) (lf 5972877321)) (node (lf 4362592311) (lf 7896026217641687826484) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 140754334679156) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 1108015258624950352) (lf 3309873) (lf 3309873))) (node (node (lf 127005338427527) (lf 95661806960668) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 117653516173376) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 7231862345302922264590) (lf 7315742765) (lf 7315742765)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 136350381572124) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 900812290893873192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728659) (lf 1130494775464869902) (lf 1728659) (lf 1728659)) (node (lf 140204444672215) (lf 1107975676205858852) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 43433863536651) (lf 1144021519413788718) (lf 43433863536651) (lf 43433863536651)) (node (lf 135801968320663) (lf 1144008871808598060) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 138004682096688) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1062968266563715120) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 112155421147171) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 918833285265195060) (lf 175926223028272) (lf 175926223028272)) (node (lf 827429) (lf 140746615554056) (lf 827429) (lf 827429)) (lf 3350935)) (node (node (lf 10920688686960707141640) (lf 100059853537308) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 119310502125765) (lf 109957605867592) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808201775) (lf 972878684111962126) (lf 61029808201775) (lf 61029808201775)) (lf 3309935))) (node (node (node (lf 4764917767) (lf 92369916117032) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 6715398563727063498796) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854691524) (lf 1130511268542185492) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2039929) (lf 8707755005684329529380) (lf 2039929) (lf 2039929))) (node (node (lf 1155209) (lf 107214464090164) (lf 1155209) (lf 1155209)) (node (lf 499763) (lf 9150404811357684154414) (lf 499763) (lf 499763)) (node (lf 1126021967398977738) (lf 1130522266879852612) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3211535) (lf 134152767570000) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 13087014990) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512599404548) (lf 100060793143350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 974951) (lf 6051171644292049518604) (lf 974951) (lf 974951)) (lf 3227975)) (node (node (lf 11611234443) (lf 109957605818396) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 2097390) (lf 7305649324896429572116) (lf 2097390) (lf 2097390)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 107213658325020) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 7527046293573482151976) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 137997836484616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641205941) (lf 140747555078166) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13490004101) (lf 900827139401121836) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025301) (lf 819749696624312364) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 138001058660388) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 1062940778772693030) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5838659591) (lf 10939383872) (lf 5838659591) (lf 5838659591)) (node (lf 4362575917) (lf 95663954706478) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 1130534362850115672) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 140750642348100) (lf 3211559) (lf 3211559))) (node (node (lf 88858040197222780681601030) (lf 783720896249823260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1144014369366736950) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196221107966115880) (lf 7305793435686459179020) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 112155286855708) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 7379517376979811090472) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 137998104920076) (lf 53331750412361) (lf 53331750412361)) (node (lf 65428660084791) (lf 8707610890496253411364) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 42334217805837) (lf 107214061174830) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 7896125292435443646508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 1130522264866586662) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099733975230) (lf 134152767569968) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 153937533648904) (lf 139651063988288) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341879) (lf 900818886352961588) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 675614714117668872) (lf 1892547) (lf 1892547)) (node (lf 3326259) (lf 9076870070726705397868) (lf 3326259) (lf 3326259))) (node (node (lf 8486322021408760414342) (lf 963865983540641820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 117654187327552) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429720636300764741676) (lf 8707601871202370748430) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342691))) (node (node (node (lf 13221666949) (lf 139646432993308) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 918826689403387944) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352197) (lf 1130512367651176462) (lf 14564352197) (lf 14564352197)) (node (lf 136905775308983) (lf 101166076264484) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961593105863866925062) (lf 98960543318068) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076626847213796245654) (lf 7379508373079091216430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 17181925424) (lf 778267) (lf 778267)) (node (lf 3449251) (lf 140753461166128) (lf 3449251) (lf 3449251))) (node (node (lf 417827) (lf 963882483530252364) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9371864822732938641460) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 7305793433487435923464) (lf 7852564549) (lf 7852564549)) (lf 3473729)) (node (node (lf 101716168319113) (lf 100062001020956) (lf 101716168319113) (lf 101716168319113)) (node (lf 118760746303684) (lf 1117002666804510792) (lf 118760746303684) (lf 118760746303684)) (node (lf 13503516619794991923246) (lf 972855590743834638) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3195253))) (node (node (node (lf 11208302727) (lf 92369916264488) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 783720898397323308) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 1130534358286712852) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131097) (lf 1153030367264423972) (lf 8121131097) (lf 8121131097))) (node (node (lf 3422724115) (lf 100066497396790) (lf 3422724115) (lf 3422724115)) (node (lf 417835) (lf 95662746632238) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 1130538759554515012) (lf 6510338127) (lf 6510338127)) (node (lf 3408153) (lf 1108004267937939544) (lf 3408153) (lf 3408153))) (node (node (lf 125905424130181) (lf 139651063988302) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369576645) (lf 1144014369366474806) (lf 15369576645) (lf 15369576645)) (node (lf 7449927751) (lf 828752500785184780) (lf 7449927751) (lf 7449927751)) (lf 3391821)) (node (node (lf 15771984011) (lf 963882476215304220) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 136347495694414) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679251) (lf 972858889278455828) (lf 7852679251) (lf 7852679251)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 107214061027356) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674252) (lf 6641611585233067819048) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806791) (lf 137997836746760) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 882787995705966614) (lf 2023543) (lf 2023543))) (node (node (lf 1006739467) (lf 94564442800163) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 94563235004460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 137999715794980) (lf 135804116164759) (lf 135804116164759)) (node (lf 25502318652) (lf 101166210482214) (lf 25502318652) (lf 25502318652))) (node (node (lf 12282159251) (lf 117658683621440) (lf 12282159251) (lf 12282159251)) (node (lf 4094074909) (lf 9150548926545760272430) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 1130534364192292972) (lf 843843) (lf 843843)) (node (lf 3457321) (lf 1107994367903793222) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952352403462) (lf 900814488306286620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 109957605818432) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 140746884251660) (lf 16040960235) (lf 16040960235)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 13086867484) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 918826688061112360) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256791076936) (lf 137998105182220) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 65427854778423) (lf 101166076002340) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 13758472331) (lf 963865988708352046) (lf 13758472331) (lf 13758472331)) (node (lf 101717107957927) (lf 963864884029276204) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 1130538757541249062) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249059064) (lf 107757508788272) (lf 17249059064) (lf 17249059064))) (node (node (lf 10478020865789331144716) (lf 109956397858883) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325175) (lf 98962489475124) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 738665111048454152) (lf 1925283) (lf 1925283)) (lf 3408183)) (node (node (lf 2751782949) (lf 819754091852234780) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 139646433230912) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 1153011674090078222) (lf 15906676909) (lf 15906676909)) (lf 3260777))) (node (node (node (lf 1006706695) (lf 92369916002344) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 92365419823144) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 1130534357884059662) (lf 14832836805) (lf 14832836805)) (node (lf 140204310323383) (lf 140749837729828) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171591) (lf 918841538447507508) (lf 1171591) (lf 1171591)) (node (lf 136901614297269) (lf 810743596881182766) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 138003206307928) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 107764488208452) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 112163273048140) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1144013269854961716) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 891787498379329544) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 828755251310133384) (lf 112155286831132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118760746303624) (lf 112156629123148) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911023) (lf 1153040261392826382) (lf 16040911023) (lf 16040911023)) (lf 3162487))) (node (node (node (lf 13355835527) (lf 1144006675268616232) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785700) (lf 9371729710346070769708) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554745) (lf 1098968476817162276) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 100066497658934) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 1144009971319963694) (lf 1548467) (lf 1548467)) (node (lf 8523604047) (lf 1130533262130511942) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 140753998643318) (lf 3391773) (lf 3391773))) (node (node (lf 125906229436549) (lf 1144031964036055126) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 9150485880549023481910) (lf 15369543813) (lf 15369543813)) (node (lf 16577847527) (lf 7969732107153134878732) (lf 16577847527) (lf 16577847527)) (lf 3178833)) (node (node (lf 59926403964941) (lf 117653516173340) (lf 59926403964941) (lf 59926403964941)) (node (lf 12248998395249496195084) (lf 1144031961552781398) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880275) (lf 7305793440084505690132) (lf 16577880275) (lf 16577880275)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 90671650296583557193433100) (lf 1117010363385823260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 138005084799003) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121131109) (lf 738672805482364950) (lf 8121131109) (lf 8121131109))) (node (node (lf 1122313) (lf 878300894926897196) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 810742497369554988) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 137998776270870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956283577) (lf 1153040262869221412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329093) (lf 1144014371850010678) (lf 1946329093) (lf 1946329093)) (node (lf 2056383) (lf 9150485876150976970798) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 138003205521488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 9076689904751377694788) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 810740295393411100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834057990151) (lf 9371864823832450269238) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 972854491231944716) (lf 15503777959) (lf 15503777959)) (lf 3293523))) (node (node (node (lf 1597579) (lf 100060054863900) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 7895990182247599030312) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197523471) (lf 1130538755527983112) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 1153056754604359702) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11476787339) (lf 1116999921515298860) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1130538757407031332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640382) (lf 8781623047872106397734) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870385950048390) (lf 6442999872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 819754092523339828) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130538762373087342) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 1071975465952673872) (lf 3457327) (lf 3457327))) (node (node (lf 127005875314855) (lf 1144008871808172060) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 112156629106752) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 6125057700878335901710) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 10939531292) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 7527172394363048755240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512451469747699730) (lf 140754333827084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775538391) (lf 1062939679261065252) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112711552835717) (lf 1116988376039227438) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 16844980272) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 134148203872304) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 109964249792584) (lf 1564823) (lf 1564823)) (node (lf 1441187619047702576) (lf 900818887963639860) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 893029) (lf 1153012773199069192) (lf 893029) (lf 893029)) (lf 3473723)) (node (node (lf 3288670245) (lf 98962489376796) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324271) (lf 972855590743572494) (lf 69826438324271) (lf 69826438324271)) (lf 3162479))) (node (node (node (lf 2617368583) (lf 918826693899681832) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 9371909852132142661672) (lf 12282405043) (lf 12282405043)) (node (lf 16443449493) (lf 1130494775867523092) (lf 16443449493) (lf 16443449493)) (node (lf 9150697582724241866934) (lf 9002893903664964468772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9597722761) (lf 98962489376803) (lf 9597722761) (lf 9597722761)) (node (lf 136351858475176) (lf 819750794927980590) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728715) (lf 17181925560) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 972886383511928902) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 117660831105102) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 1144013269855109172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099008066820014244) (lf 1153040260990173192) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342661)) (node (node (lf 7181033515) (lf 139646432968732) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 9371909871923351961676) (lf 13758980235) (lf 13758980235)) (node (lf 17181819116) (lf 738671705970737172) (lf 17181819116) (lf 17181819116)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1144050653250650140) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 1130485978969063432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905641320629) (lf 738672807629848598) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11342520455) (lf 107213926957100) (lf 11342520455) (lf 11342520455)) (node (lf 134702859493557) (lf 7527091331768779194412) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 140754333909014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284664) (lf 101166210220070) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966046916740) (lf 112155286855744) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004373065187498) (lf 9150503890549486485550) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 193520556769360) (lf 138005219033168) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 1071964470836330564) (lf 3309861) (lf 3309861))) (node (node (lf 56627600613383) (lf 963862685005709340) (lf 56627600613383) (lf 56627600613383)) (node (lf 98531217785703672605851654) (lf 9150548930943806783542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843396968520) (lf 972878683977744396) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3490135))) (node (node (node (lf 1089541) (lf 13086752796) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 7379508369780556333096) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 1130485979237498892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528440148023) (lf 7305658340891777351716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 42333143932939) (lf 819750800632234030) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633159703) (lf 9150485875051465343020) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1130511269750145062) (lf 1777753) (lf 1777753)) (node (lf 141304358953199) (lf 12348686384) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972860937) (lf 139646432968739) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 819754094670823476) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 140754334695542) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 9076861052532334362712) (lf 3162419) (lf 3162419))) (node (node (lf 6715398561535624495238) (lf 900815587817930780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416071) (lf 6443089984) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 7305649321597894688782) (lf 7315693645) (lf 7315693645)) (lf 3195235))) (node (node (node (lf 11074117765) (lf 136347495456796) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 9150485872852442087464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 137998239137806) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672183) (lf 140748494602276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43433863536647) (lf 819754099167117364) (lf 43433863536647) (lf 43433863536647)) (node (lf 7010591510958326464662) (lf 9372062976718496792620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221000) (lf 138005084799024) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326211) (lf 1071975465952673840) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 112155421147203) (lf 303139) (lf 303139)) (node (lf 175926223011888) (lf 7896125296833490157620) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852630117) (lf 891813890416492552) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 101716168335525) (lf 918834384642424860) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 963880277863219272) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438094895) (lf 140749837549582) (lf 69826438094895) (lf 69826438094895)) (lf 3342703))) (node (node (node (lf 4765048839) (lf 107213658636328) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 783720897457799212) (lf 16308953267) (lf 16308953267)) (node (lf 990910679371776148) (lf 1130512368053829652) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147509) (lf 8781541981979301953572) (lf 8121147509) (lf 8121147509))) (node (node (lf 9530605704) (lf 1116991674574110772) (lf 9530605704) (lf 9530605704)) (node (lf 499739) (lf 9371765740242601426990) (lf 499739) (lf 499739)) (node (lf 1810637) (lf 1130533261996294212) (lf 1810637) (lf 1810637)) (node (lf 3244303) (lf 17181376592) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 136347495546947) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758963909) (lf 963870381587300406) (lf 13758963909) (lf 13758963909)) (node (lf 843847) (lf 6051207673089068548108) (lf 843847) (lf 843847)) (lf 3260743)) (node (node (lf 15772000427) (lf 1117002666804314140) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 117654187327566) (lf 44535388921869) (lf 44535388921869)) (node (lf 2097388) (lf 738671708118220820) (lf 2097388) (lf 2097388)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 94568939094044) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 774711500119310376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097415308) (lf 138001058430984) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712114357) (lf 972878684648833046) (lf 16712114357) (lf 16712114357))) (node (node (lf 13490266249) (lf 918841537910636588) (lf 13490266249) (lf 13490266249)) (node (lf 103915996881045) (lf 9150404810258172526636) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1130511269615927332) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 1098969576328527910) (lf 2089211) (lf 2089211))) (node (node (lf 5838921751) (lf 5235040320) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 1116988373153202222) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 1130537661385048152) (lf 827459) (lf 827459)) (node (lf 3227943) (lf 1153040265016705092) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120685952419553314) (lf 810742494416699420) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118210990497927) (lf 918844280247222336) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843396739112) (lf 882782498147827724) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 112163272884252) (lf 4630585349) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 819747496393097256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 138001058463756) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975162455) (lf 8781397866791225835556) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9887797112474035109892) (lf 918829986595848227) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11437512780695877238806) (lf 918828888426643500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 1130533259983028262) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445881521099197104318) (lf 135252279214128) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 153937533632520) (lf 918844286085726280) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341871) (lf 918833285130879028) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 828744803935240200) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 9076897092324469669996) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707295297670) (lf 95663954444316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 1117010363385823296) (lf 4899528713) (lf 4899528713)) (node (lf 15906726093) (lf 8781388847497343172622) (lf 15906726093) (lf 15906726093)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 139651063988252) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 9150503887250951602216) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443449555) (lf 137998239399950) (lf 16443449555) (lf 16443449555)) (node (lf 140204310421719) (lf 972878685588357156) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1216014783430647814) (lf 900818892459933748) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297153620230170) (lf 138001864130628) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3482023) (lf 140753863868464) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 112156629106723) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 963869282075787316) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 882780299124572168) (lf 7852564517) (lf 7852564517)) (lf 3506497)) (node (node (lf 828755251310133384) (lf 1116992771199516700) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972888033719779464) (lf 1144024264971386952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718443) (lf 1107963581578215438) (lf 17114718443) (lf 17114718443)) (lf 3228021))) (node (node (node (lf 13355786375) (lf 92365419733032) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 7895990184446622285868) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854576788) (lf 1130538756333289492) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1693419988264583256) (lf 972867685371740196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570207763) (lf 107214598045750) (lf 5570207763) (lf 5570207763)) (node (lf 417819) (lf 963865983540789294) (lf 417819) (lf 417819)) (node (lf 8523620447) (lf 140754334285892) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 140751985377368) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499013) (lf 117654187327555) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 900819986267308086) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 7231862344203410636812) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 8633859947400709554314) (lf 112156629106716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 139646433230926) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679219) (lf 1098959680723877908) (lf 7852679219) (lf 7852679219)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 98966985670684) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 6715398561528040243240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1130522262853320712) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827109511283) (lf 891795194960723990) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5033271307) (lf 94568939520044) (lf 5033271307) (lf 5033271307)) (node (lf 9002857885867424759956) (lf 963864884029161516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1130522264732368932) (lf 122609976533143) (lf 122609976533143)) (node (lf 25502253116) (lf 972878685722574886) (lf 25502253116) (lf 25502253116))) (node (node (lf 14429642899) (lf 117653516083264) (lf 14429642899) (lf 14429642899)) (node (lf 499765) (lf 9371909855430677545006) (lf 499765) (lf 499765)) (node (lf 843811) (lf 1130537662727225452) (lf 843811) (lf 843811)) (node (lf 3309867) (lf 140750776565830) (lf 3309867) (lf 3309867))) (node (node (lf 100617059377319) (lf 94563234840604) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 1117002666804314176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 8707836057283482812428) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 117658683621404) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 92364211748904) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 1130533258238197772) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 113039213253971786519593046) (lf 882795691481890852) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 112711552835723) (lf 95663954444323) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091751) (lf 94564443078700) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 140754334040102) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 140750642249776) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 109964249645128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564847) (lf 1116991671687970868) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 26940786663433) (lf 98960341893148) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286981) (lf 1144050653250650176) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 828753600431046670) (lf 15906480301) (lf 15906480301)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 900812289282998307) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1116985074618318888) (lf 3691421747) (lf 3691421747)) (node (lf 16443482329) (lf 1130537656418992142) (lf 16443482329) (lf 16443482329)) (node (lf 140204310192311) (lf 7305793448880598712356) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222791) (lf 98966985883700) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297257) (lf 9150395804158429397038) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056413) (lf 138004548485228) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 972885284000301124) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 963869282746941492) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 101166412513416) (lf 5235015708) (lf 101166412513416) (lf 101166412513416)) (node (lf 118760746287240) (lf 1117004865827618892) (lf 118760746287240) (lf 118760746287240)) (node (lf 17114718383) (lf 9076861011850404134926) (lf 17114718383) (lf 17114718383)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1144021519011135528) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764785684) (lf 6715425585324827770924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254295) (lf 137998776008726) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956299993) (lf 1107975676206120996) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14161207443) (lf 100062001127478) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 7527172397661583638574) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 1130534361642156102) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 891820483728162884) (lf 3440925) (lf 3440925))) (node (node (lf 6641602578041397330052) (lf 136347495694403) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 918834384776822838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 8781388846397831544844) (lf 16040911047) (lf 16040911047)) (lf 3211601)) (node (node (lf 26941055082509) (lf 6443089948) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 9372062999808240975958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880243) (lf 882786896194338836) (lf 16577880243) (lf 16577880243)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p34401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8285fc4ef08e142f61d2839e9f8713dc7e14e799cf235ea85dc5550c1542e63f486ea8f931f7c3e450b7840615441fc85b49fdf3fbc12c50b584460962859c4651bde42c60948e0ea15f011c04c47438ffa1d0c17c50ad874a0262855c2a705cd42a619382a2a0eb05440df9074a14f17ec33050a5884e427c85150798ed61fac3af908d20f1428e2ba8427071d42260958e0e89b705647bd44778c86422438d447388e6136c23b4e79840639e2850c38f213f0354377876ca13b0c24122509b81d636c27f7cfef0e2542461ad8051212142362328467211a398284cc2c505cd425e1468285061d16d62cd85b4a12b11e4299509386aa0abc822907b20c7418c3b8509188160dfa204c409080613b2847c7eb0ebe0daa846c5551cf9191632285428597018c83742c985920b2c187508b811a04b4097802f1caa383c6f78295205542263a687e28f5f1fac3d785248ecb05640da46cd8d9a1d923eec7e90fb9421e3b885d50f3e1f32842c2c30369420e23c82a7024d420624c8fa4a0ff0d4c01b836aa0fb00dc828507b82a215ec0cd44ab895639ea83cc46506d6398283bc4651cc141d61148198a0e703c40935071825a383a837c3550af211ec1c8504ba0961c6a836c66d0932133a835c12f1bdd41a608b8390a0cf0dac832cf7d0ed5418e3cf8718a0c31a2c74050578ee2415c2c7505f89c6103282ec57d0cd6416e29c85e28923124c24884eca0b341542ca50578f3e1efa82acfdd0f6d414e1158198a0a30d4c2aa836a89571abc74044a9895213842554f9381063e4a827c449094d4136157903aa0971d343e08590a0930e941e685950a963982823c035006235ea822c579090a0e42821c04d0046028c802830ea0831e7c370503f80e6026216bc58300ee0e8216ac2d506060b5a81ec065013a003a81dc151206940e60a882290332034481bc7170ddf1f7c37750358ae201ac0cd50338bf619f4333439b86ba0e6a379c7cb0de540c603e839e854b05c408682a1854a0bf41504f7b81063dea817c31906462a02320c56d0a9217cc2c787b70fd21f74320502d82ae013c0bf502b81f2043a814c7f50e471f4439150278ade1652812c1e50475408e2b28186a0430b3416281d888b7116c276501f8bf640762b0861aa037178c2f4501986760cfc0db501786720b3a7a3cf47047519a63a687c082cb053c01d820502c9199634b86bc8a6719942998668a02b0564809c585036d1d2e17c875b0e95404615a900f90021cfe3f3873ea01b15f43578662a017198c33082cd094940262258600a00f1ee43eac7eb0fa94016142810ea007056c0f6802c9fd7018c7f55001803e150a77dc57b071f0d541c74ef59df619d477a4fff86aa01bc1c8470d8e1a1f663e587d89ffb05642c085429ff71d6436e4ff983a6160403a81b29fef1eec395c7df0e553fd62c98ff383323fc63ac87b69fdf1fa43944fed9fba1df27f5c355071e3fa604687690fd21b72764c3c9075e306a763cec70cde3b222fec5430d3217f42764fe786aa05443898769033618bc1c84fe585f21d3c3fe87428fdf0cbc1a346d38fde1b4c3d1850a9fc70cbc1a44fe1862e0d223f2c7f30cee1b5636a87e486d30d4c1b44fdf86aa0e2a7eec7e90ed13f6e0a781649fb30d4c2a583bb06d13f5e373870a9fab152c1df85949fa70f8c1fe46b78a060d0c35b4fc99f92142a7e8c4ef06de103a7d5c32f1f553f3e31386a49f9b0c8c2d9869e9f9714347e4c34b016f1e9c3d487568017002c00283f5016d3f1e0ab80490ac60a4c0ea81848d8b003c36286c29f8b168c1f54fbd81023ef27e1c50d1f831aac7dfc7fb0f411bde3f386f69f7b0d74250858307453eee1a086b89f7315ac2cb4fb78a9a05927dac33d0d653e6e00480011f353ece137830e9f6313bc2094faf8c2e1a4a7d6c26705a13eae18c834a9f53125c1d14fa78fd21eda7d2c0f9024d1ae634b86b89f470d6c0ab805700591f6e22484ec8f8f1fa43e346cd8d9a1f6a7d0cc5d09d93e7e2b2805706fd3e763cf87648e131fac384471184ea0b92368c6d10e213e6e2a585951ee20daa3c8c7cb0f213e661ae839c9f2f0d741cf4f9386ba3e4a7cac697036e16042c286b89f27161c1cf4f918b0a06d27c7c159036d3e360f5824a9f1713bc2374f8986ba0e8a7c3c35d1f0b161c1d14f8382b2161c0db4f81889211d27bfc7610dcf1f7c37347798ffa1de23e1c7df0f853df63f5875e9ef7161c0da47898ffa1e223bdc6fd0f451b5e36b877a8e431fc43904f799e821e8a7bbc6d50f191e3e3c787a90e813dd63b2879f0e1d3dce39c87e70dfd1ace34b86b29ee31d7c3f587b89edf182418f869c9edb1ce43f387f29ed707ac1234f69869e1fda7b3c0ab0b523d827b2c57d0cc53d7e18e8f5e9ec7056c0ae830e9ec307ac10e4f5f8c121a727aec32d0f593d6e7a483489eb31d4437ec7f10df93d5e7a483469eab05ac7a9c327042d1cde3f887369ea30d7c1b084ec9e9f040c30184709e9b099c7a5c1eb064e0c3a0a0c13902813d267a087508f5b097c15a47598fd21c4a36dc6db0eb11b0636087ad0a493d1e35588030e4f1f4439347258ffa1c927a2c0f900593d0e22484709e831fc43f747fb8ffa1fea79fc0ab04393cf619382189e770d2c36cc7fb0ffa1d3a1a7c6d90e050d361a782eb06993ce609c83170281) (ReplayFast.packedGroup 6 0x15242a58e7d08d639823cbc7971c8542362ae90908f2f051c7348797038215bc07680eb1af636c404e9038a0d300e481e476982a215bc1aa90270f6e1fa4389876920d2066a7a6c3391e991e5e73481471c6201d43cb83a507563984025809903a63952381c70305f242263d487488f2f38c48448def1caa06d43b8879f0f7e42340a3807503a642bc1ea8e690ade1e5c2c7508d836a1dc43cf87bf1cd215bc846858e8ba7074c03a81591ff2160411e82410ba5422e07c90e2a113051c7188e690ade39540e981b50ee21e7c3df908b1cee422474082e70d0e39f42a4858ea11743ac2c741b5828e43a473f81d300ea05647348355208a383c16081b5035e16048458e7aa1d715242a58e7d08c6398286dd03b054e436a874c07503a61242872c56f21c9439e3a6871aa1cb07042c95081828e01cc2338e7d0cde39fc1629080a10705441aa87130ed2066c8418390a1c70b3409350e18382390a86ec3e70825174e0da82bd061d0e8e8068e7b1c8605442b78355038208ac7fa81990a261c6c3a687730f9e0e441d185d29fe707040a88fb904563fca1d1c4790745436e0a88199044608ac73d857d0d5e416c80650cd81d6051a375c57d0dd542ce2b787c10b253fd60a8822b1fe942c67f88592a157012c1e9903ea1130b04844508b844603846d890a3084e1db437780d69f7713fc7dd50859fe216527c8c159059a3e42838d0550b2541ae34582e6a0a7190c28a858ea093088c06b504785861a0c173449182b21242821c68b099d0dae1a9854b06d5404e7ac834488d30d54829445b88d2116a0a3c1471c853e161a9836a9a7b05440cd46eb8d5e19821d1c6a30a6506de03f8159059a404a0a3cd3d039606dc1e583a308f23e147348e55028e41243758e310ae204b470784a11cfe19cc82181451b6240e4001808ca08715c40e586e30e9a1f042cb46eb8dc241c20a3ce551a7a06dc1d184791f0a39a41ae83cb039632740ed8159010604b470784a1058239fc7c1856d0ce6088c0978def01f2051c0a28db100ba1bac046802f208e00b4821828d20551bae37186dd0e9a1fa43e086eb1faa0344730809b00aa00b2830c66d0cea39f474085fb201a198c73d86a30ad6174c28985929f0b0f2c0e583550ade018c1c887710ed21e7c3f487bf0dba3dec8458e7c9ef7152433a9026874734f40db83cb0396418472a8f85209204b470780810dc238c42b883a30e361d343e0812f1bde3e941628e7f0ce63f542ca8e610f2f15242358e7c8dc305647bd43a38ae20d740e586e10f2e0e8a7c2d06106ba076c0418f84a0c334f40db84af07ba395483081db03960f2c52584b514994186835812d1c1e01fc1608fa4a0a711f41c841b79cee06dc8308e548f2f161c2bf8e311cf6124e0a89052836f06dc73b8d3d09260f0c7308797092e42ca3cbce7709260e9426746e1810601f471890751b61124e0db8e771a7a1b846f78493092e42c2249cd3d1cee124c0db86e11bde39548248033039604a470784cf213239fc3cb808ca093018486681591c611e5e371874d0f8242aa3c6c4d70f1a1f9c3cb46e1836e39dc2498d3d039639543708495092e39fc707856d00be434c52790852091434e3378e7d219f0a5417446e19cee39540db84931a7a072c3708e0f010203e409382a705820b147188e7f02a215c4030819b0e361d343e090ab149e119c864c66f1cf942ae0e590c88dc3072c02f90d51c621b842c1857f08ce39fc73d8e7d0cde41347f88fb88dc3072c86786e10119421686e83cd1cc11b862b886e10f3e1c648559084a1a30f347cb50cd80c2017c7188e0f1ef70b047bd50758ae241d2855c07d1f1141e62a58fa98ad6164a0dbce771a7a072c73483b7036e395434186891cfe39f486687bf0f3e1b847d4866d20f1421683a8db0a0f3018c1db81cb08ca423473090dd204d06de69e8e6900c60edc2b783550926072c0db8e311caa41e423c83910ee21e7c38c90ab20f541e672a8e691a7a0edc24981cb21a2383c83c8def0066133c1ec90991cfe421486684631cf943362a4866f204d421603183b721b506de2498e55036e383c16082e6836f39a469e8063036e04a46f784c7219912462c29084836f39547348d3d21a2383c24881b707b1434669e81291bde41e686884ce8927078483084929f5343846f7449383b6434c707807f09260d742c38fa8892707848698e0f03b634f4734849107b2131c0dbc49100c60edc160807f02b232740938023002a03e407e8def21c21b8c36e8147028a1d343f48db10ee61bac8518e7b0b0206dc11180d1013a35ec1728f4b06de0322248c063076e15bc1aa807f02b2133c23c83910ed21fa436e90e11bde03e42498063193a11842488f5120f200bc82380a50059438603183b70396437e019808ca0db41b473f50d383b634f40e5805f21a6020c2c38f97074a0f34730854b21aa125473f856d0b26437601b90db839643663df90d78f3e1b8404650d581063e1a869cd3d025237bc02f90cd21a311941ec50cd899e4334867c03720ed4336734856f06aa0edc23c83910ed21fa436e90cb8396023283cc56f06aa0edc267847920f20e42864c3cd1cc2152c863c3a50ada164a334c6e30cd2164a862c6690dc51cb637082590f3e1cb2861c71b0a4a1d343da445988b213b285ec35d217943061ae80810942)) (q (ReplayFast.packedGroup 6 0xfd41fb8e5f1cda3e7e2ae837e9f2b39046d78e2f1bda35e40a8822900ce00e404e80d50dda1bbc38b819503320a9c28e812701e21b127c8d0070c1539f673e8e449f071c6c6f38da31bca3dee73d857b04521ff277dc2a70cd536de20f841d1b6d3a0606a9037033139fe1e283af1cd539f623d8e4c8ffb1dcc87381988fe316040d947e9875e37b23f3c58707411f862c2900a873b01fc1ce47df80ce40e23cbc5710f2d1f462b88ff28c8319bc32047cb82b23e523dac07f21151ece1d98f7a8f63017483a47a980de424a3d3c35520891e7e07d90048f3b053c7db479989f63f3a3cac4331fa5058e0a7816282d3053c0b44167829e059a0a1c139028504f609c813c827f04e409f436586a60d921b3c35306cd0db61a9836c833b05440ce419582a206521c8c355072106660a88198832f05440cb438d86aa0e321c9c35507251d6e1df8e808e0b1d6c382474d8f521e9a37cc7a90df11c7e3a6871e8d9f1d3436746e38e9a1b8a3a2c79f0e891b2e3cf86ca8ee31e7c3b846e98f3e1ba23bbc7d10eed1c763e8871c8e731f9c39c47478fe21d1a398c7f10e611dd63f887748e931ff43a4473b8ffa1cea39ac7cb0e691b263e586c88f271f2c3f047818fbe1e02223c7e9088d1cbe3f4872e8d7f1fa435f45258f6a14923c3c7b30a491e163d8852489af1e7426b47838f32135a3a4c79309ad1d1e3ca84d6888f1e0c22347458f0e111a39ac785088d0be63a482f88e671d1c17c47318e8a0be2132c73304c91cbe39782648e3f1cd413246c98e6209920f4c71f03d1003e364800e8d8f1b1c00746bf8d7e003a365c6cb001d1b3e367800e9cf715ec037841f071d39e62bf839a9cef01a48514e6980de41ea16bc35d05ad0b2e1da82ca9cc30d748184e5582b24062721c157204538c60ac8ff89c1f1a6480441658aa605926d8c06f1df535ee1af8fc48c031a6430041f782b607da35ac6970d6906ce0ac81b2836305640d843eb86be0faa0c3c157030d06160ab81848303055c0c0418382ae060a0d7c159035d169e34d85a687430d741d0427382ba09ca0bfc15702fd3276192869c86ff0d6c1bf47eb80fe3e423f1c58321811ade34b86b68f83020c7c1475f86b63e7a38dc06900de369a0dac309060a0b420a3c1471cd206d40348e0e8e2700b429a81b2873b056407081ae871715bc1aa90590715088622484a2828f051c110839d0cda1f8c73b83d119390e760a38221073a37bc72a439f8b0e1f021cece3121c2051c1ce83cf1cc20f4473b83a51c6215c40a88fd50f721edc3f587e90ebe1c4c1b58001007a06646bd8e430452039c6d8439d9c620d740a3822100e60e741cf84970936127c293857f1cee39ec870871b1c1f43346d84c9d892e133a3e0c0731f2d1c6e0a3857102a20d7464e8067046a066438d87130e9a1fa43e087291faa3984025837f09de13b47218403080239e412c4def83a61b823f1c2210ce619d472a8e7f1cfa1b0e2508583058a40ca0cdc57102a242140cd42218d86395210dc21b05fe0882361c1470d8601d43f18e771c1e37bc0da4e0f828e1f8c73b86c300ea383c0368e691bdf161c1e88f968fc7051c70787e300ca426a3f1c1470d86074c03a8e0f036a04ac6f790af074a0f3c83347cf879e3e5a361ce0f028e38c40a8857100d606d403b86c31cee390c0e087cf206a1c6c3a687c10fc641b481e9068a0db07040da8571028e0e941e78e6120c3152c2c947cf828e01ac0da80771c8607043618e770ae2054415382af1cfe160c8668db10452066438d874d0f821f3c7cb8583028e0e941e790611faa39823cdc4d705f242243cd50699f2e160c73f86730c8614542c846c3828e426c0a3806b036a0e8c73f8571055e390c0e0903b0e361d343e087e320da42043378e7d20ee1c543f586c320d2119c6f75081a1d61642834c14702a203cc07690691af541de1a985231cc2190c23190c8a0db051c1e8807706ba11e41ce503d86ba40f40a350679cc2051c0da80771caa074c0768d7b01d636c404e803d0a960d4c0ac85870366088c068908f0dd940f623c847f05ae39fa7fac0771f2d3f9e04e80d49d0301041b5479783823fd2290c077095715fc7cb43a387a20d7424a82d6836b39a43cb8521036a0e941d983ab1cee39842318e7d0cde41b20dac5210f2e19b473481471caa06d473b86730cea39fc73e8e8121d20b142fd83a31c6106d6721879721d639a42b784ab1cfe06d471881c11fce1fa43db8592836b14843cb8e55210237bc3378e7d08c6398402090eb1cd20d5483381b4895743ac72a85210f2e19b4734856f028e43a424c82c51c6214cc0e08ff5095514863cb866d1cd215bc1aa81471c1e41dc6f780f30256395473b85210756163473084631cfa19bc73f8e8121d238c40a880eb01da36c46bd8039207a1b2c721879f0e32436a290c5211c851f36832838e8a43383c83b8def025639dc8758e5501e61e5c3368e690ade0d540a38c9d216638c40da90e903a61dac3b88e7f0fd61e7c33786c30f9a39f423182e91cc20a3c02085d31cf603ac0768db11af640f4213822d0a42175283bce431cd2420c1d983ab20ee39da841ce0f210638c484890b39cd207042b7835521661d3438d907b022e0e443b8879f0f7e4392841c7971caa19b40a381d321d2434c73f4fa78ade420c7d39026a123) (ReplayFast.packedGroup 6 0x3df403483551bd635dc079809d1fa61b127bdce6b00ee3dea7f8c0771fe1398e1f98fd89c13398c1e88e089cc739ac1e78e629fe3108c7c486730b0615fc7454fd39cfe00e46f54fcf8a8e415a7e2c5470b1d3ede2bf8f889ef7108c7c4857f1d09397e3a486fa9ca3025c0054e0987a6397a6dac0671ce63dec72647179fe240da21fd0370eb241b21b5c309202d04666dc8e091b7903462118f890afe38da005c1470016046421f80750fce03446d28daf06d6026402580451b5a35b40369065090a36ec2488daa86d7074c6d540d1887e01d43f381190016051c38b80651b6a0264017804b008a011c068841f1ca20dac2b7838f1fba1edc267866d0d12163c2a4854b1ccd0dae7db856f071e1dac7be836a9f6f37ac0958e629ca335d43e68e5090bf38fc3e68d7281a3019472f8d791bda0d4c73f83f5013a03cc3ae876121721afc373885f017203441288e409b6b051c0058119087e1c5c03280750fce06e40e98e53083e024c0768fb7216636d27dbce570ade0e3c6da876d098240d27c1c10b020139fe01e8fd29c1317ec375471780ea1f9c38b8099009601146b7471783a63822367c0d521721df421d443f8232002c21f8da51b4e01ac2b88da9038235ec6d786cf1496045c23e8d3d1b66133c3ac866d20d91b3e21f8da703b2002c6d281191b5207040a38d7b1b5e15c403580ed1ada3e0c23e812b072241946d18fdd1b5a11ac3db87b31b711b1e08b8390887f046400581471af610fc07686c7083e38bc7208d7920e61dca363c39300ca29248398e7b1ae215bc04e838f0eda1bbc069443f9af60464005814703721b1c20f8e2f200e39046bc8571206e1c5c3ac87810f6e41842c985971cbe15240258e711f6e118c21f84c11cd51b1e1c9806503b206e404980ed0d8e1b3c1c6876d1fba1e043db8e7b1ae215bc8328e2d0fd310ec2c983ed211d1b3e242847d1f9e39ec71c8683099d1b1e7178e411af215c404e90908727383420f8fc485af08a40cc4119828e046416b8da700ea1f9c81842d7801604646d28e7f028e40c4805807705ae15c402584631b7602646dc82af0cde06e42a4904b2075046608c80750fce051c3ef804b0132074c8198146832b0bec16c40d7832a035a08ccd7b1cfe002c0a387df0d9e019485181510ae2426c0769093203241cc04e822906aa107c06a86ef0eda1c5c1c9819d02321b1c01c84650fd1426e2b881471cfe1f7c231909b00161b3c0329019045206643ac87b70a921644859c66d099d428e1d78e2ea1370ebc7385093875e35e2848c2291d0139fe0a38d7b1cfd423e2a2837ea11741542cc4fc59f8a3812803d073200d3f160338e0d1c0e07047e2508984da0402842ce2b038238f2832c03d0ade3f4c8328390a10711bc840c4e7081d1f3601e8fd30ade1f326b7cd6f1c1a382c2b7841f00d200f43e68fd2a0f7107c23e8bcaa0ef11f423f8e72a0eb1e043b0506d8f6e16662cc85110b2d419e6b7847d1af937a63db858e9bcb108c20f8e6e9af701dc7cc4c998a06052a49dc3e701511e6e64d84ec8d9f0ebc706442186120b6220dc6cb0e3108be49e876c82770da4288838e80171b3c00a8073028e419c09382a71276002c1608dab083e394a005c047008a012c0178147001636bc6b68dad1b4e3f4c3ae87591cd207046d4400b883e106c2108c991af2397c6f68e2f013a0d4c7e9815100ce1d743b086bf21721b9c07b80f50016034409d822f04661e6a49dc1470d9e012c0228d7b005e24ec6b68dad07ea3f4c3b0893d8f0210ea49dd06d00e61b3c00a812720ce051c02580451af6011c017893b127a29244f58de50582394c6ba8e511bd201a483a4de5a0e601a473d8d711c5a379483ac09d1fa6041435f875c9cf701a473d876d0dde034c06b809d045235ca839ce2f038239026bdc0731af541b604986cea0d335c41fa8e2ca0cf01cc7cc50219ee241827f8cff120c13e5672883f51ae935ee7cc87df875e0eec72f46cf80e602640398f99028e06e47ca80ed0d9e074c6d58e53083e36d45e5866d0976133c72b46cf8372076436787df083e35ec7c1cdb3099e1a2c6de4d7b8e3606e46bd81d903722f3c23d84bb1b762f5481082e11f4a2d1c7c1810913d935ee2b784c10b2e1edc7ee84b507211f7e6d78e2f0fbe3902052c0a5080635ea831d0610a96010482cc7b9207b3df47c250079b5e38bc7208571206e1d643db859320c2151c72f908d1cd93e560dc80731f32051c81890332032074c076903d083e38bc3efcd790ee715c404e87de8d9f06e47ca86cf1b6a1dcc33684cf1f9d1b3e71486cf200a3e0c1538fa48ee7401c2608db48d9f1c6c1aa8da91c5235cc0a88db1200a027401c8773054e41cc367504587da10ea81ec3af1f29401e81e8daf1b4e401c6d8503d887a1df43ac8fdd206e38bc38d90398ade0e3a81bc067045215c40cc50358f0210f21d0c57f074140ce1d78e52a0630ebc6d750238cde164280cc3af1c81402e1dd8daca01315bc1c790079fda10f2802cdb11ff3418c7344ff3883e08a404e857b1d01065681b81949f2b36bc6bc809d1c5e390411480671f2a035407c86ef024e1c5c15381949fa70fd47ec4fcf8e3636cc7228e331f8b15ec11487fd8ffa36c26dac56f0b2e1edc3dd8fdd0f020e3c21d806907da35b41fa83f71b5a3e7c6da4fb787da))) (q (q (ReplayFast.packedGroup 6 0x3c9221ecf2f1da60f14804843d1e4a1df43ac90371d5637bc77c447d81da11f250cc3a5079e3c9442fc41f201111f66ef8d7f02be3cbc7698da1043607fc50c885f1e5a11f403b804b1e5e3b4c77c846b1e6e02640e98eab078a19d421f447d82223cbc79284a908fa0eb45554a199da636840ff815f043604446bf8f2f079e025c79284a908fa071c50c4d7f9e32010c2ac8f2f1da603ac0768ddf1e5a36841dc81ff07ea02746da4d7980de15ec2494211842205fa379c3a51da60f3c78c8f2d03821bca6bbc47d075a0e426b8c85f1c4935be3b281b3030a3d340c14d6d8aca061242fc12b1c051ff62b281828fd301240bf47c989563cd238bc4651e311bce2b880e702363682377cf190b2e377c3778ed28de3010c7c246ef8ae21c5a2cbc1c11da5105e2b881c30331104620884dd082d14662bd806f045610743fe45158b7e17a2234c56f075e0e3c3b68fdd0f021edc3f44461848611662c08f8e8727090c3f8411ba04239fa078c33b05a5035633584530bfe0402068c46108b1002e03684688007000c068800b074a051c6b88daf01aa36940368097072636cc23e851521d236ec2bc87a70eda1dbc7ee87810de61edc0788db7087a13046de851917e103c662580750b02174c3b282a70256368c023828d021e03c408d4515800636aa1c9c147001603440018d711b5e03546d2806d074a0f4c6d68dab21d236ec24290650725035600180d11ca21fac6dd8d711b5e051c00580d51b6611ec2bc8075074a19cc28a8db71fbe2fc47ee85ed0f6e36ac28cc58f0d0e15246dc40d580ea0e941e98dad01aa36dc28ac5810eca0b046d540d581da35b41fa8fd28007051c378841f00d2002c1d2856f071e1db4377876b1efa35e4068807503a603b41c08e050a2a0f4c6b7885f0a32165c71882231c1603540018f848b2f107c034856f071e1dac7be85971aee35fc7c280031bc9165e20f80690ade0e3c3b58f7d013a39fc6f28e648a3303b428c85490a96399c2338dea8a2b051c20f8069074a15bc1c7876d0dde074c07690e90b2e14546c0809d1bca03543e482231c6136066be86731b011f2674586731d091456034856f071e3f743db876f0f261db43e486ef21d2074c03a858f0a2614542ea8ded0b0238c43b28223054e035404e8d8120ce190a6f6c069071e1db43778d7f013a034a2cbc0690ade0e3c7ee87b70ede1e4c3b686ef00ea39142cb8e7d1c9a35cc2c7809d0a2a03543218223054e06ba6bcc14700160e943788d7907a637b2704c50b0e8e1e8a09dc43b0efe1df47be8fdd027537b6034841f0ade0e3c3b68781087603b47ca4de580d239dc116909e9af31bc40058069028e107c0688075074a15bc1c7876d0dde395c6bc8581012e03b40d9822301aa02746ba4d79828e107c034800b074a15bc1c7876d0f0210f426080690ade0e3c7ee87b70eda1f242c785131c7a175472d475b8b0a06ca378c0d100ea002c1d281470de212bc1e88e0901da35e473f83f50ec21e047208f7b087639b46f285e51ce91bc6068807500160e940a38e3703a643a46b88e6b07aa39cc2b686730de237942c08765054e0b047069077025637b42358e710a9217cc2c786430f261ef2378c0d103a603b46bc809d21d239cc339856d1c82051c00583a50de239bc116875b087610f41f683f71cda157473d8f8705c60b9c13a86171ce215242f98f910b1d3e1e15f824b03e607ac2e04e7b896a2c4a378d0e91ce619cc2b681d300ea1604718876504460a9c1608e0d00ca41dc06a86f121721e4c3db90529c7309bc7074e379ae2394a705ce0b1aee01947f34e3583e6150a719c5e50acd38be7b885989bcb3e1c6f24e2d8f72163a702c2c1209206ba6d3d057071d175611685d49ae3034403a8f868eb715ac3be87810f8e1eec2ea85130b1d1c6e14782e88147169405181f68b2f19cc71e90e91c9904663ad8f710b1d03460688da7028e002c7028daf0af636a41d281191b660f4c6b88dac823303446d38147001639447028daf0e3636a41d281c11c5a36dc08c81c10af6165c3db8dbd0af61d647ee8d3d033241bc15382231b761abc82e4e2d9b6240147ee82a70f6e16646d5866d05cd046633686730cea04646dd4e059b520e941e78dad0ae235c60e090610f723df473f839381da35b2068c00b074a051c068841f00d20e4c6b88e3307a615bc1c7876d0f0203b4834843a9ae3002c1d280d1028e107c03483931ca238a47178e0508fa0e343b68781087a13047148e2d013a03b46b84e2f874a03b46b8809d1c5a19b47158673213238e2716c069083e15bc1c7876d1fba1bbc3db80d51f8a08b471a8e370bca38ea1c9c00b074a03440a3841f01da39ea068c00b074a051c1c98e2f00ee0f3c06880ed1c5a41a46b88fd3887641d473f4f7f9efa0d927bdc551013a00f41018db581723dfc1b44393828e002c7288f7b07251b3e11480670d9d0e4e72083a520e615c47e990370cda1d643db859320c215247048e711ca619cc17482e71b6a0a541628ded02560e4a7bdc067074a0f441e780ed1fe235f47228f7b013a15c40e090909fe3019c8058571087e07047f8903721221d6404e87b720c235da367c09d07ea1b3a805ce3f1ae615c473f83f50ec21e048038ff10875401e73f8f7d0f72152c2c74fd3a0e63f4a21fc1c1087d3f4e21f8e409bd7) (ReplayFast.packedGroup 6 0x36cc04686dd0eb2105c0a88571095e34f411980cd1e4a119c2bf8e250102125c7c440cd8066017404686dd1fba1b7c1aa8feb0722109406686c501e603dc07a82b50f1e1222690c5590de11b8e02780ee8a3f01fc160876484e7014c14b902a8423014c2b18299030900be09d8d691bbe017401781b904e63c9471b821084e709cc2338581010636ec13984670b02020c85e81b9027635a428f90410f7e166433a8f3708d636da28fc1b9027635a4046803504210afe2a687cc84e706e409d8d691e320f0c01b854b0dc5090681e86de84233814744402f9bbe3b4c09d8d690396119c2c0805d1a423be401781b109b61d94120823d1e4a00740088e371d123944187828304e614ac0c2402f9df204ec6b481cb08ce160402e8d2105820afc15e8e251bd6088c11e81a9061e08440178e5b1d12013c02b80531b423c64701809d06a60f0c2a580f3011a1b7c82086c50f7e147c2c94e5b805e04ec6b481cb0a9a38dc7928f97074a396a108cef9027635a40e5805d1ca23c947cb83a504223a2401a854d1cb7023436f90410e121efc0b3859904ea383633682e88e5b1d441a44211827635a4108828b1b4205fc70681f90e59395e39582589ca304ec6b4805d1c6e3a241088e511b4138de2b783b71c6d37ae15e82bf08ce160409d8d6900ba06cc00d801101063c941db856f1bd63a2471bc0350a9a19a26f5cd211c6e39446d082111bd539462b7813b1ad20edc0188feb083e3cb271bc17f03060a2c29481f7061d1bbe2d281f688cf3cd436784671b4236cc3778e891da638c62a6856b087a1f32706c03100ba0232377c6ef0dba1d6479a86cf027635a47068eab00c2124c7694e0d8dde41043df8db31e6a15ac36790610b263c642a2854900ae3cdc77c8293039e0612705c1cf0dc11bbe3778e25027635a4705805d028a377a705cdb3027635a42338da100621b3c04646ef9b6604ec6b484671b4200c4367805f011a04ec6b4851320821efc6d98f350ad61b3c2c990610ddd19a6334808c9b6704ec6d98d6888cf04ec6b484671b670f2479645d58d9e04ec0468d688a2704b4797446788ce1b3c09d8d6901d2377c02e808d01d2377c79a856b0d9e1b7482087c70f7e3b4c2c985131b6617526d2c13b1ad204a46d24e05839e3be26f6c235082d37ae106830e9b77434479744679e6a3cb4233842301d2377a233c02f027635a401a8e89006e3c640198e0308d63cdc2a484671e4a3cd42b586cf0b261eec3c0843b07da1d7c1e68f2f025a389477c871781f20a4408744679e6a15ac367813b1ad20e0403187171fd600bc01b80331e32380c7968a1908d215241ee84671e6d36e62358f2f0f663cda6dbc12f1c0528662b5841d14311c5e20e8f2c877b04ec6b483c7077a1c5c79744938aee124a6dac2d905c936ce2118f2c9b5f04ec6b483bd1e59360614881848aeb15d40188d809b5b0f942d346e39f0a1d9c371808c9b4b05147124da39ff606626c0c41d1fd535fe0978f2e9ae304a47124aab827635a40948ef90522380a3b6c58703651b961d88f2c8d9f04ec6b481cb1da508461458210827703b409d8097027606e477c81d31d563b4c5558e2500d615c40ea8e891b4200ec0ff879d0e0e1d6416b8ddf00e206641158f350e121ee43b684ab1e4a3cb41cfc3af0b2504ee7968da1073e04ec36786e501320e941e883d31e4a3c642b7811a8dcb04ec6d08ed30096012478c8e89043607fc6b846cf9da6016c03b807500e23c947558ff31bbd04ee769839f0276012c1e9809900ea0704755413b9da636845558e251e320d4c01e83f5027603ac6ef809d00ca1b9403b80751e4a3aac1d3841f0d9d1b965558e251b423b4c85780991c0601240798e89029e07fc35f86e5017104ee1cf8ed3074a0f44792806d038204ec755841d083e01d479a83931bbd2aae6d08ef9073e3b4c0398aab21563c646bf83a507a23c94796856f07ea39fc3b0811b0f02070421d8eab083a107c1608f3508c2377a6bfcda1073e2aac8558f191da640fc0248e890436071c0ff8f2d1ae30fd42088a1495573be41cf8ed3037207540e98e891d5615340ff85710f9a1c2c384872b0f723cb42c98259074a0ebc1158f251e6a125c73c4a19a0e20e3a3e6c03b03fe3f6a3b6c39f0a961bbe2a48f1908c63cda2e9c563030910fe133833905a50e7e77c843f1e5e0e7c74485d30dde3aac1488def1ae11bce12c8ff70b31174e3778eab0ba63be2377c43f0f9a0f3c3b686f30ddd174e21f8077073e3a242e98049030a149c7c487cd079e158c6f7844908da136425347cf8a4e3e5a3e6c43f00ee174c1cf8e890f93012404c477d864e3d823b6c43f00ee174c1cf8e89009242b22e9c39f1d12075477c447d80ea026221fc43f1e4a0e7c7448f2f01d603b46ef8f2d1b4201a41d6841f0ade0e3c3e6876d1e321e04822875e887f3c941ea8097074a0e7c74480491da634842b2818503063cb4193856f01d6377c034841f071e1dc43df80ed087e36840e0809d1df23aac6f285d31e6910fe1cf8e891e5e1ecc79b8fc71df110f638487b90b250e7e0758f2d1da611f471281c71bbe35fc797843d073e3c941d6841f1da6071c25a84c10a9a0e2a1cfcf2f1da612fc260839f087e3aaa1cfc3cf073d10f6039843d00ce01a47558f250b0e1f3a21ec073143210f420f84230f92)) (q (ReplayFast.packedGroup 6 0x1a24267476d81061db242fc3af10bd43861148a108aeb0ec42ba4fef84563fbc2494f758c9a128a233c0430ab23dd423350db894e35ea7bacf7506d1395e72b82be823715bc1d7811aa1af3f1c23a4fd79fae02e2818c05320613fa60318fe9059514e629c85c0a0ef00dc83b4e3780c638da869c06f0f2d379604e84271bc9428603490a0857f071c15f50d180aa40aa866c063072143262ce8ffca18315b43398594a17b0eec08d50b38a621702856c6d10a49428e2b18474a13f027405c509b80c6151c0e583b70ade19a27bdc3f91ef5424e04380ee8f8b1f147ce8368a12303ac1254e579cae1c2a847c22d04b141de04690c520c13e861158fa0a0eb025c1ec50738992128a838c09703b510f60e3843d0f3941b6155823883030a4c0c050698342068c7c45067816a050a82ec5b70b76150a3e6c36106ba12921ffc433016a050c3e683fea0af15742ad846ca0a73d6c34f504b8a02195409284a6a0930cb41588349208b1cfc3a9503d821a185c2395035823e048c016503389ee04e43a3503185323fc2810c1f1049540661ad835f0819402e27b8d6920133efc285500589e613dc5dc4d69866a35a27fdc19f04913fde0d282d49fe7149c29885c10bd13f9e18a82531fcd3fc62b18186849b193427f86b48493093418282489c07380c7e64fe783ca08227e9c6db09ad3e5636c86a89d6b3ad43c78e3c9f0f1c9411b41b18b0a06c27b6c45102013d5e03d81ae85030c6c0b082809e8b157c0c14e258206389279bc7e519393cd617682b09e5f01fc0d74f2d8abe0602792c64f0d6909f612f827c9ad313dc6b443ff87c60ffa78cc1a9202d3be636587869da716f42dc85429ccf13ec7334eab86621aa2745c5c30bcd3a261c084a29d0b030405d802c9cfb099c14f4e7b89c6104a73acf570d3939ce0d282ce9ce30d1c7a4869e9cdf11c427384129cdb0ad4735d00f0d5136e618f8db90d39399e31386a89ccb0c942d4869e9cb705ac14e4e5188921292712c603053d38360c582b29c0b0f8c2164e038fee1d342834deb8b7e031410e4ddf8b9e1aaa6ddc109028136e67b6827e9b6f0a8c6d9c309043136be27e8d7088af115c2764da5870612326d0c63b0d5135fe08b82b49ae30cd46b4c6290d512aae070824a8dcb1b9409847cd8eee1c023d8c5831fe91e3e2b181808dcb1bf437a46cf80a605fa2eac19f0489165e0c0817f0a4e00440d9451381023e62233c5590f991096024818284e701e47a2423381f23e8a09dc57b033100be09d8d690dca3a24017805f00c2018c7128eab1e4a382c77c402f884a3c941398e0308ce15fc017807d027635a47c4859704e608cc7014273827635a42128f2504e6144c6d0803108ce15fc017807d217a1b3c04690410f7e1662289c6e51d12014c233802f00fa0ef41ae8157027635a4050802d01f238942ea8f19079a144a2eac6e51d12014c0ab835d005e01f4050802d01f23894233857f217a04ec6b480370a961e3c82087bf0ba909ce3368ef90dca3a2413986cf039e0a4475585710f621edc3ac8d3d054e0b923d8c2730dca3a240e78eab0ae2109479284670afe00bc03e90bd0d9e41842c98f190a9211ac79b45d58dca3a24233857f005e01f485e82730d9e16542b88e051d55109609d8d690baa00dc0198f191c061ec42b7813b1ad20edc2ea80371e3200cc7018aab07221edc3ac842495571dc43df87b18d9e11946dc45d5827635a41db856f0baa1b743ac8fdd084a0e42399c66d0b31118603d8460884b11e43728e8904e61ccc3d88e251c0a1b3c0178eab1cd20a9c7d284248f6309cc36781171df239a40e78eaa8e671b3c017807b00f23aac71281171cd11b9609d8d690e663c9403186e48e6700bc39980e91b411e3e367813b1ad2017c046473388ce15fc017807d217a04ec6b4803502be09cc3678ed3057e07840ed870f08c24104160808d00be3892388c57100c2105c3888d3c84e709cc769471184be0ccc11d87270e6509ce6d9813b1ad2119c01780cd1d56018436782731d1200d404686df0e121c4415f8da08ed315342c9471181d200ba372c6cf1c6d0ef603e84aa84e7119c09d8d69077a09cc1d284ab0dca3c92139c3bd08ce09cc792857f09563e2426387111c06084479b813b1ad2119c01780cd1d5615242b880530d9e3cbc33a85950f723df483e8f190aca06141488ef88e230ef41398f2508ce15fc7c4813b1ad204bc7978597892e35c2139cef9005e09cc14884248727435c38c4273805e0e4c7128273084b36947014273877a055c017805301f209cc0c2817f0a5a00b480180a104390e4e09d8d6908ce00bc0668eab00c21b3c0948e0300a60e4a1dec13b1ad2119c01780cd1d560184367801100fa01e47928e25076e3be45558393830a15147068768819b01ec1c9402f884a0ef409d8d691bbe01740668f19006e023436e8759005e3aac2cb83bd027635a46ef805d019a3c6401b808d0dbe3df42888f848b2f0b5c76943bd819a36bc78c40cd819a10941de84651e5d109601785971d550ef60668f2d077a10940668055027635a46ef805d011a04b401a8e251df21c5c7444425805e3aac09d8d691bbe1b743ac87b11da503360668e0284673cbc09d812f1ad1033609d8d69019a35fa079c71102cd033609d8d690252377c09d8d69006601740178eab0386) (q (ReplayFast.packedGroup 6 0x912915c4ef1e85458e34c9162809b013402782a0a453092c12287db8b021d92377c4ef0fb5029e05386ee9aff18bc6bf52278db2489618a834aa4471bdc09951d78676475a4acc95912ba00b2792c33d1e49488614d8563053d487e04081269ce70cec739513d84ce44f290ec7b90b21486e14e855f22ed46660ec81e100ea3e3a0fbc1f7061d37266e482051b5108268cc8208a4330cc41a541918326064477c51b5a36a081a159c3330ff61cec1598742a3470ccc8d14f4389923d0a8dac1032369485e280814aa42b3d2464e51d584ce4752909c4ef0819484628081250295483e2c18662a41b04440c491f4a3e31c148f8520b8bb61aca6d6c5d71b59482627484df08dd481e2818f50a40b3d641a44d419a82070c0e48e28a40701c403a824485130c241448218a40306bc7474d419a7206f46a051ff864a05028fec603053947ee22786470c1e45e269fc1c71a7d47e65c98627171947de1d58d5ca3eb099c16751f3898604d28b8c4c322e145660399158a3d302ac8f44e159a9a37e40948e14a35f0c948d751f18ff21a828e9c309042d351e8e98d46a3df1fec35351ed8b0a01ec0d951eb866e399a372c3250dca0502143c287061d47a61a79126a3cf01cc09351e58e7e0ada8f1c24b048a16048f0c0750ec9477e1d28594a3bb07840ec901580ea405222cc07508b139ce0908e72a3b7044420351d9867e3d2a897c5bd225d475e32a91d5824a0b4a6f4c3f70d3d12a631986390d8237a20d8c1b10f8206bc03f84a8a3a706f469f51d1865a0d228e7c1170c760ada737c4ef1cdd47362778f428e1b1c3430551878a060d0c8c351cb86120a8a8e4c3190d39471e32f86b8a38b062412442b385661a9a8e1c18b039936b62db8daca3831ff415051bf8afa19aa8dec16b043546ee30a8173054146262df821a8c8b1adc2eb86448bc30d042f082470b0a452a8c3d189230e452a8dcc5c30c3a452a6efc4fd1bbd46de8a28806a36b057c15051b382ba45ca8d8c5df0d6d46be34f8f69224d39ee26c8e7aa35b1a6c0f7830ea3570c9c0bc8615053946a62e185e8a32b1cec392818b2329469e0b581d8a34b02ac7d851a384ba1d0a159c2f504620aca8d0cf410d3d467e1348f4aa3370c948cd8140a2f703948bd519d9b863d5c747519b9ed232728ccc7230e01465e0658406a32b383417a8236a32717cc33786cca32301fc0d94f87865e3eac0f28f870e9d463e35d918d8c9e443a8a9c4ef22a5462e1b78410a31306dc3e5807b080d461e23087cb00fe052a8c2c1170265460e0559126a303062c747517f86e2455a71ac30905fe38d28bec30905fe0a728bdc0e3005945e613586008d9b1b3481b5177853a0a7c8bac0530305228e44f88a30a853eee3268fbaa2e709a4016513b89de0dbc89d846ca2e31bdc09a51498cba45220fbc3e507ce07da8b7c36f07b145b602883de9c6b3d8c71a830ea2cb0cbc8b2516b8222062415b51698ffa0a8a8b3c16b03b545961968aeaa2c709ac187516186b60d741ea515f86ea18642b3421f843e0a8a8aec30f1ec607bc2a1515b82f2086a011c023024d45660388406a2af0f7c1ea80771f11455603a81aea2a70dbc206515182ee086a8a7c283061d45363e9860aa297140c1a186b8a29319642a15137899a44da8a3c32d1eb5451636d8348a28732748a0c103227f180c239513d86760c3a7f3c7231fcd44ee273840ca27305cc0f0513786de11ca89ac543226606ac168421f8612087a899c6490ca6150a078c26701e144c60b581e0a25f0c9c0bc912d83d60862895c5d90bba150a06bc06701ad43fe1d790fe8aef019c2bb50eb8ae243aa829c31920a50ffe19083fe9fd30ed47f450a580d2429250cc3af14310e7e2b7839ea0cb0ebc83251298ad63f12881c549220544062ab91009b770c746dd4e5b864e396a718c1c71c6135de0368d769c6f072471b4ded80c237b238dc6870e350b5e03382d68e8b0d643a2444786b2111a39ac3590e691cbe0aa872e84cb0554132471f82aa1c7a364c1550d9107a60a981e8a0cf0c848334da1866a3682893c325028504ee037813a8303158c0c0507d878241f281bc04120a13bd60e090368f4f01b43d34ef39dea19bc3398ef2842b157c10a47fd80ae1ff23f3c0830fcd390e02b8e42a24b0d247ac9066a2470c74260850b0ef636ea712c3250dfa3d040a08e25193944860cf90169b4313ec6d0511f881a104427380ab08ea040c09e511d8c92194c82e511b89ee142a88cc4f30a15445e2ef91158d761ada889c50b22233efc35445d586721752887c50306861ad26d9c32705c205ac6d98e5aa21b16fc10e510b8b5217aa64cc4810e8d19161a185030d6e1ad42ed8644880f0d0c64c4215809e08540c344018802101c2765059839e124215cc03720b10ade15c82f1056d0bbe1778782882f018420b4d219efa3482884c0731f49441e26184c109762f3a882c4950a65440e2b6866f0b29440613c8166a1ff01bc50c50fd8c621eba87dc36f07bd42c68588198a1f307e412c50f78a960efc3cb5001804240027f5c41f1fd543d60308796a1e7152c878c5710b2543be20583d88d8f1d647ee86c71cd13a060278e80a1db102c06450bb8cbe0b62366c6cd21753a062af8215030509061d282408aef08d42bb84231d0143ae2a381c30b254396192869ea1c7) (ReplayFast.packedGroup 6 0x42c62b890b0858f0c24163534fa2364d3605b91d0a6930cc499e4169807e155c0b44f1788e611246b3846d09b239426b3c073215d35966b28d671e460ec47954d67876a0f1c78f4d659ace35941d68d60874f0e9c78f8f0907723c8a1d3d3491e2e0e9c795534987020eb49a4534b854e1d64734478d80621e3285bc0610f1b06fc046448f8f1a123a7ffc57b1ffd1f161fc803d0f8a42da9a4cf1507523c7a90cd0131e713e5619884fb1f2a48628dbd1b71d554b3e27b92cf1d554d1e27384dd08d9444627b9110a68b13bc236534380ea06ca10fc32702d6087a9a0c5071ef2327293cc7a30dfa3d0489390e5015649e2948c25f25214cfe27b831906624cec286533d8632446c99dd1450f554ce63f291c8a66f130428752cd86924b343ab46b386821aca99ac161028d4cce05b928aa66313341ea532586260d22259c4f30966142a94dc3372225469e17091a690bf01a442f510189ee4a6a6efc3371bbd114e01f910084e309c4229471183861c427d3c06f1f4d4bb61bb92fb00593f0618b93249d9f13dc7e0850a9d4f28ec2588a409d270cc4197832d15dd371e1ae815925d935661dd8d589b833a4c6e08dd90456371a749cea71d9e3a4a997c3230d394cb61908142827f142c3d087a30ff61bf4352813f13254cae7e6899aa3430c648d0532980360044064471382b21c4a993d06715194c969028142a6471194909532188c60a7a98fcf691f993cfe712912706123cfa98ec7a30a194c6e2c38542a63312fc5585317898212fc5ec53158fd6128a0fac1f50b4d4bae9758eb0a5e74bc49798d58a627139c26e8470a6230c840a052cfa59e2012888d1110a194c3e27b911b06623f02986c4f71d554c2e27b83311f954c2628780b706994c1e26683dca60b35047158c152607070c655530186623f0a97bd2f719814bfe3af847284d30054134810b24414bf61e48e30a5f711347c152df84d64b7a97cc3c31e1544961909124a5ef072c60b52e78d0a0a7a6a4d2e71a914bd618b8142a5e70eac6af52f1876e0f0c780521986324862977c55f0b814bb62c3905ca5d7072c6a94e6b85c21af215dce6b05754ba67bc869ca5a7015c9694289864e0a22889c4f722254b9e0e581c11a8514e62958538a5cb030c0164f8384d23e0a971c55f084942ce29390b2a5c3186414e52df8c22383a96ec4c1096a12fc5e852db8c320a8a14cc7fd08de0a64236445788be115a96cc327053d4576193915ca5af2ea4551906713c93e1e1298f86a5ab3c6c1db8d629b6f0c9c6db514f86320d22715c28b229d34ee69d81c31c554b4e193805100aa087a968c30905fe0a8a6a4ce8f038635228b9cf6322e60c3a967c74d0a193a9e11682291d4d3b3e11a8ece9ceb0c6473a4ef19e823f326c3cd87040a3912709c32d15d937d67588e9f04563bc26a5ce131a9604a46fa52cd8e9a143a965c5b320a54b2625a84c1176d008e00d8022a4d3183493452c7a0ce3d6491252c584a2079411c52a1864a1bf47a091270d3e02ac95052ab8c064aaa15ec30f057a0912961c5630c3548ee16f819f036a17520c3c55f030d46ee17091baa01f0d0c8c6824d024d383619a863b2476403c70652c182c2290a95fcf490fdd4af61748eb8a5770cd491d52b981da350295bc501209d1e3e3c78f2d205a390c367925ea24309b489052b5842a0782959c3190d3d191e32386511da517f62c185fca563079418d8730a55f021c09a52ad8a4e157c8cc512185be4482955c10304fd4aa68e89045056d4a9e0c2821aa54b0b7c1685275a4ea0502946c64d25194a8e27784ed080611d2950c5a90435461625d91849ee73dcc6dd47039b760ccc12f8702a4df0c74084926f1b754a7e1989296a4870cc4921445388a6180294ec67f2539412612f9048a53b1a14300529b89f613f45f750fb899a43ea94cc313251548ee27d923aa50b050464e810325094a5e9028dbaa52b055c0ac81d8a52705b4063821aa523045c941528f84da0b4a946c4c9209d4a2e19883489ebb18bc7ae5289865a0cc45ca52878b86093a8e3c33d238d484619d9210883701bc20d813aa447488c2ea52858c063d0a911c309224108fe91186fe814f08fc0534f5f9ebe36ea34ac4cd0d294a0e19a863b20223682163c2c704894a06137927f8c1a383a93ec5a90bdd1b9608486e4a4f70de492f52798b52104293bd24b09ce3f427afc7050ff23d7a93ac279193949ce3a891d09ecf0c9437e8f41224e3d9c34f527180ae35b2937c6ff0e7209ea936cf7304fd49ae3fb834f1b7549a63098542a3e30c948f891268ba7087410c804f0ba547e693491f9172949a69348c010c5e2ff2934c6290c762fea933c121080d499614f80530539075e02381d6a4c714cc77e526186f604347c55171a2e21d4a92fc4ef082a139c23a525d8096104292dd22100920a6a92cd14b058a101a92bc4e1029549561ca83dca4a712e45da52519dde108c6e746f98df204d2927c33109fa0d2436c8d70a49b131c224924b86de3e2a924c1211e31491e0be82a0a48b352470881291be5490e8db86aaa483056c0ac82469b0b3acc71e82051b09488614d9221030540a6814820aa47f068c124523d8b861a9291dc63b0d5948e613386150c1e44d291bcd490252384291ac449098e48ce277836f08d948c6090811d005948be914922d80fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4dbc10a857103721a6c27584e509be055c1198c1906b6159438a866d0e3230942a4866f0b26309c2fe8ec918391c6634c93888e2b06e42cc82150f624dbc2b881b90b2215246128c75183a0f1460f42338f6208542b881b90a9608cc612859103721c5460f86990d2e19b43378c270e320eac60d878d8b06125433047198372418238ac6751fa908ce10a857126de1ec40dc869905264b0c63a9358842b4dbc11987151efa08549c782330eb21edc67d83b7037208542b893570b25085667d83b704661d643db857126de06e469582151916333a10ad36f04661c6482087590f6e33ec1db8d2b0ee23ffc23c80610f1a43ac0dc8fb9042a19b49b781b90d2e0b6c64485330a9219bc1cf8d0e842b437c1cf85491886085468f50df9a12085461e4fb983721662695c69905264b0c63a846b0d0e34ac68d4cfb84661d643db87151efa15c49b781b90d324e1486f83631a2e0a4c961846b0cda1a1c6958d0719f60f247dc4d2b825e31e268bc56506b61a6c27584e509be055c8118549191a340468b83c90bfa16643398d2aa1bf4e3c9ab939121be33cc33a8ceca72315c42c8538f8d320a4c961868719ee4e1e2a590dea70b08cc3ac87b70e3241042b8936f0372055c63a938506b615949c39022a71b34043378d02a70f01842a38549191a333c6808d1f07921e341e6908d1885408e81183c90b25408e34d84eb09ca137c67c8d0d0bfa408c6875385a6de31d411987590f6e06e49ab90f107920f0c67550df878641fa119c1b904660e941e483b7218b01847b8ccc71dea124c6f6cd0b19f20ef462b4c8d8a92343263ac69905261a249614233a6de06e434c8233191a0a4c961868719ee00dc63a4c8d83724dbc1198c8d1bda1efc820938500c206e49b78233191a1efc82087b71fba124c77a85711a7a0a9c20b822319e2314c7b8904d190601e49b58ce91ffe11e47d2808d006631b27b8ccf10d361a5c9b08cf49bdb4d5c0dc90f0991b15c40308cc3006e31d46678c8b006e436263ac54b0d320a4c961866d1f0a3dc49a84233837208cc399c7330ae2322c63a8cce991715242c94c7588d6118c634812f19911cce9ae80610f6e3f743998ccd0afe15f46628cd12072413463f8145189e107c66347339bda313c3df904100c2023401880e9186908ce030857126de06e424982330e660a4c1488d2518ea15240198c598b26431485b473380c2124c77a8c5d0aca0d6c2b88d3d054e1a6c27584e509be1a5c0ab8c591a4e17f467f8c770f1a310410a8d1d21d61edc7ee8fff022e322c03c873298ef1b748208fdd0f7e3ffc2cc84790cda14ca62cc06109263bd462e935d0d3218748268589191601f43998c410f1a41043df91030b32349433692c28e67018410a80a11a3a3e8c87580f90f7e31d482090de84673bd49ae81b90ae2018469e936f0d3215f4119938b0f1a31dc62c90eb2206322464682150e66310a646c6991a3e1cce39992c29913159434d829302d6347c621840b0b8131660dc936f0ae2018469e8ef526ba15f41198417271631dc826878d054e1a5c3db8fdd1ffe4e1c317863b18b20b840b58acf04a62efa62cd36f191205146158c8d18b132266448c2f191b08542f7868b05c931de030878d18c23114046803318ee0a4410a802f21d61edc7ee8fff022e0514646538b8ae21a6436e90411fba1efc7ff85990b2619b43178549271234aa119d35d0afa15fc77a869918aa340c8268c85046641043df91030b323404336938985264b0a119c07900c21e340468c3b006602841198c6ea70f15c400582cb191a05146305385806e42da9c1c69b061a0c1c34b857f077a09142f1503181f240c43498497243d4e0634c86970cc2198c23c82a71ff33fe47ff537f8d3613ac27284df19ea33a41ae85fca6f300c40198c2ca6e719bc9b1846319c54dbe3d881dea6db0fe41b44cfb99f633b468a857f26b94d663368fd5183d436e24a866a93a718ec67247b183aa4d641d289d30f62436a9b2d37919da0eec68350dba6ca0e8c9b749d3a6e64d640ea81d121b64d944e98cd90756335a4e9c4e509d212b4231846519ca0c04185829f060e0b3c6568c8119b231ac1578485165a04244e95365a6da336286dd37326b20e9427284e926ca436a9bcc3bf078a33aa9b2d37326b207540e881b900ee0d74024869b061a13ac1838697061613a40ab80ed01d60914054802d020211949be936526f14df61dd8cdaa6f332bc61c8ceb18a633c404e8576a6e74d641d2937326f24dee24b8512a6f3075466e935903aa4dde1e28cdaa6eb19cc6725373a6b207549b75371a6e20ebc1dd8ce8a6e333e41d58ceaa6df33641d78cdaa6db0ecc66e536b8d361a5c9b2536981d631529b3c0eb18c14d6607581d103aa4d646608759195a3bd462853658afe178a9b1c67319b94d660ea8cc10f6e07540e881b926b14d862be85e2a6bb1a6c34c815706b615942a1535b8a9e0fcc1b253598d3613ac27284df02ae4d641ae90f30aca17f49ad50f3995a43cc66b5359a6b24d749af906119ad4d7e2b7857119614d7634d869902ae0d6c2b285430afa4d6e9ad8ce50ce616629adccdd19ca118c8818ce2a6b333646708cad0a32336a62cccb519923bd462c53578a961524679535580ce070411490b09afb08046be53538b02076a9a8c5710b294206277908108e9) (ReplayFast.packedGroup 6 0x152c36783f306ca3df43dc87168d9f01ac2a5819d0d361a5c71787b10522149c2af86cf03f2332c1cf87b90f763df43958f850002286468e90b50bc538be7178cdf033a01ac740903b18153e6e0358d1f1d02310a764cda71d9234242b7806b042234342aa819d0b261ee47be907f1ee23e6c60e4ec9833a3b2460e903b85961c5a7dcc0ed04393e6e0768c3c9ee300f49b64ec980d63a0461e8cc71d92342c2f28d109d9306746f280eb18ad398628c8d1c9c5f03b461b4da789be13a423a920918ea31aa6c0c06b07e60fd46398e81185933ee61081cb199533ce914915482773f743ac869b0d321a5c4328a510a8616142be8caf19e236c42e7813a99db1a2c3324cbb8d321a5c2c282c30cc532363378cce981f316c67780690a96369a3d8c0531b011c663378d2c800f001c7c24399873213a426f846c873301ac1089208871f01ac1c78e8109d6137c206438f80d613ac26f838f0ffa103a1c7c30d06024432127cec9183a0edc67c419d833a4dc41d2806b0ffa1d7c18683011bd506761d2819d071e093a0bfc06b061a0c040bf81850abe08721c7c06b071d06760ce83a507920f2c1cc87190f62072c0e18c0f1f2632ba607c1570aca1e362888caa8e3319b43c68c0f0cde4dcc38c8d0c981f13941ae815709be1a6c27585650bfa343a3c6c66d0d321a5c6768aef0f1a33d2577c66d0cde335c38c8cf28fab0d7434d84eb09ca137c0ab8cf10aca17f423187c99a4e19bc69247b182ae33ac2b2851119664d742b4859100c21edc3ac83811ee10e660ce8ceb00d649c4646829308c63372127c19d074a01ac60c87fd0ebe093c2a385bf1841093e0ab819d183215942888c1309ca0d7426f869b09d617f46138c1d26ba15a4035927104ea0f1460f8463184a19bc2f9860b0faa1ee42c881c1182906761ae869b061a13ac34c84e5060e137c34b830b02ae0d4c2a583c30f6214442fe85430ad215fc3e4805b010201f403b8399181e0b641278c0d1826309c61182af046a05445748ae715de06742e2863121851f261e183a50776307403587c88f9f07040338fee8f630efc1e183a50ac6157c293854b06a60c1c1858e610f9e016c040808300ee303c6098c1f1842309460685712706308c2cd82350f62309c38a82cf04291ec60a885f3055e1494873819c871f01dc3e442158d321a5c2c190da80d701ac10a83a51f2638ba10ac06b042a073c66d4215871e01ac0e78157042a158c3d84215997601ac0e781b902ae085467d8e2f0b0e14449ae85450b261ee47be8d2b19ad398e66b906318d538be1c7806b039e3362695c0371cc533ee03581cf19f6157c66f4cfb871e01ac0e781570f633364288c69b0d320d7498d421580d6073c1c78cbb0ad24d743d88157042a1a6c34c856b19be157c2a1835d19fe1794682421589d6137c2d4840d0ad206e434d869919ae0fcc10a91390a860d741ec8938842b13ac26f85a9081a144401b83f306d21d8c7be87d90f72166467186090a36144426f869709d2182c5aa8b430cda189423684c7042a339265dc06b039e1ec460b438f80d6073c3d8838f182d322e5dc85cf15ed319e24c8c669913160434d8697083e178c1218c0c98fb1194990438f80d631f49ae85850d361a642b2835b1ffa0edc2b78063039e06e46708ce526e616643db8fdd071e107466d4c7d876e15bc031806b039e06e483b8cd698cf1a6434b8585059a19aa10ac6990d2e085238bc56f20c108562c2866080d71ec40dc936f00d6304c10a8caf0786124c9af90610f723df403587b1182608549c38cae89270f0c2498cb518ea32ec38a8cbd0596440a38ac6990d2e1a0c3c6449386ba0f0c34d84eb09ca137c0ab8493197a17f42b18cbb20fa19d471744938786152c86082cb8f723df49c342158f6201ac609936f037208546588cb3046713941ad81570aca137c34d84eb0bfa32f41e48233196a31d41e684651976319c88180330f7e4104094808d18fa016c645423380ae04b40978c7d0e2e319a10ad35d00ae1ec40358c1326de06e41c08063076e066465a83dd196611a420e8cb90afa32f4339908b059506666598c75197615241db8063073e1efc820808d00661194633406b842a1ec40dc82330f6e1d6460a806b183601bc2498c230276088c0cc857d184e41346078ef5028a30320ccc69b0d2e178a035cc89042a1ec411987b70eb215c40dc806b0e2a15fc9b5935d044630647cd81988e2b08543d88c2318521ec49b78215182a06e411987b70eb2124c000822b0e2a0b8403587bb0e561ee47be8687184a414460c90f91c8501ae10a87b1182a08cc3db87591dea303403e81b9074a0ef4611849300d6303c7dc8c1f1917125c7cc471583721ec42b8821526de305411987b70eb2322c1538c891fba1c6438a8c1f1a56306c67d8fb9878a307267dc4df09d233ec9ae846c99f70a9c6bc8c27182a0c34183857f048e308c67d822b072a2c1a6bcc6990d2e483a695c69700de0ecc8378fff212a309a38ac7b1042a4dbc0dc8c1504661edc3ac8ef5181a1c54613904d028a303a67dcc15061a0c1c34b8247184608ac592863b1639322e0cb8e69044608ac60d936b1845322611987b70eb21ec49b78215182a06e43368719184a19bc33a8c27183e1c5638a82a7058a40ec60747158d321a5c8828f65183635e461142338f62)) (q (ReplayFast.packedGroup 6 0xe640bf81571996070c2af878c8743072c0bf439982fe021c003838f023606740358ce907b20e6467e8e81187633141fa81cb148d0e6608d8ce9000e05fc04383d9071e067403583f3148e072c662417f82360e6460d811b00d606740038ce902fe33f466283a10b1f03b461d43a18a961f147bd83a119fe033462a417f823633a42a58007071e06740358e81045e30ec66281f9007a0fd473f87611efa1b9c3dc909f18aa0e840668cff0ad6163c66c817f21d24e321d0ccb126be1f1a1ccc00700d6055c1d0839918423064740855f0f92302c2888c150ad61f1c60943998bfa0e623e4c35d000e01ac34d869902ae3a042af85110a8615a42bf8c41199a32e43e3c1c121791e9e1ae869b0d32055c6778cf10abe15fc2a145fd80ee012403585fc87430e842d4835d00d61a6c34c84df09d2055c2f4857f0a86158c236807709be13a41e890af08e91b369ad86751efa1ee47e245fd87a202621d0c3690b520d74003838f033a01ac34d869902ae308c60c85470afe0fcc2a18563184a0e741d08fc50a373dfc3dc43a18ae215b46098c270106124497b8a4714ae0f7c33f85ee873b19bc33a8c27183e1c5460b43698b5246a2108c1c304210d960e5930284230184858419799ba19d4671417f80d608440bf4181844608ac3b68c1280cb29242e185cf1f26091c511404f837e01846d190b6800f046c0ce806b0d360c34275869909ca0c1c26f869702ae33e4675835d009e001c684855f1da614442fe8cc70ad215fc65982471a1e342c0e0822b20f228b451187b7072a1d64513863b032d001e66d811b19f20604686813b19d6152c0ce806b06ca32cc26d80831c160a9c1618c871a1e17cc2b680071a1603346638c5700ca163c3db87bf0fba4104321847908fe0e8468383d1183a00dc86540078ada17cc2a583530b3644a43dc8f7d000e1eba1b2c11b19f20604686813b19d6152c0ce83650f723df47b88c3d198e4d540748c5686cb15c42c7418180d608441b2417f98ea4822027c11b19f20e3c0278c3d045e34240bf81811a1905fe0bf8cda845f1a6c977417f827633ac1fc860309be13a4688817f0d1611b20bfcab90406331a027c11b19f233ac0ce806b009e40b40c182750ac6343409d8cdb052231c42a590370d9a3df428d8e2c827719bc33a8d0f19b61c54683411b823604ec11783691a1a1e9c0ce806b1d02157c66381cb0382307466d8cb3009243a43d8817f1a1e0e7463847a78bd208bc08d813b06d234342a5856f033a01ac66381cb0382307466d8cb321d21604687851f0cde321c2c790550f4d0da61b48cc6830301ac0c08cda86d3072c60e8fc719b508be1b4813b045e0fd403587c71d02179462347c786d204ec11783f510f615bc1f9811b033a332c67d87c90382107c66f8cb7181e43a47e3802f0cde347a117c369033a01ac3e38c2d1d0208bc43d8c2a985b0da43e3811b033a21ec11787c98ade06740358c5b0f92313c2c081cb181a31448748fc70a3e318462f8c490cde3f3c3d3487b823601ac066887b185a32ac0e580e7182530b608d81c30382039c60a487b986a0704619422f883e08bc38b486b8b02178a3e3c7c7027606742f7886b0cda19923e3c3690bca1f1a435c56f200d1f1e1c7855f06d201ac3e38cbf0236070466a47c9989e070462647c78d3203348648951083e318a1b4c13b0236067403583690ee234747408c41199a072c611856f0a9639fc0e08f7d19c232e43dc8fc721d21f242c747718b5217a21b4c38f02760e0420e819d00d61a6c34c84df09d2055c2f48e810abe17041b48ed3127e25441ec83f5186e1ec486b4369827601ac740855f023606741b483f5186a072c0e08c37181630cc3d88fc7009216146c08c43030a31141cec27523250da609d854b033a1dc41b48f7d07391dc62af806b1d02010401e8c2d0ba31ec461b439d883a06743bf843a827733ac08d819d0ade04ec62987170ee21efc661819d00d6072c0e08cd7183232bc7e3807509224d5c67a8aef0b1d04ee2b7811b033a01ac66181cb0382335c60c8caf00e23f1c248935719ea2bbc2c787b71fba1e9c64182c10739046e0ce806b023633ac09d8c6d042215bc9ab85d11872164c3db8fdd0e2e03a4629471780d2107c81c45d18156046c09d8c6d00a605fc1488cd68277046c1c0819d00d604ec6778e811872330c2e883d90e2e33c46f280eb18a517462e887178bca33da2e8c71719d504ee081811b071e0674035869b0d321a5c0ab85a90ade151c2c987b70ba221942f487c702763ff467a8635195d1f1e26f84e92145174608d85470ade06742c987b70eb2040c1c086990d2e0f541ec85d10a4e1f1c67a886b195e4e0473484cb1df521ae08190e91cc51f1e08d85270a8e15bc0ce85930f6e3f74081838f00d61a5c3d38635190632bc28f8e628ba30e041ec804907aa046c2a3856f033a164c3db8fdd0b520e3c035869b0d320c0434b830b030a369c67a8aef0f4e320c2e88635195e3ff42c0887b0a3e4b9c2f746359fba1d641aa81511cd23ffc31a863b0d8216ac52c45d18a8e15bc67585930f6e1f1c3dc835519e210742cd85d1071621ac87e4da787020f542d486990bde17a433f84c70dd51c5e678841d14910d969048c7519b5046e08d819d06c91b3e2668a6886cb15bc831411b9d92046c7648da7033a) (ReplayFast.packedGroup 6 0x3d048ff912720ce32748728103007202ac1f880af112a180c2d483f90b5e16ac3a385f501ee1cd43c2800f1b76236410f877d10ca1c4c04c818f8112063c6a247978f2e1e9e4a384f5127d1e5e1ad894724f2142a3c6c35f06b6406420787338b521bce05591ae8dbf0d7c1ad836109de11b4909840f0dbb180c2d480ab23e10ed61ae835b078e0ed477f463589ce484a2e8c04522d916866cd814703fe3b1208cc56d077e152c33981188a3316742d0824a892701d4857447f80ba0f240464467813a42921c7c1590a86400400c8d6e84230fd423341998aa23dc20c0c1c71d5d01ae2a681c7073d001e0c08cdb033201ac00392710aca137c27485d0833b1944251419980d6001c9388301061631f46768d110303001c03587fd061a0c040c0819907a637ac3af4199800e4d740cc82110b0a0854003935d042216142be8583033206746608cad19b2146467042118332001c9ae806b24e2067427284e91f5e08441c783a114ca293c1ca84a287434d8c9ba8d18871f0844035800724e206647d7818126ba0e3c27284e919ba4dd410a858709462fc407586df19b10e4e1928f5b21c90e3e0cc800726ba160410ac215198108460cc800726ba11fc249821108fe0664003856502ae0e3a108c3a108f20e4c108438f871e33342888214892715fc2c08215046511fe0cc83a126ea01ac00392711f5e0674527836f14ae297c2198a68874333740ccc181000e159403584df09d206621c9c181000e0f3c6bd42118b860604108800726ba01ac938819d0b120e4c1d08e810466124c681867308fe321407585c3061a0c1c1258c5522aa08b41608faf162d124e23d8c451bca4d9a1d0ccfd08f600ba1cec2dd1f5d0e4e0c0841d08464da21c7ccff1a4e11ec68a4233998a334423d8cc8842b070465641999f8e0e3a0c0c18100d6001c2b283930f6249c4149819926ba15a43fe81f906b6067434d869902ae08546808c6f0a9200cc66281cb045e408c65887bb1ffa1cac67f8259211e04a41118c55190a0b047ab421582ae001c2b2851103020e4c0359271042a08cc003935d0afe01ac938818102ae1594288821507260a4c0cc82110ad21ff40fc8363033a018431a808d20821efc68b85930b3215243ea8fef199d0606035800724e20e4c14981990ffa07e49ae8565033a055c60d8c250a2215fc60a8c1318460e740e081810de50e4e60b8199000e4d741c9858719b10e4e0cc821100d6337c7408cd9000e4d742b4819d0afe124c6608ce10f1a32b20ccc381000e15941ad869b0d3206647fe839307ba0e822e8c293071d0e8603580070ffa14543af43938726001c0cc869b06b61a642b28ffd0ba24bdc670800708c60e822e8c3930d36001c1ad86990aca06647fe806b24e20a4c6768cd5039634a41d0c063042215d450c85491f350e4e1c0869b000e0d6c34c856503323ff4108806b0ffa1a5c61085bf0bda1d7c98386bc833306740cc8393182a304c61181c10a310e4e1c0800726ba1624108806b24e2067434b8063042a0e4c2e8808d00620e847408e611995174636e934b18ed0e8661a851918810e4e108806b196e32e4740857518650666108800726ba01ac938857d074208541c98cb7197a3a042498fe9196a0664656439380d6001c938821500c608440ce86350ba20e4c39945d1833a174485b4635800e1594035803309263a0463987b119bd1746003935d0afa067436e90410eb23f743df8e691ffe1664317938b19c9124e003856500d600c42e893788743001c9ae857d00d649c413a819d182a304c61381c1182e0a4c61285f30cde440c2a48f908423001c9ae85a904221e5c2498c1b00d6001c3fe85a9061a0c0410e819d26ba08443cb8547182a15a434b83810f4e304c1d081c10afa164c61387b7018a18d23d3c0070b5215941ad869b0d323ff42f4479780d6001c3fe85a9061a0c047dc439987321ff236fc41f083a31721d0cc1b182a308c609859b083a08ac8438db0842316a4108800726ba0e84249c57f0bd10e8603580070ffa0c34180821d010e0f741ccc0c50ebd0e3e3d88470842b021c186830725ee072c9824211800e16a4035927106020c2c2318465053e33b42f7417f898e1d7a003c399000e020c2c3817f010e3e4c7c484c707bd046e2609348800f046c1cc817f033a151c0038cc3195e0184108879704464dac6784007800e046c0ce817f073234ac7be87b921d632ac0e5849321e5046e0bf819d023633bc01b854b042a32dc665822f838615c462c42158236055c34c869b07320d7410a8d1d0afe150c2b18d1f02fe33bc01b819d00d603341d08c5b00ba023436f90411efa1efc83e91031a2600bc8238cde842b46a408dc21507320d740bf8007071e0674035869902ae3a042af822f1da614442bf811b07ea310461a8c330a9643d208dc1570732157c288817f023606743d3937f198632bc57780610fa108561cc838f00d60c341838157042a33bc3d3855f0b86144466183a1048e32bc1158a248f1b08ac027421582fe00dc0438399000e1e341ef838f033a01ac34b854b1fb21d747be87590f720e8452c82151f521f2210ac54b07420e640bf819d0f8a32dc2b8806126a234f41538629042a00ba3e2c3a1073206740ab85110ac6347c881802f0e2a337a3c6c38f033a01ac1d08a468bfb3e4c65b43a18742))) (q (q (ReplayFast.packedGroup 6 0xd842778475082a040c2d483ef8f6247fa1c7c6bb130a4a7c494425ba63e419a0cccee907563b8a0b4c35b008212fc28787a30f8a1bf48938f4121ca080c2d48c9d0a9e47fc0828dbb0f420c9409c84f502d2066412d88dd12be225c2c691bd10d1096e27a84bf0a1e1eac36d87a107c6380c3a485f5088e1ca43e9860b0b1a096c7f18258833319b4264895507c61d242fa818f888e45320b4c3a506ba0d6c23c8383099e3c243458eda813f054c0aa87308083063c0cc916102d20064015802700420104277895906a21ffc26f83ef130a027c0c784cd1302131c6b88979120247ac1c788c4833301041f78985013e063c38981990ffe13344c084c712f2189c755892887df140c0c780410d6213344c083fd0fee0d3c89380ab09a61a5c1f78f5089a70d7c1ad84ef081d0ff61af835b21ca16a490986971ea201040c786b1099a26041f7c169003200ac0138021008225641a887511ebe23b419283ef0e0a1fe41fe43ef82d200640158027004201044ac83510ea23d7c47683250a7614d4296853f20ce0fba1fec53b0a6a14b429f8fcd07df2194451438f8a7614d4296853f07de1fdc1a790671b760e3a1f7c53b0a6a14b429f8fcd1ede0e3e4518f4d11d906661ad83610f4d027e04f8041031e131c0cc409f80820c941ad87c50ea2027c0ccc7c912f1027e27887cd024a24048e8892880830fbc0c7809f033201041ad9278833305a40cc87a306a31bf47a0912707f243920ccc3ef031e027e287850d09ea027c2608970813f13c41c7404187de01043c0850d09e2134a020c80f02d20fbc0c7835106b61e843d187790f121bf47a091ff224e32748728041033215541fe87c50eba1d844af84af098e1f0c373860512aa041427989510d8202e404e809f0b6a10b2269c35d06c2143c28684af09e613dc4aa8f7512c505a60b4818f06ba0d6c998438f86ba0d8427984f509ee259c1c7897487fb13343e2438f89963dd20b4c3ef06be0d6c3308169224e1c0437e87050eee1e8c3fc850d21ca134c2d483fd24261e020b4c0ab031e0d7c0b4838f1fa225421c7c3ef0cc202ac0b4838f06ba0d6c77f818f06a213d428687a30f561bf47a086db23fe32748728f6f020600e4301854f0c0a16a4208880f11ba1f142638955020a0e141c386bf112e02b42d68ef88d7f0d6c2088ceb043e21a476e82e712223d341a6825511710e3e1ad895f12e2104427a85a90a1a3de4872416981560fbc330818f027214b400c80b3016a02bc1c78971114e1eec27a83e30a1a1e843d187490eea3d0495083fb193a06142d585f504ea05a21c7c3ef0cc24cdc05780b5016602ac3d087a31e8232748728f6f0c0a0fc42d581699e8243942d48c9d0a9e1bf48ff83ef06b619840c781390f7620340b4886f11363af43be88bb04aa24620b4c35d06b63bfc675853b0a6a14b41a8853f09ea1d2407b8169028e0e3c751815100de15ec77c416981ee053c0b487070d7e0e1c223480d8a5a00640c292a1110d1eee1ae835b20e91e0699b895e8cc31984358d161031d19860c784c707de0d7429f835b1e2a3bfc33087811ba625b42138f0f0dd61ac4789478186b633ac1af814501a238746ff812901d6355a358c35b0cc233ac4c0835f08ae19bc788466186b625e44c086611e26189c28189848cc314d429f86b10cc10fbe0c7878122c21eec266878d22c21eec3e38981098e1d442578325027214ec29a852d06ba14fc1ad836112f220343f687f7069e47fc89390671b76040c1f788a311da1f243a4886508ea180c49491d106924ce4480832b065e120413388c519d23d2a432c92909be2192406c7c70ea21ffc192853b0a6a14b429f8fcd1ede228c476896d101a1a5c4948865a3a20d24480832f1e9a2312406c9790a6a0d7429f835b130a19843138799083a3c1a3e4c4f912d91eee8b084af0f761f1c3d187d48f7745843dd87a310191eee8b0835b0dfa3d0489390e5015616a4208880d0f561b6c6dd88dd06b61bf489380ab1e8243942d4841122c2131c266895f193a0c941ae853f12a21eec211841f1e0a3c24375866f1e0d1eee2d480ab06b61eec45c80e10efa371410188968f773f8c4884781831e458425787bb0f1a20343d087a31e82439464e855506b61bf489380ab0b5210440cc87610f8613344af84c70f92255430291ff020a203c3c086e70eba01043d286f70f120d4421d86c10b6a2192360c0ad0b5a1afc3608115070e18ac246486586b61bf4893877922c212bc09c835d0172027404f842f0e92120c09a808707b1203625787d5898e1f423c6c95d09de1e323e8c50b0f9313d427989668f8f0c9436fc6fd1e8237a4893418f928e063c1ae83610dbe1f1c287850d09e213cc27b89431296128c32684c112911f1e0c7835b0f461f1637e8f41228647fa36fc947031e24fc21986df12711e9e3d3846c8f770fd41f991ae8f633da487247a788de1e5e301810323351c4e1ad83610dfa3d048ff8c9d0206180c23a418f8f6211e4257879712721e9c09c89470a161e8c37e8f4123fe449c8338c9d21ca040c01c80ab07e202bc44a85a907f216bc2d58747088a110c301880d06a200ac010801906b6009c2678dbb0cda2364305821f0efa1f4c432871301321b040c786be8f6312bc3cb89390f4e203409c83510056008400c835b004e251c28587a30dfa) (ReplayFast.packedGroup 6 0x3e340138019107a20bc42b883310320cc421a850f0f421eac3fd86db0aaa489412b8ffb1029117e1da84af09a600ac29d90090056117a2c6c4d3005614ec00c86bd0b1a130428587a10f461fec7a0845f01c20cfc7c685eb0b5220da43dc0e1067e3e3243cc31910df4cec28548438662453a3e6c3370b9e3b3a358c33f1555117e35887cd08bd208e18b928a805700ac26947cd9bbe1f3215dc25f0575207626084468a7f14fc6b447d5820605023ddc1c91a8d0d6e84281c706b514ee27b887a8a6b1b4c34f43c1800e051c1008cc687530c34411435f875e0f246aa40198032134a1aec007042d0d6e0de8e8e80430cc47e040198b860064010930106be008400c84f70b863f0c286833710f221bc45a816981c24842010c35f02d2008400c85c3261e14ea0b4c16912a210dc49f4169886610d449c4021895e458200cc02b126a00ac1af896306ba0d6c29a85e50032252c01083a9086e0f04257850f01da1e8c37e816904360754296cedd07563b920b4c9631156419c42b401980560d7c4b185350bca05a41ae835b07aa12bc3ea850f0f461bf43dd887f04aa095c46688ab003202ac44740198a5a00643be92a68fab00ac1af881d12c505a6015816912961eec3ea416986ba0d6c21b81691d791f561ae835b00420f54257834d0eae1d343ea4021804200644a5843701320f0229ac02b06be258c29a881d886625d229ac88700560d7c4b185c30a6a14b4010801906b63c54688850d0f421de4765897507c610b440e854b12964d5475287bb10fe35bc421488fa5ea215a443c02b10f713d44ba487986620cd447b486f8b861e843d187fb0ef21aac35282f306622444490891907c6326421448699c9e21960e08e3a90a313dc3524661866a3f0a223c6611b750d7e015845f09ee111c2e1835f06b63f0c28682eb0f463d0434f85a92425212e6ad83ab1ac1210e0e38146888f0d7c1ad9213004e16fc2d4802b06ba0d6c42b8819107a13dc19184350d3e20cc3fb83d50e9a111a41bc69f06320c8c447482981c248a2411c007043120761ae835b1e2a0eac78f480f8642080c0a1480d86323f223efc31323a11f4625a8fc88f9b009c40e43c186b60f041d5838e87830d741ad83611dfd00ae01583b586ba0d6c1d483d5078100ae1da86bb0f921334013918d004200ac093835d107a20cc42188290706045c71047c98d761c4a3e2c0eb02c2000a3d8c38308511e9e3b084b28f1b1d84260850a8ec30c6499d46d186821b421dcc4330a190ed61da86970ec20ee43dd86b109ea163401388150632130428587a30f561e3436d91d1069a20a412b825504ce20648ec881c8b1b009c42843b987820ea41dc84ef0b1a1e8c3d5878d0db61ac427a8435004e20dc18c8e030cc60d2440c8829065e3d3440e46b1804e20f22c6c6b10b191e367a0802710463dbc42847818a121dee3bd8dba8eeb13bc23a476784be49ba29dc53b12211d8634b92068e53058412b8e3c8e270d0c12646e79b721fe417891448da3177c12546c19eb2050235fcf1507f23672358c4af0a1e10dc3e884c70781198e18c91d08cc31dec287458d8a1613d44a84577a666446a2aac82910ae368442143ff8b660ffa29fcfbf0a0d14ee219891888bf009c42b43c1804e20ca1dcc4bf098626021dac027105d0db61f6836c87530ea422f83c087530f041d483b90769134e013884a88bf0d741ad83b3078a3bfa1e0c35b07820d741ad8f0107763c6a213c0ed043510560ff8d9e87830ebc1d58f0a82cb0f2c978404189fe13b2013c041004e05941e283b586ba0d6c1df8efe82cb0ecc02040278082009c1dd816486a30a9c3314165804e0ed4020835d02ca0d441d58f1a86a301041ae835101da0d861e191f686a301041ae878d06a21c143fc90e507f20eac6cc43518f1a0ed402083a50a7614d4296853f23fe419c08188a31b7623b40b5832706c23d5422f8309061a3d4414d850121c505960dc804106ba0d6c28787a30dfa3d041a891ff224e32748728039015615542d4841106da1d9c3688165028e36ec46e816b112e080c0b4c3ab1d81009e1ad802706ba3bfc020816901da0e3a0b4c35b004e0d7477f804102d20e3e1db8d5682d30d6c0138f1506ba3bfc0758dd302d216a42f290e51e1e1fdc213874d0a1e25b20b4c35b004e3af46cb8f15076a3c34101838f0a1e1e8c37e835b1d7a36ec1ad8d971e1a080c20883b502d2226c8de88e0871f0c941e0838f1ebe26021e0c53b0a6a14b429f88a3237a23b2013c3b500820d741ad83c11e120f246aa80ed01d63654013835d06b610542f28f04804f0d741ad8d9500823c0c20883f7004e254220ac35b06ba374404e8ebb079235540dc85c3084615dc4b68ea1086e07444a887df0a2a07fc44d43c1875e0102013c02b004200640138431086a25621dac041074a008400c809900820ed41e043fd9aaa0eb46ab43c186ba0d6c1e091f71aad0f061dd835d06b60ebc6aa43b5808210541fe87a3076a0f2428743b587820ed21fec04106b61bf47a083fd224e439405585a90822022c4344447895e142a20ac041011621e21fec04106ba0d6c3e38351076e3bfa1b0c53b0a6a14b40158021003214fc013836112b20ff43fb834f23fe419c08188a3064e05ac8e58f5487fb14ec29a852d0a7e43947e685a9237a228a1b0c35f06b6)) (q (ReplayFast.packedGroup 6 0x15ac1dd81c70de108460038ca304223102032c05f005e053c1dd80650572179461142b9800e30440e3854b0119019602f802f029e0eec2a58007039601942f28ca3057241e2032c05f00ca38dc0e583bb0a9617941f9808d811a41e21f9cf9319fd01961dd8007061a0c1c34b81db07e6324460981c714a238dc2f28cb100ca32e21f9c3bb0a96001c1868307038217941238a230456328c6118043045d053e0038c970a9a053c0ff8c3907e632bc2548c190aa30f2428dc035045d12a66578007192e153428d935501ce314a1f9c007192e053c0ff8c3907e603b460c43f3800e325c71b84a8829f001c64b854d029e30641e48035045e38dc2548cae829f0c341808007029e085c2f28cf105ae32bc07387cf18a50b5e00c8045061613a40ac81d3092601d481f81011d09053e0038c97038e053c60c851b061a0c1c50985e503a633c46578247045629c20a7c007192e0f2401a879d0bca1c2467887b90ad61da2017c05f000e0c34275830109be1a5c10c840d005e33ac64b8cef029e154c10081c707e6159c343851b15622a9c4498a13155e16ac1fb8c3905ae076c60c8cbb006a33d43ce856d0c3e42b216bc1d305ad0fce1f9851b99da4d921f9c019000e325c0e38cef0402154c67584df09d61034186830104321a6c34c8aa71122284c1fb85e90a864d4c61c8ffd05af039c657935518a500be26f84eb081a017c003802f0aa20b5c2b3851b07e6051c68683c10086071c21e879d26e21c2409d921c87e70064003869b0d320fcc1dd843d126e17a465285430d9a15f464f8ca70d1619bc5e3451b8032137c275840d0d361a642b4854302b215b42b8851b19660fcc49b42d780be00bc26f84eb081a001c186830104321a1c16b856d0ae2146c2da83f3154e08046538cbb192116d66878cbb1965146e1dd937126ca1c5468742d78aa2137c275840d000e0c3418082190a360eac1dd93710786051c1e08c1d0086071c3ce80770e0e1c2c3ac87c30b6a0fe461e80e7008a315c04c82d703a632ca2dac3c1142a16d40e98ded05ae32ca28dc551000e10f40a383f3154e080c618851b039603b4608451b8a36164a21ec5510086080421e402f800e34246508559038e0eec38c86870cfa15b42b8802f197632da38cc019000e1a6c34c85670e3215a42b8854302b232da38cc00719421bc62ac867da0c2023604687b889533e4c67443ad840630c20cdc4e909ca128c6648233198e33341d6841d179501e60038ca30402347202fc05f1a0a0d5467380071952053c272869709d2153438c8d1b0766066c69480791a5e128c23d867317a62f443788a4b07160b7c2e284a916f101e66738007195201e40de81c9197e43a46144079833634a402f8d050e32346c6738079197632fc02f8d05033634a438c8d1b0766001c654854d0fc501e61d9856f000e32a42a6866d0cfa165469687b90f6e1c247ee8453001639dc63c8c8f18c603e416280791f4e049c65f847921d24334614419b80be341438c8d1b076615bc673800719521a64272869709d2066c65f85810f521f8416190e90cfa19ac6148d2d08f2072486690550f651ea600c869b00be341438c8d1b033632fc2c08159076613942748d2f094611ec3398bd124d21a320cdc3b3000e32a42a681bd00de066c69790c120aa41ba0cdc06f000e32a40de83b30ade15342be93810cda4d440cd87b7054e3f7442b471980be34144438ce70e321a0c65d8cbf0de2001c654854d00be1ea468247e3a1a633523d4d3810afa34a487f8d108e33017c682871918520edc0038ca90de215bc3b483b7000e32a4031803521b11c6669786f119ce0c3418387a900e61c640e982c11052455238cc05f1a0a32fc67386f119aa1f8c38c8cf710fe344238cc073000e32a42a684631a5a1c648818fa70f7203e4384889b18f11f8e02f88871a091ea6697805f1a0a13942748c8f095a12143f18cbf0f52221e1d78d108fc7017c6828ce703a601d452580990756012c67b46f1800e32a40e38cd480bf001c654805f037a221a02fcce7111e346c02f8007195215343788c7911361c243dc87e31a5e15b40038ca90a9a118c38c85909137001c654803f0d32059c22982751a5a1a2480e46f180be223c2328d1a811b3df4378405f914e30a466a889b000e32a467b85590086223c68d87e31a5e15b41179061197e1efc3f39041092e023402f8c8e914f226c67b8d1119aa21fe0038ca9042221fa44dccf70776344244bc22b1065223e44787e31a5e001c6548cf70ada19cc1df8fd5112b34843dc488f895e1f8c697800719521394274854d111e43043db8759112a323c253904d0fce32fa44ac7e31a5e001c654854d111e43043db87590f721c2444a8c29000e32a4697854d21821ee4384803502ce09d409790d118f122566738007195237bc65f8cd51dea0afc63180e7188d223e1e28d108fc7160c3f18ff518511f8e3f18c8f19ce1c540968d1a910f3e4c65f487f81da311a42bc57d0d321a5c335847907660e4241ec30905fe0a6a41bc0570ffa1df46b64833838e07fc72b482f803202f497248199a9e0ebc6a848158032157c864480d87f23c2a2c6c2570699155636d853b862e4742269c6271d55117e36d8662876b0cc427b880c8057446c013c0b71045006600c84d3005616341da84af099a132422f80e1067e) (q (ReplayFast.packedGroup 6 0x2944183830b059e28d427284e9094e274c525414fa6ee3372079c007192a338c13c8c6a809f001c0278c93186a08146654083800e071c0e08c90806b01d4186830719e500be003802f006a15346494035852a017c017808304860d9415c8cab054e001c0a790f10f721edc38487591fba105c19980f3194e302401a81670f3a09d412f92b10e7a0b9415a812d0d163462079c0070d2e1a04139853308f23ffc64d803501e5053e017808304860a541b282b9195609640038697029e1ee49a8862903cd053e1568233005e020c655857102a21c240a787ae855b020c121829506ca096400381db10c508ce02f802f010608cc121829506ca0ae465582ab055a15c434b85f30c4618cc2ca8bd90f6e1a1c3ac8c071a4a2e8420b823106323f941a3414f80be00bc041823304860a541b282b9195609640038697029e079e0ed8a50829f15c400386290b2a1edc3df87592082105c2e381e71a16328c602803502ce1e7423f814e8573017c01780830466333414a8243005e001c15c8083005e32aa15cc061192615ac69e87590f6e1da214ac259005e3052139c6811af10966121805f005e020c11980eb000e32ac6498ccd189e15340de823500ce42c2121c02f0486096466383c519910966663822f07761c546618cd108c63232121c083005e001c6558cc7192615c40de83c5077615342c88cc919861ee42318709199e114c2328c688467331c11983c5052908ce0038c93195606f46638699048609641398cc505723fe423c86eb19da08ca15cccc70486096434c8697054e3d946688673052b33b46644273800e324c65581bd0ae21a6434b83bd0afe313c0338ced0ed233243db86730eb233441a88d3c84b3090c0038c930a9a32ac0de85710d2e293c5ec859503b61edc3ac8fdd04b2148466242598d3201bc1c88e6908f218ec3758cd08487001c649854d195606f42b885c30cda1a1c3408595199e33443dc87b70e121d64229904d18d231fc12180471ace0b8481542438f7e41043db87590f721c240038c930a9a32ac0de8c03182a00d420b847f0f3a059c0f2814f86461c42046c0070a9a15246524083805e017c0a78ced00321a6434d8ffd0a8a16040468cc719920f1427284e9189e090c041851f198a31fc252907a84870f140038c930372074c60a803508fe41043df8599218219b465d8cd0829f017c017814e83373bc43a8414f8486001c6638c93199a053c662841d04b229240e48c1521d233b40cd4259800e324c2a681b903a628640318c14829f33342b5824302b2144404181b903a630540a78cc30aba17a20a7c00719260b2c3b4408381061f9c27284e90dc212440a742439f2608be66383af198900c661e83af187500be01884e5060e08bc017803100960264075805f19da139418384df09d2052c332868705c240ac238422f80e601c40a5422b98ae0ebc62a421199620ebc659413b895617a2032c4eb09ca137c27482291f4100c6017806500be001c0188079027608440a38ca11822326c1e4854703960e7c50985e90f6e076c7ee8717011a312a108c0070d2e093c0e3854d1562284c0ed82110f721edc3848fdd0f3a000401a8c1d1836286481c8c89184508460e3821119f215bc3b44211838e01ac2cc87690cda189465d8d02827701e4032869b0aba42342e085e50032046400386990d2e093c0e388911562284c554905d03b615a40d1876914e21ee42e78709057e310208cc007023101e60038079211a17940508119828e304464d8c311946072c2ba40a183fe302c71b8c3a80f3001c08c821100f2328471b8cfc80f30064108804f00a2001c1008c9b0792072c2a3839f0ade018c84d87b7143211a40198079083e319462580a1011a076c64888610d8e09cc63d408d8d361a5c2c082430bc500c6017805f0062023409d8211800e30441008c208277017c0178031011a046400383c9027632842a68035045e17f20a7cced094d04ee08c83c9000e151c1008f9319224d542f483bd189504661e08d08811b0e04003808d028e30740e3854d006a1e7438387090eb21ee48628cb302b214442b08d0d027616442b68118811b00c404683bd0bd102360038065011a30440e38f93181a001c186830703b609148708c12811b001c1e481cb14263e4c0ed404f800e013c1d68ca0809f08040ff8c3e80630194003869b0d32157484685c10bca371c0ed8031028e30f46858897196500c61868307048e013c0e08030809f001c6098c9119724bf46194031800e15c4046814f1822328c61883c9045600c4027414f8a9a07fc2a88c0a811b284c50883c90456308a032c007061a0c0410b908d0751010e343861a805f00bc02f800700ca051c6758559038e1794685808d000e051c0e385e51a16053c2b58ceb0ab2010c183830b26e24d941e187150d16307403b8211057e059c61e8275008a02640e98d7b092e36d2108c007028e1564021869b0e1e1c247ce87b90b2204ec686855b06da17020a7c007028e071c6758043061a0c040fc82170f3a1c2c384872b0f7241e41e18c1d05ae32cc11582588233343c34085b480cb00bc02f814f00ca17941dd80070232328c0e380ed0421046600382b9052a06e40e08c91092643a46328ca7023233b464f42958ad60eec26f84e9052a33b42364295800e1a64343855b0c360a548318c648573) (ReplayFast.packedGroup 6 0x9221f9c2530fdd0f06228811f094d0eb632d8657005d0e8625a9118873f080c1a6438b816e142a1b6c3311cce1b644114365863239c21a8c3170d82208a185c6fd1e824a12183c47121a211b2168c331057f0c4c94b42b98dfa3d048ff8f4f0d39084e1609154841f083c109830e855b1ff49718410852b20bc93d427385421ff492f423380fa3e62117c4111c86051a0cec449033908b62fd86790ccd006600c92ec845700648ae4215803246ca108c01922e5079e00c926883bb006491841a38032191a0cbc0192471058e00c917a829f006471a411980321912079c0192291028600c911c811b0064864407b80323b4a03cc019226901c600c912a80db0064899406b803240d2032c01920b9017e00c8e84809f0064801403180323ff2017c0190a8500b600c802c80170b747d64001800200c401780eb182e0f2466d4001809e00c40058001005e017c003830d0d320c1c0ec824500d601b40328cab189a08b465c86eb092a0842032c69900ca313c11a8ccd0dd6125411740658d3208a403286eb092a08aa036c61d005e002c10a8001095e001c1808697061628b4515806d04e60a7450e860900e101b6017806d006101c651484f72226142c17592e880db4df466b406b861a0c1c122800703b20854257869706160b440358463195a33040368a29145a28ac8058a1e80db08a462983bb18ad01ae183830d048a001c0ec821500f228ac6608cad04523142027c02f0016085400084af00be001c1868301060e1a5c185867f0d0a0b4414e81d9048a32b46288cc1045228b45148a1d143e288418f934e8063002c017800703b200bc0058215149a1a5c017800b042a294400084af060e0c2c27b850b0f421fec018861d05a228d48058da1149e132452540318d2e00bc005821514a213dc00084af0a161e843fd8031061a0c1c94d86a5250e288a018c697005e002c10a8007006207745288001095e0c3418080e9042e284c02783230b52293401ac4f70a6900c6017800b042a000402f8007061a1a64180830b00e20764857829b145e03cc342861b0ab6086450980e7009d002e017800700d6078401a800b23221604018869725ee29445118f931492173c67f8ca31c6e308a005c02f000e01ac0f0803509ca0c1c185800b00f6052a035c075006200d401780011f260c1c185808d001606e405080ed000e01ac6498ccd198a331c08c8c7e80d7001c0368cff19463104685816300d501b6003806d028e38c461e406d800e13ac27284df09d201b43cd8c311bca03ac625406d8a9a38c461d806d185d04662a6806d80da2862050c035014102360508c671f2602340dc80eb029e330408c8ce082c71ee438482be8233001c0b187b902321c2464d82bf0b1d058e00387691929046600387b90f6e1c247ee8e7718960afc0768c2a811b01d40d9903f215601141868301000e085c27584df081e3fca03ccce30cde3392018c05f0cca00bc000805f0d0a3e4c01880f308ca4dc2018c07900ea00d402f802f00023e4c183830b26e200c40dc90ab001500c67c986850cfe08bc046866d000e03b407580310142053c2c884c90f72000c38481ff02c5028634d869710d501e67c9824e806b017c3328019032e000402f86850cfe00bc7c980070d361a64183830b01423ff40668079006a0b4c8558e3280f3000402f802f25ee1a146608007061a0c042f282190ace093c03c8a128143065c0038301005e3e4c1868307049603ac97b80e9049e085c5098cc1014204620cbc02f000e0c3418381e12122006434c869b02b2068c2a1819f00be17942e1802f000e0784000805f0d0a0c042b3912d032d06be20f90a0832f001c1858301005e0a74000869701da013c23280f315062a2c5428a7f150e10d4330414f8ada15ac6934001800200bc00382b91929002e3ad82d3035d00060cb8f93005e08cc00c854d005e065c14a814f0d321a6c0ac81e7001615842a185690b2a1edc7ee87b90e1213a427285850946180c156869719ca3364837847b0002292c5e9838b0f3a068c9978b0305af1fb415dc7fb1bbd002e00c854d005e065c14a82ad03ce053c0ac8189000e1a6c34c830109ca1a5c18584e9053a0b5c2ae85430ad216142ca84a30d261edc5e88a4f17b22d247ee84fb034e33640058b7d08f60cd415d42d7805e337c003830b060200bc14e854d032e0a5415681e7029e0b5c66c80f30ade409c02a87b71fba002c8158c8085af001c1858301005e0a740cb8295029e2d24349861d05ae0ea454142d78d2e053c5a58201168e2cd427b8331244e3aaa156c02f19b9079e0a78197005e079c1198cd7052a336415682b9838e3302156c54d112a409a14ac69909ca1a5c274866d0fc20e820f3cf93032f00bc0f3819719ba0f2c60b4197805e079c0cb808d1982001c64a8c170a3632b20cbc02f042a001c0f381dd032e293c02f83070616180c33c82d1146a28ec12cc319228e47220cbc02f000e079c02f8301061619b41d0819704b209ce235829b203d09660038cdd192a330460b8cad19ae15c403090f7087a33842f28cde83cf00bc00381d9042a021c180830b03ce04440398d67053602640259365145e1b944c541e7805e001c0ec8215060e1a5c18582cf029e28d452881e7149a28ec30e930d0632090e40386db23a1053e017814e8467001c64a41e78d2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc140a7430186020ea20c8c15103211b1e277911e857b0ce415e4079867201e2360c31d24e9065e19c81968d1309548ca467b86264122327c0071c55053e186814e82331aec08c459589fe0eb435a436384de18021a7c0c5231105362da864f02b6055c1a7821b1e7a05340ab821b015620ac89387050ff2056c79e80c509523dbc4958c9d0c061c043bb92a10f46243449280170052043c1d0891d099211cc1b187951229053625480ab055205341978fc0829b0aa40ab88c10a86449c4578705029a1fe47b788c6869f16d4327867b0b52056c0ab82a90d1246bc87280ab0fee085c1a783270b2a12a2344c32f055219f62d483928cf716a433d80ab235e20aa33dc5a90c9e056c0ab8217064e20ac2a388d28ccb4a843a84543862e150a327c88d026e216412a85b5110500ee01d8fd71fb5154e0ac8553038e06f474c41c59a7606ec0e28d428c8f0c5c90c464586620cbc46544a98952234a311c4f3064a0d2c90c8e751f923f2c3a881030c0612bc25886fd1e8211cc430912706de37a4433414d89520aa428f814d05a236ec4be85758dfa1e8c1d0414d8a3e0cec25482a902b205743278561029a0b6419481110aea1eac311828f0ea1188e18b815706920d3417892a10dea04241d0926f0262071443845758e0a36ea254c2a902ae23a425485750f461eac36d882311e6158495083288aeb15d41d0851f11c915d6467832d062e129c8e883931f82180c3a887570b5202ac37e874d1e72040c2ba88db09de497c1b7830b11ae239425891188aeb0c5c0ab825b0a862212254c8e905520c5c4778623119e0cb425484c10ae9188e47782a911d2055c260934911e607fc472856122320ca495087a289530c5c0ab8349094e0e4c7e0875104064a84254461f82ba055c85445fb85461a2414d45998d0619ec15044e9853a1e5c14d42a989d2213418c8847055220fc25987ab0db60d2419785b510350aa6274884d108e13049a48853055207fc41242a989d2213442384c10cc61d5c3a682a889d3211c2cc88530bf6209427484b50a3e20fa274c3310632056c0ab911b076a00d43d584e90b521b6c79e9325103d17ee27b83310cc6414c3a785a90ff646a43554599908e007c01486bb0686443c807918d049a209441f8117096a38643418e2289d313a440b45918bca086a29acf79096513a612b81371025106e345929485f31a1c94a428f8dfa36ea0a6c15902ba0cf49524137826e4a540a6852f0a820b6c16f861a829b4a5409b8603029a0a3c18c841b05c2213417c8902894f48541a4441ba52a04dc301814d051e14bc2a085910c350a3e495888d10560b8416f832111a623d46dd810904be49b20a6c1370c064a5429785410cda186c16d828f02990be690a91d0829b053447a8561124a24c4155c4c12015053618c8561029a205c44f8277115105360a691d10ea23d049974277898200aa11ac4bb0c5e19da0a6c8fd098213a209bc137029a08d42cc80170052055c2da889f11d2211c08788c1021204e4197825303ca379c6fb834504ee3f9211ac14d026e17ec94a815705b616d444f88fd108e23048b283150272094c0f2834d0e9e1d4437e8393224e1d0c2d48205046a393a0ffc33b02b2057409290ba829b17ec94a801700520534172810f06520cec2b08f630d7a31e40ff84a6829b16d417c81370bf64a540dc82db0a6a16d418c83490eae1d340a684c10553142c27a8838829b0d243ab874d029a130428584f5113105361a487570e9a3f043a886fd1e721d3c1c980ad007212cc09c8159029a055c2d4880f03fa08147148e4f0e8603d430f82a9055608d47038e4d101222f420d8fbd09321304761461f91f213042fec4f50a1508d60ac81571c52150415482ab1c0e39340a2900d1b9208d472442f9826e17ec94a8159029a055c4528811062a16d442688c70272094c0f2832f068a1d3c3a886fd1e823ce40a18dbb020e041405688ef05b6240c82991c90e8616c42d682050bee187a09bc5fb252a2234495815902ae16d4492882b1166130417c82db11a636ec08486ff0dee04dc04381da85f324ac26088f505f21d342fe42f9866607941908139101605640a681570fee0be4872826304c216c42d685fd0f461bf40a0932d101e00e405682050c3f064471445fd8a1613d448a45fba52a0b8416f8591111a234c47a831b04be20ac09c8dbb069e16d445981e506660be22dac15902b60cfc2ac424782b2056c1a085df048d16661898315110916566dd881a8b234a5417083290ac205640ad815d02ae076c04b8001061e0cac19f853d0a6e414c2d4901a8b1f1a0c88745759f9213d446f456986de4d1c7e845618d2e0d0c7b144e9920e23f4015882489bf3adc70882af1d1d07fe29785410c36137c274801702ae00946548cd503fe08046238d2321da11d2041c15902ae020c64981bd1955020e0ac80828ab30384122455382b2055c43445519cb23acc0ff8d908a8f49ac87245459bbe1b643f74543a54249ca29ac32d065e22ba290c63b0f59147e0ac815d0676049432a82d88a37128c252861d022239b2288c7f90db64c92255c4ff25190e2e1c5834c895322943048884894f22140848816892703cc7da44918bbe1ae2046c24b011a091223dc24b2482058a234c23f23fd114e1338f18887b07448f04417865e094c96341ad835a) (ReplayFast.packedGroup 6 0x465c217427985de0d5c1ac81390e921fb4192848f04f219c434e448f85de04e41ac835506ae123a2b0c4fb24851446280805f02950bbe177884885f7144495942f780d617a2177c561098212d4427884105de1f2442a42ef8ac212d442084c1109e12fc41884f710760bdc21984f705de16a42f485c3260220b217bc4490ac212bc1ac8357106a0bec92586030c2e040c410831f0d3a1fb43f987490e720bdc13f46e7896a25ea1fdc3190dce472205bc0b70cc50bbe1a9835906ae0fec3bb87f505de1a7a379c33106321b76921836920a5191627e896a8c8313fc224834300be452c0a58623a56e12b426383bc8c3f0d0c32f91d48b6b13d44b2459f9f9a094c95f456989ea25ca2b0c82d109215a427b85608ad3215441d884909ea142c2b48841109213d4416835506ae1e843d587790db6167c2e185b5085d167e27f91c70b3d16d606592110b3f198c413459581ba03640124569905a212427985618632158229ac5351edd15861ac835710de0bcc704455383160ada2a6c3e50051150672f91fe84f30d641aa82788a7b46e42144537a4fa0e4a297c317202636ea28fc751104512a6092865f256d124e37e9182890f099c8eb420f86de083c301913b268e16a43798fd084f309e43c584868837180c34f85a922750eb604b90fa85f748cc41a42f989822ec2154c4c126110a561e183b71e110a360b591dc84f30d5c1ac8746842f0c4c08492050279083e277919b193a040c3fb91e9210507fe385903e83cf07c405441dd84ce4b620d1c0e10491065e13c81678e1a059a0c1c1d10e11038e2ad859f0051005e00b80e282c7005c2ca415d802e124a0adc0170759056600b829482af005c4174019802e00620a6c01703cd04de00b81dc8233005c0d140f3802e065a050c01702c5020e00b811880f7005c0794079802e0282038c01700f501b600b807880d7005c0384065802e01b202fc01700d500be00b8064805b005c02f4029802e00ba012c0170059007e1078182802f106c0ff801f010605343438553004a0b7409b815702b2350400b802901d612a4087854d0a3e09e40014083826e055c0a681591a82106c0dc82e901d603b4041815b069a22320adc41b026e06e41748157029a05646a080ed010614f429785410a6e228c45284c1010e07fc3a986f7026a044420386bc8107056c0ab8f52803f04dc0ab814d02b235040ae80eb026e055c0a681591a82007c20d81b901060ba4076801701320e9401282a703fe056c89e92110e36000c2a986bd0f3a1a8c35785e50ac208143208d8a82bb04dc0ab814d02b2350400f841b037203b40ff86bb0d0e1a2c0fc85b5002e026429e852f0f2a085c2f44025804a05362da82f8804b106c09b81b905ce07fc35d82e30a7a14dc0ac815b02ae350407580ed004a0bec14682452036106c09b81b905ce07fc0ab81591a82007c00b8099029a1a2c29e852f24ee1702012c13702ae07fc20d81b905ce05646a0801f01da005c04c86bb0c460534343868b05c614f4297815d0546040c01282178ad21702012c14d026e06e41548325003e005c0ab81591a8202648c592190049053609b81b908360b8c0ac815b02ae07e4193814d2572085a2b0c13702b2055c72381bd1d29106e09b815902ae0d6a17cc41b05f1154e09b815902ae392c0de8e968a9b04dc0ac81571bce06f46f8441b826e095c0a642f9826e22cc128814c804b14f42978017004a170406487a9111a1eec6c44247825604bc69a41ff8aa604de3e781ff05f20aa420d8df9026e055c727852f0a82186c3f184a8826f091c09b815b02ae3cf47aa86dd0c3d106e0ab8017048e04dc154815b0052043c79e87331ea907fe17c801700521af40ff841b0ac20a3408741ff85f2091c09b852f002e15040ab86bd0c8a0d3c2b0837f064e186c20d82e503fe410c239441ba52a091a17cc247026e1f840ab801704361f3c297815903b6025c07585bf06fe0be46c68ecb0a9a0fd475f42f9848e056c09b87e11eaa005c014810f08360be4239454d8f9e091c09b81f902ae36347278dcb0a9a1eca3f1c2791dad1f86123815902ae03b40ed47cf848e04dc0fc814c8f8719348a547bf866e3d1a322c15902ae41c2311c6230b6a1912311c931066e16d4459424790ba21d43df887d048e16d442d8813065e188c27a886c8f7f217443a833109ee1f0c3df86231025091e0a68253048e216a311c7c310b2096c43383191cea188c90c8fc90c0621c408184af23991f0e18c815703f205341a587512542204a3dfc85910ba094c2da885a8f7716cc48647b3813a00ea154c2a910551ea6446882b016a24323cec6bd24b20b9a3cdc7bb1a8e070c71d47958a7a14dc2f147699dc20eec776475b8ffa014c239473d9e821a82395c4db262916762f6859d0bdd03960bb821481c70394071802d03ba448238cc1df0092076238bc26d1ed911f602583d308f90ec61d88fea8e2b192413782d28e231124825470f8c121f947b7470b802a00440934709809211f2383c4f724851bc6519899314d6299c2bac5751b751bae0f586d08d9b086c9388410830306040a3468986721a647c6869b03d6091401885bd0601134e18b8fc8892337ec0948d52832f0b740cb43c186661a22107c007041d0d8627b84d286070eec1b042c786060b1a1d4c50107810d061a08490829f)) (q (ReplayFast.packedGroup 6 0x13dc29f487d97622ecc5b682f920150aa61548bde90ef2bd45378af309ea1e721b4c369248507d61f481f490eb0c7c81747959e821e520ddced11d5206ec74348718392393a436c1bd028d1e56732879490d7053434948698bae00a2433c4bf09822c1a431c4c1141d218627a8e04837b071c0de485d9eca15f482d41bd837a3a42020c6970081216e26c905e90b30c24080804e90af13fc8e34855843a17a40f79360894b12944dc428d82d60a340ec87c10945214e0f680a8894b3dbc4d441b7836e1292427c1db26a63e3a426c14d0d19212e74c81bd1c9d21262f6859d0bc509fe12f810904fd211e1e583bf1aad21062608bbe907f05e48af483b85c23eba41cc1ef1b591f9e30c87e6906b11242518081209d20c62608bec905f0ddc81e482d86620cbc58c482b865a0cbc573482989ea0f8c219842a8f2f48d43cb924c904f1124412c4c9209519c627f8670818f0dec0638410877b12541de48218b9e277a3f2cd6500960e9a05fc7e5017e00920dfce9d037e3aba40fc5ef0d5e17a21ded14b077a101a210c21b043a073c21045b9819a20420b1c3430b7216f40ad8163103717948a54817809e0872409c2550699121e16e84869023099c16c47e58fca0092405c6850d160a7a143c007050d0e3e181838f1dfd2026091805f009e02a23f9cb411ede2efa14ac29510951f9e1bc93448fcb013c49d47e3895e4ada3f0c26d059d1f7618c930a8fb3177c7dd47cf8c5240446b447bb8c3a48f412440fd81fa09123d9c61d056d1ebe8f288008f5b3cec6d7470d865e1c32365c6cb0eed1ea627a8bac8f3b14347bc8fcc8f2b1bf479f479389fa490a3c5c331065a2e423c3c54f0f0b182c3ec871a8f071a647d946438be6190c3c9871a832301ec887400980120642007c009001d1dde00487868e6700243d745258012149238dc0090f091b2e00486ca8d8b0024362471383da04da387c5bf0bdd11ee19f85bf064e07ac897877d22c60c04063806b233e11ea2ffc4cd227517862df918a859307ac19f86970a06445c1a085df0bc20c3c7b585ff0592199a386c32d15d11c2619987ac8d4b1724352857908511b9e898916705b6461a369d19f1e9a049a322cac704b62f9231fc36f0b6b133c989458389821c3a2b4c5c32215106e20d869c8a83099c7124523963a3dbc56d435589820d5228ec18b04aa3a3a274c32702d6099c274450582d64a82177c7510cc503f607e82ee86b3173c921435786620c546ef82531e750d563698f6e85df01fc09342438866173c980421f8632090c6b841598df61fb440790e4801b13bc0ab837b210500261aa815909821414004892d06aa12bc00682ef02b204e41ac835712de13d425489051fa6087a28bc5830c89141600481590dce0d56177815902720d641ab8e09001a0bbc0ac84f50a2e245c192835511f6474419687510eae414c12c8fc10dfa3d043a685a90c0602ac8ff850f020637a44a7925f1f620de41bd83e509af0f9c217c15b0c810d5600683538cbe04941e0400d85de135c499831702b204e41ac8357001a258428284d70ad20562006c4d702b215a4177815902720d641ab8e09095e0032004c4d705de056409c835906ae00244b984f50e9238243d084af077200344b040098012140c177815902720d4c1ac835506ae1aec88a80830bb6443c3898f250b86187432285170a3a3c24704842f06ea12fc4a0451d922e198c47d45178b6a0562282c74909571bec3d087ed224e37a4286400d85de0c9409c835906ae1d242a086fb0fda040c8938c9d0d3e02ac30185a91cdd002617781590eae1d341d0874f02720d641ab874909ea259428e866d0a46056417787570e9a0e8426b85170ea21bf46dd8f41193a182c3e987dd0c7e42e41ab83590e9e04e43a484f5001a002432684ab099205140698ddb0a0a375a2dac4f30b69093612680288d6b185c91a451f8b8617b226bc15909ee0bbc1ac835720661e8c28681391c12135c382851f074213046dd84bf123e24b446a89090c2e48d435a890e8a3f0564177835906ae40cc28f46b58866245a26bc2ef02b204e41ac835709ee135a322cf891f7a123e03e8406889f05343474159924e0bbc0ac898302720d641ab82d111d6113c247462383e204da2a0c2ef02720d641ab8540889f19143a44279867a196435c424d889e45e210fc53b05dd056613c897705de249c12684491ebe23ac19286b50692129c7e083930ea2180c05585a90dfa47fc081821f229645e42ed85d700520f0408f812302b2256c12d915b11410f068a584490a06188c203421f8e12230c177892704f225dc12683250d6a0d243a886fd23fe040c1c985a91f8202ac25386031ebe23ac247873b0c3a197c47f9187043e101c97d80cb01d616541e0887702e2076a10fc61d08920bbc0888499056e42fc0c5895b10ee096c10f88a08e13249c126827912ee0bbc7af88eb091e1cec281834101c2177c30e865f080e09248b588fe8d6b09e44bb8503124e0cbc19688c311fe19c632f8340891f0bbc19286fb0e9e1fb497a8349069a1a7c055832f040616a424788c284f309344b5892705de0c9409c835906ae13e43a482790e9e044420380e11fc6230a126c96b0686140c4bf91150b861aec35a824d0c3a10bc4bb448f8efa2282217c2ef02720d641aa835709f21e0c24786d70222) (ReplayFast.packedGroup 6 0x377c0a09127193a1a7c5d58107020a181c3028353112a2dac54d833303ca02b410185ad001208e421182368a3f10cc4ef8bb104b63d7c54e8b39112a1af428f488389823b3a28fcaf517660cdc17c851f1d9d1f768338aa48c8716ac2d786428d9732742f980b3a24e439405980af0b5616bc36547779326269c4ec89cb239205ac1708267064e47f23b0c7ab0db63f8a3a2c1ed03de0faa38bc32725421e540b582e68e23283c567825b17d9142655289e704b62eaa154d06702fe35a455241bda0ce36ec540417fa64e2732013c17f004e06f41548b11066213dc18c850d10c21eac58786db264a198c56b848715c90aa619782a917c21f7427b831904aa094c286886114a62acc3d187ab17be3d0436d92b323924c942d486031b662d32154c4f5055214343d087ab0ff61b6c6ef83f315750aa627a832f0a1a1e843d187ab0ff61b6c6ef8813264a29645aa816b254227ea0dec02702fe06f458484f50a1a1eac36d866304870d4c57241bd804e05fc0de82431566094c3e482a884870cbc27a831910c20cbc7e582530f922ae20dec02702fe224c19781bd09ea27cc15f8891169906f619787610a19009e0bf84790eee009c0de888f09ea0ee43d18f41048614167e68994848713d41dc87a31e821bf43d087790ff60f8c8338f3914fa22040829301259e40cc35292b30b8a17e40f4c745110d06f618c832f10c206f443b81e91406267c12987dc83d30cbc20b82bf15862a143ee92cf04aa187450b84c9107506f6197831910c213d412183b91f961eac12986db159e198c26487111531009e3bb81bd004e13d41dc87ab0db607a442189ba83d313d41dc87ab0db61e8c7a086fd0f420f8c0fc847902720c5c79c92f51b76040c08280af2566472433187490b5617d43a281e904ca1d0c4118e9315c20494908871701ba14220dec32f110606f450183190fba13dc43082550a1a28044c687a30f563d0436d92b323924c942d486031b66270a0dec32f057e14142aa850d0a1e13dc2578b5d090e2e2c3318fc107261d443aa80ab0b521bf438e91bd1e7229840d8812f04aa06f48e14505865e0c5c43082bf17f22d6c3ee84f704aa143452f85050f45220e19784f504860ee43d187ab1e821b6c40993251fc2264c4e583192566472443085a90c0636cc50747c3864e1e523bbc7770f86220c447ca7504b626ca441c4f507721e843d187ab0ef21bf436d88830f02419c3318a6c8f870c6419787c310c21f2443bcac104b628023e1c32f09ea4cec1dc477791261ddc3e189b306a620ac15f889115b11f0e3e4832f0f86280418c886189824b323e1c32f11260c5c15f8fe30eae1d3428784c111222d6a3bbc4f507721e843bc88830f561b6c3d186fd0eee1e046dd88930a76224456847818cc626aa3bbc4f5077219363d586db065e453a013c9b3163213dc013850c8aab1eac18b914487ff15543d5417f82fe19b41ff8af51226277c3e48bb309ee0cdc7e191110a1a171c2e587a30dfa3d046dd8c9d21ca153c2f987848a133d0487285a9254200b41938177102d0ffe0bf83ff09ea11e457988b1135a0f8c09c87c915fa0ee43d087a30ff61de43a486fd1e821a948ff8c9d21ca04142fa854f0b5612a63a2877687ff05fc1ff84a9095e11248258b6b0f922eac2e78660895313d428487a10ff61f2444743ff8cda11e41ff84a9031f0f8c27a83b90f421e8c3fd86fd1e82377c4f3813921ca32748ff8dbb0e9216bc2fa8105031d12a625783e309ea140432687c30b860ee43d0877908520e0411043ff87c613d428084790a121e843fd877907fe112426485cd13ce0f8c33684a88b9b0cdc2e786ad0852187474444a989ea1e0409c85090f463d0437e91ff2682439470481050bea153c0c743ff89ea14243d0877907c6140432687c30b8610a41c0844920e505fe0bf8ba31762277c17c825b1ebe143c54e8b390f460c9c22486fd1e82449c8ff90e50156040c2d488912542087443e8177024a484406e885882ff13d40bf8af313ba242c5d48f5f0a1a130459b87a10f464d043fd87250dfa3d0430386051bbe449c8ff90e5175602ac083810506a62dac19988911536079405682030b5a002411b8239019e1734365417f89ea11e41f1817f11622bec4d684c102721e0443b83b92682382456987a10f46181c30287fb0ef21bf47a0912723fe439405581050b56224439a8afd0d4a1c6a0bfc47902fe12a426089e507fe2a8a254c3e309ea14243d087a30ef21bf47a092d7265604e419290670286050444580b3015e041434f8e090d3a16ac2d786050e6a1c6c00785cd019e21820bfc3e309ea11e40bf83b90f421e8c3fd86fd1e82377c3f989e7125e2efc420813921ca327489391ff1c1216a42d585af0c0a02ac08291bd0e6a29142c5871a82ff224c446815f02fe12bc26084a913ca2dcc4488767167d05fe449888d09ea14243d087a30ef21bf47a08883230e2254172889702fe449a44bc9e51ede26fa0bfcdbb016602bc59f8b2723fe439464e85ab0b5e04141fc860500123a7c0bf8e9a912b2244449c343018202ec074851091230c9c0b1888d043a05dc0bc81ed03de10ba441c501238e48442e18882911f377c5d5487f90fe279a1f9c31507e522360b1821a8b3f0c642cf48878b5e1dda442c02d0439220e065886090ff27344f2853f8982))) (q (q (ReplayFast.packedGroup 6 0x384908833f242e047c09180b706324cfc0f484f507724d3445a41e990fe2b0a07bc02701c2484419f9217023e048c05b80f70866229a07bc02701c2484419f9217023e048c05b84790a12229c27b83e307721e743d087a311162a344cd87fb0ef21bf47a090330cc20cd419286a90d4a47fc34f85f90b8a03dc0f440b781c20cfc0f58f8d005a48a42e18f550a7e02dc27b833126021aac21b880701de1b6c04b8230816f21f4196851b09ea02dc1dc487d93b22e2c59984f50ef60ee229fc1eb1eaa207429f82b310ef025c077481d91462ecc2a1c7a30a4114fe27b86610a1a27343bd8b2688bf009c19f80e1242e048c08f92110a7e117c21985430632207443b887d10ff096c501487d89ee0cc441f481d958613dc198883f1581150e219843701c20cfc0f5802d048a48a4077809703062ddc2a189ea88bf1af440e831908be21f438884c110c2143c19687a30dfa172243ec4f70f39117e22f8acf15320cb4430445f89ee0cc428688610f56117c54b481d81c20cfc0f5802d24523d541728eee8a7f009c07092110a7e207412d887e8a7f0cfc07092170246047c908853f103b10cc43e453f903a2a94551853f15192076070833f03d63e34016922910fa170c7aa84f5077220743d18661114522de2ee923e916b1e7454c48b38bba17b2457c09703bd22ae2b49242915316a4959443f85ba10fa453ca9d04b6277a452cfcd1331228e37e89e71b763d9c1938b40903b2dcc4e6881d164d1f763ee89e689570c9425548a19b76419c545489f9b762cca44dc5730d952266199818b2589141e25f89f0897b12f4283489589ea2b0a104d067016a0822447c09303b509be219826e911b49f4872488795ae36ec4d848859e8249f434f42ab97be0aac5bf4855898226923e7cfcd14f51ece2de915a8eff16f42f7426f97f23dbc5ae41a585a60b54184826d04de069c0d2807111091cce7a08b2513763f347b78a7d0f2a2b8236fc619021a491a316c09301dd172e4d5906714d917264ec9067153106de0db84a28a4313d41dc44a991262232253c3350f9d007e2af801e877b125c1de427f863a09fa143c297050d106619a8418892707ac2ea447d83a611f2109c1d304250c2e192830a88770c5c2534419822e14821cbc9e904ee2f22146c32f065a2b92118d3250cc62ca2089c31510dd009e1468397004e044c5e084bf04622c2419787c9267a2f82146c397004e08c45ef8113178212fc584832f06324d24829834917c21d3c3a883530e4a1cec37e8f4116fe3dbc8e48b4d0a9e181444a89f315663f048ff81e504a616b405680b1020a00247c382390196170c203914b02221eca013c397004e044c118843508322bfc19785010f922f246ef8357100e2a9c36d932510262d0c52384490992121c170828c883308c41cb8113004e10d457f832f09ea1e345e343978462009c21b811308662c04197905307ee3f044f5436986320d62131c32f0f19090e1b482fa823349f495941138dbe08c4013811309960e943e4882d02322c244a68be1063213dc21d877f0892412c5bf866304b2490c829874f0a9e172c2e387fb0e6618cc98641198f9213d418c811913620d644fd411989ea20b423c8139057e046445b8b1115ae124c2438a7315ca198c12c8fc120a6490c1a8874f0ea2153c0fe85ad0832172408287430e8e098c254411989ea20b415f811906b22d5208cc617099611248258139105a0d242538fc120a61d3c3a8854f015616a43fd87250dfa377c79c8b870206041c082847306ee046455d81e504a602b42d6874304c6221a08cc4cb064e046442a821d072e0ea402741138dbe08c4089882d0632090c5ef8be109ee20fa121c319105a13d441f8b0f06b22fb2089c6df074a08c4013824317be2c244a6832f0632414c1a4874f0ea20d4c39d86fd1e822dfc8e48f6f0c0a181c5a689f31f823ce40838105112a10ec559877f015a16b439986c5001218b408982b684871b7c1188027111e0cbc1968242911f13d4447878d13f1223e27a8139062e0afc41f8b5306a622545c28ab920a63f042d885ad016202b45878fe30e9e079412987250e86098c130888780123e1c2118238907f1304437482d865e0cc4588482b865e1cb618b886e8dbf009c118872d08661f2441686df14060c6436ec4f70db91b7e21987c9105a1b7a396c027086608c4396882d0dbe280408d8a028e5b10cc3968a011366167c260832f133e414c44983f7098e0d4c44882e51b1d1cb621986df06a620aa36fcfc107ee0e4a2d2c7c70ea1147e18b87c7065e1cb228dca03057e2d72118c02704620ace1598ba3086a2e5a159c43708662e6211bc3250dbe1e8a118c027046e1f24265823115e62e8c4ee8bab09ea04e419283370b9e377c3ff88030dfa3d043938dbb0282449c64e869f08922cdc08381050a9e412c2498b6b1536079405682030b5a1cc411c8263001108c626587c90a0210cc57a89df176604e4192825b09ee0cdc54e844920962db42498b391b76097c37d87050e860acc28d87fb0ff218741cb87c10d5637a41d48227046200b46c14493899647ec1938119072a01c441f85e90052170c2d286ab043a124c3ff411988921f242808e510946047c0918119005a215211bc0270a3e2bcc5d189dd175213d41928f5f0982142c59b87a10f461fec39286fd1e82) (ReplayFast.packedGroup 6 0x210c3a887571e821d341dc81bc8a1329dc12d89b48957167c4d040f18e2603c2121c243000e009c17a84f70956210c3a787510eae1d34286833109ee1fec35585c30f8e21ec4da44ab866213dc421874f0ea21d5c3fd874d261a1aac88d850d0b8612bc30e811b095614243e3883b131d142619882550ee20d92255c7c7140d090e003802704860bd625a9348848712ac2198b57066213dc189824284f70bd413d44ab866213dc967850d260215cc3d187ab1e821b6c94c88e306321e34331869f0c861a72216c3310485005e16f819f0e32005c2ea862324450e5e0cf87bb24750bae36286ec855348b436941dd8b86068a0decfcd157905fe2198bac82fb3f3454e4007804e001c0be817f200a279c4f084b50a161e843d18f4126561de43fd80e1067e3e344ef85c307c610cc355885108520bcc240874882ff40140ee82a9074212d43d087a30ff61bf40de87dd1b4205fc16e82670dfa419c3bc87fb02720c940a180350f8e38941f882ff0e921ac42e18a9d10a2120421442a9953e419c37e87a307722eb20eec0e1067e40140f58f8d103a170c15483a1096a1e843d18ecf0ff61de437e82eb10a236ec0a08637020a07747a086fd11a22ce436587c707c60e1c21442a992362eb425583e308660ee43fd87790d4a10a421687a310a201a437e8f410d9604148ff417d800e009c0be90052592279c4f089e50a160cfc07087a10f461fec7a087990b863e34995417d800e009c19f80e1200a4b2428587a30dfa36ec0be87dd168207ac0ee8f8c82fb4014964850b0f461bf48338dbb0f4a1b543d087fb01c20cfc0be839725ae06f415486271cce1e6413382eb0b8605040a186b11ff6040c05582ff0cee180c15185e925c603ba1cbc1eb1f1a170c3cc8b3f03bb44bc193818fa2c601aa0becbb716762a7c805912f064e07ac7c68b6f0f0601aa003c027000e279c4f089ad096a022619b88211d9d001e0138007027205f40c78bb909e60e8425a87a10f461e9439d86fd1e821bdc6dd8afd125e2dd43ee8b41022e0c9489391ff0d3e4a840b5810507e229143a4818b088604d415b80890c7a02ca0c7c027000e05f40c783a10f421fec6d08ae31bbe2db20c7c027031e001a0bec17d17720e8419285090f461bf47a08dbb23fe1a745a081030c060b740ee417d8cda063c1d084b50f421e8c3fd86fd1e8236ec833817d064a222c53780350d3a4a6c2d585af05ef18c411bc6370f0905f611b817d15a508de6ef817d1671063e3368af7031e2eb20bec2dd0f85001e013800702fa279426082f713cd05f60138007046e05f426082f7086e12cc3d087a30ff61bf4154417d82fa1c4211bc23709820bdc5dc84b30f463d0438b87f285ef13dc805850b0f421fec5b791eb15c508de5df817d89ee05f428687a10ff62edc6d08b72800f009c003823705ee0e5c21b84b30f461bf43ee443784b62b221cbc4c109ee142c3d087a30ff61bf48338a9f23d629ba17bc64507421e8c37e92d6800f009c003823793ce13dc4f284c10a161e843fd89e123d626b2003c33b027208dc5df84c11772401449784b30a6a0c943d18b410dfa3d049508267064e1e5489391ff0d3e1a74003816b02ee0c3c148810507e2181452282b383da382409b844110b2016c2c580b2851f13cc27a8bf2846f13dc11b84c10a161e843d187fb1e820a3c17583370d7a2bdc34f85690f310a3e27b84c10a161e843fd88831cce322c5d6423789ee05f411b833715f505f6964817c846f3f0c57d85cf176105f611b850a82eb1d3c0ac9224816f36ec59b4027804e05d43ec80b701c248440be8bab13f62e1c18c832d23a2414c21d82bf0ea216a43018b550dfa13248fd8f3917c2040c27a847310de12fc5e4837505ed05f627b86f302f907ee19886dc82fb13dc19f80e1242e048c08f921113ba2dac19a84c9051e2a6c1cb850d056607ec59b91fb02fa1944250930707aa025c1ba814f245105f68fd86170992112419f80e1242e048c90885011076128c346872b24520e540d181f1029e1794288817d22bd07ee19281391b76097c37d870524de1d0c3fc81fb21c90e5e264844901c248445b58335067e485c28087a10f461fec37e86ab0d5236ec2e1861d166e068c41d872a851f2dac19a84f703d63e3401692290b863d543558b37051e1ffa155c4f5107d05d601380b705560cfc07081752422485c5d589fb10622e1c088832d0a763f043a980ab0dee4abc07742ab804e02dc15580e1242213dc35186bd072e142c2608ab913f22ea419083311156414a1cbc7ab0db60e5c260900b16d6208c4e743978f561b6c3d186fd25ae208c4fc42ab8b8a1a8c01380b7067e038490892170556047c0918435086e2e5c1cb8bc68b8b009c0f580b701c21ac490885c3260219845b5453f8b5a1e1228dcb2b1b76273a22fc9f91b762d4a21bc1eb005a21dc91443ff933e14ec54842319582269454b84f507fe0ee205bc0b7004e05d628083410cb6195c2ef86710f920cfc07082490d62101c81087eb06120bfc0a7805f02ea024c0f082e5021a4b6a0cdc17103c103de27a84f7176502de1188433086e03dc01380e124220cfc90b811f0246117c05b81e90632146c0cd928a8a3713dc0138319067e038490b811124222a44921934f0b8612bc0d190210312144433d8a85105e2aa2118c0f7004e)) (q (ReplayFast.packedGroup 6 0x41402e823109e6142c3d586db0f461bf483387a50daa3d043d087890a060d04154861d07fe222433b80e10c0a101c059811109190aa628182a88463140c11882a981c2177c1a083f9080d017625a84f30a161e8c37e8f39020a419c09c87a50dee3d043d087890ef21f3c53a888107c647243a38605055202cc09a8829091a017431586ca82db140c0b684f507721e8c3d58f410db60ac428480e1080e3f342b985df06820fe61248ffb0fd50ac618c832f095620fc32241bf86861a5c0df41a58c7a10a208cc027000e02bc0d282b109e602bc25a850b000e1aec3d18f4102310e1e197932485630e1c1588006870f009c00380af034a13cc25a850b0f463d043d586db070a0e1c3c0822b09490e1e27984b50a161e8c950838706021c5a1c3c4b509e604e428587a31e824acc37e92f507e238242218f39020a36ec3e387a50dee1e843c4877915b222b415480b3026a1234214882900ba226a1c2c4f3096a0b26326850a834b09bc15881a5086627f428f8b12834b069427a8bf116260c641978860834b14343d187ab0db6453c7a0832f0e1a26d417a852282fb045c3178708815f02bc0038027034a13cc25a850b0f463d047e684f3096a142c3d18f410dfa1e843c487791116266c09c90e523fe449c3e383f1020a38240be8443055202cc29e848c81670e1c1c280b2855304442418407019620a20d2ca9f13c2069483341bd8a4205b655e825b13f902be0b681bd015d06fe0f580e10552101a0dec007004e09bc0de84f3096a142c3d286f70f460c9c164918707f2045c21b8433037e04d404386e6837f0b9c21081bf026910de38b89de88431c5c4c443f98e2e27320dec9e1175a13d41dc87a30e2e4a840bc8082815f05b40038027056206f4057826f8d761dfc04140af89e612d428587a50daa1bdc3d18f410dfa1e8439d889704de2c9c59f8ad3022e461411a862f21ca449c30281350066041430382b70b5602bc004416d82da001c115c22b060305ac180422b8d2e0c9c89e81ed067a099c8d683f90546184430c822b00f6176c8a543f9821a042c09b8595080d0c0634b8327227a07b419e8267235a05e40bb807b026e452c2dc840685eb0cf41938267235a38949508179052601ec17942b181c21baa0dec1bd034b1bf42a18bac82ff03a4203416d800e009c0bf850303d213cc25a850b0f463d0437e826f137e3d0437e87c7193a439495091270c0616a405583f9056205bc0b681a505fa0bcc03d85d70bd10bce8a58e0f05db176c43441a5867a08740f681ef026e01ec21081a485630ba49388edc84df36ec44b417f8a06278459d817f03d31aec792417fa59205fc22341bd93c236ec59d4113896a21ba003c1bd000e009c13781e9056228244ec89a709e612d4196811285630c5c15883a10f461eac37e86db23a21722158c78b224a2b220f4c027000e06f413782b109e612d428587a31e8207a47e689a683d306f4003802704de0ac4003831709e612d428587a30dfa050c0558f39020606f483388a102721e847a087790f8e472434f860307e20fe470482b314fa07a416e801705421ff476e41e98d7a1afc0f487fd05b63bba0f4c0e104ce0cec15182a105fe1ac412285c303d20b0c16084290902120c71342b389e612d417a42b1886e2822137c26f05660bcc27984b50a161e843d5873b0db60ac417689bb13b207ac19f80e1065a045c12291d103123cd2176c3170a161e8c193886f1ece3a4a158c4f3096a142c3d586db0f421cec197881305ea0bb418b89d91326045c1588d7f0312469c50742f58ec2142a179c2b3064e28243c58b91062e47447e0875101563d0434f82f30b523d8458f42f3862e47443a886fd1e72040c3ab874d0eaa1c747a082590f8e1a7c30188610a1e16a45ff812f1b6636dc533815f04aa470a159c2b309e612d428587a30dfa1714196889f13b10ace3c582f484df09bc17984f3096a142c32187a31e82099c15989bb23b20c6434f85a906010ace27984b50a16190c3d186fd04ce0c9c18b814301560acc1ae82670bf228b2159c31709e612d428587a30dfa050c0558267064e0d7415982dd1c490d7619381eb06ba4762159c32709e612d428587a30c861eac36d83170dfa050c1a4832b1e72041408181391e8223243998b2523921a7c950860507e205dc159864e8c870a9c28587ab0db6204c19787a31e8209d40fc872d0eee188e3c68a0e8bf30b6c71242f384ce28241798b1f23b2038434442f385e610cc5f942f3865e0c5c133832710c22ffc16e86171c4a396c3a8881314cd09be31184f3096a142c3d1826f05e610cc3e38a0285e717e427984b50a161e8c37e864309e612d428587ab0db60ce40f587a50dee1e843bc80e110f609142e1858103523e2432889cb14064c941f1842905e638241c1848313e204d4266808707b9194627984b50a161e8c7a086fd0f421de409c8dbb1e7223c45ae810507c610a4704863d870e0e1422180b284df17e431184f3096a142c3d186fd0c863d0435e80e109261bc4137863c8c872b846dd89ba8c7b06e41748eee8c472d8c5048dbb0dfa1e8c2908bf28bf30cbc17a84f3096a171628587ab0db64c947f089ca85eb2d8c15f8a08837b001c17a81bc8b5f0c2417f829e8b171d0c08282438d921c6a0dec243037915ce549853b134106f6003802709ee) (q (ReplayFast.packedGroup 6 0x144402f84ad08a21652318d2fb0b2917e62e787068ba7133420d4151865e0c640a880190ba626944d3899f0b9e3b3c25f84b5133a1ad44d045d3865e094c2908a031cea0d9427a8fc90c0616a425784bf227627c22e5c2e102e64662069c32f04a607941f986470e9e1d4439281050dfa409497a809d0072034a0a8c319003205442b9832f0b9621e4257820f2631172e19787070b9e4cf425784bf041e2aa20a8c3f30eae1d341978253074214840a88bf917fe13d43cb93171f9105461f987570e9a0e8419782530c8e040c29e832f17e6185c89b84f517a612fc7e440d3847208ec0a880d28b93203c95945c5823626ea2dcc11b14f9165e31391128ae713dc44a45218b3e14822a6c78d1401150e32492808a8312bc348453d8c2e48aa290c32f07e6094c3a787571cea0d943fd874d0a41148e277830a8a43153c27b8ddf261a446c28685f3097e182c49e87d6846313cc19682308a3f03142df86cc8a37197432c802f0955143e16f85ef00f21a3a05ac5b3016a40a47e645099e5a179a282ce3d0fd2165c6a444b78b5246920c6c18d0ad608e2255c4111f620de42a64483894a120a0cac2fd032912961e2884687674b541d98d5c890735646b14091812a024401244819e42376442f8f2687370e6c8838bfa848f352c1238de1025a34c222fd2531739110e0808595029510de060915085d71c2c815410f8022043a069c06705d6034a0dac1a7036910ce0b68f968843036c81043ff93ee27fc21889ec87fb095c1298a2887f3055c1c543b9896e36921cfcb23172a062c535439d87ce19021cdc4b909762f521c5c41108260dec1f38024870b0c3c11e82d885eb427416c42b9861209ac04642b382c228e20aacaa1016a278a0a9c15302aa1d0a158c6c9001d0a362d98fcd1fce1fd2145c4f907c610c43d84289864a0ae2119c8ab072506fe0df839a83870a242e941bf846605b20b2d2f302ca0ff20b6c57f1f2609220aec609087504ce0b68dba814f13343af4019814e04cc00c83a10f561b6c3d186fd0f421c9405b81e9000e198c4ee91ff0206445488b808304de170c57991bb1536226451e4019800e006405383a10f561b6c3d18f410dfa12d42798b6b139e4acc05b801903d2001c013872d037e0d32053c133003207a40038027170227d45d2831904b2474430187510dfa050408180a7095e12fc2398bc306ea020a053cb81063247443ab874d014e142a099c019000e009c145828d022e0e843d286d50dee1e843c4873b096a13cc09981350066057411a862f091a0adc30381c282bb2ea40ae89f8851b001c00c802703d202dc14583a10f463d0437e84b509e62dac4e78b8525661cb414e81bf851a203c0df8a8e85172e044fa8be5174a130419680a70e59070e2bd806f076e070c334415d865a1cb205bc019000e05741d087a30f561bf436d80b70cc6146a0cbc557032d0576013800700322e044fa8b4f1b761bf43a88663174901662938058814f13d45ed40598bb6057200cc00703d2009c158801913ba13cc8c789f90f1a0cbc15489b080330acc0f48027000e0ac41d087ab0db61e9437b87a31e821bf4279832521ca0bd400c8059107e0a74197880f055229ca02cd18f15720fcc1548b0e803307a417a8f4121ca1bf489380ab23fe040c25a8007004e2a6c1018205014e00641ae814501d648da00cd18f05163914267835d01ba03640a280eb00324bec02c8594814f0bd47a090e50b521bf489380ab0d2e44f41ae80a70bd10d7620380ef02224aba159c027000e07a415883a10f461bf46dd8b37063213cc8c7845f107e0cbc154888685632e9418c8bdb09ea463c5f2883f065e0aa4585429d89820e2a143c4b5066a18ec8894231896a21e20f4c1e9000e009c18c823113ea27ec27984b5066221ba118c319046213cc1d087a30f561bf47a086db25ea36ec8e8828716aa2e1c959829d17da08fc1cf8aba853b47445c38267015620fc1a6882d04060d7455d4287896a00aa11fc617015d08c64a98be709ee0cc413b82d104622e04331825924860e4c3a7854f0b361fec98686330c721e12118c27717ca0b445a78617066202bc55a81750ff64c3430e8231095e0e72118c33109ee3f2488d80350f461bf440741e983d20e843d18f410dfa1e843fd87ab046212d4003823f04ea242c5d589dd1b4204e419291ff224e439464e8b6b02060414055854f0c060cec16e81bd015e0a8417f8a9b03fa16b41218af3002e03843fe824508e613340c180ee84870cdc94d874b0c6218dc121423f83d20e843d186fd000e02da118c00703d20e843d087a30ff63d045d586bd13ba2ea43cc856921c908260f88024816f02dc4ee41e9800e009c5d241bd85ba15020b6c109047d046619285b303ca0822078c14501dd02be193833b05ba099c73e9265053a46b48d5828700ca03c202ec6170d29001e08c80af000e009c18c805d02da06f427984b50a161e8c3d58f410db647448c788a4837b26847e687f70e9a06f20b6c05d023202bc003802702da0e843d186fd06321eac36d91d10566445c35d918d0b9505b628181bd0f461eac37e86db20ce07a42b9405d823202bc18c8007004e05b427984b50a161e8c3d58f410db647441c2805d0a0a0aa4452405d815e0464013800702da0e1418c84b509e6142c3d586db23a21e8c37e90671e72) (ReplayFast.packedGroup 6 0x7da05bc019016e03c419b85cf1bbe3b3c3ff84af096a12fc277820f06162e6a078c0f1095e12fc1078ba081e313bc19284f50a161e843d187790dfa3d0418591270d3e174c5dc80ab0b522e84209843507060f848d4842881a73d0437e8325224e47fc34f80ab020616a413940b7803202dc19b85cf11063b3c25784bf041e2e7a05bc6bd003213d442083250a161e8c37e8f41224e47fc34f869d0156040c2d4860324be0dbc5d084350e1e2a944078eca813f07a40138bb3016e13dc30b80d3175a0a1c04f8b6d015e2a72069c4ef06161ad43d180d31731027e25a809e816f009c5d986bd064a0cdc5d882f9110615a401a409f866e0794190813922323b3c94d80350f421e8c3d585c70c7616c43a186fd013e090c07a8140804f02dc01389a9016e009c00c831701e22b7c260827715c22b6427a88790a160cb43d187a509de2b4437e8f410dee0a740a18f39256602ac08185a908260d741fc84e7028a4222078c019060a02dc013801915c203c42aa802a81e313bc18587970f462b5425f817e816f03c41978027016e0e744e140b781e20cbc18b82ab022603c41978027016e0c5c2818697107e0d24279875109de2d5c37e8f410dde3ce48e483e507ce040c3018f8102a30dec1bc842e822703c40138113138613d41314113862e03c419782ab01e2009c13b8b5c81e3009c05b811301e2009c18289c8822703c40138113065e0c143208b61096a0e8426987a304a61bf47a08a891e72472406285bf0206180c180411381e20cbc01387970f922d6c5a484f5097e1cb2078c0f1004e272c27b8369138503c60f4802701e20c5c197815109ea0bbc0898b6282a30c5c5ae87070a42170c28a8a8481e3009c277844901e20bbc5b4882502a10bbe18b85f882a311245b48b3309920a2417740f189de2d6c5ae8797061613dc5a287a301a712fc2854027804e03c400c80d30b8a05444da84b304621e8c4d58f410c7a13bc95985a907f20a7606e926682a3171418c861f13560cb441f84f51365034e0a880d3062e19b42aa85fd0f461bf40a180ab0a361c5c14e451b8a36443c8a585db0bca12ac3088e38853b1eac36d853b0f463d0437e8ae914da13cc2e4829c82a3034c18b866d0d7a09dc58f84f309660a743d186fd1e82050c95982030e1e16e2069c6450c3e0d0c34b850109de15f437784af098e0ef41f283e702a21bf47a08f39020647243018f8106f60de406946458cda191435e870e8c8b09dc53e84c1163205fc27a84878f460a7437e8f410b9103c600c802701e226e41828487136a12d427989bb0c870cc443c44878f92121c4dd84f713560cb43c0831910f21d4425784bf1e82114620d89ae81e3009c07884508bfb142c88c84f5162511462288317060a2c7432084b50a161e8c37e8f4102863ce48e492b309de16d605581030c0616a4209918b0b69114622883170aaa05fc3d186fd1e82050c055863d0bfa18f4277833b256616a473d83f90242052a2fec31702fe1e8c37e814301563d0427780dd11520e2a228ce93062e11442aac4af096a12fc1078b0289ab4bec08580ff217d05463a887a30bfa0542228d33b02fd054629d8ae681e3009c078861f0f922bb458b832d09ea054443c40f1804e03c42438b25005605463cb886681e3009c228817f01e2114427a850d086a05442578e93062e0d243a88f4109aa106c58344d5820614f2228ce930aa905fe88d850b09ea2c620a8ce93062e481479c40f1962e2b9c29d85230ea1009e013815081a7056c2284027865e034c078802702fe0e7627a878c82ff1e9c4fe4027865e0c6415580270c860c6430f832f133e27440f283f30f1a0964829874f09aa180c2d4857d0e8648d41de825d073a196c32b849902fe12aa1cec5030d2e1bbc1f383432296383c22885db018612aa078c0d3073a006418b832f055603c2180d18b0b6a3ec2078c503068619142df834f018a10dc8de830101e1191618b832f107e19b419784f3157a10ec82982531f82180c2d486470156462c7d881030b690e760698027073a1adc2ed910f0cae188e01785ee873b034c1ce865b0d5e195c0138573805e17a21cec0d32296179401385030d2e0cbc7e080ab08221bbc1bd839c8a9b2fcc21a8bd281a719b435e80d30e1e07a2069c3190cda034c2a68253134e21549a4454d8cda110c197834b0e9e1fec2a68ddf0c45110e27b84f51405034e18c832f01a6094c2b9883e81a719b435e832f06961d447a0844309ea15cc06985692565110e197883e82a3054422186338032140c1a180c50b7e0d3c8de84370602190c078c633003a462c97d809901e1190e06288908887006418284430c8619041978319134a281c12987d08c87110c19783191402269427a82531f9212bc2be44438886190431b882a8c8313cc27a8bf08c7b047497d4637895e083c96e461f8686484442b861f0cbe049440882db0199110e18b81390a060d0c34b832f09de1bbc22483e70afa12bc41584f51582094c0f281751cea191c3a186030206097423a837b00be110a2bec5030d2e1bbc1f383e508921f9c0ad8641106a0ea4256c10d00190c1604186bb0b7617ba0a8c01902a2031419385bf1bd639ec21b8309060a07bc0f685150bc615f42bf85810bde1af4228800b095a18ce2ca80ef23ce052a256c617089a042c40590be88a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0419085ed081608f40778003005609a4085c1c71095034e34586830bde4b7c017408d867e185c17082dd01c206dc01d82c3245e0c349688fa5221206b40778149011a0344201845a81a313bc9a29347077a1032046c68b01a210142f7404d84ea001c0448617009a0a940a080e1027e00040df80d325f60234042c08f03420212069c0e1116e005c30b833f01fa034c122807f024e113408582a103a203bc0a492a281a7185c17f8277053e49fc88487b503bd013613a800709de022488b8617067e03840db804d02a2034c0a584e1031e1f9c9a2829906de45f40df824b23c6170c035826b24fe458c188818104d24bac25a84bf0a9a1c1c5cd4269851e10d452d8a37046228fa0c0c61d03020a3c96a8ea709624b3c533418f84ea001c04480e1067e185c026815101a64bec10481ad029613840db9117099a06fc0c785bb1e8a00bc15c82a122fa4a7423291e3052a072c147418f89c6216c99191c081a709d40038089067e185c070804d02a2445c0db81bb01fa48bc17f917d04d2486c14f818f0d261ff4818820923ce17fc257807f1a920a3c1c784350a16263406987a2877b112c01743b98ffa11941504165a5e60efc0b2435d8d16163a161c4ef05060a4400f87fd0c6a11d201dc4ef06f60434385925708e900ae436828f005612c46ea8f290b42366c04e8549007500ae5208a67131e12fc015428f8586292a0ddc4f7051d054607082670c7a4924046c1bb00490136277837b021a1b7c0a8804d08ea112c04641b7899206dc11641418c2e0cfc28084c90d6a135400080a102821bba026c37b021a013492f43218d0217ba138c43d01dd04fe170819b10ee025c05e913903be0c840d09069004a0f7409f85ef0bd219fc138806a86431854307839d00d61a1412485e91b8e0f72161ca35050e29420e5c2c3039634fa161c8711a9908b6070833f242e048c08f85110377055c139419b8126066a0c7c16f22ee0c2413591bf0495054618482ff24c904fe04b90ef10ed0226044801881af0cfc0f5912f064e063c43d408984ea001c07083b902a213bc153847b045a46c40448479067e088c25a813f1bba0c840a584e105320ef477b82c304923aa40dd85dd01ae429c1ae934506de06fa1dece2308f23ccc408848521aa3c8a190c63d01c204840ab8273095a04da09fc275000e03841dc8151045a02242798479027e133a0a8c151033d04fe277836f073a112c308847502064b7c30e852b0c7a11ec07091b1067e45d4190814b09c63f4405580ed02ae06a412485c30f3604fa190c7eb21320c821dcc22d04ea001c8d8808908f214cc1d0d2df073b22cc311436980921b8a104c20924510be60f9824a835b17740d642778612044c0a7422d811211e413a8007045a1af20ebd2df0051067e16d922282a3067c2ea812105b604740f8802502e2075c41e40fd861203f2020c44909de01041f2815082830f9c2884089803209d400380e106d208b435e827709ea022431b83250a161e8c37e81410286040c05580ef073a3774795835d00ee0be21cec4cf07a622cc8c590810c2200ba044c08913c108b6070850305521b448d885df0682101c18482ff04921ed42c2807f045a0a8c82c829e86d3038419f92172422048c08f815704e603bc28880930092011c173883d24510be613b82f91f110d766ee8f23083e3caa190d17d048909de5d689fd17e609dc5f8430b81de012c20743018102064a17cc423083e3cc42bf8f2284e707c449d41b7889249820b7c52b0a4e19aa071c0c50bc102be3e081b68113281c08d8a08804f1304243850a800f0224003802715a62bd427a81f715f6130400c89ad0a161e8c121861f230e038a044c007004e2b4c0f4808915ee2bf41438ae3135a2bdc1d087a31e82099c64e90e50c0616a4277863d04860fe416e80af1ce6034a044c50108f226b409c8afd09ee22c419284ef0f2e2bd40008af10dde10d425f83e10a1a4d0401a8e090f421e8c2a785f50ff61de437e830b0d4a47fc35e81050e1e1cd453785ad0e35001e0138089000e0be41828301137e20e428f85bf069e0314949816f04e6135c7d84007800e2cda180c089004e2a040f282f9167213d428183430d2e40bc1828b3f098226fc194813904e6142c1a986ef0f422c9c8d180f084e72cec13983a085f302240138b4103d20cdc1808883167e3b3c25a82f916750c062e78b3885f326fc59c8ddf0a461ffa177c20514fd0aae25f89c08327145c7db914a81130224013863303260a7400c82638c7a055c28d4193a30e07dc00c80e32592064c131827384861e8a131c3a10f52142a121c4ef0dfa3d048ff9127193a16d487240b789ce02da0c9d2c913be266c4f089e5139a13d419184b30c5e045c3d087a30f4a1cec3c48f410dee154c15b83b90d3e461409a8061032616c4019866881c713bc28186970dde15f41f383e5098e0ef412180150022030c086837b07f242042dd861101c6056c2ed85888487017c318840683ef0c1400c417f822e18bc244411382e64b8205bc4ef0c7e11d204fc9df086a276a044c027013e07a404486bd13ca13044f383370e1e266c05b859713c102de4ef8ddf0ffe20147a0874d265e044c301923513b5022605b89e1096a02244f340b783d2279c35a89df13b612fc3e6409f813e009c05b411389ea10d425e40f189d6) (ReplayFast.packedGroup 6 0xc940208027045a030c0778047008a16a401a84af0019009e00a8041064a009c02181fb1675010600380e10032009c021804116c62d04116816901862ccc077832d20a616a402240158032001c05e80430082272c01389c501c209c41168169137e40bc00a80c3137a03bc9a780910555010e00380f7095e006402184ef041e03ec25f810905a2466c301818f089201b4238418f804e2e6a07dc019008603dc257820f09de009c0038041262e12fc0848bd3233611243018f4300db11b402a822c808703dc02084bf008627c427b81bb13b5010e07b8019000e12d40db831f017a12bc1b7841b07160f543fc844d0db6492c9a280fb0c261834035839d008617a42db802f00da0e540c7928b13c106ee18f842c836f0c7c00c84af036e130425f89ef08361fe436d929913c906de0208862831f01044ec89e704be1f7c18984b5097e1d4450481e913e103de07b84f7045e06ec07b81f709ee0cd4003833f050e08140709217022206dc18f80190082142c1dc87a31e8213bc22484c9031e1a72102c87913c107de27b8643139903de0dd804101ee01044f38041063e06ec0fb89d881ef36ec37e87510f46142c27a8b8b0fbe010407b41bb837613dc117800702d2009c0dd820513c106ee11880071b761bf43d1850b02d201040dd4231800e01040138169141108be3bd850a83ef0cb4221886e83d31cdc92692ab2469063e3018306800f01040f481f7000e063c27b822f06260cc494c87510dfa3d046dd8879095e12fc228422f831e13dc02081e903ee001c57a89ad1b761bf43d1850d0a1610d4257820f15e1063e0fb80070082063c57e8b1f13762c646dd82bf09ea1bf474991230f460494592850b0caa1f8a102c3130aed07de02081e9045e13dc003823106264a6492187510b9e1bf47a08dbb03ee0b241028a00846308c402081e9004e13dc28584af097e0a146ef87ff0dfa3d046dd89db063e106a142cbad13be1e5c5cc42318f421e8c3d587fb0dfa1b6c6ef8dbb2532277a117c007063e01040f48027045e0cbc1858387057e283c3a88443141213247a082c90836141a117c04103d203dc4f38bb91b761e5c37e828f263908162e984bf13d507de27b8354831f001c02085751375010601580410a06001c1a085df0c3a07dc00c80270552038443d81a3080e40bc0c481110fd608140c7822c840b4aa459641f78082001c2ef850306820d0c00c802701c202f40d18b3b080e14440c787ea808307dc00c8205045e08c417780db017a03842038499093a13fc34b86ef00824d1c1428f8a85df13fc11780190d2e0d4c37783e700820bbc15f89b91402275c27a82590592180c257934685df0cbc70942858206180c1fd4231840a08bc0138a07057e0cbc1968b1d05522e3a117c01913ca15d45db8797173e12fc2238435176108162608f5f0b063dbc30e87f70e9a142c27884f513be0c2c195832f0d72177c4d941c7a08a47420d3c1a70ca60b520d6c0eb0005063e061862c8237145c887409f8c96482a013c09f096a13cc00c800704e20384015811b0a06177c88b82a9080e0d040d181110c3a062428587a10e760adc5938b31137a009c53f411b8032027c0038271005612d4279811b10ea142c3d186fd1e821a7c2d4818f137e2ce45409127040a02ac11785d3086a2cd20c7c019013e001c138802b10ea12d4279850b0f463d0434f85a90dfa038419f80bd08f208c40c79127015603bc2088e7b008a390c0a58003026e0bba0c7c4b509e6027c00c800704e200ac08d850b0f421fec07089cb132e063c1da839704ae261a08dc019013e001c13884b509e6142c3d18f410f421fec01588750d7a071c34f85a90bd6170c08d8b410f322cfa08dc11b0e0e2da208dc11b004e272a04fc31f096a13cc28587a31e821a7c2d4809f035a1aec2f741ad896a13cc28587ab0db614d42ba809f13ca08c499289d7065e0aa44dc409f896a13cc28587ab0db61e843fd85350aea0c7c00c83b9035a09c4070809f13ce269c118858d13b2005c4c9409f896a13cc28587ab0db61e8c7a087a10ff615d418f827500320a1c94c89cd072e174c04f8284835b0ef44f381ad26490ef694c89ad1bbe277a1dcc9e50aee283a1c5c09121f50b0e3458e4e84e3038419f887b03d603141a782c3092617741388244834b11140d2436182064bfa185d3251e923dba161c5bf069e0a7c062877c828318ec0a0410b82ee042a0bfc4bb02fd0ae6277838a838713bc1fc40b5864602d206fc30903850036008800c810b037c0424045808a497214fc51f0f1d016629880588533001c56e429589fa17320cbc11f1011003600a800c82cf155c0b3403f807e065a13dc27b0527361c1018d7c84f73a0c20a8ecc840f09ec103428f974210d45d9428593361e3c99a898884ef206c887426984be4a0a0e3ca8b15020d8454441b784be129a0d6c32f066226ea0c7c9cb1b4226f20c0cda10db21f7a0a8c6e107b505063d78da0827f118c1dc410b85261d6a06dc5030681034e2648fae817b07c406d83e7017a02a2068d203013102360ab84108113212c0858864809b138c26c80c3061500ee03585ec8057006413a800708f6006413a800709de0fb404491170c2e0cfc02682dd05c203840db803b0586023497d814b0412138427281ad01a611c406887e7050a425c1b7814f24fe)) (q (ReplayFast.packedGroup 6 0x91a15ac3c505370ecc1e592d4851b0f446bd4283a07e09f20e4c819076e0724729427d871e0c0c1af4277853617ec173426187da10a41a883e4849b00841f2420782060fba0f7c62703d30cc48db41978a460cac0bdc2bf0531059609b928f0049058e2448231098e4a44238415b84621224168844c82631f0c3a840bf8e021bfc3918739040d028e0c784ec80db34dc70b812f1bc5014e253844d04b61052004c3430a021f24141814b0222048c08f8009229609dc1a085db0bae461c029806d0146076c04380ed012e0ae42b480bf0aaa45c40fa40bf82621d443a986fd0dee02fc83383d6817f15a48f9820281470b9c051835b01da10a421783fd1b0901b603682e70902028c04380ed084a0ab42b1815b1de5028e0778d490156055c214843507c20a34217406d80da03bc0ef80a30c9e0b92036c08701da012404b806d017e390c20885690ab6056e25781350dee1d4c2aa813182ca096c1eb40bf82e60932036cff10ac6075a029c5010012452c2eb85db04ee0d0c141814b023e048c08887c90952224c0af80ef010e012402780bf032e087427384dd05fa0c4419382e52056014c01481850c02025c3018f970ebe11bc25781350dea1bdc39b875302ca01b429687c707fd01b626d827d03f5014e2b290a280130d0c28082830296047c091849902621adc00484a902c6224c13080530f6605ec2b181e880a700240b184a902621adc1a185010506052c24c865702461f2434b815b00da07bc28880e50b4e014c30d931284c33e8c2b2806c80131f241a185010506052c091811f02621adc24c8fbd02220e9c1e0865b0cae002405884028013196c32b861d04c20024058c157005e0ae2004c32508a213ac25382030a0e0964954832d0986181430381891f820e4c2348249015a02c42d6810500110986192861d0aea0dc40b284eb094e1d3c12c92a9065a1cec0c48fc107260ad412480ad016216b428386050c0e0984004c00906a90dc632d8657005e0dc41b985768aeb1e5c22843c18f920a0c1a1850102960444091811f1f7a126409886b7074e18742ba825b089a11c419683c107260ddc1ba85a90aef01b401243c18aea0c9412d844d08e2112c0fa92a9098606246e082490a290e9e32d86570c3a02341d383d5078215d627a841507ae0c648e292a88783096c225855507821d422adc3a707ae0f043a8825b0aa90f5e20d832b0b3e10521e0cf410dfa0c9483381f5028643943e384c310190e9e201845102ca13ac253875104b21bf48a09310811b00bc046416589d6198c253413186861404141814b09323ef408887c90bbe1abc2eb918702b6059417282e702e612a40ed8087012e0a442f7855b08e6040c09886f70ea60e9c2aa84a507e607da0b2c5d702b6177c35783430a020a0c0a584991f7a059414883d50bde156c9568f1682cb175c0ad85df230e1abc1a185010506052c24c8fbd05220f5c0b242918aba17ba0b2c16503be35241de4283828a0f041a1850101c203743e580eb0f920a0c0ef8d4908520f9429183930b52207a141c0e1230e051407580d901ba0b9417381db05060a440b88f6d004915a628383f904b6112a2aac44d0cc611c22a8c5330d7a00647134481893a1354177851d07710396193830f0422039406084808a9b0c1c0c584d689030bf48e9442b837207e413a816105d23ad2059c0b30855001e003848087ff001c1ff439b800e0e6a22fc00708bd0ff600383fc873f001c1cf4155800e055229ac0070d9d14c600392888a47001c8b24521800e217a28dc0071719145e003889c8a2b001c53c450d800e22fa21cc0070871142e0038bdc8a0f001c5f444ff800e255a262c007098913de0038aea89eb001c4ea44f3800e2cba275c0071705136e0038b7a89af001c5b844d5800e2e4a269c0071729131e0038ac48983001c5f744bf800e2f3a25ec007140912d60038be28967001c5da44b1800e2ff2256c0071245129e0038ba6894b001c5ce449d800e2eea249c00711cd12260038a86890f001c5a84485800e2d7a241c007167911ee0038b6488eb001c5b34471800e2a5222dc007157d11460038ab6889b001c550444b800e2b2a223c00710e511160038a628887001c5184435800e28a2217c007143510b60038a388853001c521441b800e268a20ac00713c5104e0038a0c881b001c4f64405800e2112201c00713ed0fee00389c687f3001c50543ed800e29aa1f2c00713210f860038a54877b001c52643b9800e29a21dac00712d10e5e00389fe872b001c5c44363800e2eba1acc00714b90d560038b0c8657001c4db431f800e2c6a185c00716290c1e0038af885df001c59042c9800e2d62159c00717e90aae0038bbc851f001c5f54287800e3002142c007164508c60038acc845f001c5eb420f800e2f32102c0071289080e0038bc48403001c5ea41fb800e2d1a0fbc007160907d60038aac80e7020403983d883d340ac23941bb9bfe0eac70041b7a36a04f2089c61904ce0b6c0b9811305420c443ea414f80d6053c125418f8d321a6c01440fb8aa208041018d7481ef001c4c887291345030e74784db1d5901b635781f502b5010e24184a507924be2020c00715424b0459e403589fa0d62015c64906c5009e1968e74802b001c00a4019800e47e200ac2b3152900365fb800780560064003801501c2) (ReplayFast.packedGroup 6 0xa6c13e846508aa4a8a001c5dd0bb2053428981bb03d6177c088800303be076488480ed0b5e390c8408163831e0ce40848202800717742ec814d0a2606ec18e85df02220b8417580030d1617940b1821704060a6c989825b220203b47d8828e80070b8417585dd0bb205342ef870b01fa04442f7818703b6000c04391e701fe08bc8df8683217e14e2117c5a9037219b40dd927f109a12642578291031e0dc409a86f50e7a17cc01f421f8d7a006429984cf07363cca0fec33f0ab207ac0d185df0e16008c07081fd012e21dc0ef80c921f61af429983a105c907f619f8559061a0bfc0d185df01c203f410f82e705c607f407c9109243e4c1a10fc33f0ab207ac0d185dd0bbe07fc266915706de1ff41ad838e8283104c27a81410979085e101820f840a14c415f849308ea073c2794205890612cc1df82aa84070fec20984f504d212f20ffc6bd0032498a0d7ceef1dfa373c7748579035d07f619f830f03e2035c070870b244207f4070833f245e0bfc07e851303fe06ec07782010bf60a6a100c39903ed07f618e81fd0192014c29883490ea23d0430b84cd25660a8c23985a9106d07f60fe80ef055a0a8c343860f073907f607681fd116617bc2058e810bf6455a0fec80b0d0e45a41ef41fb87da111c21681cf07c905a624e828706620c641dc81fb01ae112c12b834703fa1d440b48f4107f23f34121850683f7127423d82d107f1036e07085df01b6101c3f5824883ef0f6413e81ba82fb1234268848a80cf079430484bb02fa19dc2b6861d0c4214948a590e70b8608e481280671a7904c60988faa836f1c8437e81b6828713bc19286fd1e820a240a190e509ce12da0ddc1bb094907d616d84e8837708040dd822f06a608040dd822f055207dc197840d1f8202ac10081bb045e0aa40fb832f06320d243a8840d057e0e4c0fd85a9045607bc0fa859f040508060dd822f09b60cb4206853b057e0e4c3a881fb1f8216a4055800903de080c12d81f50f861ecc8de808305cd07be208824306f2020a0ddc205041e13f40dd84db081a073e1988319057e0e4c21d821f03d20a0492141bb839e06ec4138200839f073c1988319097e13ec02f834903d2490c100874f0c76170c3fd84db041e377c0fb80e110f6005c20681f5077a06fc01082571d5a119c6e141cf8d460c640e78489039e136c198840d0a760afc3a781fb06a21fec0818da1097e14f410782031bbe096c0fb80d703e9073e0dd820105ba07ec168840c83771034411836d0e9e12fc3fd8169041e377c0fb418f83760ebc0c741c7876638741d58e1e831f0eec6fe40a18ca617740d5858880bf13ec0f74031856e073c1ef822100620dd40c7403185820adc0e783dd038e126c24f83df00fe08847c7803106e6102408f805f014209ca109c3eb0b460be2018c2b704420b0403f8f8f006203840774031838e0adc0e783dd09420f7c11082c100fe3e3c1098189022202ac2e88e55023e038402f802d204217641ba803125be0ce402985310cf6085c27a41cf856e073c11082c100fe3e3c15b8213081a08bc25280e101de02ac0104221838e161c2c2850104410ade0e382c103a60adc280872a87ab0dbc7f942b78892071a109c1c7058200220e7cf930535071e86a821307aa073c10983dd09ba0b040c48111097e136c100862f094a0adc18c81c6839f0b0403f86bb0a12073c2f69117109d142603f87db0fd61acc79743d584260f7426e82c10312044425f84db028208ba109c2c100fe074c8f391e104261f6c0ff80ff10f60f5435885e9061a42cc0a4840089bb0b041d2829b03a607fa24cc8b7029d10960a2863086f73d7c19541798b7a05e430c8db6850317cc2cd86390f0d04ce0b081091b7649bc37f825d0e720b4c14081110c061504099407d80fa3eda0aac155094d07f635e81fd01ae3ae419b82e702d60c8c19a836309520c1c76c885d1daa173c1554335864a19941a34323882a13d420983f9072e0c643d641fd863a07f4191841509ea104c1fc83970a621eb2191c61d063a1af41918425066a0aac1188531068e39d473887510c0616a42d986fd051e1b1c1bd822d10ba179a19ac31d066a126424e83631b5e13563ff8f411119126630e83471ce21d3c2d487fb1d161a9a212c4d709a610941ca41fd863a1af413a8ed9095214c41a38cd30e9e1d440a98f4109323274872854f0be6137423884d509a600842d6862506a207f42c544dd993a17cc872854f0cde0a1c22586390a7d12a626b82ab0c521272191c0190a663b6218ec31906461132189c31309060c5c1fd431386260c7420a4015802a13ca24cc4f507f218a42094489841e08bc10084a5249e136a237c39709ea0fe4927841280771dfc01d442589fa07a21ebc7fb0793377c1b1427f9ee609fa1e0c1370fc200921dfd29109ad0ad625984f9094a117c6d2416d82da3fd214dc29b056a0f241d78d5e81a3012c06843b387760ebc70d40fb81f636121d3cead0a42370a1c7c42f07ca096c1f0433989120fec12d8486863708c40b086f085eb14247468dbd0846051a09ec33905e902fe18d80bf02790dc61b883af07563c4a1b8cf1d07763c1a19bc371060e0cdc155437186620cbc142435f8a460afa1a0c355230213aa188c3111dba0f1476f4311877e0eec775430383160a6215cc4750f260b22123c14501d6))) (q (q (ReplayFast.packedGroup 6 0xaac20a84831b761bec39d841909ae005c015803b0fd201040d6402181c2000c19f8001029613c42038021002e083c026402181c2006c0778003067e00040a584f1080e013401081fb05c6478c0f587e902b606b412b8729002a384408b848480430cfc0708001080e052c2788003009a006c07784e1004211d41f6802b00761fa43e2815a80430cc418984f10465006e001833f01c200040a584f1080e006c0328021009b0c4c1cb8413097a0fec046818103d2170c27a861d24763e3417a83e502c2106a010c065067e03840008407029613c400180ed0036013405584e1004211d40848071002e083a038c47505c60fb4015803b02b6058412b80be80cb0cfc0708001080e052c278800301da006c02680ab09ca138425982ab082a120c89386fb0e021cec391841909ae005c032803b005718340154065882a0c4c055832902b6010415e81e324fa082a028c08b037501360558313009a019402884b305560d8c2148483224e1bec3fd873b0832135c38a803b205a056c0208133028e36ac937861d08460bc43564051809a0142032c39724a20232028c0ab224e008437d800d09620fb423a877900a23e3406281eb0b860a3c122828b21aa4c1c0dd4051a05a1ca40ad404da56a17ba00dc003067e0384000814b09e2101c06b85ed063a02ac2e1808d24fa46ba001c33f01c200040a584e300361a2c00180ed002643540df81a30ab217947db81eb22a64ca2001c01b00060cfc0708001029613c420380ef009a035c170831d00e2068c2e185e500c9013619f80e1029613c420382e30142074c0ee403f8b223e3200dc03f0036068400090d500060cfc070814b09e2138c270840700a2170c2ec823d0bca01fc050819b01360294295929d009a004e1ee8012809b03b404b8e7b0099029645b866b09321a4c8dd817308ca159a04dc19b042a09ac054849901da44e203fc0e1116e0532028c8b7049607cc0a685e90b52092c1848f8d063a22dc27884e100a214e4300800b0c3a035408183ef082a07a420940518bd216a41258f8d116e12642b9855f00a645f429882fb0671006e0018001007e435419f80e1029613c4203807101de07dc028807f0b861f6c00d809b0192035c050c313041e023204dc003007e0cfc070807101de000486a81f700fe1f6c2e180ab029613c42038271063a1ff404691270e0a1fe464e860301360a84107409b803a006c0fb84650716004a046c4152486104a03fc0511f1a408487685e880e3062419f80e10002052c270840723c201d48f185dd061207ac2f485a92166002c080810307de13d425e8117028100fe001833f01c200040a584f1080e068c2ac85c30bca07ac18e803f01da019673d80530a62490c2098231224a0a3a026c1bb06fe0c4201fcd4903be07ec21440038002038419f80030ab204f41848681202d000e00b833f01c200040a581a903564354001861d0d02192433c867f029e00fc026917f0376026414d403f802e0cfc070814b09e21364270840700ca07ac01f406580ca0e9c7574065871e014c12b831903d208c2005c0bd009a0092001c001087e0cfc07081ab21aa06a400b814b09ca1364270800b0652000c05e804d004a09b493f83850ae5002e7c681eb0bb217940a6802b029e002c169868b007f11b41ba80d100270a6c0dd400b85fa09b40168f608007005c000843f06260cfc070814b09e2139426c84e1080e0ca40298339000617a42e1838524860974209831b24dd000e28c85e50b82092c82b83090d160b4a000c0e1067e0004090811d058e000c0dd8513002604dc1b4803f002e0284032800b05820b3493f814f0dbe0df4309827d011a159c8578071031e014c19c810901ed002e00b81bb023a0484088833f034615642f281eb03860e3c045809b10da002c1ff86e506710196050801701c2004c09b8369058e0474090833f00fe068c2ac85d903d6019204dc2c506b5019604d864900ca0b141be835b011a0e3a04dd27f005217bc04485bb071d01fe16382c1059a49fc2278529029d00fe00080030a26004c09b81bb0552133c35e87e4802706ec08e812101c20cfc00980bd03e21754122903f058203bc016838f04020722001c00102420aa4070833f074a000c04d842103e217642ee8fb7048a0b04166803f099a21aa01fc0e104461af40d740038002047409082a9026e02441bb83df099a1af44598f8903ed0006011814901c20cfc001807f21aa049c07f8001007e48bc3b287db03d6028c1ea93308147036c17381fe807f038419f88b7012e0f740fb845d06de0dd410980a28003000c86a81bb0002133c1cd84dd1dd60ebc7734001800601fc09380ff21aa1c2c0a480e1067e445c0008f8d04960c3401f85e908023e7a01fc1f3037601fc09380ff01f21c2c0118111007e053445b8282807f06ec3ba80c901de02640e892d102c5000633681bb000601fc09380ff01f2435419f80e101fa05242ec85dd047a1f6c0a681b9014a03b40e881ad03a60a840009371031e0c3c194821b00e217c401f87688003445c03f812701fe03e4385833f01c203f401180010d2642fc0b7837e8003052422e800101c20cfc18784ed065209c410940a581de0a6c127827d08ba029427640038e160cfc07080230292068c2ac85df0bb2177418681eb03fa06ec289821f029a000c81f80ef0192) (ReplayFast.packedGroup 6 0x39040768e3f028e35cc1fa803d006e01b43b58f7d017901b60258147006e028420f80eb1b51018e71f804b028e00dc0198e4501d603b46d48d7307ea018c72080b90ec601a63c880a480c701a420f80bf013d012e23c81ac806f051c019806d1c8900ce01b80331c7e051c02587b91efa39fc0748d72809700dc03b80631c8200cc71f854b00960214726849500fa39242b580d0810b00cc71f854b00ee431c025403780ee00cc71f804b00c639041e88d39006e152c0a38da9048211fa03bc04b00c639041e881b91a8200043b6406380660e040fb81ad00660e040fb804b012e00cc1c081f708f238fc0a380631b5201a483280ed1ae5018e02584790ade039c6b98e7f20ca1d740378fdd1c520284066841d1c9100ce71e82c300960f4c69c83cd1c82051c23284631bce392c01981290a92381c03b8d3900c615bc0dc81db076228641608da908c2392203bc04b21320b9c72682c10cde350429a404b809634e40428e4101fe012c69c809b01f9012e71e8147011a01fc71f8e4108c6012c23e83a300ee392c04c8e291c9a19bc2f981b9051a15c423c84971c0e4134157847681ff4dec70340bf9fda02fa07ec1291c7e11946f340b9879e39fc71f409d805600041aa825307e60d9473a87510c061bf489391ff0156040c239809d096a07e425d82930ffa1d7c1238876813b00041aa850b06ae0a3c02ac353001100ae228802b09d6015419683190cda0d243a8871708050156243860904b100ae015840300aa0574243405588a2100c02a8451080600041aa80fd064e09d409c802b054e0c6427f87ef1cea0d943a787510c0e18142d487250dfa3f048ff80ab020e041410e81e30e86063413286c90dd21c6c05c859b013a08ea07ec25500ab07d41f0402b865e00041aa401f803e015401540fb8826419c11840f787920aaa07ac76d22aa07da079c41301c3377c1cb40df8462096c14740db8632463c19b80db0656104c1a3874f05760e5a06dc33b231e0cdc18c834b0ea61bdc3aa871d0ea21bf430b82dd06ca47fc89385a9020602ac150815f0ffa11cc92f84af099a0e3c02881cd241a04d2067c2dd231e0cdc153830709660aac30b84fb082a04e422681e5063a12b413a83631bbe173c3ff87bf0dfa3d0439881b7013a033c8ff8c9d0bee03d401c82b081af13dc2698ddf0729035622684a702320c1a03dc07b03ad03461d28592817f0e9421c40bd874a0d9a052c3a50989028e1d2839081430e947ef409f874a0e3204dc3c30375024e21881ba811b0eec0dd408b878e06ea044c4b9037502161db81ba80ff0ebc0dd4071879606ea036c3c5037501ae19d83c080cb0cec0b2405d82e2042a026c2fd01bd011e35d809e808b06e4282401d803a043a021c3fd0a2a0954217403f8e8a115a01dc4bb026900ae0368491025604b4699401f80860f7c0dd40198b5e084200bc3830375002e6ef847480073edc2f44001867e03840009211242e0024091811f000609c40ab822d01de005c316836902da359c0258045037616ec00586bd05ce0662005d22f05fe0c24077800b23f6496c13b814f00d60884124400b85c6132418840038002038419f9217023e048c9088003001606ec265801701da00b42e8801324aa14441048fbd03e20914018869303c200ac7f8400b81c2000419f921702460e9421980032422047c00485010032002c055802d00a614c47e0841b2596100a00cc4c90339002e07080ef01c2000419f92110012088c00f862d0a2210840f8824503a6074400c803f0015006602980190bca03ec20d82310a2e116c238802189fa073a00fc0e100020cfc90b8123074a000c08f9211001248bc3b282091ace07ac1b48019071e0d6c34392d105c5005e43b80ef012a0822001c0e100024844004833f242e048c08f80030d7a088c00b80191f1a07ac06b85dd048a0b9421e800b8016397200cc31d00a614c41a488850ea1005e07080012422002419f92170246047c0778003815600b418e80530a623f04237400181c20cfc000840700061af400b801901460ba47778dcf0a423ba486a836b0ab1006600b831301c2000420380030d7a0cfc0a584f109c613842f685ef0b8616a404691af015603bc0f3862d10ee023c012821f04da081c080401781c2000420380030d7a0cfc0a584f101ae005c0cf821f003214cc2a8831d012e35ac2f685ef0252170c2d483ef0119005e0708001080e000c35e8017015603b400d85ef1d02072a00dc429049a0fb200bc0e1067e00040a584e303ce03bc001840702d2028c06b86bd09ca138411185ed0bde4b8c0d6800b002e422404881bb037e133c2618f23075e3caa00bc33f0206425c130823d0111002e6c988331d71000e19f80e10002052c27080171f06038419f80010296138c00d81e7080e000c00b800b0bda17742ec80ef09e202440df80210022021403a9203061200ec00f85ee807717b42ee802b22fa0b7404481fa80571854307814e804300941b48047012600848f1814d25a1008616e80f30541002e2f680ef09660d8c010819f0bde18b443b808f09ae06ec0df811725f6071c0058f9e80430aac25985c301de008426b91e30c76045c95d81f125f620040488f77056900862ec82dd01e647d422987150bde2054150805d215d005e070801b01de000c19f80010296138420380210966)) (q (ReplayFast.packedGroup 6 0x94406740058556006c2418001060e0a9c3368011066e00141b185cf09de18f416e82670c2e209c1528e73075a143c2ca802502ae070c7cc845f07ce103c49d85e5000e0bfc63e4005889a0c1c0f2802702720c740aa84a701aa4cb42d982510df61c048f887430e4617dc105855702ce182c002872f0fa5006e15580271b761bec3fd800107920c1a008c23f0002009c00885a9003600b62a384828037009c19b82bf08ea0a6495982d700790046413801b0022030410d80570092000c0fb401b800208fc19d801b0242047409b804f005a1654054821b043a0fa417e85e90bc6149c3298581254a061200dc33b0036036405d814b09c6214a00dc33b00d2000411f882700ca006c031819505aa0b64184804d0f3e08642f792710d1611ca031d0d50bd21fc42c085e30a5201d4983837f03ed006e0328001104e194c190801b21aa4d0c8f6806301dd006e19d82cf05fa0c2410e80ab01da352400d4065904e0b7c2f780650cfe01b40ef808f00d501b686a8013012e060c21340659fee0192034c23f0a8613bc2df80c50a3e031c86e84ab05be04dc0d3406780860d2a031c0ed109219fc009405985320164164405f8d7a4af202dc23107da058423a40598632151201dc0230e160322015c043060e11341288428801f0c5c09c834b1cea00ac3a7854f02a6003c22884c70b56017c17b8f94801f0c5c1a581390e9e054c73a854f04b616b40f284b50e86017c7ca85f7046d003601e8017004e0c5c1538139076a003422d8331007609d4000830b04a607941a58e7506ca096c0ba87510b52142c3a186fd0bee47fc8938107020a02b431e81c30d92016c007403b8076009a01ec017004e003401d832706620cec18b8001061607d41ac881304aa1d440988335037a193c0bb82b30c7a07b409b805f0b2a485c260403b85a20b22015c355258e145200bc001231e009c00b802b0073120c7af849c8057463c013802b1b763d7c37e82ef0ea20e1a015d18f0a06009c00b8313067a124c14c847b065e0e4c21d8fc1069216a430280ab0e9e1d443a9835303de1de437e8f410dee121424391ff0f8e0fc4082802b02960b2406584f9016500ae0888145212600ea00bc027231e08ac19280170c3e00e428a844b065e0d241c9843b1f821d442d48603015607bc01587c706921d4437e881f04ce0bcc7638113008500e6013829d231e00e412d826306a900e6013861f04ea0a9c09c832f082e079412983f30e9e1d443c481530e861bf48ff912700720414056803d0a0e027425a8e75072612bc30386050b5a1c7c3648525001e18ac1c4811502f900f601383f30ea2187c12140178456113418381e5231e009c01e863d0c3e0a742818017229609e432e825b00cd005e24e84b30976175c2ed85e51f6e0d8c03d81c3094e02d400b815f22bd00f68c7861f0c7a0a7402c86b7221e046c1b1803d0cb2015403180678162129a031d10f093a12cc25d829103ee005c04b8091085206cc06c835b2132101a00bc093002e133c78d40558abe17ba013c39700020cac01384130b9e105418c8792804f009c20d826f00aa0fe420a800106560cbc18c8027083612f403184f506921d441158f411ede0fea031c001082a0c6415391d1230e1d3c39d8789022e18bc20a800106560e5c013841b1eba154c1fd83e502d641c400b808902f9009e20a8027082600041958357072d009e031806707f6009c27a8415053a167c131840280cf018c034802709ea0d4c20a832f07e61d4412991a10b5a16c43a986d50e9e1cec3928069004e13d420284bd231e0fe4304842b00cd01a620a841306624c943a787fb000203841954027882a00041958253065a0a9c18a81f900d2009c2cf834707f6100c3a787530e761e2436a83230d2e0d0c281918700120e5c25e84f907f218bc277800106561054196811702fe35fc25d82350aa6110412e817d0c060f9427680f1002e02dc14b907080d31054000832b04a60cb418a859f068e100c3a783050ff603ca013c41507f21824013406380020caa030c301091e064a015c4a70056141a025c0fb051d00f62eb8190806f120c24e860904fd00ce1bd82ee806300cc72280371a7200c40458146806300f401b8d39006639140978de7006201bc1ed403d8066391401b8d39025a381c0978de701f238f401e8e4d09420b1490f403d806639143398031806e34e40188e07006604b47224031806e34e40198e45006238fc01e804b05963f52025c0371a7200cc7228071037235040a88e3c807b00dc0198d391c8a01c41ed856d1f7a3932018c0371a7200cc722803108d604bc6f340319c96152471e803d1c82020401b8d390066391403880311c523504030857123be1edc3de87590f2234f409782a71bce3e9423c80a4807b00dc0198381002500de0198e45006e012c01e83cf1c8215bc71e806d00c601a4703406380da00dc01e83cf1c8215bc02581470066018c722406d80da38f401e80331c8a19d43398e4b1c9a11ac1628de70256381a036c037007a0f3c720856f009600cc722806d0ede1e4405280371c7a19b404b82e680df19d4037406380c635da037c46b1c9501a60188e2900de028c031c0690edd00f601b809700663914031803d0cea392c3398e4d1c7a1b0c703812b1bce19b4867403d9c8200f42bc857b1c9a38a48748e3c807b) (q (ReplayFast.packedGroup 6 0x200440386fd1e821cfc36d91ff224e32748728349020602ac30185a909ae10a42a682ab0642473c2598501075220d40a1847302aa0c9c96988168023000c00382e11cd6003e013800300020cdc00285ed0bde170c2d490e507261fb415584a923dd002e19b90e507261fb418383d7055500260018007000a0004004800b0f82004c22c90150bda20ec35e400b8012001c0ec816b115e009c18e800300020cdc00582ab01be0d240a187508017009c18e800300020cdc005830706c6014c6ef81430ffd002e1a4843b06a21d44301814306c1002600080050016001401383250006000400484d709a613dc01a839480130034001800100120aac28e82848013001c0068027000a000400783070a9a0d8c6ef8e8f00121ffa007c0010a3a14340108016801b0014013832500060004216843508520fb48e8874f0ff6377c1ac400b8f82455400940098f8600aa001c007000a00048c3800b0006002400680050002003c2408015097600440758145003e109200ac005000212cc28d831f0a3a1112008ce9f1d6237340e082290869003e0dc88af0336077c1cd842501da3a7c7588dcd0ee6363a006c0050012002c0038003004e0c94173800d084a101c088800f010e442404b839b026a1bd47a08143002216a47cf913f0d4100460028007004e000c00582e7001e003421284070012021c0888097073604d437a81430dfa449c37b875301da07548de827b02aa14ec238400f800a0024001806100250036002800b000e0b9c0018001230e01744474003800a001c005801105ce00340008009099e000c0bb8095021a1c2c01592448007002c002800f0012133c003801105ce0034257802700021094203811108d2040c00a802b027e3d14757807300060e9a00ac0050a060d0c173869702f2038c00c80ef22b2005200cc32706860014740820d22c6006401486670bae452a00cc5db0bd1005619380e5007e0062008c00d0016001c0b58171000a002421284cf080e025c43b803b00c245ba007c0d9080e0024011400d801600140009187001a41c400484ce801b12bc0058007004e0014000918705ce120400686030c22186479b861d05da452a006c007004e0a84081810d08d210948ed400b800a001c01383250686000430b826f0d761f240238083060a443c08d82910b9617bc0fb802b25c6035429183450ea21bf48ff81030b3211ca003c00500020034003800f001600448c383430d76011c041835d03b6223c2f7859d029a157407584732056101a008c00b000a009c09c800d000e0c4c0008011060e135c24182ab0e0636ec0f286fb089a1fec3bc873b069e106425384b30a0213242248363015e0f8c83880930529004601380050022124c23a84f3039e13f41644011800200141af80268017001c00586bb00aa020a005c0050002009c0af801b0a460c4c1a48197057e002a007c00d000e003c0028001002a17a422c81d902be17bc35d83370b86009c18980108037135c3b38482802b00340138005000e00042d492ad01060cdc1c9802c801f003400380050002077c0f087c103ee004c721800f0b7e029a007c007000200148c383370f82004c01385e908c203bc0558fc1001d001e01380050002001c00682e5002a461c4578009099e0e6c6fa8eeb1cf2006a00ac039000a00042918325000e0afc1a4800b8db2002a006c0050002009c00e8015000e003412a803709ad00360068442802b0054013800104de0cdc0128443057e10a2012c015000209bc19b8005003a009c1928139004a0c1c26b848305561c0c12f82271c1a12cc01784c9036100be00280270002007419b802509ae120c3b3815f060e0c9409c8703044a15341718dbf01d60712012c25502f5007601280150a3e009c002800105c63abc017826f066e00c4084852f1be6153400e92008063120c24385a5069900be00282e3004e0004003805f230e3a3c2a6818b0a4614bc2794025800a009c0008443085a10d4199852f08510056000802b000a0b8c7578025008a00540618521233900960128442802b00040158005004e010400a85230a5e0c0c2214025800a009c1928139000210bc216843503ca1c0a00dc07f1dcd005e000830a802300443b382bf09ad004615c8482801f1324102400b80160b22006cf5f0771001600b8004800f00cc14c4005800e48440758005024a1af40138001001e003424e830706c63d7c6ef84830ffe1fec2128f41021a439470a85a902b210dc226400d866e009c18b800d0f26170c33e85ea801f001c90880dd00020cdc01382ab057e0e4c23a85a90c7a10940e1843701bd001e0008337000a1af401380070a6e0aaa003c0270002003c00382ef093a0c5c2b085cf0019003e01384b3063e003418b8034800f13547334005904e004400280070002003c01381390036131c11885170a2a114427d800d07c6173c6ef87ff10061bf47a087c70e8e1b5c0d2401b84a6096c1aa400f80020cdc00380050022209c013852f01be003c1b240078002001c002800d0022150c00d82df0062099c31e819b1ce616540ab81c3004a24ec03c81b5005d00c60138337000a00440ad817b06ae094c2978474803710bc21a835707d9001e00280110632009c19b81b90086019c06d8751053e1bf47a0803100b61b0402c40058022209c226801b0906000418380050852) (ReplayFast.packedGroup 4 0x50002000c00484af001e0044003830709ae0aac214818b099212cc8e78117099a1d0402886f8800f00140088027064a000c00083370012001c0058fc1069210ec2d487510c061bf48ff810300261f0c0064013a0d617ba006c001002200ac05585a9000a001c00682a11d5e1ff41fb80f508220d02008c00f000e0b840028027064a04e40018001066e002400886850cfe002c2d48db30bd2170c009830709ae005422687ff10061fec0f2872702b21cc48368eb68027003c008800b0b5217a40048685000e36cc33f82e10336001401383250006000419b84af1f820d24055874f0ea61fec37b80d3084a03bc043845901ae04d4088811709be0c7c12984c6802317bc2d4800b804e000c000800a801f000c35e800e801300140048011004e0c940018001066e001c0098015069210ec7e083930ea2180c05585a90dfa47fc0818017050a0fb41cf8255028611cc025828f25a61f1c2128e9122aa03ba00bc005001200440018001066e004c00a82e701ae009c192813906921d3c0a980172202073a00bc02700120c941a487510dfa47fc08183930b520c847e080ab0876180c0038501089211cc41a84a302760f3c1bb842501dd005600080f7060d004e00280090022009c19282e70006000419b80070ffe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34401 : (runProg 6 (evenMask 217) (s34401,get4 s34401 0) p34401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h52 h62 h64 h72 h76 h79 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z5169 u78 78) u103 103),Z1108,Z1108⟩,⟨Z1956,(R Z5867 u112 112),Z1956,Z1956⟩,⟨Z2942,(R Z7257 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z129 65),Z4313,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1333 u28 28),(R Z5432 u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2203,(R Z6252 u28 28),Z2203,Z2203⟩,⟨Z3085,(R (R Z7545 u64 64) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R Z455 u77 77),(R Z4496 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1488 93),(R Z5543 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6592,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3455,Z7734,Z3455,Z3455⟩⟩,⟨⟨Z931,(R Z4700 u112 112),Z931,Z931⟩,⟨Z1765,Z5674,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6957,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4139 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),(R Z5329 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1986,Z6012,Z1986,Z1986⟩,⟨Z3002,(R Z7369 u64 64),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z221 65),(R Z4351 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,(R (R Z5459 u96 96) u112 112),Z1357,Z1357⟩,⟨Z2235,Z6384,Z2235,Z2235⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7588,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4532 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1508 29),(R Z5578 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2501 49),Z6684,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3528,Z7778,Z3528,Z3528⟩⟩,⟨⟨Z968,(R Z5096 u78 78),Z968,Z968⟩,⟨Z1815,(R Z5716 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4167 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,(R Z5367 u96 96),Z1192,Z1192⟩,⟨Z2083,Z6088,Z2083,Z2083⟩,⟨Z3021,(R Z7503 u88 88),Z3021,Z3021⟩⟩,⟨⟨(R u72 Z285 72),(R Z4402 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1394,(R Z5485 u103 103),Z1394,Z1394⟩,⟨(R u12 Z2261 12),(R (R Z6452 u28 28) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3318,(R (R Z7652 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4567,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R Z5607 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R Z6806 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3578⟩,⟨⟨(R u52 Z996 52),(R Z5117 u78 78),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1833,(R Z5753 u103 103),Z1833,Z1833⟩,⟨(R Z2785 u126 126),Z7100,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4274,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),(R Z5396 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2175 106),Z6164,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3046,(R Z7523 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4440 u103 103),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1454,Z5520,Z1454,Z1454⟩,⟨(R u109 Z2318 109),(R Z6520 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R Z7694 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z894,Z4619,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5640,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5142 u78 78) u96 96),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1871,(R Z5795 u103 103),Z1871,Z1871⟩,⟨Z2831,(R Z7176 u88 88),Z2831,Z2831⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3919,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1119,(R Z5182 u78 78),Z1119,Z1119⟩,⟨Z1968,Z5946,Z1968,Z1968⟩,⟨(R u62 Z2959 62),(R Z7309 u28 28),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u12 Z149 12),Z4321,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1342,Z5440,Z1342,Z1342⟩,⟨Z2212,Z6268,Z2212,Z2212⟩,⟨Z3094,Z7559,Z3094,Z3094⟩⟩,⟨⟨(R u12 Z471 12),(R Z4515 u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1493 93),(R Z5551 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6612 u104 104),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3489,(R Z7740 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z936,(R (R Z5077 u78 78) u96 96),Z936,Z936⟩,⟨Z1785,(R (R Z5682 u103 103) u112 112),Z1785,Z1785⟩,⟨(R Z2626 u116 116),(R Z6977 u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,(R Z5335 u112 112),Z1154,Z1154⟩,⟨Z1998,(R Z6028 u64 64),Z1998,Z1998⟩,⟨Z3006,(R Z7489 u88 88),Z3006,Z3006⟩⟩,⟨⟨(R Z244 u77 77),Z4366,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1374,(R Z5465 u103 103),Z1374,Z1374⟩,⟨Z2239,(R Z6400 u64 64),Z2239,Z2239⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7617 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4536 u96 96) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z5588,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2507 113),(R Z6700 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,(R Z7800 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z979,(R Z5102 u78 78),Z979,Z979⟩,⟨Z1820,(R Z5722 u96 96),Z1820,Z1820⟩,⟨Z2734,(R Z7083 u88 88),Z2734,Z2734⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4171 u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1197 u88 88),(R Z5374 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6108,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3029,(R Z7508 u88 88),Z3029,Z3029⟩⟩,⟨⟨(R Z298 u78 78),Z4417,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1401,Z5498,Z1401,Z1401⟩,⟨(R u106 Z2271 106),(R Z6468 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3323,(R (R Z7665 u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4580,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5614,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u52 (R u49 Z2524 49) 52),(R (R Z6818 u28 28) u88 88),(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,Z3595⟩,⟨⟨(R u52 Z1005 52),(R Z5124 u78 78),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1837 52),Z5760,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2804,(R Z7113 u88 88),Z2804,Z2804⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4280,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R Z5409 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2180 106),(R Z6188 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3050,(R Z7531 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4450 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5526,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,(R (R Z7704 u28 28) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z908,(R (R Z4629 u103 103) u112 112),Z908,Z908⟩,⟨Z1735,Z5651,Z1735,Z1735⟩,⟨Z2575,Z6876,Z2575,Z2575⟩,Z3642⟩,⟨⟨Z1065,(R Z5148 u78 78),Z1065,Z1065⟩,⟨(R u109 Z1917 109),(R Z5808 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R Z7204 u28 28),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z5313,Z1138,Z1138⟩,⟨(R Z1973 u104 104),Z5976,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u106 Z2982 106),(R (R Z7332 u28 28) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z174 72),Z4330,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1347,(R Z5446 u103 103),Z1347,Z1347⟩,⟨Z2219,Z6352,Z2219,Z2219⟩,⟨Z3101,(R (R Z7570 u88 88) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z512,(R Z4520 u96 96),Z512,Z512⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,(R Z7745 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z953,(R (R Z5083 u78 78) u112 112),Z953,Z953⟩,⟨Z1789,Z5697,Z1789,Z1789⟩,⟨(R (R u52 Z2650 52) u56 56),(R Z6987 u28 28),(R (R u52 Z2650 52) u56 56),(R (R u52 Z2650 52) u56 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4151 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R Z5347 u112 112),Z1161,Z1161⟩,⟨Z2031,Z6048,Z2031,Z2031⟩,⟨Z3011,(R Z7493 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z264,(R Z4377 u96 96),Z264,Z264⟩,⟨(R Z1381 u28 28),Z5472,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3243,(R (R Z7636 u28 28) u88 88),Z3243,Z3243⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4550 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),Z5595,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z6752 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3559,(R Z7829 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z984,(R Z5106 u78 78),Z984,Z984⟩,⟨Z1825,(R (R Z5729 u96 96) u103 103),Z1825,Z1825⟩,⟨(R u62 Z2752 62),(R Z7087 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,Z5381,Z1202,Z1202⟩,⟨(R u109 Z2122 109),(R Z6128 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3033,(R Z7512 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4425 u96 96),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1408,Z5509,Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R Z6488 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R (R Z7672 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R Z5620 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R (R Z6831 u28 28) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨Z1018,(R (R Z5130 u78 78) u103 103),Z1018,Z1018⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨(R Z2808 u56 56),Z7128,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4290,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z5421,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2185 106),(R Z6204 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3055,Z7536,Z3055,Z3055⟩⟩,⟨⟨Z406,Z4465,Z406,Z406⟩,⟨(R u29 Z1473 29),(R Z5532 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,⟨Z3386,(R Z7714 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z923,(R Z4640 u103 103),Z923,Z923⟩,⟨Z1750,(R (R Z5658 u96 96) u112 112),Z1750,Z1750⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6946,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3649⟩,⟨⟨(R u93 Z1082 93),(R Z5156 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,(R Z5825 u103 103),Z1934,Z1934⟩,⟨Z2893,(R Z7215 u88 88),Z2893,Z2893⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),Z5321,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1980,Z5992,Z1980,Z1980⟩,⟨(R u106 Z2992 106),(R (R Z7352 u28 28) u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4338 u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1353,Z5453,Z1353,Z1353⟩,⟨Z2225,Z6365,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7577 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z528,(R (R Z4524 u96 96) u103 103),Z528,Z528⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5565 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2494 49),Z6648,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,Z7761,Z3505,Z3505⟩⟩,⟨⟨Z959,(R Z5090 u78 78),Z959,Z959⟩,⟨Z1811,(R (R Z5709 u96 96) u103 103),Z1811,Z1811⟩,⟨(R (R u52 Z2654 52) u56 56),(R Z7001 u104 104),(R (R u52 Z2654 52) u56 56),(R (R u52 Z2654 52) u56 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4158 u78 78) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1170,(R Z5358 u112 112),Z1170,Z1170⟩,⟨(R Z2052 u8 8),Z6064,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3017,Z7499,Z3017,Z3017⟩⟩,⟨⟨(R Z270 u8 8),Z4388,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1385 u28 28),Z5478,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2251 12),Z6436,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3263,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4556,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z5600 u96 96) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6794 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨Z989,(R Z5112 u78 78),Z989,Z989⟩,⟨Z1829,(R Z5742 u96 96),Z1829,Z1829⟩,⟨(R u120 Z2764 120),Z7092,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3794⟩⟩,⟨⟨⟨Z87,Z4254,Z87,Z87⟩,⟨(R (R Z1224 u8 8) u56 56),Z5389,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2166 106),Z6144,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3038,(R Z7517 u28 28),Z3038,Z3038⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4432,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1412,(R Z5513 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6500 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R (R Z7687 u64 64) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4602 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5627 u103 103) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6841,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5137 u78 78),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5787,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2817 120),Z7154,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4296 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R Z5426 u112 112),Z1327,Z1327⟩,⟨Z2189,(R Z6232 u64 64),Z2189,Z2189⟩,⟨Z3079,(R Z7541 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z434 65),(R Z4482 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5537 u96 96) u112 112),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2393 45),(R Z6572 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3437,(R Z7725 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z927,(R Z4676 u112 112),Z927,Z927⟩,⟨(R u106 Z1755 106),Z5666,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2589 49),Z6950,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3680⟩,⟨⟨Z1095,(R Z5162 u78 78),Z1095,Z1095⟩,⟨Z1943,(R Z5836 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2907 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1111,(R (R Z5171 u78 78) u103 103),Z1111,Z1111⟩,⟨Z1957,(R Z5906 u88 88),Z1957,Z1957⟩,⟨Z2946,Z7285,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,Z5433,Z1335,Z1335⟩,⟨Z2204,Z6256,Z2204,Z2204⟩,⟨Z3088,Z7547,Z3088,Z3088⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨(R u93 Z1489 93),Z5545,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6596,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3456,Z7736,Z3456,Z3456⟩⟩,⟨⟨Z932,(R Z4707 u112 112),Z932,Z932⟩,⟨Z1770,(R Z5675 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2615 113),(R Z6959 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4140 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5330,Z1148,Z1148⟩,⟨Z1987,Z6016,Z1987,Z1987⟩,⟨Z3003,(R Z7382 u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z226 65),(R Z4352 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,(R Z5461 u96 96),Z1358,Z1358⟩,⟨Z2236,Z6388,Z2236,Z2236⟩,⟨Z3211,(R Z7589 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4533 u96 96) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5580 u112 112),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),(R Z6688 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3531,(R Z7781 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z969,(R (R Z5097 u78 78) u112 112),Z969,Z969⟩,⟨(R Z1817 u103 103),(R (R Z5717 u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),Z7039,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4168 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z5368 u96 96) u112 112),Z1193,Z1193⟩,⟨(R u45 Z2095 45),Z6092,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3023,(R (R Z7504 u88 88) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z286 72),(R Z4403 u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1395,(R Z5487 u103 103),Z1395,Z1395⟩,⟨(R u12 Z2262 12),(R Z6456 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3319,(R Z7653 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4568,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5608,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2521 113),(R Z6807 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩,⟨⟨(R u52 Z999 52),(R (R Z5119 u78 78) u103 103),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1834 52),Z5755,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2787,(R (R Z7107 u28 28) u88 88),Z2787,Z2787⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4275,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),(R Z5403 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2176 106),(R Z6168 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3047,Z7524,Z3047,Z3047⟩⟩,⟨⟨(R u79 Z340 79),Z4445,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5521 u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2319 109),(R Z6524 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R Z7696 u28 28) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z905,Z4620,Z905,Z905⟩,⟨Z1712,Z5642,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6856 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨Z1042,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1042,Z1042⟩,⟨(R u45 Z1873 45),(R Z5802 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2839 u103 103),(R Z7177 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3931 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1120,(R (R Z5184 u78 78) u112 112),Z1120,Z1120⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R Z2970 u42 42),Z7310,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4325 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1344,Z5442,Z1344,Z1344⟩,⟨Z2213,Z6280,Z2213,Z2213⟩,⟨Z3097,Z7562,Z3097,Z3097⟩⟩,⟨⟨(R u106 Z495 106),(R Z4517 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1495 93),Z5553,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6616 u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3491,(R Z7741 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z941,(R Z5078 u78 78),Z941,Z941⟩,⟨Z1786,(R Z5686 u103 103),Z1786,Z1786⟩,⟨(R u52 Z2637 52),(R Z6980 u88 88),(R u52 Z2637 52),(R u52 Z2637 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4146 u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,Z5337,Z1155,Z1155⟩,⟨Z1999,Z6032,Z1999,Z1999⟩,⟨Z3007,(R Z7490 u28 28),Z3007,Z3007⟩⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨Z1375,Z5467,Z1375,Z1375⟩,⟨Z2240,(R Z6404 u88 88),Z2240,Z2240⟩,⟨(R (R Z3235 u61 61) u64 64),Z7625,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4542 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R (R Z7802 u64 64) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z980,(R Z5103 u78 78),Z980,Z980⟩,⟨(R u52 Z1821 52),(R Z5724 u96 96),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2742 62),(R Z7084 u28 28),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4172 u78 78) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1198 u88 88),Z5376,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6116,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3030,(R Z7509 u88 88),Z3030,Z3030⟩⟩,⟨⟨Z300,Z4418,Z300,Z300⟩,⟨Z1404,(R Z5500 u112 112),Z1404,Z1404⟩,⟨Z2276,(R Z6476 u88 88),Z2276,Z2276⟩,⟨Z3325,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4588,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5616,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z6822 u88 88),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,Z3596⟩,⟨⟨(R u52 Z1008 52),(R Z5126 u78 78),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1838 52),(R Z5762 u103 103),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2805,(R (R Z7117 u64 64) u88 88),Z2805,Z2805⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4281 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z5411 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2182 106),(R Z6192 u28 28),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3051,Z7532,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4451 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1468 29),(R Z5527 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z6540 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R (R Z7705 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z920,(R (R Z4631 u103 103) u112 112),Z920,Z920⟩,⟨(R Z1736 u42 42),(R Z5654 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6883 u64 64),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,Z3644⟩,⟨⟨(R u93 Z1070 93),(R (R Z5149 u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R Z5810 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7205,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z5317,Z1139,Z1139⟩,⟨(R Z1974 u104 104),Z5980,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u106 Z2986 106),(R Z7336 u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u72 Z179 72),Z4331,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1348,Z5448,Z1348,Z1348⟩,⟨Z2222,(R Z6356 u88 88),Z2222,Z2222⟩,⟨(R Z3102 u116 116),(R Z7571 u88 88),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4521 u96 96) u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1501 29),(R Z5560 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6636,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,(R Z7746 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z954,(R Z5087 u78 78),Z954,Z954⟩,⟨Z1791,(R Z5699 u112 112),Z1791,Z1791⟩,⟨(R (R u52 Z2651 52) u56 56),(R (R Z6991 u28 28) u64 64),(R (R u52 Z2651 52) u56 56),(R (R u52 Z2651 52) u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4152 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,Z5351,Z1165,Z1165⟩,⟨Z2032,Z6052,Z2032,Z2032⟩,⟨Z3012,Z7494,Z3012,Z3012⟩⟩,⟨⟨Z265,(R Z4378 u96 96),Z265,Z265⟩,⟨(R Z1382 u28 28),(R Z5473 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2248,(R Z6420 u104 104),Z2248,Z2248⟩,⟨Z3259,(R (R Z7638 u28 28) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4551 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z5597,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6753 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3560,(R Z7832 u64 64),Z3560,Z3560⟩⟩,⟨⟨Z985,(R (R Z5107 u78 78) u103 103),Z985,Z985⟩,⟨(R u52 Z1826 52),(R (R Z5731 u96 96) u103 103),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 Z2754 62),Z7088,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4186 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R Z5382 u103 103),Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z6132,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3034,(R Z7513 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z4426 u96 96),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1409,(R Z5510 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R (R Z6489 u64 64) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R Z7680 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4597,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5622,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6832 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3616⟩,⟨⟨Z1023,(R Z5132 u78 78),Z1023,Z1023⟩,⟨Z1859,Z5778,Z1859,Z1859⟩,⟨(R Z2809 u56 56),(R Z7129 u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4293 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5422,Z1304,Z1304⟩,⟨(R u106 Z2186 106),Z6216,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u52 Z3060 52),Z7537,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R Z5533 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z6560,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,(R Z7715 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z924,(R Z4647 u103 103),Z924,Z924⟩,⟨Z1751,(R Z5660 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z6947 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3651⟩,⟨⟨(R u93 Z1083 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z5827 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R (R Z7227 u28 28) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4134 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1144 u88 88),(R Z5322 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1981,Z5996,Z1981,Z1981⟩,⟨(R Z2994 u126 126),Z7353,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z194,(R Z4340 u103 103),Z194,Z194⟩,⟨Z1354,(R Z5455 u96 96),Z1354,Z1354⟩,⟨Z2230,Z6368,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7578 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4529 u96 96),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1505 29),(R Z5572 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R Z6652 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,(R Z7769 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z960,(R (R Z5091 u78 78) u96 96),Z960,Z960⟩,⟨(R Z1812 u103 103),(R Z5711 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7009 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4159 u78 78) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1172,(R Z5363 u96 96),Z1172,Z1172⟩,⟨(R (R Z2053 u8 8) u56 56),Z6068,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3018,(R Z7500 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z276 72),(R Z4392 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1386,Z5480,Z1386,Z1386⟩,⟨(R u12 Z2252 12),Z6440,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u120 Z3295 120),(R Z7643 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z688,(R Z4557 u103 103),Z688,Z688⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5602 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),(R Z6795 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩,⟨⟨Z990,(R Z5114 u78 78),Z990,Z990⟩,⟨(R u52 Z1830 52),(R (R Z5744 u96 96) u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u120 Z2772 120),Z7093,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3795⟩⟩,⟨⟨⟨Z88,Z4258,Z88,Z88⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5391 u103 103),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2171 106),Z6152,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3042,(R Z7518 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z329 72),Z4434,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1441,Z5515,Z1441,Z1441⟩,⟨(R u109 Z2314 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7688 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4603 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5629 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6847 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5138 u78 78) u96 96),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1868 u116 116),(R Z5790 u103 103),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2818 120),Z7156,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4304,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1328 u28 28),Z5428,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2197,Z6240,Z2197,Z2197⟩,⟨Z3081,(R Z7542 u104 104),Z3081,Z3081⟩⟩,⟨⟨(R u65 Z440 65),(R Z4483 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z5539 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6576,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3451,(R Z7730 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z928,Z4683,Z928,Z928⟩,⟨(R u106 Z1756 106),(R Z5667 u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2591 49),(R Z6951 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3684⟩,⟨⟨Z1102,(R Z5164 u78 78),Z1102,Z1102⟩,⟨(R Z1945 u46 46),(R Z5854 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2921 113),(R Z7241 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z5178 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1960,Z5938,Z1960,Z1960⟩,⟨(R u62 Z2947 62),Z7307,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z139,Z4318,Z139,Z139⟩,⟨Z1336,(R Z5435 u103 103),Z1336,Z1336⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨Z3090,Z7548,Z3090,Z3090⟩⟩,⟨⟨(R u12 Z460 12),Z4503,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1490 93),(R Z5546 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2440,(R Z6600 u64 64),Z2440,Z2440⟩,⟨Z3458,Z7737,Z3458,Z3458⟩⟩,⟨⟨Z933,(R Z4708 u112 112),Z933,Z933⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R (R Z6971 u28 28) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,Z5331,Z1151,Z1151⟩,⟨Z1995,Z6020,Z1995,Z1995⟩,⟨Z3004,Z7390,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z227 65),Z4358,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,(R Z5463 u96 96),Z1359,Z1359⟩,⟨Z2237,Z6392,Z2237,Z2237⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7611 u64 64) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4534 u96 96) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5585,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),Z6692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,Z7789,Z3536,Z3536⟩⟩,⟨⟨Z970,(R Z5099 u78 78),Z970,Z970⟩,⟨Z1818,(R Z5719 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z7054,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4169 u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u88 88),(R Z5372 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2096 45),Z6096,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3026,(R Z7505 u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u72 Z289 72),(R Z4404 u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1396,(R Z5494 u112 112),Z1396,Z1396⟩,⟨(R Z2263 u42 42),(R Z6460 u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3320,(R (R Z7660 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4569 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5609 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2522,Z6808,Z2522,Z2522⟩,Z3591⟩,⟨⟨Z1001,(R Z5121 u78 78),Z1001,Z1001⟩,⟨(R u52 Z1835 52),(R Z5756 u112 112),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2801,(R Z7108 u88 88),Z2801,Z2801⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4276,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1278,Z5405,Z1278,Z1278⟩,⟨(R u106 Z2177 106),Z6180,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3048,Z7527,Z3048,Z3048⟩⟩,⟨⟨(R u79 Z343 79),Z4446,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5523,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2320 109),(R Z6528 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,(R (R Z7697 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z906,(R Z4627 u103 103),Z906,Z906⟩,⟨(R Z1733 u42 42),(R Z5644 u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2558 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨(R u29 Z1044 29),(R (R Z5145 u78 78) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5804,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2868 120),Z7202,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3934,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1127,(R (R Z5186 u78 78) u112 112),Z1127,Z1127⟩,⟨(R Z1971 u104 104),Z5960,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u106 Z2975 106),Z7311,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4326 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1345,(R Z5443 u96 96),Z1345,Z1345⟩,⟨Z2214,Z6288,Z2214,Z2214⟩,⟨(R Z3099 u116 116),(R Z7563 u64 64),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4518 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1497 93),(R Z5554 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6620 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3493,(R Z7743 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z943,(R (R Z5080 u78 78) u103 103),Z943,Z943⟩,⟨Z1787,(R Z5693 u112 112),Z1787,Z1787⟩,⟨(R u52 Z2648 52),(R (R Z6981 u64 64) u88 88),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4147 u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z5339,Z1158,Z1158⟩,⟨Z2001,Z6036,Z2001,Z2001⟩,⟨Z3008,Z7491,Z3008,Z3008⟩⟩,⟨⟨Z255,Z4369,Z255,Z255⟩,⟨Z1378,(R Z5468 u112 112),Z1378,Z1378⟩,⟨Z2241,(R Z6408 u28 28),Z2241,Z2241⟩,⟨(R Z3237 u61 61),(R (R Z7634 u28 28) u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4543 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1554 29),Z5592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R Z6708 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3550,(R Z7810 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z981,(R (R Z5104 u78 78) u96 96),Z981,Z981⟩,⟨Z1823,(R (R Z5726 u96 96) u103 103),Z1823,Z1823⟩,⟨(R u62 Z2743 62),Z7085,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),(R Z5377 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6120,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3031,(R Z7510 u88 88),Z3031,Z3031⟩⟩,⟨⟨Z316,Z4420,Z316,Z316⟩,⟨Z1406,(R Z5502 u112 112),Z1406,Z1406⟩,⟨(R u106 Z2282 106),(R Z6480 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3326,(R Z7668 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z830,(R Z4589 u103 103),Z830,Z830⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5617 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R (R Z6828 u64 64) u88 88),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,Z3613⟩,⟨⟨(R Z1010 u28 28),(R (R Z5127 u78 78) u96 96),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1846,(R (R Z5763 u103 103) u112 112),Z1846,Z1846⟩,⟨Z2806,(R Z7121 u28 28),Z2806,Z2806⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4282 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5419,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2183 106),Z6196,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3052,Z7534,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4452 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1469 29),Z5529,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6544,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3384,(R (R Z7709 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z921,(R (R Z4632 u103 103) u112 112),Z921,Z921⟩,⟨(R Z1737 u42 42),(R (R Z5655 u96 96) u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6887,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3645⟩,⟨⟨(R u93 Z1076 93),(R (R Z5152 u78 78) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5815,Z1924,Z1924⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),Z7206,(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4128 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,Z5318,Z1140,Z1140⟩,⟨Z1975,(R Z5984 u88 88),Z1975,Z1975⟩,⟨Z2987,(R (R Z7342 u64 64) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z180 72),Z4332,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1349,(R Z5449 u112 112),Z1349,Z1349⟩,⟨Z2223,(R Z6360 u28 28),Z2223,Z2223⟩,⟨(R Z3104 u116 116),(R Z7573 u88 88),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4522 u96 96) u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1502 29),(R (R Z5561 u103 103) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z6640,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R (R Z7747 u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z957,(R Z5088 u78 78),Z957,Z957⟩,⟨Z1799,(R Z5701 u112 112),Z1799,Z1799⟩,⟨(R u52 Z2652 52),Z6992,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4155 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5353,Z1167,Z1167⟩,⟨Z2035,(R Z6056 u88 88),Z2035,Z2035⟩,⟨Z3015,Z7496,Z3015,Z3015⟩⟩,⟨⟨Z267,(R Z4380 u96 96),Z267,Z267⟩,⟨(R Z1383 u28 28),Z5475,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2249 12),Z6424,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3260,(R (R Z7640 u28 28) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4552 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),(R Z5598 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z6767 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3561,Z7844,Z3561,Z3561⟩⟩,⟨⟨Z986,(R Z5109 u78 78),Z986,Z986⟩,⟨Z1827,(R (R Z5738 u96 96) u112 112),Z1827,Z1827⟩,⟨(R Z2757 u56 56),Z7090,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4187 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,(R Z5385 u112 112),Z1206,Z1206⟩,⟨(R u106 Z2164 106),Z6136,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3035,(R (R Z7514 u28 28) u104 104),Z3035,Z3035⟩⟩,⟨⟨(R Z323 u8 8),(R Z4427 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1410,Z5511,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3333,(R (R Z7684 u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5624,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6839,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3617⟩,⟨⟨Z1029,(R (R Z5133 u78 78) u112 112),Z1029,Z1029⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5780 u112 112),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2810 u56 56),(R Z7145 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4294 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z5423 u103 103),Z1307,Z1307⟩,⟨(R u106 Z2187 106),Z6220,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u52 Z3066 52),(R Z7538 u64 64),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4470 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1477 29),(R (R Z5534 u96 96) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),Z6564,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3433,(R Z7716 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z925,(R Z4648 u103 103),Z925,Z925⟩,⟨(R u106 Z1752 106),(R Z5662 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2587 49),(R Z6948 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩,⟨⟨(R u93 Z1088 93),(R Z5159 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,(R (R Z5829 u103 103) u112 112),Z1937,Z1937⟩,⟨(R u49 Z2901 49),(R Z7231 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4136 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1145 u88 88),Z5327,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,(R Z6000 u104 104),Z1983,Z1983⟩,⟨Z2999,(R Z7354 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z195 1),(R Z4349 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,(R (R Z5456 u96 96) u103 103),Z1355,Z1355⟩,⟨Z2231,(R Z6372 u104 104),Z2231,Z2231⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7580 u28 28) u104 104),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4530 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1506 29),Z5574,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),Z6676,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3512,(R Z7774 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z962,(R Z5092 u78 78),Z962,Z962⟩,⟨(R Z1813 u103 103),(R (R Z5712 u96 96) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4160 u78 78) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,(R Z5364 u96 96),Z1187,Z1187⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6072 u104 104),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3019,(R (R Z7501 u28 28) u88 88),Z3019,Z3019⟩⟩,⟨⟨(R u72 Z277 72),Z4398,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1388,(R Z5482 u103 103),Z1388,Z1388⟩,⟨Z2259,Z6444,Z2259,Z2259⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R Z7644 u88 88) u104 104),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4559 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),(R Z6798 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3574⟩,⟨⟨(R u52 Z993 52),(R Z5115 u78 78),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1831,(R (R Z5746 u96 96) u112 112),Z1831,Z1831⟩,⟨(R u120 Z2773 120),(R Z7094 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4270 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R (R Z5392 u103 103) u112 112),Z1254,Z1254⟩,⟨(R u106 Z2173 106),Z6156,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3043,(R (R Z7521 u28 28) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4436,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1443,(R Z5516 u112 112),Z1443,Z1443⟩,⟨(R u109 Z2315 109),(R Z6508 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R (R Z7689 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4604 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5631 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6848 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩,⟨⟨(R Z1039 u116 116),(R (R Z5139 u78 78) u96 96),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5791 u103 103) u112 112),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 Z2820 120),(R Z7157 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4310,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1329 u28 28),Z5430,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,⟨Z3082,(R Z7543 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),(R Z4494 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R Z5541 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2396 45),Z6584,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3452,(R (R Z7732 u28 28) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z929,Z4690,Z929,Z929⟩,⟨(R u106 Z1758 106),Z5669,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2612 113),Z6952,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3689⟩,⟨⟨Z1105,(R (R Z5166 u78 78) u103 103),Z1105,Z1105⟩,⟨(R Z1946 u46 46),(R Z5856 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2933 113),Z7248,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1116,(R Z5180 u78 78),Z1116,Z1116⟩,⟨Z1967,Z5942,Z1967,Z1967⟩,⟨(R u62 Z2957 62),(R Z7308 u88 88),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z141,Z4320,Z141,Z141⟩,⟨Z1341,(R Z5438 u112 112),Z1341,Z1341⟩,⟨Z2211,(R Z6264 u104 104),Z2211,Z2211⟩,⟨Z3091,(R Z7551 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u12 Z470 12),Z4510,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1492 93),Z5548,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6604 u104 104),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3488,Z7739,Z3488,Z3488⟩⟩,⟨⟨Z934,(R Z5075 u78 78),Z934,Z934⟩,⟨Z1783,Z5679,Z1783,Z1783⟩,⟨(R u113 Z2617 113),(R Z6975 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4143 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,Z5334,Z1152,Z1152⟩,⟨Z1996,Z6024,Z1996,Z1996⟩,⟨Z3005,(R Z7397 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z232 65),Z4360,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨Z2238,Z6396,Z2238,Z2238⟩,⟨(R (R Z3233 u61 61) u64 64),Z7614,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4535 u96 96) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5587 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6696,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,(R Z7799 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z971,(R Z5101 u78 78),Z971,Z971⟩,⟨Z1819,(R (R Z5720 u96 96) u112 112),Z1819,Z1819⟩,⟨Z2731,Z7082,Z2731,Z2731⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4170 u78 78) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u88 88),Z5373,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2107 u42 42),(R Z6100 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3028,(R Z7507 u88 88),Z3028,Z3028⟩⟩,⟨⟨Z292,Z4410,Z292,Z292⟩,⟨Z1400,Z5496,Z1400,Z1400⟩,⟨(R u106 Z2270 106),(R (R Z6464 u88 88) u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3321,(R (R Z7664 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4572 u112 112),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5612 u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6817 u64 64),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,Z3594⟩,⟨⟨(R u52 Z1002 52),(R (R Z5122 u78 78) u112 112),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1836,Z5758,Z1836,Z1836⟩,⟨Z2802,(R Z7111 u88 88),Z2802,Z2802⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4278,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z5407,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2178 106),Z6184,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3049,Z7528,Z3049,Z3049⟩⟩,⟨⟨(R u72 Z380 72),(R Z4449 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5524 u103 103),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 Z2322 109),(R (R Z6532 u28 28) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z7698 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z907,(R Z4628 u103 103),Z907,Z907⟩,⟨(R Z1734 u42 42),(R Z5646 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2574 u116 116),(R Z6868 u64 64),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3641⟩,⟨⟨(R u29 Z1057 29),(R (R Z5147 u78 78) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z5806,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z7203 u88 88),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3938,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5191 u78 78),Z1128,Z1128⟩,⟨(R Z1972 u104 104),Z5968,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2976,(R Z7312 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z173 72),(R Z4328 u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1346,Z5445,Z1346,Z1346⟩,⟨Z2215,(R Z6292 u64 64),Z2215,Z2215⟩,⟨(R Z3100 u116 116),(R (R Z7567 u28 28) u88 88),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4519 u96 96),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5556,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6624 u104 104),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R Z7744 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z946,(R Z5082 u78 78),Z946,Z946⟩,⟨Z1788,Z5695,Z1788,Z1788⟩,⟨(R (R u52 Z2649 52) u56 56),(R Z6985 u28 28),(R (R u52 Z2649 52) u56 56),(R (R u52 Z2649 52) u56 56)⟩,Z3722⟩⟩,⟨⟨⟨Z35,(R (R Z4148 u78 78) u96 96),Z35,Z35⟩,⟨Z1160,Z5342,Z1160,Z1160⟩,⟨Z2003,Z6040,Z2003,Z2003⟩,⟨Z3009,Z7492,Z3009,Z3009⟩⟩,⟨⟨Z256,Z4374,Z256,Z256⟩,⟨Z1380,Z5470,Z1380,Z1380⟩,⟨Z2242,Z6412,Z2242,Z2242⟩,⟨Z3242,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z580 12),(R Z4549 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),(R Z5593 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R Z6712 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,Z7825,Z3553,Z3553⟩⟩,⟨⟨Z983,(R Z5105 u78 78),Z983,Z983⟩,⟨(R u52 Z1824 52),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u62 Z2751 62),Z7086,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4179 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,Z5379,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z6124 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3032,(R (R Z7511 u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨Z319,Z4422,Z319,Z319⟩,⟨Z1407,Z5507,Z1407,Z1407⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6484 u88 88),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3327,(R Z7669 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5619,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6830 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩,⟨⟨Z1017,(R Z5129 u78 78),Z1017,Z1017⟩,⟨Z1848,(R Z5774 u112 112),Z1848,Z1848⟩,⟨Z2807,(R (R Z7127 u28 28) u64 64),Z2807,Z2807⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4284 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R Z5420 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2184 106),Z6200,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u52 Z3054 52),Z7535,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4458,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),Z5531,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6552,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3385,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z922,(R Z4639 u103 103),Z922,Z922⟩,⟨(R u106 Z1749 106),(R Z5657 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6918,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3647⟩,⟨⟨(R u93 Z1077 93),(R Z5154 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1928,(R (R Z5823 u103 103) u112 112),Z1928,Z1928⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R Z7207 u104 104),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),(R Z5319 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u104 104),(R Z5988 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u106 Z2988 106),(R Z7346 u28 28),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z186 72),Z4336,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1350,Z5451,Z1350,Z1350⟩,⟨Z2224,Z6364,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7575 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4523 u96 96) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),(R Z5563 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),Z6644,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3501,(R Z7753 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z958,(R Z5089 u78 78),Z958,Z958⟩,⟨Z1800,(R Z5708 u96 96),Z1800,Z1800⟩,⟨(R (R u52 Z2653 52) u56 56),(R Z6993 u104 104),(R (R u52 Z2653 52) u56 56),(R (R u52 Z2653 52) u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1169,(R Z5355 u103 103),Z1169,Z1169⟩,⟨Z2041,(R Z6060 u28 28),Z2041,Z2041⟩,⟨Z3016,Z7497,Z3016,Z3016⟩⟩,⟨⟨(R Z269 u8 8),Z4385,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1384 u28 28),(R Z5476 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2250,Z6432,Z2250,Z2250⟩,⟨Z3261,(R (R Z7641 u28 28) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4554,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),(R Z5599 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6768 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,Z7846,Z3564,Z3564⟩⟩,⟨⟨Z988,(R (R Z5110 u78 78) u112 112),Z988,Z988⟩,⟨(R u52 Z1828 52),(R Z5740 u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 Z2763 120),Z7091,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4188 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,Z5387,Z1212,Z1212⟩,⟨(R u106 Z2165 106),(R Z6140 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3037,(R Z7515 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4430,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6496 u28 28),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3335,(R (R Z7686 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4601 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6840 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3618⟩,⟨⟨(R Z1036 u88 88),(R Z5135 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1866 u104 104),(R Z5782 u112 112),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2815 120),(R Z7150 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4295 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z5425,Z1316,Z1316⟩,⟨(R u106 Z2188 106),Z6228,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7539 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4472 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1478 29),(R Z5536 u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2385 45),(R Z6568 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3434,(R (R Z7717 u28 28) u64 64),Z3434,Z3434⟩⟩,⟨⟨Z926,(R Z4675 u112 112),Z926,Z926⟩,⟨(R u106 Z1753 106),(R Z5664 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2588 49),Z6949,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨Z1091,(R (R Z5160 u78 78) u112 112),Z1091,Z1091⟩,⟨Z1940,(R (R Z5831 u103 103) u112 112),Z1940,Z1940⟩,⟨(R u49 Z2902 49),(R Z7235 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,Z5328,Z1146,Z1146⟩,⟨Z1984,Z6004,Z1984,Z1984⟩,⟨Z3000,(R Z7362 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u1 Z201 1),(R Z4350 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z5458 u96 96),Z1356,Z1356⟩,⟨Z2233,Z6376,Z2233,Z2233⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7581 u28 28),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4531 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5576,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2498 49),Z6680,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3524,(R (R Z7775 u64 64) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z967,(R (R Z5094 u78 78) u103 103),Z967,Z967⟩,⟨(R Z1814 u103 103),(R Z5714 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4166 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,(R (R Z5365 u96 96) u103 103),Z1190,Z1190⟩,⟨(R (R Z2056 u8 8) u56 56),Z6084,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3020,(R Z7502 u88 88),Z3020,Z3020⟩⟩,⟨⟨Z283,(R Z4401 u112 112),Z283,Z283⟩,⟨Z1391,(R (R Z5483 u103 103) u112 112),Z1391,Z1391⟩,⟨(R u12 Z2260 12),(R Z6448 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3317,(R (R Z7651 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4560 u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5605 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨Z995,(R (R Z5116 u78 78) u96 96),Z995,Z995⟩,⟨(R u52 Z1832 52),(R Z5751 u96 96),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u120 Z2776 120),(R Z7096 u28 28),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4273,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z5394 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2174 106),Z6160,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3044,Z7522,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z332 72),(R Z4438 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1448,Z5518,Z1448,Z1448⟩,⟨(R u109 Z2316 109),(R Z6516 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R Z7690 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5638 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R (R Z5140 u78 78) u96 96) u103 103),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5793 u103 103),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 Z2822 120),Z7165,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4312,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1330 u28 28),Z5431,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2199,(R Z6248 u88 88),Z2199,Z2199⟩,⟨Z3084,(R Z7544 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z447 65),(R Z4495 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z5542,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z6588,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,(R Z7733 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z930,(R Z4699 u112 112),Z930,Z930⟩,⟨Z1761,(R Z5672 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6955,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3690⟩,⟨⟨Z1107,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1107,Z1107⟩,⟨(R Z1948 u46 46),Z5861,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2934 113),(R Z7249 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34401 ok34401)
