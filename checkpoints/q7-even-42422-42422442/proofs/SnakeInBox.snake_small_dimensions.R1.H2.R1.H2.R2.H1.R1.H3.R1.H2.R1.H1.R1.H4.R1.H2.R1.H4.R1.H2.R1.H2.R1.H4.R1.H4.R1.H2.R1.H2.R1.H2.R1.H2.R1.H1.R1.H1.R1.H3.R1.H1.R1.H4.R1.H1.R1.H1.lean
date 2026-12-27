import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s22950 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963869282075574307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1008898686111711262) (lf 127005338443943) (lf 127005338443943)) (node (lf 102762974708232082422267924) (lf 135256305746036) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16175079617)) (node (node (lf 110512261177481) (lf 864776900026302492) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148170899) (lf 131952670539860) (lf 12148170899) (lf 12148170899)) (lf 1728715) (lf 3195205)) (node (node (lf 10134659219) (lf 117657408553044) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 8265042170506912530496) (lf 1564851) (lf 1564851)) (lf 15638241445) (lf 83572547674136)) (node (node (lf 10330573028832560971784) (lf 1080947480969510936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14430036103) (lf 130851816718356) (lf 14430036103) (lf 14430036103)) (lf 132507192090799) (lf 107212853313564))) (node (node (node (lf 1089541) (lf 109956263641123) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 7084360459103108497438) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122610110881991) (lf 135252279214136) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 42333143932939) (lf 1008893187614048286) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447589) (lf 864785691555921964) (lf 103916265447589) (lf 103916265447589)) (lf 6510338135) (lf 3490133)) (node (node (lf 99516071190675) (lf 756691609017630744) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559213) (lf 131948912214092) (lf 12953559213) (lf 12953559213)) (lf 16577798375) (lf 13087408212)) (node (node (lf 1286173) (lf 900812294920405020) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 130851950936086) (lf 128106595147973) (lf 128106595147973)) (lf 16577896691) (lf 810734798842003486))) (node (node (node (lf 13221601413) (lf 123156241842252) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 8265042151815214858270) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348761) (lf 9003056050843736145988) (lf 53332287348761) (lf 53332287348761)) (lf 3391773)) (node (node (lf 774704907479523460) (lf 94567664287788) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16577405079) (lf 810743596075876398) (lf 16577405079) (lf 16577405079)) (lf 193520556818520) (lf 3490145)) (node (node (lf 10256777027746147745798) (lf 963862689435271192) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564831) (lf 91268592222216) (lf 1564831) (lf 1564831)) (lf 132506789388457) (lf 810737553325326360)) (node (node (lf 105014031999119) (lf 7379508363183486566428) (lf 105014031999119) (lf 105014031999119)) (node (lf 1925323) (lf 107764488110136) (lf 1925323) (lf 1925323)) (lf 16443539636) (lf 98967322124340))) (node (node (node (lf 11208351879) (lf 92369178460184) (lf 11208351879) (lf 11208351879)) (node (lf 7449468967) (lf 963865989043896366) (lf 7449468967) (lf 7449468967)) (node (lf 123709622395033) (lf 134156257230956) (lf 123709622395033) (lf 123709622395033)) (lf 3326247)) (node (node (lf 11745222795) (lf 963869285968166964) (lf 11745222795) (lf 11745222795)) (node (lf 12416622761) (lf 8855301945472603127860) (lf 12416622761) (lf 12416622761)) (lf 1925315) (lf 3539321)) (node (node (lf 7895918115861830975622) (lf 7896017195049270280216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681079912863791333380) (lf 7969732107153134878732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584194605) (lf 1008913529116033048)) (node (node (lf 10773348927598900822020) (lf 85767544733724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130856783528078) (lf 127556637229126) (lf 130856783528078) (lf 130856783528078)) (lf 7852466233) (lf 963864889196724268)))) (node (node (node (node (lf 1335429) (lf 1008913530995081268) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 7084324430306089467934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 65426915254343) (lf 107763280150566) (lf 65426915254343) (lf 65426915254343)) (lf 16107962560)) (node (node (lf 7379454313395251101828) (lf 963856091828633628) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308920467) (lf 7084333445201925619756) (lf 16308920467) (lf 16308920467)) (lf 6510321741) (lf 3342663)) (node (node (lf 14161436819) (lf 1080981567977685078) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 1008911876090331200) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 86871082819614)) (node (node (lf 119307280507017) (lf 6346391615862070296604) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259987013) (lf 7969876226739257507860) (lf 57729259987013) (lf 57729259987013)) (lf 16040911023) (lf 963856087936163868))) (node (node (node (lf 4630585349) (lf 109956800512067) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 7896017198347805163550) (lf 1400875) (lf 1400875)) (node (lf 135804116164807) (lf 9076770962947600744504) (lf 135804116164807) (lf 135804116164807)) (lf 3293449)) (node (node (lf 86321394720907) (lf 98967321968692) (lf 86321394720907) (lf 86321394720907)) (node (lf 6936804533563976614036) (lf 900814488574951468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6376054815) (lf 3424599)) (node (node (lf 99516071190661) (lf 7084261376612771282968) (lf 99516071190661) (lf 99516071190661)) (node (lf 12684992669) (lf 1080981565829988436) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 123154966773795)) (node (node (lf 1279072875734867980) (lf 1080956280015552540) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 128106595147913) (lf 108861718052886) (lf 128106595147913) (lf 128106595147913)) (lf 1108019665060905138) (lf 900827138461597726))) (node (node (node (lf 7231862348606289805445) (lf 131954482479180) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1008893184392658974) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 130855172161606) (lf 53332287332425) (lf 53332287332425)) (lf 3359007)) (node (node (lf 1215997189164187654) (lf 810743600102408238) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 855785096216887446) (lf 864786791604420654) (lf 855785096216887446) (lf 855785096216887446)) (lf 123709958095064) (lf 3260771)) (node (node (lf 87421443301511) (lf 774702703892070424) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575609) (lf 118756383326216) (lf 12953575609) (lf 12953575609)) (lf 1080992019110461608) (lf 900803493189935128)) (node (node (lf 122058542669966) (lf 8264952078723155656732) (lf 122058542669966) (lf 122058542669966)) (node (lf 12249124504285601153092) (lf 127555697705016) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 974935) (lf 123158389915744))) (node (node (node (lf 1122313) (lf 864774701003046936) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 98967321477172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159866572952) (lf 9003074076237361938520) (lf 123159866572952) (lf 123159866572952)) (lf 3326259)) (node (node (lf 11745353871) (lf 105562780565568) (lf 11745353871) (lf 11745353871)) (node (lf 12416524441) (lf 98961684267060) (lf 12416524441) (lf 12416524441)) (lf 8929278100447367282850) (lf 3391869)) (node (node (lf 48929945346069) (lf 864774696439644184) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026930679425286276) (lf 8707836057283482812428) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507057873069) (lf 878288799225069596)) (node (node (lf 99517145063557) (lf 963856087936303132) (lf 99517145063557) (lf 99517145063557)) (node (lf 102158438002440724053245970) (lf 1900648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1693418338057388088) (lf 1080971124496269356)))) (node (node (node (node (lf 1335431) (lf 900827140743299136) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 7895981169550786134046) (lf 128105521160359) (lf 128105521160359)) (node (lf 52232641372183) (lf 9002893914660080746552) (lf 52232641372183) (lf 52232641372183)) (lf 3219847)) (node (node (lf 1006739467) (lf 774706006990356510) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (lf 761941) (lf 3490125)) (node (node (lf 29139004497941) (lf 6346382606463792283672) (lf 29139004497941) (lf 29139004497941)) (node (lf 532541) (lf 1080969471202066496) (lf 532541) (lf 532541)) (lf 7449944167) (lf 95668451541038)) (node (node (lf 119309428007061) (lf 7379409283991684235292) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729259986953) (lf 9002983966861419020308) (lf 57729259986953) (lf 57729259986953)) (lf 7584211049) (lf 1080949679992627228))) (node (node (node (lf 4630683653) (lf 1008916274136809539) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 864777994974527518) (lf 11611234443) (lf 11611234443)) (node (lf 9076798002144061571222) (lf 9076897063737167347768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077)) (node (node (lf 95117487743109) (lf 11275468884) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 94563637755948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101321375) (lf 3440987)) (node (node (lf 810733705035423890) (lf 7895918115857467949080) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 532543) (lf 81372987424776) (lf 532543) (lf 532543)) (lf 15503777959) (lf 734172511369134104)) (node (node (lf 120956816359564) (lf 7379472334386467536924) (lf 120956816359564) (lf 120956816359564)) (node (lf 128107668906121) (lf 129753378816036) (lf 128107668906121) (lf 128107668906121)) (lf 958549) (lf 86867056287774))) (node (node (node (lf 1543626759) (lf 123158389325908) (lf 1543626759) (lf 1543626759)) (node (lf 1062944631225090188) (lf 1080950779504394270) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972287513) (lf 127557845188696) (lf 48933972287513) (lf 48933972287513)) (lf 3522847)) (node (node (lf 87420906365063) (lf 95667175981102) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287171734) (lf 95663149383726) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1990885) (lf 3342697)) (node (node (lf 14429659287) (lf 7084333434206809341976) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 134149546344456) (lf 581699) (lf 581699)) (lf 1925227) (lf 107212584878104)) (node (node (lf 352291) (lf 864776895999770652) (lf 352291) (lf 352291)) (node (lf 16040681671) (lf 135252279214136) (lf 16040681671) (lf 16040681671)) (lf 7986913385) (lf 864785697394393132))) (node (node (node (lf 110510650499207) (lf 963853892805378072) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362461229) (lf 963875884648546368) (lf 4362461229) (lf 4362461229)) (lf 778315) (lf 3391803)) (node (node (lf 79724123619464) (lf 1080969473349779520) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288604825) (lf 963869282075836468) (lf 106115288604825) (lf 106115288604825)) (lf 7315693637) (lf 3506557)) (node (node (lf 31337759285257) (lf 900803493995544600) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664485213765386246) (lf 82473304375316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 131957302050988) (lf 810737553593761820)) (node (node (lf 6641602578041397330052) (lf 774711505488019486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 64327135158293) (lf 2015350) (lf 64327135158293) (lf 64327135158293)) (lf 208914994659388) (lf 1008901980485607470)))) (node (node (node (node (lf 1597579) (lf 963875879145463872) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 7379481342685233922078) (lf 128104447385737) (lf 128104447385737)) (node (lf 103367511432038939215151126) (lf 127555697705016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 13624254603) (lf 900806796556959774) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 7896017206044386557996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761885) (lf 3375445)) (node (node (lf 46731190509573) (lf 7379400274593406222360) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094009373) (lf 1008916274136842312) (lf 4094009373) (lf 4094009373)) (lf 7449927719) (lf 105562780491840)) (node (node (lf 972878684850667668) (lf 8264852999531353325596) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57730333745161) (lf 108861718052886) (lf 57730333745161) (lf 57730333745161)) (lf 16175177961) (lf 774706001822973982))) (node (node (node (lf 11074084997) (lf 10939433036) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8855301933377975222302) (lf 1417261) (lf 1417261)) (node (lf 48934106603593) (lf 129755526299716) (lf 48934106603593) (lf 48934106603593)) (lf 3408153)) (node (node (lf 702640716170477700) (lf 783720902826508332) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819308711) (lf 1080958476085788716) (lf 12819308711) (lf 12819308711)) (lf 1843297) (lf 3318163)) (node (node (lf 1237015) (lf 783718704340123672) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 118756383326216) (lf 1581247) (lf 1581247)) (lf 13282160193960349040712) (lf 783709901133471768)) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 1044953874296258696) (lf 1359910) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16443654372) (lf 1008913529518686238))) (node (node (node (lf 10134560903) (lf 1080987066810892384) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 94569274900524) (lf 1433647) (lf 1433647)) (node (lf 5973286937) (lf 130857453863016) (lf 5973286937) (lf 5973286937)) (lf 3260709)) (node (node (lf 10671497359) (lf 864790094165835828) (lf 10671497359) (lf 10671497359)) (node (lf 4362543157) (lf 7379562419573154644020) (lf 4362543157) (lf 4362543157)) (lf 1990887) (lf 3375481)) (node (node (lf 10671546503) (lf 7084360455804573614104) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 1146892) (lf 1630403) (lf 1630403)) (lf 1071986469458493610) (lf 963853888912908312)) (node (node (lf 1400995) (lf 900805693018800156) (lf 1400995) (lf 1400995)) (node (lf 16040648847) (lf 127556503011396) (lf 16040648847) (lf 16040648847)) (lf 7986815033) (lf 107213927055404))) (node (node (node (lf 110510650499205) (lf 92369446895644) (lf 110510650499205) (lf 110510650499205)) (node (lf 167133283991596) (lf 117659019165772) (lf 167133283991596) (lf 167133283991596)) (lf 1810643) (lf 3440961)) (node (node (lf 1204243) (lf 1080973871396290632) (lf 1204243) (lf 1204243)) (node (lf 1414164371881738282) (lf 8855446060660679245876) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6778560549) (lf 3408255)) (node (node (lf 10330573011789929414664) (lf 1008889885857775640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14430052551) (lf 108861583835156) (lf 14430052551) (lf 14430052551)) (lf 7584210991) (lf 900809546141335580)) (node (node (lf 10847144907794593103878) (lf 900812295054622750) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135043605) (lf 135254426697816) (lf 64327135043605) (lf 64327135043605)) (lf 210014640652382) (lf 107214463926324))))) (node (node (node (node (node (lf 1106053) (lf 963869287243235380) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 1080956280149770270) (lf 11342766215) (lf 11342766215)) (node (lf 102762974726246480931749908) (lf 8781397866791225835556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1966304)) (node (node (lf 110512261243017) (lf 900805697045331996) (lf 110512261243017) (lf 110512261243017)) (node (lf 16308936883) (lf 1080981569588297814) (lf 16308936883) (lf 16308936883)) (lf 122060556353738) (lf 3162439)) (node (node (lf 12013707411) (lf 123154966773844) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 8855337980866691924032) (lf 1564843) (lf 1564843)) (lf 16443613413) (lf 83572547936280)) (node (node (lf 84122774184073) (lf 8265105198911463276568) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466154191170060422) (lf 134150351650836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194343) (lf 89620667334684))) (node (node (node (lf 872488965) (lf 109956263641155) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 7379508364282998194206) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 122610110881943) (lf 8560262128882793775160) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 24740957888517) (lf 1080950781652107294) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973625493) (lf 864785692092792876) (lf 101716973625493) (lf 101716973625493)) (lf 794719) (lf 3539285)) (node (node (lf 99516339626131) (lf 6346391613663047041048) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559197) (lf 1080981565829988428) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 117657408552995)) (node (node (lf 1279055281468375052) (lf 92369446404124) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 110514274869385) (lf 134150485868566) (lf 110514274869385) (lf 110514274869385)) (lf 16443662547) (lf 864780749256523806))) (node (node (node (lf 11074183301) (lf 123151745384515) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 8855337962174994251806) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973401673) (lf 118760544075846) (lf 5973401673) (lf 5973401673)) (lf 3440925)) (node (node (lf 1171471) (lf 94567664353324) (lf 1171471) (lf 1171471)) (node (lf 16577355943) (lf 7896017207143898185774) (lf 16577355943) (lf 16577355943)) (lf 193520556802136) (lf 3514795)) (node (node (lf 87421443301523) (lf 6420241640352802766872) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 101164197019656) (lf 12819226783) (lf 12819226783)) (lf 128108474212521) (lf 864774695634100248)) (node (node (lf 104464276177038) (lf 810733699934355484) (lf 104464276177038) (lf 104464276177038)) (node (lf 1663115) (lf 108863999754296) (lf 1663115) (lf 1663115)) (lf 2023543) (lf 105564391891008))) (node (node (node (lf 13355835527) (lf 774702708455473176) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 1008901985317683246) (lf 7449468943) (lf 7449468943)) (node (lf 123159866687688) (lf 134156391448686) (lf 123159866687688) (lf 123159866687688)) (lf 3244331)) (node (node (lf 96217938911367) (lf 1008905282241953844) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622745) (lf 900818886621462580) (lf 12416622745) (lf 12416622745)) (lf 1925283) (lf 3187075)) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 9002749775282748817420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129722466349) (lf 1080947480969109528)) (node (node (lf 99517413531813) (lf 963856087936237596) (lf 99517413531813) (lf 99517413531813)) (node (lf 130856783495310) (lf 134153707094086) (lf 130856783495310) (lf 130856783495310)) (lf 7047159865) (lf 1008900885470511148)))) (node (node (node (node (lf 1597573) (lf 1080962877555081268) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 7379472335485979164702) (lf 101716168335525) (lf 101716168335525)) (node (lf 48934106488855) (lf 118758396592166) (lf 48934106488855) (lf 48934106488855)) (lf 16107962560)) (node (node (lf 7379454317793297612932) (lf 1008892088102420508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 783720898263105580) (lf 1482805) (lf 1482805)) (lf 794717) (lf 3375433)) (node (node (lf 945853788350218387) (lf 1080987065535823968) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575925) (lf 1080969471202000960) (lf 4362575925) (lf 4362575925)) (lf 16443547813) (lf 107212988088350)) (node (node (lf 119309428007063) (lf 6420178592157042720796) (lf 119309428007063) (lf 119309428007063)) (node (lf 40136939708425) (lf 108861583835156) (lf 40136939708425) (lf 40136939708425)) (lf 1080995317913796782) (lf 1008895937198424092))) (node (node (node (lf 1409392645) (lf 109964249694280) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 8264952079822667284510) (lf 3154485291) (lf 3154485291)) (node (lf 135804116066455) (lf 9003056044246666379320) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 95117487743115) (lf 105564391735360) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 900814489111822380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778271) (lf 3490135)) (node (node (lf 99516339626117) (lf 7379409281792660979736) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 1080987063388209236) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 123154966773827)) (node (node (lf 10478164998020038557708) (lf 6420241642551826022428) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128107668906181) (lf 127553416003606) (lf 128107668906181) (lf 128107668906181)) (lf 2007157) (lf 86866519416862))) (node (node (node (lf 1543577607) (lf 117658683621460) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 1080950779504328734) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510288981) (lf 134153707094086) (lf 6510288981) (lf 6510288981)) (lf 3408159)) (node (node (lf 87420906365067) (lf 864786795630952494) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974287270054) (lf 7896071250339426730030) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 106994141370981130044981282) (lf 3309923)) (node (node (lf 10671562903) (lf 774702704428941336) (lf 10671562903) (lf 10671562903)) (node (lf 12953559225) (lf 127552476479496) (lf 12953559225) (lf 12953559225)) (lf 1049465172316979368) (lf 900803493190197272)) (node (node (lf 999903581552427150) (lf 8855247889082935050268) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12249052438445024641036) (lf 129754720993336) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7986896983) (lf 783720904101576748))) (node (node (node (lf 1188989884648439812) (lf 900803498022076440) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 963869287578779700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 778333) (lf 9076897081329353392216) (lf 778333) (lf 778333)) (lf 3391797)) (node (node (lf 6420178585566483398790) (lf 105562780631104) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106115288703145) (lf 963869282075770932) (lf 106115288703145) (lf 106115288703145)) (lf 7047258181) (lf 3416479)) (node (node (lf 31337759301641) (lf 864774696976515096) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026930679425286276) (lf 9003074034455920082956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507057823917) (lf 92369916755996)) (node (node (lf 125906229469349) (lf 1008892084881096732) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430134419) (lf 1933420) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312) (lf 810743601377476654)))) (node (node (node (node (lf 1597575) (lf 105564055699520) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 8855211861385427648542) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426780905495) (lf 108863999754296) (lf 65426780905495) (lf 65426780905495)) (lf 3227907)) (node (node (lf 9814001136676590682123) (lf 783713206245113886) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 64325255864341) (lf 7379508371979579588652) (lf 64325255864341) (lf 64325255864341)) (lf 6241820701) (lf 3227987)) (node (node (lf 46731190542357) (lf 6420169582758764707864) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 8855401031261475225664) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 98966986424372)) (node (node (lf 119309428007049) (lf 711654508132024348) (lf 119309428007049) (lf 119309428007049)) (node (lf 57730333745221) (lf 9003056024455457079316) (lf 57730333745221) (lf 57730333745221)) (lf 7584194665) (lf 1080971123422527516))) (node (node (node (lf 4630814725) (lf 1008916280780783688) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 864777995511398430) (lf 15772000427) (lf 15772000427)) (node (lf 9076798001593970114710) (lf 108864805060676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293461)) (node (node (lf 95118293082253) (lf 117659019640918) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424645268) (lf 963864884029259820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827031) (lf 3473755)) (node (node (lf 810731505810817156) (lf 8264852997332330070040) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228243487) (lf 82472499068936) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266164902) (lf 702645109250031640)) (node (node (lf 120958896808084) (lf 774704902915325980) (lf 120958896808084) (lf 120958896808084)) (node (lf 1044953874296258756) (lf 134151425392676) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 958517) (lf 963857187447791646))) (node (node (node (lf 4764917767) (lf 131948912214083) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 8855401012569777553438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5973385241) (lf 129756868477016) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 96216999387271) (lf 963865987433283630) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989973884518550) (lf 1080959575597350958) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1876163) (lf 3285391)) (node (node (lf 10671546515) (lf 783709903146827800) (lf 10671546515) (lf 10671546515)) (node (lf 614467) (lf 135249057988616) (lf 614467) (lf 614467)) (lf 7449976939) (lf 89620398899224)) (node (node (lf 417827) (lf 7896071240443822080028) (lf 417827) (lf 417827)) (node (lf 13624729743) (lf 108864805060676) (lf 13624729743) (lf 13624729743)) (lf 7986913369) (lf 900814494413422636))) (node (node (node (lf 92919001325703) (lf 1008889889079164952) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583686701) (lf 1008911880922333248) (lf 7583686701) (lf 7583686701)) (lf 680011) (lf 3350935)) (node (node (lf 9731948684) (lf 109960827076680) (lf 9731948684) (lf 9731948684)) (node (lf 864792845361676440) (lf 1008905279020630068) (lf 864792845361676440) (lf 864792845361676440)) (lf 7315693605) (lf 3539325)) (node (node (lf 48929945329673) (lf 7896107267041817853976) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736542807803314182) (lf 90169885884436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130307833233580) (lf 810733699330375708)) (node (node (lf 8412490009117514285188) (lf 783718704742776862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327403610181) (lf 127557845188696) (lf 64327403610181) (lf 64327403610181)) (lf 208914457788476) (lf 864790095440904244)))) (node (node (node (node (lf 1335443) (lf 1008911876090257472) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 783713201681711134) (lf 128105521160329) (lf 128105521160329)) (node (lf 103367511432038389123694614) (lf 129754720993336) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3350935)) (node (node (lf 13624270987) (lf 86871082893342) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 8264952087519248678956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15101304989) (lf 3391829)) (node (node (lf 46732801187861) (lf 702645109854011416) (lf 46732801187861) (lf 46732801187861)) (node (lf 499757) (lf 1080973869248512072) (lf 499757) (lf 499757)) (lf 7986798663) (lf 109960827043875)) (node (node (lf 7969822186296669536392) (lf 8855148809891132719132) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12101532535098123534404) (lf 1228822) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 132507124990184) (lf 878296495940796446))) (node (node (node (lf 13221568645) (lf 5637767235) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 900806791993557022) (lf 3020201997) (lf 3020201997)) (node (lf 5973401685) (lf 130855037943876) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 774698310208405636) (lf 810742500590780460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819308695) (lf 8855401020266358947884) (lf 12819308695) (lf 12819308695)) (lf 1585320401457348696) (lf 3375457)) (node (node (lf 17044108140563) (lf 810740302104395800) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953575599) (lf 127552476479496) (lf 12953575599) (lf 12953575599)) (lf 132506789404873) (lf 783715955561054232)) (node (node (lf 1288081172555022350) (lf 8855211860285916020764) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1044953874296242312) (lf 118758396592166) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 134706416615604) (lf 1080950779504255006))) (node (node (node (lf 11208302727) (lf 1080987068958376032) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 1008900885806055468) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509769) (lf 134155988795496) (lf 123709622509769) (lf 123709622509769)) (lf 3326245)) (node (node (lf 11745239183) (lf 900818891184865332) (lf 11745239183) (lf 11745239183)) (node (lf 3825639449) (lf 864790089602433076) (lf 3825639449) (lf 3825639449)) (lf 1892547) (lf 3408249)) (node (node (lf 118208171532423) (lf 7379508360984463310872) (lf 118208171532423) (lf 118208171532423)) (node (lf 1663171) (lf 118756651761676) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 963877532842246168)) (node (node (lf 1466531) (lf 7896107269240841109532) (lf 1466531) (lf 1466531)) (node (lf 130856783528134) (lf 134153572876356) (lf 130856783528134) (lf 130856783528134)) (lf 7986683961) (lf 94563637493795))) (node (node (node (lf 92919001325701) (lf 774704907478728732) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466419) (lf 123156577386572) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3506497)) (node (node (lf 1543675923) (lf 9664364620) (lf 1543675923) (lf 1543675923)) (node (lf 1564861) (lf 900825483691229248) (lf 1564861) (lf 1564861)) (lf 15906709733) (lf 3441023)) (node (node (lf 10330573028832560988180) (lf 1080947480969445400) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15503794375) (lf 1212436) (lf 15503794375) (lf 15503794375)) (lf 7449960495) (lf 900805692213452828)) (node (node (lf 1324114368157466630) (lf 92369580556318) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 102762974726248130400632900) (lf 134155988795496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 210014640521278) (lf 98961684070435))))) (node (node (node (node (node (lf 1138821) (lf 1008905283517022260) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 6420241643651337650206) (lf 11745419399) (lf 11745419399)) (node (lf 102762974726248130400518164) (lf 9002839860469435924516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1966272)) (node (node (lf 6198790635083801870468) (lf 85771571265564) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466515) (lf 1080987067146436704) (lf 1466515) (lf 1466515)) (lf 1810525) (lf 3211591)) (node (node (lf 14161191059) (lf 131951059927124) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 105558754033728) (lf 1466539) (lf 1466539)) (lf 15906676933) (lf 107212585435160)) (node (node (lf 119307280507029) (lf 8855401009271242670104) (lf 119307280507029) (lf 119307280507029)) (node (lf 1646665) (lf 8707691946493453205524) (lf 1646665) (lf 1646665)) (lf 132507192058031) (lf 85767544659996))) (node (node (node (lf 1409359877) (lf 109964249628744) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 810734799445983262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804250415303) (lf 8707836081472738623544) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 42333143932933) (lf 94569275457580) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702591025317) (lf 7896071249239915102252) (lf 134702591025317) (lf 134702591025317)) (lf 6510338079) (lf 3359063)) (node (node (lf 86321931657349) (lf 6420178589958019465240) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058221) (lf 1080987063388209228) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 117657408553027)) (node (node (lf 1279072873654419468) (lf 963862689703706652) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128107668906183) (lf 135249997512726) (lf 128107668906183) (lf 128107668906183)) (lf 16577880275) (lf 864777994370547742))) (node (node (node (lf 13221666949) (lf 123158389325900) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 86867056361502) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106505241) (lf 127556637229126) (lf 48934106505241) (lf 48934106505241)) (lf 3490077)) (node (node (lf 25840603750411) (lf 963864887921655852) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577454247) (lf 7379562416274619760686) (lf 16577454247) (lf 16577454247)) (lf 15101321433) (lf 3539297)) (node (node (lf 10268893331) (lf 6641602569237720039448) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 107761266884616) (lf 1581121) (lf 1581121)) (lf 132506789159081) (lf 864780748853870616)) (node (node (lf 122056462221454) (lf 810733700471226396) (lf 122056462221454) (lf 122056462221454)) (node (lf 59928551710733) (lf 1507384) (lf 59928551710733) (lf 59928551710733)) (lf 974963) (lf 109964250382408))) (node (node (node (lf 13355901063) (lf 783709907710230552) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 864790095776448564) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159866687640) (lf 9003056061838852423768) (lf 123159866687640) (lf 123159866687640)) (lf 3244337)) (node (node (lf 10671480967) (lf 1080962876280012852) (lf 10671480967) (lf 10671480967)) (node (lf 12953526441) (lf 900818887158333492) (lf 12953526441) (lf 12953526441)) (lf 1990851) (lf 3219847)) (node (node (lf 13745439023113) (lf 8855247886883911794712) (lf 13745439023113) (lf 13745439023113)) (node (lf 125357748953282) (lf 101164465455116) (lf 125357748953282) (lf 125357748953282)) (lf 7315693645) (lf 734173611149213724)) (node (node (lf 95119098552453) (lf 1008892084881031196) (lf 95119098552453) (lf 95119098552453)) (node (lf 1071978770662473870) (lf 135253218738246) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1693418338862825560) (lf 1008913530458210348)))) (node (node (node (node (lf 1138823) (lf 900825483422728227) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 774706002426953758) (lf 92919941079177) (lf 92919941079177)) (node (lf 65426915254295) (lf 135251071254566) (lf 65426915254295) (lf 65426915254295)) (lf 3187075)) (node (node (lf 7379454317793767399558) (lf 1080949682140479516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339638579221) (lf 7895990184446622285868) (lf 31339638579221) (lf 31339638579221)) (lf 6510321693) (lf 3457353)) (node (node (lf 1220629) (lf 5829873772398985314328) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 963875879145603136) (lf 4362575917) (lf 4362575917)) (lf 15369543845) (lf 11275624592)) (node (node (lf 101715094446217) (lf 6641539521041959993372) (lf 101715094446217) (lf 101715094446217)) (node (lf 57730333745223) (lf 127553281785876) (lf 57730333745223) (lf 57730333745223)) (lf 1974385) (lf 1008892084880957468))) (node (node (node (lf 2483134469) (lf 963880277192015939) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 8855247890182446678046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571270) (lf 9076843020541638803512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457291)) (node (node (lf 95118293049483) (lf 109962438246472) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 8265042159511796252716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101321431) (lf 3359067)) (node (node (lf 6641530511650192507012) (lf 711652309108768792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592303) (lf 76974940848136) (lf 4362592303) (lf 4362592303)) (lf 16577781959) (lf 123158389719136)) (node (node (lf 103914386137229) (lf 6641602571436743295004) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502109321) (lf 107763145932836) (lf 119310502109321) (lf 119310502109321)) (lf 958579) (lf 107212987531294))) (node (node (node (lf 2617319431) (lf 117653516222531) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 963857187447930910) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287332377) (lf 135253218738246) (lf 53332287332377) (lf 53332287332377)) (lf 3440927)) (node (node (lf 96216999387275) (lf 900815592649981998) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287270038) (lf 8265042160611307880494) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1892581) (lf 3342691)) (node (node (lf 118208171548823) (lf 8855211858086892765208) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115624304824) (lf 129751499767816) (lf 106115624304824) (lf 106115624304824)) (lf 1080992019110232232) (lf 900827138058944536)) (node (node (lf 303139) (lf 7379562406379015110684) (lf 303139) (lf 303139)) (node (lf 12249124504285601153036) (lf 130854232637496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577880279) (lf 810742501865848876))) (node (node (node (lf 84122371432583) (lf 83572548010008) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260750) (lf 105564391178304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761939) (lf 9076897090125446414440) (lf 761939) (lf 761939)) (lf 3424565)) (node (node (lf 79724190736521) (lf 963875883037933632) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288703129) (lf 1008905279020564532) (lf 106115288703129) (lf 106115288703129)) (lf 7047258149) (lf 3441021)) (node (node (lf 48929945346057) (lf 7896071238244798824472) (lf 48929945346057) (lf 48929945346057)) (node (lf 125357547602052) (lf 1163278) (lf 125357547602052) (lf 125357547602052)) (lf 131957302051044) (lf 774708756574732316)) (node (node (lf 99517413499013) (lf 1080949679992766492) (lf 99517413499013) (lf 99517413499013)) (node (lf 16309182611) (lf 1949806) (lf 16309182611) (lf 16309182611)) (lf 208914994790492) (lf 864786790463569966)))) (node (node (node (node (lf 1204363) (lf 105558753960000) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 6641611579735509680158) (lf 101716168319113) (lf 101716168319113)) (node (lf 103367511432038939215151174) (lf 9002902921859335503928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 9597722763) (lf 810734804009386014) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 810742496027377708) (lf 64324987297813) (lf 64324987297813)) (lf 761933) (lf 3277139)) (node (node (lf 46732801155093) (lf 6641530511643681980440) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 109956800544840) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 107214464483380)) (node (node (lf 828746454143238280) (lf 711654508668895260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166948361) (lf 9003074038853966594068) (lf 48933166948361) (lf 48933166948361)) (lf 16175194349) (lf 92369916772382))) (node (node (node (lf 9463472261) (lf 1080973869248479267) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 7896071241543333707806) (lf 11745452171) (lf 11745452171)) (node (lf 1777753) (lf 118760409858116) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 95118293049477) (lf 123156577779808) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416606375) (lf 1008900880974053420) (lf 12416606375) (lf 12416606375)) (lf 14967038111) (lf 3490139)) (node (node (lf 810733704834072708) (lf 8855148807692109463576) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 101164197019656) (lf 516143) (lf 516143)) (lf 1908841) (lf 711652308504789016)) (node (node (lf 120958896808076) (lf 774704903452196892) (lf 120958896808076) (lf 120958896808076)) (node (lf 972888033719779464) (lf 101166210285606) (lf 972888033719779464) (lf 972888033719779464)) (lf 7852433461) (lf 963877533244899358))) (node (node (node (lf 4765048839) (lf 1008923970718318659) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 810742502201393196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510288969) (lf 134154915053656) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 9731956871) (lf 1008901983707070510) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 963865983540953134) (lf 1515577) (lf 1515577)) (lf 1876131) (lf 3482023)) (node (node (lf 118208171532435) (lf 7895990173451506008088) (lf 118208171532435) (lf 118208171532435)) (node (lf 680003) (lf 81373255860236) (lf 680003) (lf 680003)) (lf 16040960235) (lf 83568521404440)) (node (node (lf 1351843) (lf 8855301932278463594524) (lf 1351843) (lf 1351843)) (node (lf 16040681615) (lf 1605700) (lf 16040681615) (lf 16040681615)) (lf 7986913337) (lf 900827139401121836))) (node (node (node (lf 84122371432581) (lf 1080947483117223960) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583834159) (lf 109962437754952) (lf 7583834159) (lf 7583834159)) (lf 1558297154291384394) (lf 3375425)) (node (node (lf 9731948680) (lf 109960827142216) (lf 9731948680) (lf 9731948680)) (node (lf 516157) (lf 1080962874132299828) (lf 516157) (lf 516157)) (lf 7852564549) (lf 3359103)) (node (node (lf 48932092846101) (lf 8265042148516679974936) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 101165002326036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131957302001836) (lf 864780749122306076)) (node (node (lf 8412526037914533249156) (lf 810740302507048990) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933972254741) (lf 130856380121176) (lf 48933972254741) (lf 48933972254741)) (lf 1711431637323710524) (lf 864790088998453300)))) (node (node (node (node (lf 1597587) (lf 1008913531800387648) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 783713202218582046) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311441748167) (lf 130854232637496) (lf 119311441748167) (lf 119311441748167)) (lf 3416479)) (node (node (lf 909820592747806859) (lf 86871082958878) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740197) (lf 8855247897879028072492) (lf 101716973740197) (lf 101716973740197)) (lf 15034196124) (lf 3424597)) (node (node (lf 83418980840614172431630340) (lf 702645110390882328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499741) (lf 963880277192114248) (lf 499741) (lf 499741)) (lf 6912794663) (lf 10939924556)) (node (node (lf 972878684850667656) (lf 810740302372831260) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12101460469257547055112) (lf 118757322850326) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1990771) (lf 878297595452440606))) (node (node (node (lf 10000375941) (lf 13086916684) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 900806792530427934) (lf 7315234853) (lf 7315234853)) (node (lf 48934106603545) (lf 134153572876356) (lf 48934106603545) (lf 48934106603545)) (lf 3490073)) (node (node (lf 774704907479523466) (lf 864785696119324716) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416508055) (lf 7084360467899201519662) (lf 12416508055) (lf 12416508055)) (lf 1585320401457348696) (lf 3408225)) (node (node (lf 17044108140551) (lf 864783497632940056) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953575583) (lf 130851011411976) (lf 12953575583) (lf 12953575583)) (lf 132506789404841) (lf 783709902542848024)) (node (node (lf 1288081174635470870) (lf 7084333436405832597532) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1663051) (lf 129753513033766) (lf 1663051) (lf 1663051)) (lf 16443654324) (lf 94569275613228))) (node (node (node (lf 13355786375) (lf 702645114417414168) (lf 13355786375) (lf 13355786375)) (node (lf 7449468971) (lf 1080958479844114476) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509721) (lf 135255500439656) (lf 123709622509721) (lf 123709622509721)) (lf 3162407)) (node (node (lf 96217938911371) (lf 98965710798900) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543129) (lf 864790090139303988) (lf 4362543129) (lf 4362543129)) (lf 1892515) (lf 3424633)) (node (node (lf 14429708439) (lf 810731500911099928) (lf 14429708439) (lf 14429708439)) (node (lf 1728707) (lf 129751768203276) (lf 1728707) (lf 1728707)) (lf 7315742797) (lf 1008895936929988632)) (node (node (lf 1351717) (lf 8265042150715703230492) (lf 1351717) (lf 1351717)) (node (lf 122059348295822) (lf 1622086) (lf 122059348295822) (lf 122059348295822)) (lf 7852597337) (lf 94568939421740))) (node (node (node (lf 92919001391241) (lf 783712106733486108) (lf 92919001391241) (lf 92919001391241)) (node (lf 11289920812058490978322) (lf 131952670539852) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1827027) (lf 3522881)) (node (node (lf 3422724115) (lf 117657408553036) (lf 3422724115) (lf 3422724115)) (node (lf 1548467) (lf 900825484228100160) (lf 1548467) (lf 1548467)) (lf 16443580645) (lf 3506559)) (node (node (lf 84628054252196339615170568) (lf 963853888913047576) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13490512007) (lf 118757188632596) (lf 13490512007) (lf 13490512007)) (lf 7449927727) (lf 900827138327379996)) (node (node (lf 11745435815) (lf 92369580621854) (lf 11745435815) (lf 11745435815)) (node (lf 102762089264516544363790356) (lf 134156257230956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 210014103650366) (lf 98966985932852))))) (node (node (node (node (node (lf 1204357) (lf 1008905279020490804) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 6641602572536254922782) (lf 15503581351) (lf 15503581351)) (node (lf 1761367) (lf 8707836070477622345764) (lf 1761367) (lf 1761367)) (lf 1835200)) (node (node (lf 7379382255801213173892) (lf 85771571331100) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1990835) (lf 6641611587432091074604) (lf 1990835) (lf 1990835)) (lf 6510321749) (lf 3293511)) (node (node (lf 14161207443) (lf 1008923973939626070) (lf 14161207443) (lf 14161207443)) (node (lf 104466222563498) (lf 963875879145537600) (lf 104466222563498) (lf 104466222563498)) (lf 15906676901) (lf 85771571191836)) (node (node (lf 101715094462601) (lf 756691609286066204) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166964805) (lf 9002839851673342902292) (lf 48933166964805) (lf 48933166964805)) (lf 16175194287) (lf 963859940924637212))) (node (node (node (lf 2483101701) (lf 109956800512035) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 810734799982854174) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311441649815) (lf 9002983986652628320312) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 42334217805837) (lf 95668787085358) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 8855301941074556616748) (lf 134702591025301) (lf 134702591025301)) (lf 778327) (lf 3408215)) (node (node (lf 99516339658901) (lf 6641539518842936737816) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 1008923970718318676) (lf 12685058205) (lf 12685058205)) (lf 16577847527) (lf 117660831580246)) (node (node (lf 1279072875734867988) (lf 1008898685977493532) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 119310502125705) (lf 101165136543766) (lf 119310502125705) (lf 119310502125705)) (lf 16577880243) (lf 900806791725080606))) (node (node (node (lf 13221798021) (lf 131948912148547) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 963857187447865374) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973401625) (lf 129755660517446) (lf 5973401625) (lf 5973401625)) (lf 3522845)) (node (node (lf 25840603750407) (lf 1080958478233501740) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577257623) (lf 864786791067549742) (lf 16577257623) (lf 16577257623)) (lf 15101305049) (lf 3162467)) (node (node (lf 118207768879251) (lf 7084324427007554584600) (lf 118207768879251) (lf 118207768879251)) (node (lf 1441187619047702584) (lf 108860778528776) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1080992019110461640) (lf 864774695835664408)) (node (node (lf 122058542669974) (lf 7896017197248293535772) (lf 122058542669974) (lf 122058542669974)) (node (lf 59928551661581) (lf 118759604551736) (lf 59928551661581) (lf 59928551661581)) (lf 974951) (lf 123156577386563))) (node (node (node (lf 13356032135) (lf 810731505474502680) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 98967321411636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311374549144) (lf 9076843038133824847960) (lf 119311374549144) (lf 119311374549144)) (lf 3309875)) (node (node (lf 11745222791) (lf 900825488254632000) (lf 11745222791) (lf 11745222791)) (node (lf 12953526425) (lf 8265042163909842763828) (lf 12953526425) (lf 12953526425)) (lf 1990819) (lf 3375485)) (node (node (lf 31337759301653) (lf 7379562404179991855128) (lf 31337759301653) (lf 31337759301653)) (node (lf 109964384813188) (lf 118756651761676) (lf 109964384813188) (lf 109964384813188)) (lf 7315497005) (lf 711654507528044572)) (node (node (lf 125905692598437) (lf 1080949679992700956) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839167571) (lf 1769560) (lf 5839167571) (lf 5839167571)) (lf 1693418338862694456) (lf 1080958479508570156)))) (node (node (node (node (lf 1204359) (lf 900825483422752832) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 774706002963824670) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834326425623) (lf 107764488110136) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 7379454317793767399556) (lf 92369581113374) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339638464533) (lf 8855220876281263800364) (lf 31339638464533) (lf 31339638464533)) (lf 6241820749) (lf 3457357)) (node (node (lf 15944596496403) (lf 756690509505986584) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362575901) (lf 1008911876090396736) (lf 4362575901) (lf 4362575901)) (lf 9003074085041038983332) (lf 94568939913260)) (node (node (lf 119307280490633) (lf 7084261378811794538524) (lf 119307280490633) (lf 119307280490633)) (node (lf 48933166964745) (lf 134150351650836) (lf 48933166964745) (lf 48933166964745)) (lf 7584211053) (lf 1008913529384468508))) (node (node (node (lf 2483200005) (lf 963880284506996808) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 7379562407478526738462) (lf 11745468587) (lf 11745468587)) (node (lf 8191327264458147414166) (lf 9003074058645175894072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 86321394720901) (lf 11275468876) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 8855337969871575646252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843423) (lf 3391835)) (node (node (lf 702645114753925252) (lf 711652309645639704) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362592287) (lf 81372987424776) (lf 4362592287) (lf 4362592287)) (lf 16577781927) (lf 131952335257712)) (node (node (lf 103364630315148) (lf 7084324429206577840156) (lf 103364630315148) (lf 103364630315148)) (node (lf 128106595131529) (lf 1343524) (lf 128106595131529) (lf 128106595131529)) (lf 958565) (lf 89620801552414))) (node (node (node (lf 4764803079) (lf 123151745450051) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674276) (lf 1008893184392724510) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973385289) (lf 9003056051943247773766) (lf 5973385289) (lf 5973385289)) (lf 3490079)) (node (node (lf 9731956875) (lf 95667175915566) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675349635222) (lf 8855337970971087274030) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1925349) (lf 3178857)) (node (node (lf 10268893319) (lf 6641611576436974796824) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 130851011411976) (lf 565315) (lf 565315)) (lf 1080992018976014504) (lf 83567984271384)) (node (node (lf 319523) (lf 864776895462899740) (lf 319523) (lf 319523)) (node (lf 100344827939107644646129676) (lf 134152767569976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 135805928259798) (lf 878300894926897196))) (node (node (node (lf 92918464454791) (lf 83572548075544) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664227982) (lf 105564391243840) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778323) (lf 3359035)) (node (node (lf 79724123619464) (lf 1008911879311720512) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973658265) (lf 1080962874132234292) (lf 101716973658265) (lf 101716973658265)) (lf 7852630117) (lf 3473789)) (node (node (lf 48932092846103) (lf 900803493458673688) (lf 48932092846103) (lf 48932092846103)) (node (lf 1630279) (lf 129751902421006) (lf 1630279) (lf 1630279)) (lf 1080994218402152620) (lf 783712101566103580)) (node (node (lf 125906229502117) (lf 8855401011470265925660) (lf 125906229502117) (lf 125906229502117)) (node (lf 1089988771729391762) (lf 1998964) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 208914994790460) (lf 878307492130979886)))) (node (node (node (node (lf 1335435) (lf 963875879145439267) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 7084333437505344225310) (lf 128105521160357) (lf 128105521160357)) (node (lf 103366625961301253300994070) (lf 118759604551736) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293443)) (node (node (lf 11476770955) (lf 864777999537930270) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 810742496564248620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241755165) (lf 3342675)) (node (node (lf 29139004465157) (lf 7084252369413516525592) (lf 29139004465157) (lf 29139004465157)) (node (lf 499765) (lf 963880277192048712) (lf 499765) (lf 499765)) (lf 7986864231) (lf 105564056191040)) (node (node (lf 972861642219094152) (lf 7895918118056491204636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259970569) (lf 101165136543766) (lf 57729259970569) (lf 57729259970569)) (lf 16175194345) (lf 774708756708950046))) (node (node (node (lf 10000343173) (lf 1080973869248479299) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 8265006123018195828766) (lf 15772016811) (lf 15772016811)) (node (lf 53332287348821) (lf 127556503011396) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 6346382602072256233604) (lf 131952670802032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606359) (lf 963864884029325356) (lf 12416606359) (lf 12416606359)) (lf 1826975) (lf 3539291)) (node (node (lf 810733705035423876) (lf 774711505085366296) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516127) (lf 1114120) (lf 516127) (lf 516127)) (lf 7584161865) (lf 774708756306296856)) (node (node (lf 990895282651824268) (lf 7895981168451274506268) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1044945627757707400) (lf 108862791794726) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852433461) (lf 1008893184392585246))) (node (node (node (lf 9597689991) (lf 1008923977362178134) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 864785697729937452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510288921) (lf 129757942218856) (lf 6510288921) (lf 6510288921)) (lf 3227941)) (node (node (lf 96217938927759) (lf 1080959577745129518) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737953542169) (lf 8855401021365870575662) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 3252619)) (node (node (lf 14429642899) (lf 8855220865286147522584) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 90169349013516) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 107212584943640)) (node (node (lf 1368227) (lf 900805692481929244) (lf 1368227) (lf 1368227)) (node (lf 14966907023) (lf 118760409858116) (lf 14966907023) (lf 14966907023)) (lf 7986815065) (lf 94568939356204))) (node (node (node (lf 92918464454789) (lf 711654512695427100) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834157) (lf 963880282695057480) (lf 7583834157) (lf 7583834157)) (lf 1827037) (lf 3408193)) (node (node (lf 9731932296) (lf 1008916277358231624) (lf 9731932296) (lf 9731932296)) (node (lf 516147) (lf 8855401024664405458996) (lf 516147) (lf 516147)) (lf 7852564517) (lf 3383707)) (node (node (lf 48932092846089) (lf 83568521478168) (lf 48932092846089) (lf 48932092846089)) (node (lf 12027736550504384708614) (lf 107762072190996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1957999) (lf 864776894858919964)) (node (node (lf 8412526040113556504708) (lf 864783498035593246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 64327403610133) (lf 134154915053656) (lf 64327403610133) (lf 64327403610133)) (lf 7986864191) (lf 900818892459933748)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080969471201927232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 8855220868584682405918) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311441748119) (lf 134152767569976) (lf 119311441748119) (lf 119311441748119)) (lf 3449251)) (node (node (lf 1155085) (lf 963857191340261406) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 7379562415175108132908) (lf 134702322573477) (lf 134702322573477)) (lf 1826911) (lf 3473749)) (node (node (lf 86321931657363) (lf 8855139800492854706200) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559221) (lf 1008916274136907848) (lf 12953559221) (lf 12953559221)) (lf 16040927463) (lf 9664364611)) (node (node (lf 972878684850651272) (lf 864783497901375516) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 119310502125765) (lf 127553416003606) (lf 119310502125765) (lf 119310502125765)) (lf 7986913395) (lf 810737553727979550))) (node (node (node (lf 11074117765) (lf 117660831105100) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 7896107270340352737310) (lf 7315234829) (lf 7315234829)) (node (lf 6510288983) (lf 135253084520516) (lf 6510288983) (lf 6510288983)) (lf 3375389)) (node (node (lf 774704907278172292) (lf 900814493138354220) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16577405095) (lf 810743595539005486) (lf 16577405095) (lf 16577405095)) (lf 193520556818524) (lf 3440993)) (node (node (lf 47830836387863) (lf 92369177968664) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564847) (lf 134149546344456) (lf 1564847) (lf 1564847)) (lf 128108608430249) (lf 810731499300347928)) (node (node (lf 1288081174635470862) (lf 7895990175650529263644) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5167996939) (lf 130853024677926) (lf 5167996939) (lf 5167996939)) (lf 134706416615604) (lf 95668787241006))) (node (node (node (lf 10134610055) (lf 711652313672171544) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 900815594260594734) (lf 3154436111) (lf 3154436111)) (node (lf 119311441666201) (lf 130857722298476) (lf 119311441666201) (lf 119311441666201)) (lf 3309863)) (node (node (lf 10671480971) (lf 98965710864436) (lf 10671480971) (lf 10671480971)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (lf 1990891) (lf 3449251)) (node (node (lf 14429642887) (lf 810731501447970840) (lf 14429642887) (lf 14429642887)) (node (lf 46734412161093) (lf 134149814779916) (lf 46734412161093) (lf 46734412161093)) (lf 7584194637) (lf 1008889885857701912)) (node (node (lf 10773348923200854310916) (lf 8855337961075482624028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130855441318030) (lf 118760544075846) (lf 130855441318030) (lf 130855441318030)) (lf 7852597305) (lf 963864884028997667))) (node (node (node (lf 110511187435657) (lf 810733704497758236) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482931) (lf 117659019165780) (lf 1482931) (lf 1482931)) (lf 1827019) (lf 3547567)) (node (node (lf 5570224147) (lf 131951059927116) (lf 5570224147) (lf 5570224147)) (node (lf 1548459) (lf 7896107289032050409536) (lf 1548459) (lf 1548459)) (lf 15638241477) (lf 3539327)) (node (node (lf 10330573028832560988168) (lf 1008889885857841176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15503909063) (lf 127553281785876) (lf 15503909063) (lf 15503909063)) (lf 16175194347) (lf 85767007789084)) (node (node (lf 96218610196615) (lf 963862689837924382) (lf 96218610196615) (lf 96218610196615)) (node (lf 102762974726248130400632852) (lf 135255768875116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1720439936224313406) (lf 98961684193332))))))
set_option maxRecDepth 524288 in
private def p22950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa217cc67105f109f6333827c8c2b19a413e422d8cc608b2049c62d0125000630a80008c27184c00046178c2e00026dac49b1a5135560328d5483f701540fd42d186b20b42162c38f0589350e0ea8d429a3f0d7468f4c2980aa30a2308c3570c2136ce19d8cb299e70d5c679463386ae18ca104c1d7041107de0ea81f683eb07540fa41f383aa07ca1b3c35706cd0e0e1ac838287df0d741f741f183aa07c2643c31d190d0f8e29683e299db0d5c6764db1860a0c0c1654daf803e136c1044dad8286007a12bc0cb003d094612882ff04ad36ae23d83e09b53161c2cd4da781b603ca6d2c3a706b210941684da388ee368623d83dc99330cfc64c46618ce6198215ac2b5060d149e29385ce8cbb197429c4d9f80760eb46ae4cfb894633ea6cec3410385366e24084329b33109c233469b8dd61a6a6cbc10509050d8e1a783629b2b140c66d4d9381c2007a6b2c1cf1ac9364620a86a988ea1aa436f86b08c5715542b645dd8c56177429c4d8d831a36326a9c0651aa50f5e1eb848287c70d64032842b07050f7e1ef847f07c5363e0c78d8d806e022a337c6f70cde0be26c5c16308cd146e291851a9b130c941584d878b42173a1b8c35106e136160c78d83806e021a6c0c32104990dae1ab836a9aff120423f842c9afb0bfc1334d7b86720b2417e834c86d30d5c02083689aa7148c1ac83a51aa535ce15b83069acf359c343451b89fe35ca162c04f0a350b0e16182c5060d35e629183a11aef13fc2a54d75802a02fa6b9c3a10a8d35c604f80f69adf358c2b64d6d81b603d2372c3d901e91a0637286809ad706b409a41fb839e14740fd451b86a2146c20483749ad333643424d678d72197a211c4df0b15107e211841f0905359613081f89ac7137c2dc4d618b4214242744d5f88d20de4232467d86ae19f2314c6b90c5135760c48d5b80b2022a168c52d00ba0e0a167c2cf06020b426acc03501da34da6abc4fd0a9518be36b862e9aab139426c8d53884e0e0a6a8c00302c118de369863685670ec404642af85660bf41574d4f8bf6353663d81bc9a9712cc1bc842c9a9312b42644d4786220c6c5484d45806a021400680ba8b8317045ba8173178d17060b8817716f916f60ea803f03e115d62e084d10b7915c62ba84cf0ae1026e1f183db013603aa6a1c50d03ed350604a80b69a7f037c00f4d3d867e0b2265fc10102c11b4626685e3899e162a2eec6730da1153e2ee854f18b517762ee8cbf18a917762f185dd183d34ee08081329a7302540754d37812a02ea678c35719e134d619d8ce09a6311dc6984d33895e1324698c47b07b50db61ab836c9a5f126c6814d2d86ae14241b64cdd86863372695c33b0b1534a625884c89a4f025405c4c6b83b208c400f4c3186760d32341c0d501e91836306868306e530a628e837386a20dca1b2c35706c9177e61885df0bba30a2618cc310bc631aa692c35700760db2691c27f060d33f60c48cfc984717542e98c229a43075c29584e89a3f041c20f83ee9a3b12bc1ee4d1b8b6616c446f46558caa1b9637286268ccb1b5c332465d8cba1b3a371c06b0d061b8c31246f58dea1bdc34c4d19845e099a68bc5b30b6229a268ac3fb1a271bb434ec6df0d3934465f885d117dd343e27485a509051ba628f85488c3b1ba430e86bd0979343618783469a171bb436ec5e70c3f187c36e4361869e0d82684c6e30d05077e0e681de9a0f10cc2334d05862e17ba681c4af099134062d184828183040409740bd817a00140604c85868232122fcc5c90bf133fe18d85670be5112636086c30cf504de2438449097504c620c8cd10c99023e0988007026d02360478003011933f602c808c8c2301141b3460f800218443074cfb897e33e62fe8cf798f21aea31dc6df0c7518ce27f83648c3318643194cf5850e0c1a679c50506c933c6282836c99df08bc1264ced8a1a011c1b44ceb8dca195232dc103060d186e30d865a99c7079400f464999c61922674c57704d9339e24d862099cb03a41364ce38dee1aea670c22f04d9337e1788cb299bb12dc07481c88c631b4c3184cdb8b4216e266cc6e50d011a9637b86a499af190435e4cd599021af2669c6a50dee1b9a355c6c30d55334630f86a8999f0c8c0da4ccd864232aa665c5b3062e17c2664c5550add331e33686df0dd933161178268998714842a34cc189fa16ec26c8546997f177c5e3454f979217845f9454d8a9a13342a7429784f60a5a65ec4c30de132ee04f855b1955326e18c8c9a997331e43734cb78df232d66408ca699670c841a64ca7862a329a658c2f1069932be1768c70995b07640ed8306995708bc1294ca98ba617445f94ca7893216cc2f84ca599260d1a651c6770c831bac3204ca183c60c94126466b8dd619aa64fc35b06ba120a64ec43b07ce0ffa64dc4990ac217ca64cc27f192f08bc1928306992b12640d34c93990219da648c2dd05b2256a647c327024e06ca646c32504a5322e0da81b1064e04ca644c2e90339321e24c85f0990b052c0e3467d8a120daa329c6530cbb1b8c32e46238c4619f2363c60d0d8e132a641c101003d320637586e898ff19d463ec6f70c9131ee37e864f8d86193a63cc6f70de931de04f825298eb0bf41654c7385d631c618f834c98df0c9412746458dea1bdc33a4621865206d2261c6210c891306261846b0981) (q (ReplayFast.packedGroup 6 0x2041104f0d827e06ea785c0a703513c260fe8f0785d20892782c48d1c953c0e0aa815b003d3c06251848d0ccd3bfe11a826c9dfb0d0425a815d038d16fe26c84cd0b7d3bee1a0814b03853be625a814d03893bde25a814d038d11fe240847f08613bd60df86498c9212f21f2cc7918fa0cdc76081bf0aee030c1f24ef3986e2d2c1c58c449de307f41354eef81aa0e041ef4eed899a135c775c5730b353ba604f80c301e53b9e0fe82f29dcb01bc07a4ee388420f72770c3e7087a0ffa663ccc705353b7e031843284df0ba4101821c84d709bc181826a9d7b0c9c75e4edd81b6161c1364cff8912187630e8cfe9db707f41674ed98b860b2a6d8cdb104d13b5e22e8d2e9dab14040fb4e678bf638e416c8e669da717247524ed18d4e320471f4c8f8936323a767ce2915f93b3606186b89d97122c66542998b6e0a62764c3eb021532c619d8cb09d8f00dc0444ec59d461bb2761c5791d830cdc25585fc9d7f0f0c04e4ebd824e06ba731c10d1cc532be19d8cae9d570c6471785b70c8e1bcc755442389b2108a75dc4950be53ae622589709d6f17246858c869d6b179c71c85fa99d3030c6744eb39d5632f40d54eb183fa09a2757c5b31a093ab6243844b09753aae2b384950be93aa624a8cfe9d4f161c06d83e09d4b0f9c21d84189d471a741ff4e8987863a22750c2051a793a7e30b86ac9d3b15ac2b484e89cf3129c73c4e9b8b923a6619885fa9b9b0ce46e64e9781b6099a74ac6f31c7d3a4e172834c9d23078c14082a88deb0f9c21d85c907fe1bd42fd4e2989520cdc2e48e291c7d3a2e0588e8a9d1f078c1544e8d8af217f2745c0ab003d3a26067809c9d0f09fc1564e7b8b8639ea742c6690de13a0e2e18139059d3a0624885e71c4a17c2339c673079139fe24d8ce7036600f4056811f003d39be18b8e6e9cfb126c0d94e77865239da73dc15108611a8e32386a28dc3188c3704e798b9217ea73bc49b1c3d39d622589d89ce71b9c6654e718a0e07d2737c2990cda39b637685f09cd70c7424c855b0be539a60f182aa9ccf16d42f34e6586fe13a2731c5ab0559398623c8d029cbf11746814e1b89a2386a72ec5b10b662b9272dcc870b6225c272cc4911995395e64085b10bd9395615385749ca712c46424e2b868638aa728c43f0981393e19b85fb1c9b31ec0df4e4b8222069a724cc811995391e1588e45860a093a721c34d0606093a720c4910b6217c271fc5b1190d38f665c85f09c77179c71cc61f0df538de33486fc9c6b1a741fd4e33867609b2718c49b1b811a4e34983c89c5f0c4c24780a71c5b046c0d54e2b81ae1a22714ccb90bf5389e06b826c9c4b187c37646ab8d561bf2711c5c30bf519ce33986f09c431bb430f85ea9c3f02cc0da4e1d8c8218e270dc4df0ad9386619c8e1785be31c270ac1390b860b32709c1fd04cd384624d8cce9c1f126c0da4e0d830632fa705c501007207ca37bc3a90ded320e02f8c829c1319c434c84029c0f00fc07b4dcf80c2373a702c03f03e518a632f83850c5201aa6fcc0431bf1380e25a81c89ad700f46b54e01993208226ffc04106cd37f61cf8366805b13b40164dfb8a1a011c1b64665867232ba13cc66504f135962898391004e13b42eec5dd00d51086210841d090518c631881e08cfb011433e43cd879a1a4e347869287af0f4c1eb45198a3235926fcc2170a0237de15181f49beb13f42a3436189f20d826f9c27f059918c6318811c9be3010436b4def8a6208226f6c05b011537ae19c8c72805b00b411d81de9bd30ec401c82191ab9379e28581f49bcb09fc19f82cc9bc711dc2184de1864a32aa6efc5010752148c2a54147828e042a6eec50103e5376e19d8c729bb30fd41b14db78a3e36da6ebc03904a1375628681f49ba70c0c1294dd18a1a07ca216c4b30859196625b81c68c6318c432c46618a3a0154130866084af040412b8cbe9b9f09942954dcd85ce0d326e5c4bd0cce1af26e4c27f055114be2978208846f08dc274447d88fa12041f04dc789ae15b22d2c4fb0a91149e2d285269b8b115c21f88708c2700d407940c98c2603226e1c5210a95370619181b29b7f0cf40e14dbd87c236ee04c80b89b730a040854db78b2e151a6d0c21300b602226b4c5211b0d18be142810a8c2718bc3094d679ad207e26b0c47f099130a6048860e984700ec1b346cd8076017436646f780ba1ac2375c03b0dad1b7e02c86b48daf13fc1b546d587860f82369c52907051b361c184cd06d51b2e6b381fa8cc3198461446c988fa12041ee46c38152007a344c4b1039106c624d81b08cc31a2433081ce8d83165c2a646b99a0612bc6d5452b8a56082235bc63100011ad60b08341096e0722359c53107051ac629183828d5f340c2578da08cff0d5c6b045f98ba2308a1bac4a70bf107860e681e083f30d441ba41cf839e07e21bbc35106ed194633f86508c8f19fc32346698d8619a2350c6c30d811a4636186a08ce71b0c348463d8d8618f230ac6730c29185e35c86168d0f1ae434340938daa024a347c6d50d1d1a3636a868c8cdb1b7c33646678dd6199a17cc6eb05f119c637b86708c5b1b4c316422d8dae08b2265c6cd09951ab636584ca8d2f1b2426544758d6e11d234ac6b108e91a4e35984748ce31ab423a46698d6a11d2333c6af08e90fa634b83e88cc71a4c1f4462d8d2a) (ReplayFast.packedGroup 6 0x407e18a84930236069a65dc31d093219046408cba99d30cdc6744cbb9c3e32ec2f9501d808e375280dc4fd0b75406637884c31c95405e003800f01093f1e24c831d1f8e387a6f3c03f1bcd3fae7f58674a02b15141134f9f83d23e7a809c4ab066e06f2792c3371e4914ee29d837b076d38161938e04a00b401401c82a886c30e141b04e05824e381475e497f92fe11642298b1e92ff25fc2278974a0230c7c618441988da1062807c3791f5f12cc7d7500d8aee030c135500b9f3a17f2804c2351d7d401e0ec81d704d13ffe6c98ffe9c9b3b0419b84ab1c994016154850b03e5135e26b856ea00715dc760500182b2054c00f4fff84d63bfc102801e9ffb00f401f82ae964f114c5934ffb8d5610527d1c32702563e8a0bdc64d0c7605ea732c3e107be0f0473248419082211400f4ff999723eea702c50b1c0a0aa27fbce190c0d385625583371c293fd63738e409c2b31f463c8e148a170aa428582ac9fe7170c2194fcf895210f47e74ff1863639027f7c4910bd93fb637e864f1e853fae63c8f349f4304a47d04fe98a8a08927f3c05701093f9616e8b349fc7324c6434fe182263a52638c33d18e1321625b8c849f8f191c7e34ca399460d1a098c4a90261387670e81809fb3124c7ec4fdf829236727eeccdd146d3f6e249830f1fb3044c0d34ea1829e3a8214fc305053e093a7d9c32503da3eca7dcc32503da3ee26a7c5c30272353a7ebc0ad01393f267e4864c9fab03946ce4fd3863a32527e8c37b07bd156674e855909d13f3e1f381309a9b0cdc2558d4d1d813f361c48b469f6b0cdc7da4f93863a3e4a7e5c27f05913f2631d817e9f8f1bcc2fa4fc5864a04ac05a81ae9f8700d40424fc186f212cc1ed4fbf806a021a7dec0571f7a021274ac31d192a191c74a4fbd800a03aa7ddc3351cf13ee601a824c8bff170c2ff4fb5845e099c66280c30aee3ed479246398d3618e27dbc05b0a5d33962bb822f068633927dacc7b1d813eae1178faa9eab15ac7aa4fab86863eaa7d9c0b504993ec609c81c69f5f1b2421741a3821a068a7d6c3110be13eae2c38ce48347027c0d14fa983c609427d3c2e30c613e961bc83b49f4707a41544fa183d20aba7cfc12905513e767b786fe9f370de41ef4e159e6a38540de4f7d83b63df27ccc207198933a67608ce91e493e5e1e38c0e9f2b32f470f4f939902190424c8e1f0be6027c2ad8de09b5b05246d64d3f8b563762072c0e51a7d3e460f1855b0b5639127c7c4990be53e2e64085f29b27039c6c94c978502325a071c499063a3e2c0d340dd81c603727c6c1ed02520aba740c5b108a63a027c5ccbd190d3e260f68d269f0f16e41554f858b720ab27c1c1230256007a7c0c5b9055d3d962a28f649eff0e9c1ee485b860a0bfc15540dd81ba007a31ec63d0cf5216642c885b09d115661e085589efb0a0400f4f4d80b63d327bdc04107753de60d98f75036908de6568237060d3dde01f8ddc9eeb00f405d4f73836a06cc01e8d369ee30a0c183425584aa0ac278fc35b1e3d0a7614e83069edf188c1a34f6d865e06fa75dc55f1d7507ae0f582269ed708d47094255860a09527b4c57f0b0613a27b3c32703653d9604181e3044d3d8e25983e09eab0c940f78f0d845e093a2c0c5810b0a13a2162c38f05893a3619a8e8c84df01cc1374ee581a63b92734c4a91e19392e18a8e4a9bb30c94734403180623762331c3550cc518b61aa862c87d30d541f4427d83a609f230ac1d30c2908b60e8822c9e170c647854f3589563d5270fc31d1e690d8601983609c1b01647064c278652387a2efc33d0d1117462ef85d10bb2175c61341cb896e072a0fbc50703ed382e2848d6e9ba3011c6e846eb8432382a359c3af0dd5019e03386b29a87011c6a14f5f866e31f463c8f5e9ec30cf477b4f5f89563d540de85c3027210c2785c4971e153d76246831508ae12f466b8f049eb712ac3738c7d18f23d660df8f5784c63b027aac3370bf5398e18e84990c8232040d38e63190d3d4e2488113063a069a7a8c1fd1a79072e1a180e9039510a6296842907053d3e25184bc9cff0ca473f4f4d80ae09aa7a5c0b31d790806100858519893d26250848d09793d1e0ae8d9c826304c40de4f4586060bec12746b7812200ac35b4f43895204fc0de4f41896e3cfe06c81c89e7b12f467bccf70bf5384e19f8e129e77052c1a082c89e730c1417e81e3049d39161928e4505553cde1888e409e6b12640d44d399a720f82799c44b15f934e669c806307b507de01f824903ed35d61a081c69ad700f40d68d751ad53cc6283824703e535be022836c8cbb140c6b741cf8cba073a797cf2f10ce044c43f4f2f8236045442e4f2d8a0a3cae020836c9e5304540f04f1d89f63c72318c15103310a5627b82950c613c9e02281349e4b12ac0df4f2389320c742f94f2198fe0d1a6f7c0671bdd1ade35b811c8caf00dc09a4279805a09e432b4f1f86b20f6a78ec5990a913c6e43c88af014e229278cc0810e1d393e2558e4e8423149410846e38dc63c6445e827311e13c661388275118d1b8e45c88d704ee232a108c2110a9114663298518858b013c37182c49e2f029c45c4d6589be15ca690c04f1ac91a1e2aa8d208cbf135c2b9437783f6197c34383769deb129477a4f158a4a0822306c3850c193c4e0408545076d3c4619783469e1f))) (q (ReplayFast.packedGroup 6 0x19046408fd31c3e321c79183c50cce0fc44155125894e20bc892874d88ba1d347f0882aa24b128c4194f95813e3dee7ca8f2287eb0fcc1fa80e2857300d47bd42b585720ad24d1c1150222268a534ca69133a044c49d4d8d80b63632890d12117cd2e965d28b99081a2f925d2c40b08122e925bbc3f716ee0fcc5c143f787ee0fd45ed512389e6077a890cbe9071a2f72652c31d194a3c8a88fc4b90c05357602e83a71b4a022c6ae8193059937de0218df69a1f0d6468741cf80aa073a0efc23d03bd2d8611e8b608113016c01c820d011123fe2b0856711fd145619181ae839f14540e746c58662122c3624de789620cf40e342a5854a379a88eccb91d31446e55c8567164142368468ec699ef128c67b420980b6082288cc49b036d095619281e304a9445e24c84bb19aa321a362c3111e9e431435e86c51902188c88acfad0baa0d1a889cd0b1f5944461908dcca21f14f42cd510d866e39e278ac4a1087e12f2762ce590b6e3b12030c0611e29442e19a90c49c730ba471c4fa185de3e82108c4fd04213c1618a8f04a013038480445a9851216a2884c027175d3b8e2598ee287cb12ac1f246f5894e1bd212bc05f04ad399e1988e66a1f70c3c87d510781b203d2882c3350f393d6e1968f5a99f3128c67c84bca207134c27085728cfb0aac33e82a8a2030c6c2f850ff863206a287ec2fb059907b675489ae809307b40244f8b86223e2a6d7c1d71b5d43ee65181a8828f04840a350f9891612f287bc5f30de21a847a750f5865e3d0a63bce631c3e0c1463b4d0d865e343279ec4a5066e3cf2879c06707bd43c62cb83dea1df12cc2174e0b9c16216a876c065070543ae45582dd10c142be19c834c8ab342bc1b3423389d208cc2ac50e9899a0e0a850d0a10df933de67b84bea1cf128c74c430186020bec15550e5824e067a871c015000e02ea870c3c716b1437e082812ea1af075486b4f89864a093c7c48252a1bb37ec1db50db872e30d27c6cf8303650a7e19281ed1f1a0a7c15450d9861e06a286bc1d9049d4356320867721a70cc41a34ad18912121c5684ffd9ffa34da0a3c3eb028d434678586470de63aa2867c1511f9543367548890a19733b41b286110a120aba6b1c5031ac615ca864c4a3097d1a4666a85f08cf71a4433d50af808e42ba14fc325053d431e2448487107943162518f3ca187123424388869acb13446b250c18972181a85fc3271efa0ab415581d51f0542f625c8ff6a1770cdc77a50b986223c4285bc3330c9142d685a88909c8f075472350b590ee3c2c44d50b394123c2c4c741478502051a32fc4cd0cbd0016002800301d53e5e19282ac98373e5c60d4e7588aa39d2848c08101e9391e0eb821c97eb310c628839116912eee1928e4685630a04158466197ea2eec3308bde93e727cc4fb404982520122150c45705411926252864903790a8621f9090853b0a8414e50b18a1216e2857c3250082011412a50ad9e720bbc6ec50ab887e112c58650a9870613641f750a78502048408550a5829a117c21750a389163eb2453c8a711552efe131825f177d428635084bea13f136426685b89f0f07540ed84e709aa3e1a84ecf370622329284dcc811d511e6e3d68ea90f353cce22a8f32a133112c522509784e224e24f9c9f304e227c284ac2ad0b42142a848c44b12f93e1635084c0914f4244453450b8a163e12849c31b1511424613888a499d331e463e822f067e33a2847c0d91df1423600780030269422e03e80f4a10f0d047a044198832332a833c4ab210d39c612980431ce11ba637c8e8c8bc71ba428f85e29f1f0c743208c811c3e3e3c04f9066a11304fc0bd8f42a10f0c5c842ce8d19723aea79fc4b7067a3cfa841c1fd1d2d420665c85f2a0ff04fc7e450658b66419283ec0b516ab04940d74b2d965a2d9c0b98b54a0f700e40425079802a003c075503187b20eca0f4c2ef03d201ec10e4e2d862a124c7164e39828a40c22f4ce390bd141de19e8658a0eb15848365073862217ca838c0411a6d3f7e0728fdf003d343e2968d0e9dc30454770506f892a332a836c5b30bdd17d618b85f4a0d7030c1ef4fed866e3fb473c4d4f867e07f419b84ab1ea2353c1654cb5862a32d2834c24d0aaa141c2b650678ab60942832c5b115e5408e19d83212045418e14382ca9f6b07f419f8fb49b5711dc6d5506183fa0cfc662500b8662402a2d4c3ed0b51417e1448306a0bb005400380b8a0b731f463c8ce8a0b316dc24881151cdd415e18590329d270ce4749505586f20ee281ac30f2069414e18b8ebaa0a3407c65e8e588dff0c7437f504f83ca01ec11346ff8df21bfc1498f6ea09b07540eb821ea097023c0898b74a09300d405c5047850a0b3264ac499192940ce1989032a08b19d4821cc791cf1410637c8e78a07f0cec749503d881606f281dc2fd059936c619f81fd05ca40dc32786fd1e6a3b042e185771b6140de172833709563c940de80c3027240dc709503984d20ba481bc3051ea1409619f9024a06b0cc465accb50cee40ce16c834685270c741495031850a3d42817c2ff0699409e1268507204d40b62bb8374a057093c814c03f0a0207d2813c03903e9409663e8c791c2a0c146745023845e32ec37c864b19d1408632386f3199540666538cb91cf1325680c8ca6852719046408c950526321a14cc11b0531) (q (ReplayFast.packedGroup 6 0xc41ac86f10d421c14251801286b300c470c8ccb0e2900c6005803106b2136c0598d31199d136e1ae813109161d5c3b4835d026200c41ac833720d63bd2269c2db0bd50d6e16f8df286af0cdc7a141df81b609aa00ec339003340ec6e6401388ae12f2005c00b22062faa005c00b00261f62005c00b06ba04c426d84d3218e152c3c781df086a006425184bb0d7a32046658deb0f9d00661ae813100161e3c0ef843509a6136c2a590c70ace128c25d86bd1902332c6f587f8801700c41ac835b07b63f041ef84b7003a036c005879d0f6a3fe43cd400b86b200c41ef80c3001610d400c401d86b200c41ef80c306b60f6c25b800b086a1c2c00cc35d0262122c85d4013806213842698eea80170d5c1ac83b506ba04c4018835b218e0f6c7e083df096e030c005870b0e4e42ea005c03106b60d641ef8fc106ae0ed41c2835d02620074009800b0032036c0408daf0ea219823c7c8250ace1f523c0ccb91d51146624883e7022a3b1215ac33105ba43ea018c031039f0d740984031a18e1fbc42b85870062321486387808063215c0e7833d006220fc2cb82e51cde0d64009800b06ae021440e83b70f8900c6737885700160d5c00c80b90b2a31fc01841cf9cde128c42b858d0aee0d641ab878f17aa2f741918597218e210428c8be919f613ac1958337066a0d343ce81cf045e0ad45dc4841a18e210425f476998021da23f7c4a30fde12fa779c0d71e8d39be8638c0110ae161c3c0c4a30aee428476091050bf91d6e1738db28ea310d43a8875a806300c43c0481d90ae165c40e47ef90ae15dc35d8c790fdd346668c8f0483eb07d41274e498186393224fc0d7093d380e8408ec08fdf17f419883350b0e1fba64ec2f1107d31fe5ea90e117d5215e1ae860290a301fc07a4845863208fc0d448418d761af463c8c811d821e6a3c7c78f19f60cdc385483f86460d32419d0f518fe3c4228cc35906ae2f5428c8bdc903b0d641ab881d1de60e24415c391168920761ac8357186620264158c448fd30b642d985c322251f9622483468eaf115c22587568ed300c43b447c99c921af23d4cf850de11e3e24684890f011d6e22b843f0eb51cb6249856d8b6a3272272d0d5034d118e80f86a307fd04c63e4856d09ca04c4396803108c620fc419846903bd118e3c7872d10120bbc3f4812708c504c62b6881d062204c400e8013001600642d982d9108212546658e6f0de60bdc7b7456d8f920b94018878f064642ba272c4e109a615b43d484d309ca16e47018bfc8ec32ddc5be41318262215c0988761021a134c272884510a20454404872d064e16e42d887e49acf324c78847e589c2134c0d780b30fca32f62b98bfc8dc31b842f54c11866240ca42bccbd0f1d1ee618f8d6688c7211424a84e508c60b8c13f83270a15118e40e843509a6139440485bb05b216cc66586ed0c3e17ac822853506b20d5c60a8c11071220cc03f83b682631cb47e6881d1e2610d40869045214a065409c84631066117c42b885107ce052c3dc832f0b9204c2231c38502a2118a852c07d0f91411617487c8a07b0e2c59d4bc3966a2f041c58bc2a0670c2c82290329f9b373419180310f1d3f1e2e48cb7996e3cd279cc3231b993c7e25a90a49e3b01fc0cf4f1383be20cc3a8872c9d1f3ce46ec4e038b6221426b3c27f05be0ab23f2c5670fc9346666b84c0997b21440898760993f0cc486248498dce39623f4c35d10121e3c1ae81df10661cb403f90e48ea30d641ab87508fb31f6442485670fd11f662af85610fb12fe65d28b9c97cb0cf47014b698642390a42cc33b1a3120be11d8fc6902308ec5b447a989c2136c26984e510b2157c42247938b622ff224fc34303910d7601884e109a6127c1ae849b0ada1e043c9877d8abe2faa278c0ed1b450d761ad835d095e120a24fc0310c0213c4747849e89e3327c1ac83570766165c6b3449f993e13c41ac835b06ba1df4408849b1b6a0cc424187a9093e12b4760882f197a1bf42e4864f17f240f45f24e8f8aee359e2578f1e89e30d6c1ae81df098a131c24141df86b2077c890403186ae2f5401881df09e214661c48be889e30d645ee41df86b22f74892838b070a136c269854b0a8e36dc2cc8bed166e2fac10c821309e22ebc5dc803300aa14640ef482b872e3f32390c82b1fa519ce13f83251d1d0fde17190ce87eb07440e982f887e312643398f2280630fdc0188851224a3a5442884d309ca0fe42dc8bee8063327c0d0801d00160fc4390835906ae0ed403f812f01020ecc8928be707ea1d5c26d835916f62f740ba8169178a2e6c78e82bd17d62ee427880550a3a111c6b380308e4344945f383f50e41394618f827f107b0b7c731475180fe0ed21fbc3f7224a1d4435e86411902387c1e38f228ea3126486443f787e212643a891250d7a0fdc41e483f86b20d5c7894751897e127c3a847ad8b62445a3a8c35906ba130425f8e5108ae129441f8751214a1eb2892c35717a932f626d84e50b9d327e26384c5193d30061ac835b096e3002321c6430d3a0ff2600c0d907b91c9e21f84570eb601fc393482b997a3c8a1fbc64119023f4c1fc8c8687e30fc426984e506ae20ac2dc85b11d2a0fdc5fb474d8b56043407143f187e220ac20384db09a613942dc85cf0b62172460043f1886a20948928499105e1d3441984bd0d7a) (ReplayFast.packedGroup 6 0xc3c3c5875d06560cbc77b87ae8f170c3c3ae905106560cbc77b879e8f0f1e1c09683310f161f0407187e320a23f3c7c687128fc70b643fe47c18f0e31a23c5c499061e07541a3875d194a43ec33b823f1f1e3df23c3c73103ae3e1c17d90ce8ee30c943b8425f98d2097c071477983b607546c4477183b607543a6c2ab0e771d341544731825a0cc427384dd0b9e075c0ed873105aa0b6416782cb02720bec1a08f870f3e200c73c8c7b20251cc61988645213a212a322c3310c8904b6198812d0e620b7439d47658cea31f463c8752825b04b4174876a825b1f043b287790f0e054409687710fae1e2c2d9831103ae0b3c2e18f350df232042f884851cbd04b60eb82e3025a3f2a3ebc48b0fa70c4416c8d6719951f063bc8efd0f0d1de60eb81db0ef21d9479d8e5302960d04171878b05a61dc4245843f0fd11de63bc82d5065e1cea3c1ccd51e291de62038f83027212a419783110ef21dc416c8f208ef3135427381d50f0616e424883e71e6e16c421d82af0dda0434751476d9e9e2d7411f823d16ad1d767f183468ea73c948068ec08e83129422b90f88e7742743c145f583ae07641a1856e89a70c2c18687cc890f1134243425f84be1d043a9425f9f0a3ebc3fe41a99c8e3c643e940b7867202da096c2fb1f0d02de05b834b195902de12f834d016e04b43f3855f0fad04b618f87cd06461db409681d703aa3d22096c1d703b2076c30085970fc6329c13486e709461f2c63c833516c502de1a685f504be135427381d506120c7c19180b70ed61f0424c85bb1ed2329c0d4882e816f1584273904d203604b426e84d50012075400b880b0a8e20bc04080b6825b139c826901b0a6a075c00481d903aa005c2a286010b2e09a409687710f161de42d98455091620bc88080b70dda01f430f84d30e6104b624c812d100a1fdc22a84a3047e12f466b8e1e825b00240ea8017025a3e3405b8fcd105d04b6004801b025a1cec7ea875d05b604445c3473b83aa1fac25181d703b63dbc39d8c87066a1b9c63c8b639db217ea417c23f047a2d8a3f5c111047a2dca2fac1d903b60c1c1a58e4706460c7c184876b0f821c3424c80f7194e06a604f86f1098606a22b7c0d704cd097e6568323063e135427381d50bea097c3b587c10f7a16ec2d9882e84bf0c8c18f834b09c6075c00481d909ce075400b904d1fbe406c2b780b701da2f2c5d88bbd17fa099c5b7829104be1faa417c82f176517d60eb81d50bea0d2c10e45f586460c7c184870d0ed61f0424c8ff90c8e1bcc2d985f49ff312646b881a89fbf138c2b784e703aa2d745e58bb11e9e406c3e6829117f93f660ec81db06420c1a405c5b310153f562d988049f9b16cc38947419f9a1d027e7c7c102361daa7e6c11b0e613ebe08887829f1b01f47234c938662396464984e09f0b044c08a87709ccb12a409f8e649f0713740eb84e70b9e0b3a634c5b318d13df62d987cc9edf16cc3a04f698b661f027a7c23f04762ec2634c5b10ff91a1e19f822f04da0ca41838285050e1a1c05680b5003d30966348c250ba630ba634c5d50bb631a247fc8ff1182157c46347ad88961eb206ec26d200e03727a4c21f0f790036006800301713c8679081bc838b003400181c49e8f09fc17182ac97a312443334bc997a22f1c2eb8bc89e8704fc22086489b3b03646ce41c38686035c0e14e6f868639ba789c44f06be123c2024d4d9f5e0f7c09c85771a9907162588d5101a20712782c33120853c0e27e8cda9df7426c35e4eeb888212f22efc3230936383c2ef81b29d8b16d41ff4eb388823d2274fc33105ba191673c864506b9177e6f38e270bbd3a761bc90ee8d0f08bc1338cab0d0e093274dc22f015a038475f4e8b8d7631e488644e5861e139231ec1810c7a0d1a73fc0db211539be25886890016071a732c32f02f705ec0de483385ba0c444194ca3861e0b746518fd888c7124c08d8462848f04fc7e742438486091c1834e27812a00f40054c8383920bec0da45558aaa14a42744487890e12f235bcfd30d6e387a005c00b190537ae0058f8c9bc3002c85f4233801608ca6eac00b1ef936be0058f829b5b002c8004d9380163f7a6a8c00b1b59338e0058fd498d7002c7ff4c01801639925b3c00b1ed12bbe0058d9281cb002c07240dd8016037211bc00b046d2a760058e7e94d3002c74e4581801616024d1c00b1e0524f60058e8a84af002c12b493b801631aa274c00b09d1007e005801e8d23122c25190c5097a0bd43484857891643da420c4911d8914be29782cc904b32e479a481d868a18123fcc7f9152a157c54e47f98ace1584577456f89f616642b741b7810e00dc0db47efa13619da1bbc51d00aa0dda3ecc4cd0b9d069608981a48fab002c129824f012a338a3e7c31d014e3aca3e2c0471ba237846ea4279847609e2361c00b015e1b0a3dacb97166a05945ba479d8f3624f416c893a8f370b6c16e8a648f1f268c53446878016141c3434769800e35423abcc5316ce0f1c61a475185aa4092393c4a31d351c562098bde8e17073427c80331d3d1c162e48e668deb035c77d41cf8b62124437a400b839e002c860466185ba12347a7844906b9138618582d7068d136e1a18e2686bb0c3c869435b86720d6a1acc4571a3100c619d8cc4801700c4888800a826302cc126403186ba04c4245835d0262)))) (q (q (ReplayFast.packedGroup 6 0x3f4c80987f3869e0d440b4816517ae2f7c1d18b388ee7126c264473385ba4272096c7f3025a1ccc30084ab102a0d541a98491087619c440c86e70f3e38fc24d87768e6704b4399476f869e0d541a984910b623822399c4af095611ac1aa83530992121424d86710cce215c37386f9103e20bc18b831d0ee61e443998caf1d1a1dba417c82f1d76214a40fc81f10261dda42bc83b0efe0c74417c35506a612443388ff48aff0c441aa83530ce219d43738f110bc23eb2096c7f3105e11ac681848508f611e425783450c0a215c1bc8fc11a961abc21785970b0615fc818812d0582153a42bc35506a6213479b84ab1d0920be2358d03090a0cbc188835506a612a433886750dce3eb42f083468fe71fcc2358351105e200c426837917bd212e24c8839892a1dfa417c80b06aa0d4c40288150c021e7c4298485093612ac334883b0f0a1bc4409c55f1e45202e426880589561a521f8c55f07e1200e1a783550b62124468a8f368ffb0de46a647f786220cbc88a446b886a116c230846b0fe61d6234ac4910d291fce254835506a217243fb841488d7116c235869b0fe610d4254846d0fef334437d910c8fe710d41a78355109a1fae2d8849107f511ae22d84350d4e1fac235846d092221323f5c45b09561a9c21a846d109a1a561a7835506a616c471a869488db0d541a8813f082d1006200846d08091fa6120829c850b08bc17e8285049e32ac01f801e8fcf0cfc0fe82690e1e0c1416a8d4e8e5b1cb44c647d598fa31e43f1448786a60d54333444d889a396442086f108de1a8424347cb865202cc65547c380c61ac23e0c11f0d851efe25885f5038d1ef614585b30aea2f3a3cac33106221b1424583470bb6178471e90e68eeb3ba4792476b84fe3e5a3a2c0d704d51cbe39787451232046c4b84745822204544ec472f9382256c0898ae48aaf03b47e1420d841a1cba281c5030aae02da004c0091c4d071600481c48aab00242aa4731801239ba343c0090d0d177e00485de8e2f00243ea46c380121b0a005c00900150a36004828c84670024119470d801236ba33fc0091a1d17d60048dac8b7700246c9458180123542274c00919c50a7e004829e89cf00245b344e380122bba072c00901c913560048a6889a700242c042958012268a12bc009127907660048a9c83ab002412b412d801219fa05bc00909d1007e004801e805f090c0f9401b805e0a5200bc5451e1d002600b801b016e1f2c1708008816f135427385bb18d2138c26a81d5176604b411e82391979006e00d85f5016d006e00d87310e8a1dd47f0881280371cc43ba8017063a006c04f8e1f0c8e1bcc720881280370764177801a83b3135427381d50fe616ec2d98bb316be08ec096401b9f1a1c5a00bc70d09a6005c0ec81d50f2a1dac098801a8f2b068426987310f85134e00b833d0f81005e3ca81d903aa134c3e180b7002e0c8404f824f0ab63dec3b580b30e19134e2fa87bd04e2134c3df45f5847204b200dc7bd0f8609c438685f50f7d005e0ec81d51b0202da008cebb0dce31e4761400989aa002400884e7002e16e46f0801a8f4731e463e84ab0f4606f23f2cf371e0a1b9a3f0c4910fa338f488647cf82723fca3e6c4611a051f2e19387ca8f5f31f463c90130f473a0c79a41e783ce3c323b8c16f02d62ce22f4c5c91cf2111c2f440c980a20244064450d8a1a37da14ac0fb05291cbe01c8dec8e5b39644ca4237846e3c4238ec2d903b5137619f84dc8e27125c3e7471182361cb22acc20f1b1906ee25581ba89bb401c635429f8966300214cc129053d0a3e6798558851b0c9c6f5423396ce08ca12fc31320e9097618e829884b70bbc7cf4237a04a19d20edc7e5097906a614281451a7904b60d4812d06420ce465641d788ae215a096c1a903b207540eb90d704a231bc194809f04be04b40ed8774825b097c04f812d03b712648108e1e83af076c0d4823703ae0bec19581d903aa093404f855b04b61c7418884950be61bcc311834705aa0b647c3871284b707640ea81311ef604b20ebc4dd04b61c44656832903ad096e26e871104ea1cba0ebc32d025a0c3c2ad81d703aa3c8c65286e70de20b5426187711fa6097c146828f0cde096c12e8595180513760ea81d902621cc211bc55b035208dc04f8f7b0eea02cc38b4237835207640ea824d03520ca43ba83250fe6414440941db8352076c26e82370e2d13763d781a8846f07540ec81310bea1dd43d181d703aa3e3c37c864b0ea5076e0d481db03421cc20edc4dd09aa139c0ed812d06520cfc11b47cb85de3e1a3b2cf8b0ced1cde24a907282630ca409844d3867e134a0d4c1a90f791c3e3b28f1089a7075c0ec826904ce15dc72441a98e6e13540eb81d909a641345da81a9070a36dc5e682610f960cfc13444d383b21c3c2698797867e420a269c2e10f9a02dc3e884d30e6e1f2c19683470cea31f463c8c110fc23bf43cb87e39eae3c9239bc2d50fc61cdc7c6870e8fc70b7405b87d08fbb125c87d47c19fb202da3d7c33b1fb11e7e22d8d028f172efc5b64787861e125c0d3425f84be1fca3bcc30f06621d72398c7310ef2097c00dc4d50012006c27381d5025e3e0212fc73104be04b23bcc12d0e620cc416a830f068e1d7433b85ab0c8232047e9810d04be1de471f883921a21f72398c7310f0e04b417182d518d2) (q (ReplayFast.packedGroup 6 0x105c34c845307f9105e078868b1e7e1eda1fdc0d103910bb62d8839d063a1264078834f06aa038c8288e41021a201c37682ed0d3a1cac1fd8435089e3c7441843cb8132007a1cec0f1082e0f2c3db839d109e10ec77e88548797105c078839d09561a9c3af869f10360f2c2bf46a7882e03c41ce8453109d1a7e20b80f10f1a0e7421a835506a6213c21d88551ec21edc255876f17a2043437c8dc11e6a11e423b8e7a8d2b1d94270447f88fe3d8a349c44b0f61105e1ce84170d1b10fc346440d86aa0d4c71b840c8d1b112c426440d866e103220bc39d0896105c251848b01e2181c1aa83531ec21ec419b87fd0ce2199c09c86e70df2332c2fd87ff0b860d6a20bc39d08ae105a33dc6f908d717ec2fe85c30aee11aa20bc39d08961d521cec39d0916105a28dc7c909790e761ce80f110aa03c477e87b7095603c434a884e890b0c2c2da867b068d11b616d87bc887305740a8873488370fac0aa81231b71105e251835506a6372a1f8c2d9100d0e761ce80f109160f2e24a8842829f05140a786c281a30344065801e8737122c3c18cca86a3172428d412d822a20da078c3cb092203c41e5839b025a0d44416844f0e4a202c1f84351879610ec1ce40f181e20d443a384171ca61e9220bc0f1066e106a1a8c0f1073620641a887770796124c089834f025a203c21c835507fa1a641aa8353094e19c21a8c3cb073603c440c812d101e10e41a78355090a0d44353869b0d250d461cd80f11032129c1e5812d101e10e41aa835108da105c3d28139096235d2242c49b079603c408681151ece1fd21e5c39b109a0f2c09688290f620cdc24243cb879620e407888148a370b6c2f3441b873620640968485101d0fc63c485df0f650f2e0788815025a0f2c1f884a706aa0d4c24c839d0cce110c37c841a890f14dc2f243f18796379c09c849907e1106e88687a687e30d541a984a70d52106a1e5c39b10990e761aa835106a6129c2e48d908737121c1cd8f3f0a350e6e1cd83f1086a1fb41ce848707360fc422e8755022238643ff439d87360f2c24b835506a60e743d884ab0ce218fc7e9468b86aa0d4c49e451b87360f2c24b83f108ba10d41a7835506a61c7c3818efd02261c241fe893d0d310f2e41d839d873620bc1f8439b87e210d4096834f06a20d4c1cd868b0f0a1dec383848f0a361a7c346868f073a0f2c0348d708d17121c09683230d160d3c5ea439b890e0fc421a812d069e0d443b3869f0d1a208c1cd85370c02211a3b3c3f1086a1d9c28d87848ecf20ec243849b1b8204341f88435069e0d54349c49107f9146e1a783550fd5121e1f880f1102a10d477e88050f490fc61f884ad099203c4096880f09361d9c3bb43f187e2126c6a443f18a36212c24383f10d25146e30088470c0204b441185370a3604b43d588228a370d3c1a8851a890f04b430088530f22121c3f64767902a1c9622787ec8d2703c41a7835506a61dfc38387771e7e1d9c255855f0d2503c639280f1100519ee33d8400906f16d420048039076113c40147ab889e20ea392c12d01e2208a206c7fd081a3cd2345c6111bfe4462242c4430e4903c607884850d161eac77e884c8e630ca467380ad036602d4398468b900612160788485025a394c41b448581e204b4414871f08b2110c3aa908f109903c6078868b0f6204b44148443109a11643aa84ab1cbe12142bf4837889e114c3a5468b825a1a2c22787a68d17123c255857e890f113c41b40f1890e200c3d880f11a5e1e12078c4ab025a20a41a7835506a20d4c24b86710cce1c7c31f868b0c964364792809f018603c4034839c927b12ac3384487890e24f421a845d1ca61eac3d949a386ce0d9400190e8927b04b42338487086a200c77e87b0890f12ac1aa8353090e19d424a8670890f1254255835506a619c424386e70df2215e3fb8f348a372f5c5f9851b17bd1eee01d805d010d0fc61a7835307e1100e21a87aa825b100c1a2812d029b1634302412d825a215c3dd84af029a100c09687b1100610d421d845309921ecc39a847b06f201fc7e085970771215e843814c8f570cc439244638b6a118a321c34f06aa124c08986431fb51c961aa83510e491e862e48ffb1cf11c962e48e79094e3fea20ac6672081053638f812d0e121054201880308a610ec38187251a5205343ccc4791d391056201843510061c7a201c41508061e843cc871f0fda10ec22987251ec21c0a3d0c4031e7e1052201c799025a126420a8709069e0d543d885b11c7e1fb4376843508a61a7439a840300fe043408d819f05da1e823ccc12d082a0d3c1a988570e121d9c24d8e77199e1e6404f87ab092a3aa42b386ef0d1e0f3a42bc4151073177c19e8f410e0d20be21a87ed89320d3c1aa8e3f0b62345220ac82f1032129c09687a506aa0d4c20a8777093219c43738e3f102910562e484a706aa0d446da843519ba10543f68cd10df63eea417c3790f3e04b43d2845b1b6a1ddc23c8f1f102a3f843a3441b86aa0d442e4841a903f0b741ae47fd86aa0d4c23a865103791fce3fe80c3037e393c32785c30dfa400c235c3791afe3f02096c4ab025a11ac69787f3103e1dbc3c247f386aa0d4c3f9882f2026192c5e8881506220cbc16e8f20905f1fcc086881f1c62404c3258839090d1fce23587f2903f11ac1aa8353093219c4333863f0c96) (ReplayFast.packedGroup 6 0x366c7e047c79bf6382a2c8c59117d91efe2ec8bf08f733b2c50a47b79c3e244a3d9c225043a14046db47b199962ba23d5d02b04a517062e08b2f166a05d459c47a9899a371a3b0c76117ee0fe45eb47a78f4e315c2c88c5e8f4f163c2c98c588f4b078c42d8ca08f2b094c283824c8f230e641c98b448f1b0ecc01d83b8851f0d94284828e8f1311bc7564785897211a45f347839c7e112c3d4477f823613921e8c3d108411dee3bd8809071240f23bdcbd310562f623bbcced04a11dbe17d8dd28caf067432b81988ecf3cbc443886f0222237a3b2c2ef1ec91d7e1dc83b509fe0db23accd1b179d1d5619481b28e9b1b24219428985123b223a5c0690301057e2258ac882af057c0ab801e8e8f16cc2d88adc8e7b227472c88948c4302d4310473588f2378a398c89d1e6e225a395c44b08ae21ba392c27f05a519ee2d883fe889b0454226461b89023f0204ec47b013913a66af847e88370f5c21940b5815a02d20adc5b71489039620d8fc509d203940ad8295127619ea265c61b09951c8e1ec859a8e3f0cec41f47198baa2fba385c00f000604ca384c2a1164e260a383c5b50bd51c0e320867720ad121616b8453022a1212330cd6917e118de22b8660816b02d400f4141861e0c2c4e34001828218dc00042b588a60ad237fc48d0912278a36ac33f1d6113762c3906083b3076436a800f0b0e137237acce915491ba62d985b115e11b56194907c8d3332e472c46178c2e1a62363c48b1df612fa362c64118ed1ade18d84748d5b157c2b08ab28d53042c00f40f189361cc2064c0f101911a9e07886b68d3f03c4385400181e2000234cc0f10d59132e07884ca8d2f03c4363461781e2185a307c0f10c1d1a4e19d8321045e35cc6d9468d954a0c6c7208b0c85730ae405d8d370da91a2e6ff86110361105e19484168d13126472540dd845e0ca41a18f551ee23ecc2698c9701b919ee1e18fd68ce315d45fb4669990e04342d587b88893112425f46679996271a316c3a707bd16be23a897c8aff114c2d88e211c7d15f64128ea8882f126c70781b3007a1032095c3271c1e126c7b3812b081b0d043df80950d110a1626a8284873b0ce4172883e856b04547624293856a128c4838293113e0e74444840d0af90ff619281e304fe1d321cec2b50946241c149839d113d0ad6149889f0afe241c15a8889073b177c4768331190a0e7443842b58cd223b415a890906620ff44628293113e105c37c8e8d0bfa339446942b58afe241c149889f056a15f67298870856b03c4149889f07fa23147d588d306620c7424c872311fa207c16e82b51fc219dc3ae8ca509ca402c2d785ad0aba0f14087857d0d2e18b433346698afe241c149889f0c02242466e88d3082e1ba20edc2dd03b515fe334857f11d919a64808475062e3864470457f8526227c3628c851b8911d67208cd51d5911262248794882f0c74640857e881b3f84480435585be0c7c13f8e6306a50a4e1aa88e10526234c3ea86e7082d0d5614988d30faa0d5446286e71d5223f21aac29311a60d5448482751c3223b21aac29311a61f543738675066e0d5444488fd092a10344768311068e41cc7d688b305aa3e42206c29311a61f5435d84ab0c02241c25e8f391b890d5614988d30faa1b9c31f8e1f1e46027c2ad8fa911650a4e23a88c50526242413b840d11d90a4e462866911c20c6c149835511da22cc16c81fd0e1d0d564708601120e122c1aa46699166194613f82e11a9d15fe75d88fc88eb3ed44594293911211d447684ab066e1944462822f0afe238437f85fd0aee19a465d829305f60d7482d86748cd3192c79280c3067e09b2328c889087222cc321cc7d18f218d60fe87528aff0c3c2558337064a32ec37c864b0cee17ec80983470b8604e416a8de488eb22243919023118a0fc44708439022f31f480981171e4910e624c863f0dce21147914417a0de23f2206cdb111650d566658c811e720d544384403a0b639ca1fed0d111f90fc616f9010873b0b7484e890086ab238433b905711da238416d87bd05ca22ca08bc0f10b66014464a8ca701c61bc407d81170986050470f8c290c690d4e32586f91e6a404c1a7c5c302720d6a0e5c6c316a9052e21a847e81e3072c0a580f109460e74246835506a63c046e584350c961be43468f610d260bb67608f2520263cd42bb834e83971a9c1ce80f1091a0d541a98f010d7a3c543ac82ed066e0cd439a843903961cf2176c6a7073a03c4246835506a6128c6e584550e963c0435e8f150eb210d433d414b85da052c07884a3073a12341aa83531e02372c21a864b0df21e94760840d1e4a404c79a857710320d3e06181390b8611fa176d0870e32052e07884a3073a12341aa83531e02372c33b86f9061e0cc487385db068d03c61ce80f105da206c0a5875f109e114c321414b81e2052c25584a70f6e2154847872a8297052c16a80f105da206c1a7839c829703c40a587c6869f0d3c33a835c869f03c41ce835506a60ff20a5c0f1073a0d3c3f8872b00fa052c3db83f101e20bb440d833106aa0d4c33484750dfa19447ac414b81e20bb440d814b06823bdc0ce840310a90ff633883f18926213a1a7c0f10e5603c41a786f50f6d0d3e0fe80f105da206c1ce830f1a9e1c3c13f83f085db03c442780f10e560e7407882ed0ebe044c249834f06aa))) (q (ReplayFast.packedGroup 6 0x1aec35e8c790c82320478582631fda3eec50242639e16115c2448a11151a1f7c19b8ef50c923cd4063813b0b8e167a009c26300250a562518457097a1aec63c8f3f13a63eec4de426389723cfc30340138912028c009814b8296265c4c5844703af1724885414b866e3d0c4e989bf0e82115c88590b70d7a170c09c8c8106b6199a009c0a3094612240a580130d761af463c86411902392c1318fbb142e075c3dc4263946a075c514414b89120cdc7a184bf19ee33ec35d86bd0b86145c63e86411902404c7258139027604f42e2814b06b6205c2cf41d785be202a0a5c8010ac903fe18d8e4116090326186830f1365028e860911f03ae0a5413180a3125a3bcc43640a383ae098c43681d7052a098c25180a3123600c44a4831b0a0d028e0eb829504c60cdc3a7833b04b2123406d84b30b0e3a9c2ae814b19c20ef44b7864112923c0422a90ff1dea192405180ff0191045e65381170dcd098e14a8cdd09161e14251845704c612f225ac8851c962372131c1d704c60a5425a86bd19021aec5068ecb204a0b7c54a41d7852a33740eb41ff810203da0ebc7b703ae07fc42f480f80e203d23dbc4a5091212e43db84be83b7159c50941d783fe076c0eb86bd190207fc13190cc8e57332c50341d783ae43021f2c33f1a45075e0eb81ff06460a5419d86bb18fa31e413184b920263cd482d81390b8608d41f28d5f0e6a3de2219c877014e22420ebc1ff03ae076e25184890e5612f20ebc1ff04c61af432090b5094a075c197848903b5075e0ff843304c6075a219c1ff04c6115c2528e1908651e5619f8329045e02cc655879519ea13542698f988f970b7486947c9819a034c00f47b78d7613a663c8f350b863b042bb8c7d202604e479280c309d20f92304c641131e3e4c40741ff83fe12e43048785852a198e06d858701ea03cc2ae8ef11dde185601a808a83ff07fc88f4131845e04c20ffc29506761e1441f80db0b0e36ac7cd80f504d615646e04031845e0fa4098833b107e0c8c3e581ff0b2a00c22aec0db1f350fa6059829c878b392c7858a06845b1d0435d86bd19023aa476589ad05be4092087cc951fc20c748688457091212943a086bb0d7a19046408e1f034e321c79180a1078a043c2d6855d1b96198c1f4822d0c2a0cdc33747858972180c14a86c70676036c2c38eff0e9b03cc07a8035017d1b1e19d86c5845e3b7230dce21199511fe79f893482630c8c05981311ce2145214ac29508fe12d43a645fd894611d452244b58636128c23a88fa88ff0a54860847f12a6128c25a44c1944a3d744c9447fa1820a542458f3f08fe24b40a58c811d9638644ae447f8916128c79f847f08ae12f435e8c811d963864512447f89160cd423f44b58916115c25e86bb0d7a31f463c8c810bfa404c79a8ecb0272170c1ad8abe86b316c44da429586b20a5413184892182128c25f86bb0d7a32043638ecb06722a1c16f827f1c2a3bf4502443399fe21ec68c88ba852b1e1486083590866122425184bf0d7a19042608831067a12d45f280cb038e0a5403c8b3701ee027c057803d0f6e05cc5bd45fd99023bf470c87b88983386441d43598f0a12241ac843509460cd425f88190d750d6686087850946130435d8c79066a17f42bb833906b20e7441f82610c361b121accefd0946130435d8c79066a17f42bb848919ee170c35e8c8108661f2441c83391c320d623e4c4b306f21f22219c489094a12fc21986ba8f0b15543c2483b89821af46408efd0f7120de18e883690730af413043599d5232cc4c48a0706b2248a41bc317131909865f6826117711f3e754894c8da31b446db43e598f231f425983e520263cd424087ce9063115c492482f9e2e21f22aac45708aa3ae2283c47512ed072e00381ca805f141c017442388461552416c3251d2104b6229812c89db13b40f0482b868a1e7228cc43d0a311eee1d187ba8aaf015c2ab4829845e384a411c2191bbd0a766d9822f06760c8414e475d861e1d7240dc32f1e411e3e0b1878e865b0cb41978a1e903331e4235474d84c623020edc31108ae076a0a5c4a50df2192c35e8f351d82404c79284bd0b8615dc09c80c30295075e45e831b0ace075a219c337086517fe259874c88ff12e422b88191dea19248858577018604e42e1847e88670de42598c7d18f206fc0de80c302723e6c36485770bfe10ca40cc45719f1167e643859f0acb387c79180a5014215742b2861688ff11fc7cd84688893128c224481581f60322407c98f1c962882405c3250b99202607980f701aa022a403c25701e50726878878c813b0724181809d190515563688554842b08542874287862e351a142c22f0509098e860911f050e098a39ec0830a8a1fd22e6cc810b9917de76588c8889b3b2c44a4263a18244448608e190e56122c2518d1b097a1a4435d86bd18f2320477e88070bee1cf477a826310ca234422688c8900f33e47608335112520162e88c649007129423a46c5896637bc15f82bd0865173673586c484170c8474942018b9a418a0ffc201045e082c0ff8cef1e1a02d482f84d48fff24ec12647fd8a8202da3fac2f104490a1610282848d0f21641028686850f161c14380e11a690a1e19d822f0642161c69a803101ce0a161838287040e0a123f8c5b1144d0a7614e824c8fdb0c14085893a8fd731e419a85fa8f93) (q (ReplayFast.packedGroup 6 0x1f5431f40a1892e0cc43ee80a501420d74272867518fa31e4000cfbb0001034e14b834f040a034c4364205840a034c43443f185fe08d47bc420581a6218c19880d30f0239e41498861040a3bf442f42058c8619d482b865110cd034e0698e2b125a25a419889771e6e42743a886e681a7034c4a38e2b12520cdc8688ea9122e1b9c24d8c7d18f23c943a98e79018625b407980f50f3e07f410280af0115034e06984951c56248c3e989450ca224da069ce2b01a612542b3907321a21b9c4868c7d18f218d448740d3861a38ac24d83311d521b9c3798c7d18f2188c1a380d3036a415c1f840d381a63b9407a892100b61d4a1f8c2d5204a249a0dac3271ece048c36181b486af0f9c20a434f869e2194434827110c50d3e1a78969129209c44a9434f852e421c24a834f12a2250c49283110662159c2f990d10fa61b9c84b8913129e0b8424d8f67064e1e8c0918e0f04061b0a1a7c34f128e248c7ad8f3712950d3e1388929053b3aa43ea86e6852f181c14b8f3f10e50a5e4bc8607052e24cc2d98317092a1f44665898309d21b9a14bce1912c503ee7ce8e98818f125c86c4001a0263c9407d80c70001093606c80f2848730dc6288395169505761dd8523076903c60788602829715d45fe40f18c0a03c42b8814b129225ec2b08bea829718140788571029625343e7856721a21b9c48f8c7d18f2177c49a90131e6a04e42e1835b130215d43c9414b81e215c43be40f1829621b40a588750296090c07885df10bd03c60a5824301e2219442e885f063a379c84284a702ba0a4a121c0f10296157c24a88651d861be464085ed0b6221ba078c14b0486093414b80f110bd0a5e66e890c849b052c1218db3045e0cec2af83211ef6217c04f8de7199a11341264243845e0cec2af849520b61b9c82985ed0b62257c6ed893e829739dc0a5897b1236090c4a982971e7e24b214bcec30df21bf4320864f0eea387a121ce77123638ac811892c8297090c23f829712ae39dc0a58c790539052e7dd89851c32052a14ece77123e1b9c71f8980852f39dc48f8e2b204624d2121ce7704860a5c79f890c852f204c37884c31fa63cfc497811b1c32249a121c2430abe125473b84ab052e244c74686f9190217b42d8891c852f12ac2af831d10263dec84286e70de2029439c8c7d0986404c79288151fa5090e2af8e7706420cec1178e2b1b660b5414b890d063a204c7bd86ed013e19b4666829d049a090c4934297845e0cec82d90230dce414c1f889148487077412185b3052d0a5607d86a6845b02d4673414b880e247c3b1811712c903fe06e89c3022a278206ec11102262ba2018d11f09161124018822d0026028c14a84db02961aec35e8c7919020d3c70c80ff1f762a8406e8ac6869f39e417a85fc852b3864583422d8146004c11684db0d7631e435e8c81094639e417a84750f6108b62518aeb08ae146a018c48b0062004c0518295045a278a14ac6370063122c0098295069e00c425c860708820d5c2e486910b6227821abc4db0d7a1aec63c8c810c8239e417a8669034d00c626d86bb0d7a31e432083571c963eec1ba857700622b6a1abc39b138500c67258abf006212d21a7c01301462c1c051801313c6128c22b8f5d097a2bac72886bc852b0d3c00984a309160d5c260827f09b61af425c82950c0d13060a5899286af136c35d8c7d06ae13021a7c0a30946004c37f89e3160e028c0098a47066e115c7ae90c50c920d3c57544db89423baa25dc2df1b91127e16d88d8889b0adc12143c5846a0f92065c0cb0be90c1618282ff0559004e0098343868a4302116c4410b92327a0f6cd3b208e04ca009d0c1002607b41168e1919ba128c220848909761af464086bb18f23eec2fb422d81460a4a0f6c0a305261224220814b0912128c25e86bd1902386422640138026447a087ce81144d00c60e184db0e8a0bfc15e8c308027043c66e80a30026043c01884a308ae07b43ca848908ae12f435e8c8102963aa450441ed8912128c25e86bd19021aec75483c4806300c406b849f038611dc6e08ccf02021b0c02c80f4806300c424484a303da110425e86bd190212240a58e191d521caa0f6c4a306861af4640803103d9043e25c86070026028c79f810f0912128c22084bd0d7a320435d8c79029638647dd87b8821f128c244810f045a0d0e24484b90e1212f2131c0d5101d08b635e8c8103db38647548ecb1531043e25184b90e1212f435f863b016614540868339107e0b543a580f68027004c24480a3021e08b4251845713a6098c25e834301ae1aec35e8c7919020dd42bb8ce103d908b679f84a309121b1c1168441029612f477d8988845b08b44cb410f8026028c08785070912128c22b84bd0d7a19047858e4b0d7631e406b83430aba15941ba85771de2295a2b2d02d19c1157656f8aa51eaa0c941178ce119ea134a283cf3f021d12fe34981c2821f004c24480a30946043c22b84bd0d761af43208f0b0c8212241e2814b0c1242ca1e2c6f51469043e0878eb30d7a1904244814b0d8e39441e24295863e20f2087c0a30946096424486c708ae12f435e86411e16043c508426393a6263c0a5c3371e85004e24480a30026098c14a814a84c7098c22b848909463d7425e86bb0d7a31e43208f0b097e3eec5438e51151112fe79f8aa484c7128c2448457097a) (ReplayFast.packedGroup 6 0x159c3058bfd0913166482a43c9894a146a09bc15b190a42f424584710aea1d1c5fb83c908be04dc252861c826f04dc51743c982b611c42458c8507921872238c15b190a42f45188adb160a12941898474826f3aa4377868f0de21a842b3813719fe129451943c98942129451a41d7872e17720adc1d702b61f5c85e8311094a11d454b41d782b63214506848903ae42f43338a0685430544644415b8542056a09bc48906be04dc23883c882b742f4642815b094a0c343eb847515d116de0a8840282b7226c5128a4502b616dc376861f13f601f4348909905b217ac29a8f088d2309c450d467b88ea2bc20adcea92146056c51244058b6e396468984048cdf3b042bb87e68cd32c1408d8ada8ccf0c2c25183310e3919266cb81348c87157c550463790fe30444404463a03e190435e844b0f12118a30cc2e91db5182668591008b7716c43e841e9932a1adc4c4405198fa06fc0e88050819b0bbc13f81fd1c723a840f4801f019a3daa1e2c2ef064e09fc71c83c51d423e8c00f453f8d5a2aea0a7c2e3029d136e3c189888827304c2098c2089832fc45cd841317b912de504831b1c8228ca246c53f0a8602da224c78d1fcd06be38681ae886f15141dc434380a206f214bc075052d0be6004819c854312242244295863a129477a8649097a335c02841d78896283a0afd09f1be9050e06783dc8027050c0eb91110025050e0af8143142a129414a8abc83af057c0eb8a86852b0c4431b41d782862854252831b0c6d069e7458f14829f09fc19381271d7a053c260415f9c32122c224815f0286004c0d384a5091612f435e8c8105f2075c7a588ca834f0d0c50b405180a20a540d34013802600c44a740139c32004c05182a085f326f471f8ac883af285c25281d6854300c44aa8ad10c11075e564909308e9050e64283430286075c79f801283af050c0eb401392a2004c56341d7806221920e5cfe1152d05267f08af48287321484381430686052401888688293052477e833d0526072c150886f0b620be416a883e83970a4c19a84a31cf21bec66884b7038e04e4769891c8293031c19a86190916136a0a1d0870062028c246829310de10dc0eb409d81b212dc7a08d9d05f6050c0a486c3039602742dd443998f210e231bc4751581182678a86090d7518d601a8d408c33410c35d460998f21c9a2f3c1fd00fa32c417f82f106761cf43d98268883316cc2f386d90db61a9464084188bfb01d40c686a88bef39642db811b198d05160a290468beb2d242e6c7910485167e5be8b7102da2cba2b2cb4b17ea0e345a3452f808a0daa032c06502c10b2629782c8869f058c1a7455d8a460f7a283c5450e460eda119c23309ce443a274c07f01ed13962e484471cf20b7471d44c1832a01f48024247866e172412344b58df2192c3f141df8b0e077a243c0cd1dfd0d767f5835c88ff124c3bf44578e06407a226c27114c510562298706880701f4644434f888e1c22118c26f0462048217cc5c91c763eea13ec2e304f90aae15580d9016201d407742ab9e82367418181430292160412b8e88855338b43518710852f01b400f427d84fe3812090c1210252007a129c2311d1108a6090801e83a70f9c21d846283a307440e9866e840b129c2e48ea519a639020aac337039d04762d983170fa1046625385c91da23a9207ec3791a621e7a078c3e70cf5038e19b80d38f0239e2065cdab0da6368a062c2571bae03da050cd9d01b2441c02c80a0814b44342e484430df6187c24340a182aa201a000c001052e1804078400181e2034c00080a112d202947d58928814b1254117833f080632644ac40a1814202947d5892c814b3ed4117833f20b619d485c8c99105502860508fab10be161c1178495067e416c13686750dce030c3fb8e4e814308bc19f8edc80030a5c06980a112a621b473b891b0002421c49640018e9e00044bb40a1852e034c0508869014a421c49440a592a239dc48b874312d6000618e8e951c8204643738c7d18f23c94062800081430a5c06980a110c20294198885f082e217465a886703c63e3c37c8e79018f3bf414940a58662029424a87d3129e0c940f1827f05c20aa4155810d0b56038c7d689130dce048c63e87a31c2a3c941018303018602d475f870c814b3d6c79b886e81430a5c0698e77018e02841988e77121e029416a882b12420c9477e85cd20822502052c33106ba32943ee86770ab6027c7c780a505e6407460d40a1819624e418884951eb608142f887870b56043405082d50ed620aa050c2051c3e027c24a87d306620284052873e8197244c7ad8f37123902961928cb506224274652875d0fba0d1c2ad85ad014a19dc129864104521e1c17c80fd04fa186408e40c7869e0c4424a8331082a32d4065809f018e3dec3ee863f0c8e156c16a8c790de639e42f885ab1d1e1132065c34f0662105465a84570196253a22bcfa90882156c16a8ca481970cc465a845705aa110449384b1068203dc07981c700ee032a22bc331196a0d7465286750ab631e47d48fbb089b249c77e8960882b39dc486824d016210321a7c4951cee0d3c20a809f018e18fc320864718f219dc3798856882b12543e98415129e0b84220c27f064a078c39d87a4882b12543e983111eb617cc79b855b1f52257a1a7c7d30622244c48a8f5b05c209fc69f85f0840b))))) (q (q (q (ReplayFast.packedGroup 6 0x349c824871703ca18ac27d8220853308bc8348caa8463078c1928ca104623722141c05d0705096e19282ef209e0a6412d853d0506135220ac3d308410d0e24d8f66828305041a18415206a09c44df8e7f134910564e390d115d50d0e1a18141002610e42e884a7082a27aa21cc0130662272421c8e788687394c0a08c11061a118c0b1834288c70c344c685c908c50fd65d2871517e10aae84e89d8828315541fa8141153217741558a288bbb2bc472086e71eb633a456143f58b9217741fa898d0622118a1fac163061e0d0e1988e790df20fd437e864f0c82129c2e484990fca289c1a18e4e8bbb0aac3f28a968baf1f9457a45558aaa0cc42eb8cb5136d175e25384150ba226d22aac55505b215d481a89e90b6226941748c1e8aab0aac1988e790df2320425384150ba21cb42aa89e08ba30cc480c45a784ae03da2d1c0e305263be42d18ef6897b16cc3f844a3894620142e88c2b0bb631b2251c5ab0bf2174463385e118590c665fb8bfb0bae2fc2121c5f50632436c121448b802629ca1f2c01314010f1679c827c866716643d5427d8c0e076624d80e31cbe0a4a071c0e303b20ccc1e2827c83b3038c1938333045e0f920aac89502aa237a071c333091607641918cb10bbe128c25e89f514aa038c53344bd8666122c0ec8e311b66064469741d989460ccc0ec84bd0b4e0cc466e8a0701a628922d3c32f11ba034c45d44bd83b20ccc2518adb15223374069833714410766199848b03b21812251cf3918220ccc2458e530936169c2e485b3062e12f45198a09094610ec2488205021a182409c81b305aa0bf47a889f68b4f0ccc24586050b66443437c8c811a0a156c37d861f0b92126c68184350bca14d46d445858b4e16142e7451b8fca294225ec317065206cc08684a3146612f4582448b8026238c79c848a8973172419b8eb48917304400983331612004c24a811d1fb9112e0fe903881f70cc407d43338916112c64783330a36177c7188a1509722b02199c44b191e122c28d85df1c62043444a88df0666073a28dc44b191e122c46c87e511bd112e6428f390916173419381271e8e16ac22583110026146a2e6c01311c516ee0098af28b5f446c2b0855f1561168e17d8f728917321424544db894e1052245cc110b46136c300848a8b47168c50b83351cf21be46408e591465168e47584910239155624a811c89b73ce426d451b9142004c3f0890289b7004c51b83170b661f442488b0e897b12543e844a58ac2190a245c48b1126228c44e84a70d323a32245c48b094a232c71888d1097304340aa44a589161294718810d09520c5c2518905210a23ea252c48b11d6126c251810d03660ca437144a387ce10ec42044a1887603c2245c01311de0ce464e88b488ab168c1f7444b802623ba018c2fb038d004e0188012850b0ca414240a3845e0cfc67a84d301450a1674d858701470cfc1428cc48027028c009844b09460c5c22a4475820a04ca238cca917e1115623a886e889742f4433439b8a4a0b3a0b0c05902c10a5617e90fc834f161c0ef80db21e5028e009839b094a069c0518031217a258418b85ae834f0e6c0098031052a069a1cdc0130062421c85e892701460e6c498443f802a10fa009d0c12222004a21fc2ef024220b220dcd010b5110162488404882b10ec3824315862a17da1f4c2db082903c624880f08793129c7694319886a1732098c3e902610bb62aa897e829f3d2c0a7429589160002129c0ab04a500c60b18030826f12cc20d4019984a2ffa009c013190a00645078137052a3ce44da4295a17a2a5c3ed839b022d00660098019052a3ce409b4295894a42f423884a50f5a26b208dc2951861006609b8f39190a136c009c1371e7242f464280130032227425288df2186332c1cd86f105261a8425e84350dce31f463c82ec803304dc79c844b0026321485e80190632200c44a811b108211bc3d64019826e321485e887710fe3b2c3738c79066e39e479a82e706720a4c2e1815100310b36166823f16c10b364088c06802704dc79c8137002610d4166807f10a203dc17384a0859b0b3485e8013190a39d41e4843f08aa28f4413811685f30be40cf44a180fe0be478e43c988aa2b9214ac2ff05290b362258012835703d400480f682b70c6c7548e4115d1004e09b8f39026e0f24178833902b6054474982fd059a170c25083c900fa04dc178848b223e056c64290bd00260c4c0a883391d26179c0ca82fd021a0b342e184b91d961bc42618d71035512e6396898b0dce128c3f5401385e2289c41b8e410946054419c8e930bce1b9c17e801318f20b3419a8e228793321409b833902b605441738dcd05fa0b342e183c90943122c79e4463938a209472043c98946261c3d689fc852b036c71941e9873a2a0a0adc15b094633fa0adc1371e7204dc64290bd0916447c0ad81e908c60a541e48a4c852b122c250851b19961b9c63c8fbb143a179c4fe41e9a17a32140ad848b03d2265408e89e883d3278c0f484a1221a1bf43508eac83d3128464281e882b7122c0b1815b063216ec25c8a270ff60cdc14a45bb9452129433d451b9d1612f225cc4a108e9056e4c689c5138e0c6c2dd413782b642f409b8a911546321450484a508e30c5c23a413788e2056c09b844b11d511c609b843502b642f425c90ab1e6611c403f85750e8e) (q (ReplayFast.packedGroup 6 0x190c86886a68acb148c7764549910623d465188e684ab052408882548a7b14f43fe451b8aea023c3b38d1b170d145666e86e289eb0c343f78346833718441b3803b0335124e18e8011095606fa0aec54902ba15321ccc56517ea0e641c78c4482ef2ccc5ce8177172d1216179879d0f690a66047829888cb0e041be846688bf2e7c0b28b7e887b2e840b28b8087cf0f9c5d984f517590f9e27c84f717b50dbe16e899f1fc229ba1abc421215105ce2cf835702ca05cc5ce4357967205a459940ef81de2ca2187c1410e8d0c2e23d8d6083af1cd472f41d393aa03bc4f741a383a62c2c19c8e1703a62c2c0a481a313ce0e7453e41a38346325400041d38346000419882dd213a2c820d1c1a3161617d40bd80ef164629f422e85b6834717d40d18149191e279c72983551495068e14581a31616052453e81d716460e744f381d31641075e2fa845d02a2100c0bd41a3829217d40eb81a313ce126c0778e5f1645075e1a2827d13ce415c33b8641203e2c820d1c1490342050465a832b065e3bdc52540ef861610f4254832f061e075c2e48e791fda03ec72786f90dfa260416a80c30c82193c540901300fa04e40ca81a301dd075e0eb8493087a12a419785c907ce0d5c727836f077a030c68e443d83ae08fc729851a8833117c73c43e788760f9c3d0423f883208fc49a8e9f133510660d0830b85ae0c2c3f289ec86170c2c1f480011cee05242b885750fca16cc16c85af185e0ba454043e9991e0002185c3450c150b5e11f8fed0a3509560a4811513d908fe843817a83af1f942f3417b847e05242d981d711e205ec451890509223cdc376869d04aa21d477080c684ab05ec4518e530db508fe36d817b1146241411f8e5310e908fe0eb88f11e6e1bc4261817b11461b6c7ed812b1119075e70c81490b66075c43a82db02f6228c05a888d1dfa0a4c2238eb683af05ec45180b5111a1b6c6f381391ec20a4c08c8904825b0b6c096417b847e16cc145857517dd00a622981150b6a0b5c197830b0956415c733817b0cee19e4242863d0b8e04f4335861f00520a6c1f484f903ad08fe11f88f10672385c0a4423f865e052436d823f111a323c43a82dd213a241211fc23f065e32d211fc499063a052420c86411902387c7e98c870be6027c11f810d0b56156c4638255116d10660a4864b065e19dc68682d5095606f409c86f9096a17ec46b85c31bc907160e284b109361f0409280d119050d666798776837f157c0df4351887a1192096c4a70b92111c20c40a5936a04b44d780a513121f9477e89b6825b1a440528989025a26dc2538de70272172430089bb06b202944c48e8d06a10d6637d8cd11d4a26d21a8ccdd135504b60528efd1311029643d89b50d2202944dd8351135e04b44888f370fca1b9c4db815118f2117472f8f350b861cd2052c515135e0294255812d12220c5c4d68caf13563a3437c8c811366157c24a83590bd9145618880a58bbe26c42c689b50a2a26dc2d880a48a2b26c4348812d122226d4227845d0a29177e4d984ab025a244403f90851ada26aa17cc0ed05f1117e35583c8825b04b419b86911fda26dc21cc45b087104b64da845f135e0d444dd89b1136612442d8855f06be17b43768e190d3a04b44d64515937615c44d9855f18a5135e7e481bc88cb0b5c08a8e6488bf0cbc39989b486a31804348434f8b6616c454b433d97e209be2e4829284b7111c1a84231899a135a114c229151e159c56942298ac2157c54541db8ac226ca0e8c55f0ac228320acc1db1495037e4dd856713cd02d677e833d0cb23cfc14980e302a6056435a8f3f0526038c0a981590002177c06f8515016a356423285c105be049a06fc1591e7e0a4c07180010bbe037c386812788ca0d3c37f8670815708c40f1825b0ce602ac1378228811309fc0718127064e0a4c6e4909502a218c4167819508be02220dfc31d10261c847bd86e7005631f40e881bd102a06fa024c0b100911b2636486d308f91a8e84f8d568bfb08bc06d833f04cd175e0c385fc88c7058c0d0904a82931c0c57b86a308c628b40a489cb0bbe175c570470388c63bf45164149889a05244b2444d8d46118c7298a2c8027004c22640018026000237fc01320c91bd600987288dc7004c46a46db8026242a36cc013163d1b1e0098a4e8d87004c52046bf8026266235ec01314911aee0098a2a8d6f004c45046ad80262c02354c01315351a9e0098aec8d47004c57c46a1802625d234cc01315691a4e0098a5a8d23004c4dc467b80262772333c01313c9190e00989c88c57004c445461d8026269a304c01314f517e60098a848bef004c45a45f580262c922f3c013165517960098b188bbb004c47b45d180262b9a2aac013159913760098aac88c7137457b8463139638a457a44dd88c613744e5446391ca004c57c849b184e118c2b887f9029513760098af9095a2bd47f08e3f12ca1b9c22e8f5f08f2397a238c1450269118e2d88af4887312ac3f9431988e20c6214cc2f30f3a079e3c78b748173418405c84dd05320c8430240b99052025405c832908c610e40f380a289a71814718860288c702e4194903f0c0902e605c832109ba18120f2c09501da412205cc829012a4184117833f03ca10e412781e7007e134c05c905f0f9110e62b580a283cb418441481fd045e036c04a800d20ba) (ReplayFast.packedGroup 6 0x2ac22e8ed704f2423c51e909d07ca3a52055c51509de0cc47298a3f13f2034c60882e9141602ac511451589de145429f8e53147e1f9451e453fa11e28ea28ac4ef0a2a12b472f845d1dae11e47af8279162a14663738e3e8a2b2c5c2e48e4f0186422c22544ef868a181a25fc331097e427436c8331097e427447a8e77155628f40488b14897f0d1430382dd07d112ee40f87871a1a00041f2c10d05aa18c2048c33107ca13d2028c10d1c621cba015c31106620d1c33a8c791d8212ac63e8f6d103619dc6408641213a3f4c24c8f23190e32d470f84ef0b5a00ac1ae8051027a04ec04885c70aa6185a243c31101f5112e53a87e514ed10ce16e800087cb0b5475490d104e21b9c13c8c7d0f5e126c8128f2514be23340618203211606d4648434b947a1f4c57243098866226a17cc173000109ee44788b111520d44455427984f2273417c827b13b60c2448c851913b10c2633d83091ca62642184c27b13b60cdc8868fed0df231e448c8c810612276218ac40b17c50c2613d89db0b922fc406b81cf1092390466d810d13820c247a3427b84f6275a165cced0cf909ee33d89d90b62124413c89cd04f617b42af860113bd09ee13c89cd04f60b944d0427b84f2273477e867b0596117448c8991067227643738c811c2a0d4c13d89c105b64162165c9d7092a3bf44c882cb0dce09e44e68ccb05f338644e042cb8cf612b47308f5e84f309e444142ab894e172416e80fa84f309e448c833105ba0aaa13cc67b04f211740a88403134109e633d8e531322276c2e48e4f0186422c4d0426b9cee09f2132c9cd1fc22bf212fc1a10e5e3f4a12ec92b1ea628f212cc33f0895031e303862b018e1adc12c85cd0dea045e7e3811684b3031c35b83550c55031e30382590b9a18ac24c8ccb0dce31e4063851484b30b7c63840c79f76031a11dc31f0975072e2d98148838712ac40d408985c60222087c10f0001060610d854c82b701b42eb413180ee381a08dcb9902ca2de206bc4d10fb1006619d8019069a0bfc3cb80d6821f023c2e040d781ae056c08740dd8b7e361a00cc019057e17f417380d702b6046c06e8131014a329c37884c30c021a244a6413181ba16cc17382e502b6046c0008181034604c44d441818c02035a0adc1810032056c6d982bf0bf9056e06e85b30236035c71580190b86177c68286e70de231e42618f35130e27ec4f88e2f13f904c608887128237037419d80d71c5600642e1883f073a04c416a811b0b66056c79a81d11a0a34bc37684350db9056e18b86f919023aec12f8a588237035c1ce810f8c02037471580190b86068c18b85b3092a17c43738c791e6a280a06ece1901ae38ac00c85c301ba0e7409889f514ce15f452a40dd81ba035c71580190b8638644c68f350dfa193c81b899c81bb386406e80d71c56056c173892705aa0c7400c85c3021d037600c85c31c32035c08d8f3518f2180406e81488237056c1738e19023608bc0e58944823700640ad82bf0235056e06b833b1c5600642e18e191b660d3430082ff0386056c79a86f919020d3c643415b8292170c0ad423588c213a403f82f901e9070e3cb89f481bb1b9c64d40d781ba06fc70c86430032170c06b86bb1e6a1be46408e3f0b75037606b81bf0032170c06e8667196e1af206ed06f0c060cec36280dc81af06fc00c833b01ae40bc0e140dd830200642e1833b01ba0bfc0e186e718f23cd41f241c383860b1c2b740dd8dce31e40df80190b86386419d834d1b9a035c06e8f350d7d06fe3018019067620fc15f81de83030b9419d834d05fe1e5a0adc8251935046e19d8e9681bb000424c81a10de2130c725859e81af035c06e84bf046a1d3206ec33f01ae36fc15e856e8033046c00c81a1067e180c2c382648033006408d860106963864173849905aa0cfc12c80dd0292332c37686f10cda130c0ad831504ba38b413d830704f208ec117857f1299056e344898081bb38ac70c857503420b9c047815b000238640c086f1098603743448a2681bb096425583371fa606fc06e4181994e326c5139023152d056e00085b102262e3a08dc01905ca386419f811b1c5618040ad89a904d606044c3426b8df232044ce90531cb227820c0cec10aee121c06d8ce10e99056e08d8601003238ac1728e190262134c24d8571021a056c0a481a3062e16cc24a8ccb0dda1a740a581590fa2068c2b3853f0f3e2ae47898aae82b7006417281310bbe056c2d9811b0c02006417281310ae238640a5415b8236180400c82e5026215c42698e190ff22ffc0ad86e718f20b947158e190b9227d424d82e51c323b042bb80db01ea09ac2ac879f14d5056e06d8e190236006417281310c021fe42b88bff0b9216bc71582cb09a604341738001093603d4034818104d615643cf815b153116be21a85d30ee617bc256831b15310b2e5128ea9140d06062bb82d51d821bec31d818084cb121c06d8d350e9907c60f885bd007203da093c7690115046e08d858d0c05046e00c82e50bf200641738e190002198c093401982360cfc61882fd0596099419085af0b6e180419f82cb03fa00641eec3dd0bbf15842af8a5887bb068c2b38a5c80330cfc16581fd107e386425780f501e61d3401a809907ba35742ba80188b6f30c4190833f05fa0b2c0fe883f0d26187486886088b5f16542b8459f8d52))) (q (ReplayFast.packedGroup 6 0xe4e5bb8760862b12f45fb831517450d762c88be117e60e1c5ec41cf97aa0e4c5f340cb8c0a032c28c815b070a061c0c9818d1a0611e423d862f039e15fc03682970a7e050a0e7c385032606340c38d0308f218bc25780cb0a32056c16a87350b86073c1ae8880839f12bc6818479052e033c0798be7013e113c70f8f5f0c7d032e1c2818703260b5468180cb0e6a170c25584868197064c28c80cb00ba1ac41c182d1213e0c62065c38503261464611815b030e34cc2c881cf0b2e032c2a445918b220e341c98bd28b232f7c1c48bd6839f064c0c38293039e170c0ad82d505c615bc31b451982b60e140c982d500fe146414984a90afe0c4485c900b0cea15dc63e8ecd1ed915fe14988810afb38a44754519870a061c0c9855c86bb0d744758f5f0a3115be1ae88aa8abb1e646814559895a0e8c730842e8aab312c61e838718a9050e25781428a7f1b4c29f4549861e15d46208c65070e313a29fc0cf0d71032e036807f1a0639848538297019e032a227c44f13a1056e1c2827d031a126c0d982fd0362064c0548e6102b514e672983848a6f2fc4297c0d71b850e16173860680d70e140354395870a14e21b1c38506c507e61c281f886e70e141b94371870a0dc2028c39500a10e5e1cb805087270e4c028444f889e014222cc45900a1111622280508887110c0284391872201421c7c38f00a10e361c6805087170e2c0284389871201421c3c38700a1145629b805081e310ec07841d788ba075a27ac5970da10fc611783f0829f0eac3194089829e02221accdff06b106be19381ae809301d4024441986621062277c0811fd1071608f81c4887f03b431a400f801e10fa26ec49b036200dc64544bf89fe14ba009c0130d251146676814a87eb114402841d180be3b7a0e7c3f517f103c60e780f10b62124417a869d1cd905660e881588977166c3d3817a897300242e0449f8a46124e20a8382891b1b8482b446985ba127a22ac07700de007a093c059024d11360cf85c100010be60cb82f8887b10f459e444b99321e721fec59117d10f9612b87fe82bb057412143c9978601421ddc48d044d090e12183bb00a10f1e1eb841508a90f1620a90a8877328e409f8b1281df03bc5884399866e42221afc2190a990d4e63f81a317d60d2e2c98be885db105423342ab8d92042a14ec3d701e909e66db855d0a8d0996036868284bf0cbc31e41119c96044470e425d91621f9445541a787720e64028414b876e1dec028411786be0142048c0910c0d031e25385c9088e3ad2048c091018d028625484b881230e742fb405180a2024405088e681571be488640a18122014440686ad014209e48438a2f022e2b640558aff15fa099474a8967021a11747d340ab812201448438a2f01423b3c13c405182960144050827901563d4c84388f4815702ac000414b8296014405580a104be09e20a5c14b01420d5413c414b80a202ac050825d04f101460a5829d00a2190405082791fc228f41a98ae482973bf4843863f0d4a069c0a58de702720f2447a429d8c8e1bcc05580a11cb609e2028c1a7051602ac0508051011e15d472e8b82834f028413c80ab0d423f8436c414ba10e0a4a055c0ab0c02394c0d3814b053a4444505429d814209e41aa81bf106a045c22641bf866e124a0d3c0a104f2208451d811706aa2b8a0a5c0a121a209e2055c0a104f2179488890d109b90286048814b11ce052c04880a1158a2bec0558e77153e3aa437390870faa28ba050c0a10122052c58180ab037e126c0d38e5f0cc506fe0a5809111cd052e05586010296028447c414b814202ac73b814b155e02d45218b1b00320a74567414b8c0202ae04886ad015615540df85dc8157177404886ad016a1b0c2f2849501564444059846905da1b641ac8bd716b616c43ea83c70dce17b2055c0910d5a02d4361829d09b9028605080910d5a386405085d101221ab42f2855f1d5e1b9c2ee81bf01221ab463c80b50d863b0c2aa40a181420aac0a580ab1d52414c46d8e771525052e37382ab029a02d4050858d069622645118e770b6615c40a5434b98f231f4155814d014216347928ec301860d2c2b88e770d0e2332155c14d016a02841558a3b015632041a942ab829a0aac05a80a1078a39dc44c88f51cae0d4a1e2c14d055602d471880a10b1a15c41e28c8106a628f450585b117fa09cc153871f14310f1675485ed0b622aaa1a5c5751cba2ff2055c2ab0bda16c458a40a1814239dc2af88f28143157c2b08aa8812302ac05084ef117e0d2c44c809111e50d2e05080ab117e337413888cc8557124422540e585c20ff2055c0a1015603944358c9311e9039605580a106620f1465a8278815713bc05088db0156323c13c82e307fa22b2055c0a111b61c6c43580ab01ca226425f82dd005609e2072c0a106620d1407285488157028418882ab052502861a583e501560cc416e909d147a2c5427a80a1155502ae0558000869702ac2778331069612ec1f4895b05b242744b844bb81561d2413c843300550d2e1a5827906620b74651882700550d2e0dc833105ba12fc84e834b0897125458a43e581560cc41f289730e662c721f2c31105561f944b840ab903a145405583e50896422c0618f251c9e192c2e48c811e6e2c721f2c4ef095a397c22e8ed708f23d7c13c863f0cea12ea055c4ef0662) (q (ReplayFast.packedGroup 6 0x99e27a858f052108a627d850103ba15043028e4309f613f42a086050a022ebc14d81dd099e1334133834d05560cec69582910af208a2148cc6305223072155c60516d21fe214dc1dd0a0213f42a082ab053615040ee84fd0516072c60f41bb837630f2155c54103ba140427e829b09fa14045d7829117dd0a6e0a48267860231cc302413b82762f520ffc1ff169d01465e38b3500a22f02115c22b186a2d141c78c32845708ac028838b188508ae5a38387169104f609e8c3883ff16fc61d401b87f2059400d41dd85ca150430241bb96a2014462a414d8b1e2fb209ecc4707162d3209dcb3707162f72092c4590b66186a064c1cb0ac5025e19b85e8812703245504057895e150426784cd00ee084c21f80bf012e02641f0858b1a56099a008c093024a006402b8f3f0936309c0088ab3153228448338a8c824b34bc64785cd0b790046049801900ae3cfc1ce8010819b350c76a83d7029500464ff8a7914d6298418980108127053402bc49b01263d9c08685bd019a015c6138e19154a2c1c58684530b623fc4376869d0802098c08b4093819a049402b81630936309c0ee8601154a2b7c11582ab05e60c343738c7d18f2421c6978a351d8215ec04981bb018642442334093819a126c6138aa5062616cc18686e718f2421c51a8f350b8e171469784350dda1a7433686ef00ae0b6c0b1813b027a2c3423381150922101415a909103fe0a6c23980c3013e024c34f430d8936309c34642ab819a015c092860108da2b7a0eec125019a0aac0ee86011595077602b8453019a049424d8c270c023374552853915be28d4189811505b63fc437386ed18f219b430f8ec1053617ac2bb8a7103ba14d436a8ef103fa088417f80ed1c1d0aae586801915a9033602b8163068a0b7415583110aea1ba418680cd15aa337413a870f1dce2f3a066c0cd00ad0c36155849b184e015c1388a99156e00a48438a108557015c0b185bd0b9a34ba0f4c0812029049624d8c271576049452980b5162633741388ad6824b2ca424d8c271576015c09281e9162504962558163061a00a416e8149201616f42bb8d2f01aa113a02bc00100ae126c132860509a61f04667405787d2126c61382ab023e0494374857500ae02a43e0829701ea14fc03184610ebd0aae24d81b305fa06c405483e90dd215d42e880ed052e01fc0368d2f03120aaa2e8c49b184e1f3429fc0f507ee158c03183d90aca0e0a02bc11f01ee13a40798057052e063c29f83f70aa9173613184668b83303c5a18397183116fe1c58c488b7b126c0da45bb94de29c44cf82a914c916de13b89f70fca27fa2b1cc4b16a20e2c61e4561872e2d42150c45d054114e656f85b5161913ce03180cf07a6048400f811f0c9112e627984f9187112965d7910900662d12250c1011e4d12761c88b3683b7306c5b240df81be02942b181da88f3129455385610ace068a23bc4a1166d10c63198b88810f02341708425084e01746c180871be600e417d8dc8885f1274263821e87ef37fc61180f6858703b425c421f825200040cdc45917cd051e29c840113a104a624e845d05c6051c0a8819b0252067403e8297019e1ae436081ce8253127422e815108f211dc21882e3033610bc0a3819d0c6201740948ec7043e0b0c0e7c1cf17d10b0e1718da11e061bac18083f6843f09fc19281e31bb224ec1618f03043d127624e849b1fed16be84380908b5b30646078389182511067ca84408b3f15d45c14591811e2e422c2cbdd17aa0e245f4449f80c6127a11cc2390626351a2bfc2fb1af91566198909c83cf023c0f34549827204b229cc9d1022e273a28cd09f094513be5f88bc90bb617645f940e381c60a4a228c2f108a21fd226dcc3f189a0e2c5a944a197d20e5c5ea4451844e019c228447f97b62f8c1c48bfa87cb12bc1f286d31b790f966dd8d1c85df096430c85851ea108de6d2823683f31b2c0fc42d98106032a024c04900d508de03382ce80931834312400f864a078c177800f046a432c02483e48193230455880c90002033619887328193032454a82d908fe1a62064c699019a2a2c0b183e90d32394c50680c91eb6136a066c1630d3233740668a0d09420fa417180c9046d128634c80cd152a11fe23f8ed7094111fe54a80a508fe2ac2066c2d9152a033452c44db9c822ac2250cab309b62ac218ace7901e21be40868c811c620c5472044878272379a227c46507bd0e8e09688c8872734240fc435d8226128213bc89d04eb09dc5288275141e0d74519801904e6287213ac9fd04ee09d41058a3286bb0d1430282778d8e0d745078e77132a09dc3008a3286bb1b1c3008a3306ba29121c2c1fd09dd0d7619886c71d52034c3798a4d0c460d744ca8ed704e2198c50e435d93fa207c138892f1cfe287213bc33106ba32d4513427594a209dc5078275143a02e44fe435d81ca27f218dc52921d90c5618e831b01490afe365837284a71dbc67041df895e02420c3c45d0281032e17380ca82b70c0c813876e81970c5461183150a721814065815b070a061c0c9818d074601b4730862f052e0d7472f8735057e077c12989f286bb0b5429f835d0d460e4c4ca8a330c8a29321d1c18d0326032c29c83a2862b14e40658193031a01fc18a83a385c615d41c9889c862b064c1c2807f0a72032c0c383a30ab20a4c17185750629) (ReplayFast.packedGroup 6 0x4d60758457068a090c0c6818303ae36541a2854e81d7065c22e80eb068a065c16c8d9509dd03ae0cb82d9068a0664075845d08560ecc2aa83870bc204d222ec5990f52169404181ec885710ac25142d981d60d1406582d90436073a0cbc34502a2065a22dc59909f61ea47d2854688af01146784387982e303c1c38c12889f14b428c4135986a310c1c48c508023004409a443f8b7a04d20e2c1c50269061e0c381348873157409a43e587ca04d20a1c1430269003e0078134885f137409a441b9a6604d220bcd1d026908d611a813483af075c09a440d887204d2095c12b0269100e3b9813487f3398409a430b861604d21a1c343026903f607e813487d31a2c09a43a38f9a04d21cec40d02690e6e3cf8134872f38c409a438f9c1e04d21c6ce1102690e2e73b813486eb1ae409a41b1836204d21b2c6af02690d866da813486ab12b409a4351898a04d21a2c45d02690cce22d8134865712bc09a431788c204d218ac4b102690c4e30081348613132409a4303898e04d217dc49b026901fe5f382fb00fe0fdc180cbdd070e2f5217dc07f05f6005437b42fb80fe0fdc0e742e9871a2fa2164c6e502950afe33f841a85430d84340822884fb30fc5a9839718b90966063814a81ff31fc07f41db970a076c07f422d85d6181204ec26f0139076623a8482836704d424d8329036604d40ec8329045e0cfc32d822c83b304d473b81d90e160962138cd03026909ae697813484b304d41948e7c843f162429941f199ce04d20f6c54d00ae151a0e1c33918ea37320ddc7a90b49016e02d852a82b70c440e141359fee15d437f8bee80071ac400186d682531b5c063c03b018d01866f7806107bd010e10e822500863b52075c5051a4902461b2814a80f702947548028802b024422e80150c02056c10585710206340c09485751a3623fc630401582b60244150807b08ba0ba4318807302063bf413e8d03037604a40f68135002a38e407586b91a3613d45fd41bb812211740dd8d0283db14d40ad809105d21174681854f037704a42ba415b8122056c2178e5e82b7024422e810302a2056c0ce863103b242320adc09108ba054406581970c22056a081c09108ba054472f8403043e0fdc08180cb02b715d468b81ba820712cc048845d02a2397c0f6821f080609943b9819d0c6201d409a80150206056a0f6c30b00323a9c302415b87ee1dcc16482fb06060ce4302815b017e0ccc0e7415b85f60fdc0ad81f103ba16640e741dd8eda07720d0c2cd0eae024a048c60704b206840a8833903da024212cc0910c0e444417381510cca37340ca8d6b01ed06fe02b81be83db01b403e801904d637320efc425029506fe072839b0a8d068617480ca825b223c2b7887881cb153402b8cc281bb02e40bd8601012102e618e8029092e157c75d86e718f2037470180e51dfa04b4449888f1dfa386444a8029017202947558276825b00a424b831d0abe03747018ebb0dce31e40728efd04e60294105888e81cb0dd414940dd81ca15e42bb8029063a3aec376861f092e068404880dd1dfa224c70c80fd112a1454092800102a20964447412585b6049206ec2930122386406e8001025a379c66e8139074504b644a85b304b5037670c82930052157c2c680911ca60b9c44988951b6617242d980bd0ae20c2404e80dd16d503960df80298052237415f812d110a077c44d802911ba22bc32880e5119e09c4460412d805223740488c8f00020b740ef889b065e04b2014c8fb03da0244180888504fa000447481df11360cbc2da8351052610e4014430183da23a422b88fa83db07b400082db0f7a0b9445741ed91f602440f681d9110907b6048831705ce3904376869d0dce31e419c828b03be226c0d08711052611740a88631033a3cd401b85c308e1077e77e8293060223740f680010122077c47485491bcd0c060ef82bf9c3223a20f6ce530121077e77e82930fca23ea096d09d11f5031e02080f68167094405240a185b616cc22381df0142031c09680b3112d02964618145117a0c447208c8103da218c13e80a50122414445d8e53114a224432884b5117107b672086f30c461f2a014c45305ba123428a8028828b0afc1498efd112207b40528355014a02444618efd11220cdc255849106021b9c63c85fb0b860ce445d8c9510c611740a882e7028a195a0f6c2bf052602444618efd11220cdc255849106021b9c63c85fb0b863844718803d1c323ce419c81ed05ca2292180cccb1c3222ea15fc2bf117a230c048831505ea0cdc102848711210afe3f288c2842b308c10a42ab80aa0afa135c2fd059106de7df81b6838b118400040b386563ec2054c6c100ae36da04ec8ff0ae22ffa018c31f05d631cc0f183010cba390a009c0b50026027413584b10936168c0e281b1036602bc054858100610276009809d0121004e2d7812b068a0c4c0598cdd0716004c155438b815e1032189c091082e02d41894345849a000405a857505e61e6c3ac431399ba229a186cd2118550ad617985c0855702d4245429b9e5a052a148c0ed07b2099e2cd83528453009c035405789f62fac2a080570c09077663f809280af08a42a0832111fe015c2a084fb0a0207742a184fd04520c7c1558baf0536369c13340578a8213ec28081dd0a86180c27e8229063e0aac1908323175e0a6c05e80571ada)))) (q (q (ReplayFast.packedGroup 6 0xc5c19980270262012c07a810900022fac02690dd062e00041ec87a702e1013607a810b21ba0f643d3404b81ea023c099810505f60e2c0664027824203d407b810917d60ccc18b804d007a075408d8593175e009c025804f17560e945d4411b862e023c1c58333002206b40008beb05ae3a4c23c404d862e04240008beb009a046c19983170002042c0b8c5750855042e008839707160b5c23c404d809a052412a81150716446a026c0f50b26042c5d78bef029a2fa4013821107b201340278bb6824303d40848beb03962ebc0a6802707b2013c5ee411b81ea2ebc0a6802707b2013c5c5410997d60c5c2c6810901ea0714090839f0756031c2cd835106060c4c0b890dd03d2005c15e83d503b2046c0278baf004f009c8918655045105c62ba901d05e61e7468b8c15061a3012090c317024204f6189813785e61e745e241218a0e03d208fcb7b021705c45e24109862604240e28575167e3f943a3410981ea030c07b831705e615142cd857707b215d412c839d167e393425e410381b6178a07fc4bf0899037e0008345134503661d68c2281ab0e4459840c994e21de44d240c58e4a0bca045c3f70115026629181ec8117073c0d081d70336040c00040578a3e07b201bc79d0569002e00580f501e60f7c01a8dfd006e153402b8278806f002c1ef80f500ba0d441f080f3013200d400f847d006200dc05f808b00020d140c7807d03120e0c08590a70fda133417e81f481170f7c07a805d01e600d40b1808b0416181201bc03100160f7c07a805d06a20f840798099006a007c6d2843f09a615d40c78d8f020216a4233829f0a1e085410682ce801700dc005806387ee1612005c1290016134c0f685250a9a033c06d80c5006e0364018806301be032404f80ed017e083c0c8803f0346087416a82eb08f20cb43ee40c981ee31fc375876d04c22a2a031c00b01ca134c06780c5006e0d441ed848100c60004018813d17fe03b4375818102be0abc07f81db0baa2e52031c063052e0624317406387ee00c407b814b041e15340c8815f09a63e8405f403786060f5c00580c5019e0c0c018849f00c6133401b800706d6134c05f829101ed00de18180d50789002e06a83510606002c240810506ae0f6a005c611018a033c1a883030062032401b80ed031e002c1eb822506a5032630880cf01aa03dc004803d003e02fc08f83d708ce052c0728136818b033c06a83030062031400f818703160424308810507ae052c0f6820f045a048484f80c8845b18441a88105029608960728d06841f07fc2c7813c821300c406a80c5030e033c00f83510606042417683db090218ba084c031031603141818345032a0d9c1078f45044a052c03383d70852042416942258a9a337c302420f841e085c2a6420f81ee0914120830300621e9c0a581a307ae0424183834901de045c5ea418b81da09446fd835f06a5031600380c4830f035406783030062002c00f810707ae061c0c5854d0dae04f410781910b1e07fa107c22d1059064666080c883170d640a5418781da09446f48dfb0b09060e0c48483083e041c06840318062021e2cc808719e61612068c6df01a205820a9ce0d006e051e1a0815307f502c616c80b108cd021e16c808701623662050c0a111b103ae43c8e9f115502c62cc8313010e0b6418180eb0312062c679814b00ce35541128d1f07ae03d4049c25d0525021e16c80310b3233cc0438001012603ac0c982370b09024e01882d9010e00040758093052633cc2cc83130296051c0ca80b105c615d20a3c0670322089412e40b1832a0b8c07585990296019c7838d1717dd024e16c8087000200c4075859906260d44181809300ce09941c1865f213e14b41c5814701ee03d42d3809f0162092c12484f304420ac40c385ba828f064c167409385b2021c000803119e616640a5809308fe01f40c781931a2e01d403e82af1e623d1a049c07d00da064c6ca85751ac6427c70082ce810f021c018831305b20c0c2cc8cf3071216142ad8435084a10841de83c3070210541bf8d9d01e603d41c3809f00d21154049838b09aa16a414485ab021a39540c18bc51ef612542f686ed0d3a0b740a341839ef6060c4c9831105ba097a049c0f501e600d404f855b1ac602fc146820f012608e4143874717dd0a1e19882870e662ba2143c4e10cee3204836420f892a083c08b827517de1d1c39b8311065e1b9c7ad869518f219bc560420f892a0f3c34786ef050e17ca043c16319e600c42ca859906260b641a883f508ce35d42c2816308ee023477880870f160ff2043c38102c63efc6c2841d1bde083c043862f085e11a428d43fd9126232c468832f0e650fd616c8303006216646798585082a0e266c582d8806333cc01887a903da1612180cc4d18ba0e2461f40318f5200c42b8406380c6124a018c60503da0b641a883031c360c0400c838b08460fd407a83e1050600541c38503000200c404783fd0857072c12a8b8e87eb0354249438780ba0a0c00a808b082a184a180c20b06020a0c00a808c860307b4679847685b333cc0e785990f5207b20eec11707ea30d20ebc6f70f8603d20d0c30117cd054612881a0802b00541bc8150833309440ee41978eda02920c6c3b5045505461a2815107f243ba0c1c9cf0e42110433441359bf6089a075c345026a1174075845708b5) (q (ReplayFast.packedGroup 6 0x114409487c301ca057c04483c90baa136a021c0190eb6000c2b888ff17d5003e00a804300fe038c0018293001e3734190814502f600a405e80dd16b609cc417400f99ba011c19d804301960d3417f82690afe36cc00a807f0526038c00181c30352035c66484e30072003a023c04300fe032c80880150526038c0fe888f10f23f1c454400f817a003a021c04305ce386479c819f09420672021c243008603fc00a804705e2036a023c1050006153402180ff002a06ec3af815d018e010402382510139041600180430a9a13fc1da40ff802a000c07280d705ce0ed46b7819e8087005400180ff0742041417380d7033e0674163815d222238640214105802a0b9c06dc0db0679003e06e800e81ff148c00181ec81970bc406540db846a022a04ec3130139034e14681b28167094c0cb40b187d6119a04ac4670115017e796804101ea025402f8009087e02fc6968bba815f1da41b640ab82c6119c86e816300ca041c181829c815302a40268f2b05c207aa054c467084e37fc0a54087967602a404782fb01ee03d4004832b04e2021c02683d3053502a607b8083044e088415e845e810707dc0268082810f0714043808f08bd021e17d80af03b2117a03dc0030001019e32f8d650b9d00d668b878f171d000e0338003002a0a4c11a82e30069019e033803500060b8c11a4035806a000c274809f0626005403d82fb028216ea041cdfb048501ee1d18002806b000c274831700fe21442a2803504860f64796859a80db225c3f2889c80cf00a4036849500ce00540718003066e01ec069811d014a1d9443f407b8626129c033857d063a000c2a283170106090c00a813505aa09bc07d406780da06e40338029092a005407183130156320403d85c910f204b43e982d5101622a2036c313094e32142e4806c80cf0c4c00a80e3110215f46428896806b000c18b8083086d003e1288086801b00a42b380a48007000c007800d00ce00d411581a70b3233b405940358196086c01a4067801e000c00a80a900ce02c406540a98f8602a41ba4067802a003c4d1824280070c4c00a80ff020a036c0338ced00061b3411140b381161db40594105802a003c006810481630a0c26c84cd0a5215940588232820b022c149808b006200a4221875681ff003c04580ff001a005406d829308860414121844f05050416291854b006214040a840db81b603fe082800f002a042435980fe8213069c01d836b0a12035c2514105802a268a06dc00f034102262b186d702790036007800c806b2f741748be6801b022401a80150116038c00681e507c90226044822b1be2069a044c0150116038c045800d07061ac426683690486079401a83e4810f0b340524075866e346c3ae8073a13a221a036c897223a1cc2007c06d068a003c071831702c601cc09d8633029901ce06f84770d620034014803118fd01b606c800f062e01b46d28585068a32146d2831706a2064c0c480a90a5e0bbc039809a80db003c1a2833c801f0c5c1fb800f032601f40368189068a01d42ba80db03ae14bc29b8719183e2e9c20986e880eb003c03a831707ee064c036818f068a021c04480db82061612044c2af02161bac1408256810f01f418b8345020901d618b808707ee003c0c9831300ea01f4036818f068a022406d8105a13e1a8c08440db855e0c1464681f31bba035c08185ad0602175423f408983620d142ba830f17dd003e07a8317068a0fdc08281d702fa158c27e86a31e0616e413280db09b6137c2ce8575062e0fdc1a281d701ea03dc04a8089001e13d42b980bf03fe2fac010803f0aa6145c5d781cd0972132c891417d82fa0c5c1fb8345020a03dc1898599061e2fac1c580af1daa2ebc11e834e82fb02242d5831707ee041407a80f7012a16640be8fa1215a02fa0bec317068a075c29784db0baa0b8c1e4414d97ba12745f441498e163612008c0110525051e1a08147038d049e17d839706461c2c0db40dd8876037444340d5824e367c0a484270c220354098810d029a22c4089811510f20d0c454414d82920d1400040d581aa2e320a4c17d024e05340988d9f05260c6c6768181047615d40a44181827222ac20c88b082fb04c40938cf3097505c608f8b3682b30cac1ed414d830a119a06ac0d51715052668b813d98b62f8c1c88b3e8263049c6cf8dff01ed049e23b81310312356c01a824d0312049c2138584826333f40a5842705260f8c2e4827c812f025c447405d81ea03cc02e8614824329b453c883313f5046e32984ec822329c409f89f682170ab415783250dd5040e369810282130a0c2c2410581ea052c1ec81038062166a077c05d07a21b4a026cbeb004e02041d8804d0aea345c2c98c5a809b009c0408317027a0132066cd17183d01360e2814905b610d418b8333004e01a404081c5009a15d403c8beb019a0e2c047842a819b05240d1911b091e10d41a880cd02b2091c008811113dd03360a39076809b0bcc3ce80ef019a124402640cd81de004c23181d2809b05240778115009a2c4c1dc817d0c7215b2026c149022a0134732801108c627ba026c23f14a5009e18b810917d6009c026808f07160f72026c02701ee027c18b810900022fac199804d0292042c4d48a8105522a0a026c02701ea04245f5814d02060d2a013cb37062e000401381310096013410b811e809b) (ReplayFast.packedGroup 6 0xc2c010814300f2055a00cc6051c3200642b8820b0aea009400a80350001006600580151c3215d40128001009a006408782e50069008e6f7805b02b1006600c8e19001601341858027010215d400a8001210e008c68b834b17f9009e00580810752178c0ac40258016098c19582fb0716100c0da85710099008e5018a81048e2a0a010c18d0016031c3af400980c600245ee800b004e014c01083b3034e0204011816f08162f140b48b7b17d20dc42868685175e33ac0168b5909e209c2011c00917cd00860048be717ba009c02980630042002c0b7840b178a05a459b8b7b06e2008c1d78df90d0a2f545d78cd9004a13e4019836317720fcc1088bee804f009c5cd8bdd057a2ee428e82ab0015009e5cd8bc500122f9c0048063004205d459b8b7b001601e400a802706c20302013c00b00f201c400a8cbf06aa100c0604025804e2f7402a80250015009e2238062804b14740fc4023801601e4038808100120c4c0318bdd07f2008c21f8be7004a0274053802721de2e6c09f802f80fa29fa013cbc517ce0fe4160842d17e210242e980c8804b002c03c801502ea05bc5bd80c11735008e00580810626005409b400980422cdc005835100d601e404080090666051c01182d5004a386419c8313003235ec659804d04620822012cb9b05ba0442011c00b00f20d440a3806b075a0ec4040800906662f740118b9b17aa2fa402984eb0a2600942c683950b6e1b3c09f8392804b1814011c00b002a3864189804d0046023c1c5857080470e5c0058e1900d6020400a803f03cd00260048bc500160024011833306a2054c0358071010200943cd843f06dd009670c8339107e00ba011c06b035605c2004c02117ba008c005802505760ec400480f700de40a2004c00b07620af45a080550a3a0eac5a28baf094a03dc00481c4804b002c1d880f70016085c1d882bd16820054000800b07620eac2528baf00aa14745a2800981ea002459880250d0a0dca012c4f919b233ac79483628047002c00a802500162f7401181c5175e0ccc00a802700f20eb40688101057a00fc1798bd517722fa41458033023607ea01fc2df072e00be3c78d170b3d009e0108b368047002c00a8023004b02040a580f71e5a02a2011c00b0576008c07b80f300f20eb41a88303056e00bc0c183d504cd008e15282c11a222fa2010cbdd00160054034804b00c6008c07a80f7004200940a5805d1e5a070401380a900be1fa46e8402580d203dc15e8025042e00fc6ee902905761fa2012cbb90a3a013c0059109009100860108b9a804700845cd804b00d2069c0c6806317ba0af403482bb058200948848023042e37e4596806f203900960128c0b058a3032012c04f004a002a037c7e91eed01760058f2d004e0ccc055805e809700540008021173601a407a80f70012047a010c02100c605ac5e240258c5207ea010c05d004244240128069002a2dec151804a80d70714005405d80ba018e00a800080bb05b45f3806901ee05945ee8b7b013e002c199804f00d6189c6758cd9002a00f402e804d011e04cc2ad8f2d03ee004407c8bd5175e104420784f9054207341b1848f0c1e0efc1e6405d80160a2c15382a3175e13b40f084f909ee316c1d58c3c80af35942cd403981ea002c31683748017022c01c805700ba01bc18180ef00c6075c081800a80c7017401c806308aa005404580b100620c0c04a84830782015c17680f301de01dc06c80bf0016166c1098823043614f47a2820081b3017401c806308aa005404580b100620c0c04a84830782015c0778da500de06d42ba800b0b5214f42cd406380ba022c1818057012a033c1e180ef07c1017606c805701ea037c0454057811601740318057001501761fb858500ba039402e803904320c4c2cc83f7033101761fb813a807303742a6805d01c600e4072c0ed21e100e606e854d01c60c4c2cc801507ee202401c819881c70fdc09d805d8116037400a805d01bf0c0c24f40dd81160c0c02183f7002a161420a805c81b30fdc23b4095802a0d5404a40d7a0fe39a2022c66117e500ee01d80450ed205ca065c0430319029e1898003019624a4518849501b228d41aa8403131e035c5048ea9014e1bc413a84c30349035e065831301ba035c19a8a1705ee000c494827520b2326451040d98626032c06b82f50006036449440dd8626032c04580d7066a285c16a838513ed036e2d98ccb1c4a096a06cca330b92081407881671d01035e18980cb01ae28d41aa8403131e126404580031252036437386ed18f21a7413a85b108a6044c1ff846f08d5036618980cb01ae28d41aa8403131e38fc51940d78626032c73c86f90d36000c49480d7131e0d7451940d78626032c73c86f919020e2c25b40cb84ea0cc400184332139027618a814680fb156403e407f80fa09d47f68b0c80fb3f844e98247131d011e19f80c4808700542334035811e00d200ec14d134611da00ac00f00061812007c015003a0a4c00782e7062e000c0b18043008e062403e84c101ca161203ecbc50dee0b443df8be8808f04ec04c84768087053c06c80df02990076173800f062e010c00a8003003a01f422884f500150076023800f062e000c2a681311af606540218fb70039011e00783170006063c0c280f5008e35ec6e7800a808f003c0c780f7007a03d418b80150006))) (q (q (ReplayFast.packedGroup 6 0xc4c009800d035e166c0038003000200c4199801c801b001c00682fb000a002c07080e900220c4c00180010026155c69b90711eea052c00a800721c60f1c7fe400d85f6001400580e701c20c4c001828d05e5002e00285870026000c1ef800b000e0e9c046400b800e00140098cdd0006161c1ef846506560f841e18011062600040068f75017a02ec0058343002b00dc00b8484801b0014009858707be00440038029001a0054199839f17d231fc6b180671a2100560188bea8023001c00980050b0e00446d583df074a148c2a5850109f60cfc13683f1017a02ca008c0070026001418980e701c2000c052802900220bcc00380050606166414680bd0eda1f1463f401180060c4c000801300220014074801506060064319849f0791006600380030026004429a8333012e0a4a00bc3330ed1005600382b28027001466e80070626004c00285870006005411780171e9a41ec0428fc31f720944179859909aa153c2d084ee802f005c00c84890061006600b8005002a161c6d4841b06260014001844b002635e41bc854b00a23d541794017800e005c2cc8293000600042238019002a0a140024019800e0c4c00280150006112c117858706ea2f1c7c482f2802f00142c380030b36090c000803b19e1005600380170032090c00285870656000c000801b002a0ae46ff401b800e116422390550525005600290090006000400b80150626006c1c0801f035e008200fc00305e61e6c60b401b800a402400180010626006c0738021035e007a010c0071e362d6a00fc007003b09ec149401b800a161c1ba4019800a161c00c80c306e900660038003011a005c00a800106260de4149844700d2223c00880d6802b001c00285870006005200bc0050b0e106c00385990026005c2a58beb0a02029411e8bae802f001c00185991af200041bc8293088e005c00387570051004e00285870026148c20d4013800e00142c38003002614b400ac1a707be11240464013800a004c103821e8027001c1898013099a136400280030a620dec1bf808d048602bc85880470945004e66e800586260012008c00721d5001603d80051dfa001c00980eb0525001618980050b2e001c00d80110006000400c801500460a641498333051e11da00dc007002210d400280030002006400a82fb03e21d54056810d0b2e006c16a82f3051a11940a6833305260e6400e401b800a16542cb801903e202b417d8755065200440018001002a00841468465029637ec3e3824e8023001400a85970032090c1ac8007000a00542cb9055012500160038003002a006c00f80fd04e2106c1ba82fb000a41e409780108047001c12e401f800e0c4c00d833301250076003806c8037001c00f801d00360064195854b00621404128830b1a71007e00e80610036000c00080191aae010c2a585010ad6007c6a9842506263d140628e4500431e6c5e2401f803600746bb80150275007600c8015003a11dc06a831300060004308828f0909007600a824306ce001c0028374803700542668583003e006c048837f0039007e0038583099a00547e8853b000a0db200dc0070656148429183db07be026c240800503a21b5c06540198626001c453401784d602f200ac007000602347de8019074e0c4c00b80150526000403483df082e0f0c2c1805b003641246a2801f027e16da00fc007065210d444780070526000c00083370952007c0038293095206f4326863b02f205fc086879d1d0e361c167401f80020b5426b401b800e000c7de808d00320e9c1d6800700360f7a00cc0070006023400c87bb06fa3f0c7de8375000e006e014859518fd006600380031f7a0d9200bc0070006405c046805902c202141bc833303910056199900e8023019417c400b800e438c02083ca80130cdc20640078042006400382fb004a002c00a8001210e0c4c18180a70012090c040807f002a000416e8fed005d002600580190626001c8438303014e0cdc01082fb002a00042cb80391a62030c1d4807f00123c9463e867506220d1a004c0f7002a000416a8771058605da003c00b06560c2400383a50011001e195830900360064005839b004a098c008800700f2169c164801700ae0fbc241401b8656002c06783c31efe03d2008c00b06560c240088017074e002200bc025001603d41e983b68023002c131801f00320cac189830907360054000802302b2166c1d3837b01ee009c05f8d63036a004401684cf002e1e6c17980cc802f0cac184800b02b20e9c07b80830032166c6b18057002a005c1dd82bd03b200945d78bd516f62cdc5f7801b173500b61958309001605641d380f7010600642cd837b004e358c02b839b00ce0c4c00a8001016e120c0ec8551020e121404380250032163400a800100160f9c21e8bf10a220e5436785cb175e073434b402789aa15ac2b482be80470cac00c8ea70016098c00f831306120e6c01280150002421c2ca804d087e375416480810046009c05f8c7f0241009e2ca831306560054192848321be041c1f685270a16139c0f78f450189009600c800b0656098c0638dfb1a5a0db427f85050b36009418483ad009a03d407b843f019e0f5400f80bf1b2e2eea012c0c7001611ec181802506f210e40a18156804b031c1b684d1099a173c18184ff1a5a0c6200cc0190043002c19983790872) (ReplayFast.packedGroup 5 0x1c0058005001e05ec05c8011110e38642ba8767001a03c419982928023000c003802902f6157c0058495000a003c00082fb016a0e5c70c810d1a3617b4376861f04e20ccc149825b02a90036003800b001e346c2c84005800e0014149800b001e00040148495001a036c00b400d8006001c0bd800505261454021800b001e00042228029022e091c0088e19001a1d9c04784308023002c0078001016a386400840058006001c203800b005205ec28a80310032001400a81ed0c66149400d81170172221a00dcc3306ee302200ac003000e00a40bd855f18ad00160018007002a00640bd85150016109c0024019800e000c0bd85150016003c1cb838d1c3200f42ba8d1b024e316c04c8088802b000c003800b001e0004014817b002a125428a8125002f386446f4015800e000c018800b001e0004014817b17d623fc28a81dd00160fa4319828f0019004e21a82708023001c14984470b9222542d9804517ed00160018333000a0b940df8e19001900160038333001e0014046800d063e09fc16f835b0596077a006c007001e1d9c003800f1a3615d40478b928017000c3024005800a1532001c00700060c4c006800b10d222047f088ea8017001c0058003001a0044380885d10de217c0158e3f05aa1b9c7ad902510c90046002800b0662003400882dd000e12ac19883111e2203ec0ad80750cee170c09c82e104fe0a54731807280231ccc13b400d8656001c189800b001a225c001886905f60c2421a88eb0b62124412382930736004446c8575022a0494202856102922e3a008c32b000e0bec189800300160c240068869112e091c149839b0b6210d41a1810d00261bb434e80108027001c193838f0686048c00282e104fe3e8c18982fb0006002c0068869112e091c14985b11fe23fbc052855b015a078c31081571e8a080c7e5400d800e000c189800b001a0a4c00387e500da20cc437400d8006000416e800c8023100408b8028801b0cac00382fb00160c241988311068e427433a867704ee31f463c8c8102b63c9479a81390186170c2ff8ee3070200a41e1906f051a237a005c32b000e0c4c77e8341038e04e41498003001621a4050812b11020464475400b8656001c1898efd0682071c09c82930006003420c800a801b001c1988efd052604ac68d84e500f5002e00388eb10de3a7c4434005800a161c005800d067e3382006c007000a002c11783130006000407080e7001a00442cc8f890531004600282fb01a5003600280e701c2002c18980030002004c6d483030ad6034c002800301460c9414c400b800e002c05e8f1b16b1002e002800b01ce038407485870022)) (q (ReplayFast.packedGroup 1 0x14005800f0002003422382930012000c0038011001605ec05c800d10ee0bec00940118006001c005817b0172003c000800d08a602d4443400d8006) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22950 : (runProg 6 (evenMask 217) (s22950,get4 s22950 0) p22950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s22950 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5203 u20 20),Z969,Z969⟩,⟨Z2160,(R (R Z7486 u16 16) u80 80),Z2160,Z2160⟩,(R u128 Z3310 128)⟩,⟨⟨Z186,(R Z4757 u8 8),Z186,Z186⟩,⟨(R u93 Z1286 93),(R (R Z5399 u20 20) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2322 109),Z3633⟩,⟨⟨(R u65 Z434 65),(R (R Z4883 u8 8) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z5712,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2552 113),(R Z3973 u8 8)⟩,⟨⟨(R Z591 u16 16),(R Z5038 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u103 Z1809 103),(R (R Z7198 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2817,(R Z4156 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4553 u102 102),Z35,Z35⟩,⟨(R Z1038 u88 88),Z5236,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2220,(R (R Z7710 u40 40) u104 104),Z2220,Z2220⟩,Z3337⟩,⟨⟨Z256,(R Z4779 u8 8),Z256,Z256⟩,⟨Z1344,(R Z5455 u102 102),Z1344,Z1344⟩,(R u45 Z2383 45),Z3713⟩,⟨⟨Z488,(R Z4921 u20 20),Z488,Z488⟩,⟨(R u93 Z1528 93),(R (R Z5798 u102 102) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113),(R (R Z4024 u8 8) u106 106)⟩,⟨⟨Z671,(R Z5078 u20 20),Z671,Z671⟩,⟨Z1847,(R (R Z7303 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2921 113),Z4203⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4602 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5272,Z1127,Z1127⟩,⟨Z2249,Z7756,Z2249,Z2249⟩,Z3452⟩,⟨⟨(R Z299 u102 102),(R (R Z4804 u8 8) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u91 Z1396 91),(R Z5514 u106 106),(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3762⟩,⟨⟨(R Z536 u27 27),(R Z4946 u20 20),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6810 u40 40) u104 104),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,Z2667,Z4070⟩,⟨⟨Z767,Z5117,Z767,Z767⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7434 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4735 u8 8) u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),(R Z5334 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2286,(R (R Z7809 u40 40) u104 104),Z2286,Z2286⟩,Z3506⟩,⟨⟨(R u103 Z342 103),(R Z4832 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1441 91),Z5604,(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u113 Z2516 113),Z3864⟩,⟨⟨Z560,Z4985,Z560,Z560⟩,⟨Z1735,Z6952,Z1735,Z1735⟩,(R u62 Z2749 62),Z4104⟩,⟨⟨(R Z907 u20 20),(R (R Z5158 u102 102) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7455 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z3068 60),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z5211,Z985,Z985⟩,⟨Z2197,(R (R Z7589 u40 40) u104 104),Z2197,Z2197⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z190,(R Z4762 u8 8),Z190,Z190⟩,⟨(R u93 Z1299 93),Z5420,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2331 45),Z3651⟩,⟨⟨(R u65 Z452 65),(R Z4890 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R Z5720 u102 102),Z1500,Z1500⟩,(R u113 Z2556 113),(R Z3983 u8 8)⟩,⟨⟨Z600,Z5058,Z600,Z600⟩,⟨Z1821,Z7250,Z1821,Z1821⟩,(R u103 Z2832 103),Z4167⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4563 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z5241,Z1042,Z1042⟩,⟨Z2229,Z7716,Z2229,Z2229⟩,Z3357⟩,⟨⟨Z275,(R (R Z4786 u8 8) u20 20),Z275,Z275⟩,⟨Z1354,(R Z5464 u102 102),Z1354,Z1354⟩,(R u45 Z2395 45),Z3719⟩,⟨⟨Z499,Z4926,Z499,Z499⟩,⟨(R u93 Z1534 93),(R Z5839 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2613 113),(R Z4029 u8 8)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5084 u20 20),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1854,(R (R Z7362 u40 40) u104 104),Z1854,Z1854⟩,(R Z2942 u125 125),Z4216⟩⟩,⟨⟨⟨Z87,(R Z4608 u102 102),Z87,Z87⟩,⟨Z1140,(R Z5280 u102 102),Z1140,Z1140⟩,⟨Z2253,(R (R Z7772 u40 40) u104 104),Z2253,Z2253⟩,Z3460⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4813 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1407 91),(R Z5535 u106 106),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R (R Z2483 u80 80) u104 104),Z3771⟩,⟨⟨Z543,(R Z4957 u102 102),Z543,Z543⟩,⟨(R u128 Z1639 128),(R (R Z6856 u40 40) u104 104),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R Z2676 u124 124),Z4081⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5122,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1945 u40 40),(R (R Z7438 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4296 u20 20)⟩⟩,⟨⟨⟨Z141,(R Z4740 u8 8),Z141,Z141⟩,⟨(R Z1196 u88 88),(R (R Z5345 u20 20) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7824,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3561⟩,⟨⟨(R u103 Z346 103),(R (R Z4850 u8 8) u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1447 91),(R (R Z5618 u102 102) u106 106),(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u113 Z2521 113),Z3874⟩,⟨⟨Z569,(R Z5003 u102 102),Z569,Z569⟩,⟨(R Z1761 u102 102),Z7017,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2764,Z4124⟩,⟨⟨Z923,(R Z5172 u106 106),Z923,Z923⟩,⟨Z2107,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z2107,Z2107⟩,(R (R u60 Z3077 60) u64 64),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4516,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,Z5216,Z1024,Z1024⟩,⟨Z2207,Z7694,Z2207,Z2207⟩,Z3320⟩,⟨⟨(R u1 Z195 1),(R Z4769 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,(R u62 (R u45 Z2335 45) 62),Z3677⟩,⟨⟨Z471,Z4906,Z471,Z471⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5734 u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2576 49),(R Z3994 u8 8)⟩,⟨⟨Z607,Z5063,Z607,Z607⟩,⟨Z1828,Z7275,Z1828,Z1828⟩,(R u24 Z2847 24),Z4175⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4571,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z5259 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2238,Z7730,Z2238,Z2238⟩,Z3417⟩,⟨⟨Z285,(R (R (R Z4792 u8 8) u20 20) u106 106),Z285,Z285⟩,⟨Z1358,(R (R Z5474 u102 102) u106 106),Z1358,Z1358⟩,(R u109 Z2412 109),Z3737⟩,⟨⟨(R Z508 u106 106),Z4931,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6756 u40 40) u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2617 113),Z4050⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5092,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1864,(R (R Z7406 u16 16) u80 80),Z1864,Z1864⟩,(R u62 (R u60 Z2958 60) 62),(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4656 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R Z5294 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2257,(R (R Z7797 u40 40) u104 104),Z2257,Z2257⟩,Z3467⟩,⟨⟨Z331,(R (R Z4819 u8 8) u106 106),Z331,Z331⟩,⟨(R u91 Z1411 91),(R (R Z5552 u102 102) u106 106),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u113 Z2508 113),Z3800⟩,⟨⟨(R u91 Z548 91),Z4968,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6860 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2681,(R Z4088 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2015 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z3054 60),Z4326⟩⟩,⟨⟨⟨Z174,(R Z4745 u8 8),Z174,Z174⟩,⟨(R u24 Z1203 24),(R Z5367 u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2303 45),Z3591⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4855 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1456,(R Z5632 u106 106),Z1456,Z1456⟩,(R u49 Z2528 49),Z3878⟩,⟨⟨Z579,(R Z5014 u106 106),Z579,Z579⟩,⟨(R Z1787 u39 39),(R (R Z7173 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2784 u102 102) u126 126),Z4138⟩,⟨⟨Z930,(R Z5193 u20 20),Z930,Z930⟩,⟨Z2146,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z2146,Z2146⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z5225,Z1031,Z1031⟩,⟨Z2212,(R (R Z7706 u40 40) u104 104),Z2212,Z2212⟩,Z3326⟩,⟨⟨(R u65 Z227 65),(R Z4774 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z5437,Z1330,Z1330⟩,(R u62 (R u45 Z2339 45) 62),Z3707⟩,⟨⟨Z477,Z4911,Z477,Z477⟩,⟨(R u29 Z1508 29),(R Z5756 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2588 49),(R Z4007 u8 8)⟩,⟨⟨(R Z614 u80 80),Z5068,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1838,(R (R Z7298 u16 16) u80 80),Z1838,Z1838⟩,(R u128 Z2877 128),Z4195⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4594 u102 102) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z2244,(R (R Z7743 u40 40) u104 104),Z2244,Z2244⟩,Z3433⟩,⟨⟨(R Z295 u102 102),(R Z4799 u8 8),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1391 91),(R Z5490 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2435,Z3756⟩,⟨⟨Z512,(R Z4938 u20 20),Z512,Z512⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z6786 u16 16) u80 80),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R Z2651 u20 20),Z4065⟩,⟨⟨Z724,Z5097,Z724,Z724⟩,⟨(R Z1869 u104 104),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),Z4236⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4694,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R Z5318 u20 20) u102 102),Z1148,Z1148⟩,⟨(R u60 Z2262 60),(R (R Z7804 u40 40) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3493⟩,⟨⟨(R u103 Z335 103),(R Z4827 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u60 Z1426 60),Z5598,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2512 113),Z3858⟩,⟨⟨(R u91 Z555 91),Z4980,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2731 u125 125),Z4099⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5150 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2022 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3061 60),(R Z4336 u102 102)⟩⟩,⟨⟨⟨Z180,(R (R Z4752 u8 8) u20 20),Z180,Z180⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z5384 u20 20) u102 102),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,(R u109 Z2314 109),Z3616⟩,⟨⟨Z406,(R Z4864 u8 8),Z406,Z406⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5643,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2532 49),Z3882⟩,⟨⟨(R Z587 u16 16),(R Z5024 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z7193 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u63 Z2796 63),Z4150⟩,⟨⟨(R Z959 u20 20),(R Z5198 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2156,(R (R Z7472 u16 16) u80 80),Z2156,Z2156⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4436 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),(R Z5204 u20 20),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2161,Z7497,Z2161,Z2161⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z187,(R Z4758 u8 8),Z187,Z187⟩,⟨(R u93 Z1287 93),(R Z5404 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3642⟩,⟨⟨(R u65 Z440 65),(R (R Z4884 u8 8) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z5713,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2553 113),(R Z3975 u8 8)⟩,⟨⟨Z593,Z5042,Z593,Z593⟩,⟨Z1815,(R (R Z7199 u16 16) u80 80),Z1815,Z1815⟩,(R u103 Z2819 103),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4555 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,Z5237,Z1039,Z1039⟩,⟨Z2222,Z7712,Z2222,Z2222⟩,Z3339⟩,⟨⟨Z264,(R Z4780 u8 8),Z264,Z264⟩,⟨Z1347,(R Z5457 u106 106),Z1347,Z1347⟩,(R u63 (R u45 Z2385 45) 63),Z3715⟩,⟨⟨Z491,Z4922,Z491,Z491⟩,⟨(R u93 Z1529 93),(R Z5803 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113),(R Z4025 u8 8)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5081 u20 20) u106 106),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1848,(R (R Z7304 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2927 113),Z4210⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4603 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z5273,Z1128,Z1128⟩,⟨(R u60 Z2250 60),(R (R Z7769 u40 40) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3454⟩,⟨⟨Z300,(R (R Z4806 u8 8) u106 106),Z300,Z300⟩,⟨(R u91 Z1401 91),Z5515,(R u91 Z1401 91),(R u91 Z1401 91)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3763⟩,⟨⟨Z539,Z4952,Z539,Z539⟩,⟨(R u93 Z1593 93),(R (R Z6831 u40 40) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2670,Z4077⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5118 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2999,(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4736 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),(R Z5335 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7812 u40 40) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3521⟩,⟨⟨Z343,(R Z4833 u8 8),Z343,Z343⟩,⟨(R u91 Z1442 91),(R Z5608 u102 102),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u113 Z2517 113),Z3866⟩,⟨⟨Z565,Z4986,Z565,Z565⟩,⟨Z1736,Z6956,Z1736,Z1736⟩,Z2750,Z4105⟩,⟨⟨Z920,(R Z5159 u102 102),Z920,Z920⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7458 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3072 60),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,Z5212,Z1017,Z1017⟩,⟨Z2198,(R (R Z7605 u40 40) u104 104),Z2198,Z2198⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z191,(R Z4763 u8 8),Z191,Z191⟩,⟨Z1307,(R Z5422 u102 102),Z1307,Z1307⟩,(R u62 (R u45 Z2332 45) 62),Z3652⟩,⟨⟨(R Z455 u77 77),(R Z4894 u8 8),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1501 29),(R Z5721 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2557 113),(R Z3984 u8 8)⟩,⟨⟨Z601,Z5059,Z601,Z601⟩,⟨Z1822,(R (R Z7257 u40 40) u104 104),Z1822,Z1822⟩,(R Z2835 u127 127),Z4170⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4564 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z5242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2235,Z7720,Z2235,Z2235⟩,Z3359⟩,⟨⟨Z276,(R (R Z4788 u8 8) u20 20),Z276,Z276⟩,⟨Z1355,(R Z5466 u106 106),Z1355,Z1355⟩,(R u63 (R u45 Z2398 45) 63),Z3722⟩,⟨⟨Z502,Z4927,Z502,Z502⟩,⟨Z1553,(R Z5843 u106 106),Z1553,Z1553⟩,(R u113 Z2614 113),(R Z4031 u8 8)⟩,⟨⟨(R Z696 u13 13),Z5088,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1858,(R (R Z7371 u40 40) u104 104),Z1858,Z1858⟩,Z2946,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4650 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R Z5281 u102 102),Z1141,Z1141⟩,⟨(R u60 Z2254 60),(R (R Z7773 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3462⟩,⟨⟨Z328,(R Z4815 u8 8),Z328,Z328⟩,⟨(R u91 Z1408 91),Z5536,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u49 Z2505 49),Z3773⟩,⟨⟨(R u91 Z544 91),(R Z4959 u106 106),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u128 Z1645 128),(R (R Z6857 u40 40) u104 104),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R Z2678 u124 124),Z4083⟩,⟨⟨(R Z776 u77 77),Z5123,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1946 u40 40),(R (R Z7439 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u63 Z3011 63),Z4314⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4741 u8 8),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),(R Z5346 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2297 45),Z7830,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3564⟩,⟨⟨Z347,(R (R Z4852 u8 8) u106 106),Z347,Z347⟩,⟨Z1450,(R Z5619 u102 102),Z1450,Z1450⟩,(R u49 Z2525 49),Z3875⟩,⟨⟨Z573,(R Z5005 u106 106),Z573,Z573⟩,⟨(R Z1762 u106 106),Z7028,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2773,(R Z4126 u20 20)⟩,⟨⟨Z924,(R Z5173 u106 106),Z924,Z924⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4526 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z5218,Z1025,Z1025⟩,⟨Z2209,(R (R Z7697 u40 40) u104 104),Z2209,Z2209⟩,Z3321⟩,⟨⟨(R Z218 u13 13),(R Z4770 u8 8),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1323,Z5433,Z1323,Z1323⟩,(R u45 Z2336 45),Z3701⟩,⟨⟨Z472,Z4907,Z472,Z472⟩,⟨(R u29 Z1505 29),Z5739,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),(R Z3998 u8 8)⟩,⟨⟨Z611,(R Z5064 u102 102),Z611,Z611⟩,⟨Z1832,Z7280,Z1832,Z1832⟩,(R u24 Z2853 24),Z4176⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R Z5261 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2241,(R (R Z7733 u40 40) u104 104),Z2241,Z2241⟩,Z3418⟩,⟨⟨Z287,(R (R Z4793 u8 8) u20 20),Z287,Z287⟩,⟨Z1359,(R Z5475 u102 102),Z1359,Z1359⟩,(R u109 (R u103 Z2419 103) 109),Z3738⟩,⟨⟨(R Z509 u106 106),Z4932,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1567 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2626,Z4051⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5093 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1865 u104 104),(R (R Z7408 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u62 (R u60 Z2959 60) 62),Z4231⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4659 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z5299,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u60 Z2258 60),(R (R Z7798 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3488⟩,⟨⟨Z332,(R Z4820 u8 8),Z332,Z332⟩,⟨(R u91 Z1412 91),(R Z5555 u102 102),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2509 113),Z3823⟩,⟨⟨(R u91 Z550 91),(R Z4970 u102 102),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6861 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49),(R Z4094 u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5142,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2016 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z3055 60),Z4330⟩⟩,⟨⟨⟨Z175,(R Z4746 u8 8),Z175,Z175⟩,⟨(R u24 Z1205 24),(R Z5368 u20 20),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u45 Z2306 45),Z3613⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4859 u8 8) u102 102),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1465 u124 124),(R Z5633 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2529 49),Z3879⟩,⟨⟨Z580,Z5015,Z580,Z580⟩,⟨(R Z1788 u39 39),(R (R Z7188 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2785 u102 102) u126 126),Z4139⟩,⟨⟨Z932,(R Z5194 u20 20),Z932,Z932⟩,⟨Z2150,(R (R Z7468 u16 16) u80 80),Z2150,Z2150⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4535,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R Z5226 u102 102),Z1035,Z1035⟩,⟨Z2215,(R (R Z7707 u40 40) u104 104),Z2215,Z2215⟩,Z3328⟩,⟨⟨(R u65 Z233 65),(R (R Z4775 u8 8) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,Z5438,Z1333,Z1333⟩,(R u109 Z2359 109),Z3708⟩,⟨⟨Z478,(R Z4912 u102 102),Z478,Z478⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5757 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2589 49),(R Z4009 u8 8)⟩,⟨⟨Z615,Z5069,Z615,Z615⟩,⟨(R Z1839 u40 40),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R Z2889 u88 88) u104 104),Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4595 u102 102) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1107 24),(R Z5268 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u60 Z2245 60),(R (R Z7744 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3434⟩,⟨⟨(R Z296 u102 102),(R Z4800 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u91 Z1392 91),Z5495,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2456 u40 40) u64 64),Z3758⟩,⟨⟨Z513,(R Z4939 u20 20),Z513,Z513⟩,⟨(R u93 Z1581 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2660,Z4066⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5098,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1870 u104 104),(R (R Z7416 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2994 u124 124) u126 126),Z4239⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1149 24),(R Z5322 u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2273,(R (R Z7805 u40 40) u104 104),Z2273,Z2273⟩,Z3496⟩,⟨⟨(R u103 Z336 103),(R Z4828 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u60 Z1429 60),(R Z5599 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2513 113),Z3859⟩,⟨⟨Z556,Z4981,Z556,Z556⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6939 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2734,Z4100⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5151,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7450 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u60 Z3062 60),(R Z4341 u106 106)⟩⟩,⟨⟨⟨Z181,(R Z4753 u8 8),Z181,Z181⟩,⟨Z1254,(R (R Z5385 u20 20) u102 102),Z1254,Z1254⟩,(R u109 Z2315 109),Z3618⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4869 u8 8) u102 102) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),(R Z5708 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2549 113),Z3883⟩,⟨⟨(R Z588 u16 16),(R Z5025 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u103 Z1797 103),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u63 Z2802 63),Z4151⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5199 u20 20) u102 102),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2157,(R (R Z7476 u16 16) u80 80),Z2157,Z2157⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4441 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4450,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z5208,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2162,Z7519,Z2162,Z2162⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z188,(R (R Z4759 u8 8) u102 102),Z188,Z188⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5408 u20 20),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,Z2329,Z3644⟩,⟨⟨(R u65 Z441 65),(R (R Z4885 u8 8) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113),(R Z3976 u8 8)⟩,⟨⟨Z595,Z5043,Z595,Z595⟩,⟨Z1818,Z7243,Z1818,Z1818⟩,Z2820,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4556 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),(R Z5238 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2223,Z7713,Z2223,Z2223⟩,Z3351⟩,⟨⟨Z265,(R (R Z4784 u8 8) u20 20),Z265,Z265⟩,⟨Z1348,Z5458,Z1348,Z1348⟩,(R u45 Z2386 45),Z3716⟩,⟨⟨Z496,Z4923,Z496,Z496⟩,⟨(R u93 Z1531 93),(R Z5807 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113),(R Z4027 u8 8)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5082 u20 20),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1852,(R (R Z7305 u16 16) u80 80),Z1852,Z1852⟩,(R u113 Z2933 113),Z4211⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4604 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z5278 u102 102) u106 106),Z1138,Z1138⟩,⟨Z2251,(R (R Z7770 u40 40) u104 104),Z2251,Z2251⟩,Z3456⟩,⟨⟨Z314,(R Z4807 u8 8),Z314,Z314⟩,⟨(R u91 Z1404 91),Z5532,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u128 Z2467 128),Z3764⟩,⟨⟨(R u91 Z541 91),Z4953,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1606,(R (R Z6840 u40 40) u104 104),Z1606,Z1606⟩,Z2673,Z4078⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5120 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1934,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1934,Z1934⟩,(R u63 (R u60 Z3000 60) 63),(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4737 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R Z5341 u20 20),Z1193,Z1193⟩,⟨(R (R Z2291 u106 106) u124 124),Z7820,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3547⟩,⟨⟨(R u103 Z344 103),(R Z4834 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1444 91),(R Z5610 u106 106),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨Z567,Z4987,Z567,Z567⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z6984 u40 40) u104 104),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u62 Z2751 62),Z4122⟩,⟨⟨Z921,(R Z5160 u102 102),Z921,Z921⟩,⟨(R u103 Z2029 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u60 Z3073 60) u64 64),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4513,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z5213 u102 102),Z1018,Z1018⟩,⟨Z2199,(R (R Z7610 u40 40) u104 104),Z2199,Z2199⟩,Z3318⟩,⟨⟨Z192,(R Z4764 u8 8),Z192,Z192⟩,⟨Z1310,Z5425,Z1310,Z1310⟩,(R u45 Z2333 45),Z3656⟩,⟨⟨Z459,Z4904,Z459,Z459⟩,⟨(R u29 Z1502 29),(R Z5732 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2558 113),(R (R Z3986 u8 8) u20 20)⟩,⟨⟨Z605,Z5060,Z605,Z605⟩,⟨Z1826,(R (R Z7266 u40 40) u104 104),Z1826,Z1826⟩,Z2840,Z4171⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4567,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,Z5243,Z1065,Z1065⟩,⟨Z2236,Z7721,Z2236,Z2236⟩,Z3366⟩,⟨⟨Z281,(R (R Z4789 u8 8) u20 20),Z281,Z281⟩,⟨Z1356,Z5468,Z1356,Z1356⟩,(R u109 Z2409 109),Z3733⟩,⟨⟨Z506,(R Z4928 u102 102),Z506,Z506⟩,⟨(R u29 Z1555 29),(R (R Z6723 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2615 113),(R Z4032 u8 8)⟩,⟨⟨Z714,Z5089,Z714,Z714⟩,⟨Z1859,(R (R Z7401 u16 16) u80 80),Z1859,Z1859⟩,(R u62 (R u60 Z2947 60) 62),(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4651 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z5292 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2255,(R (R Z7774 u40 40) u104 104),Z2255,Z2255⟩,Z3463⟩,⟨⟨Z329,(R Z4816 u8 8),Z329,Z329⟩,⟨(R u91 Z1409 91),Z5546,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u113 Z2506 113),Z3774⟩,⟨⟨Z545,Z4962,Z545,Z545⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6858 u40 40) u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2679 u124 124),Z4084⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5138,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1948 u40 40),(R (R Z7440 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u91 Z3041 91),Z4318⟩⟩,⟨⟨⟨Z172,(R (R Z4742 u8 8) u102 102),Z172,Z172⟩,⟨(R Z1198 u88 88),(R (R Z5364 u20 20) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2298 45),Z7840,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3566⟩,⟨⟨Z380,(R Z4853 u8 8),Z380,Z380⟩,⟨Z1451,(R Z5620 u102 102),Z1451,Z1451⟩,(R u49 Z2526 49),Z3876⟩,⟨⟨Z574,Z5006,Z574,Z574⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R Z2781 u102 102) u126 126),Z4130⟩,⟨⟨Z926,(R Z5174 u106 106),Z926,Z926⟩,⟨(R u109 Z2128 109),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4527 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5222,Z1029,Z1029⟩,⟨Z2210,Z7702,Z2210,Z2210⟩,Z3323⟩,⟨⟨(R u65 Z221 65),(R Z4771 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5434 u102 102),Z1327,Z1327⟩,(R u62 (R u45 Z2337 45) 62),Z3703⟩,⟨⟨Z475,Z4908,Z475,Z475⟩,⟨(R u29 Z1506 29),(R (R Z5754 u102 102) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49),(R Z4000 u8 8)⟩,⟨⟨(R Z612 u80 80),(R Z5066 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1833,Z7284,Z1833,Z1833⟩,(R u128 Z2868 128),(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4573,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5262,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2242,(R (R Z7741 u40 40) u104 104),Z2242,Z2242⟩,Z3424⟩,⟨⟨Z290,(R (R Z4794 u8 8) u20 20),Z290,Z290⟩,⟨(R u91 Z1388 91),(R Z5476 u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u109 Z2421 109),Z3739⟩,⟨⟨(R Z510 u106 106),Z4933,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6782 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2628,Z4055⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5095 u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1866 u104 104),(R (R Z7412 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z2962 60),Z4232⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R Z5314 u20 20),Z1146,Z1146⟩,⟨(R u60 Z2259 60),(R (R Z7800 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3489⟩,⟨⟨(R u103 Z333 103),(R Z4821 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1413,(R Z5566 u106 106),Z1413,Z1413⟩,(R u113 Z2510 113),Z3830⟩,⟨⟨Z551,Z4973,Z551,Z551⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6909 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2708 113),(R Z4095 u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5144,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2019 103),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3056 60),Z4332⟩⟩,⟨⟨⟨Z178,(R Z4747 u8 8),Z178,Z178⟩,⟨(R u24 Z1210 24),(R (R Z5375 u20 20) u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3614⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4861 u8 8) u106 106),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R Z5634 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2530 49),Z3880⟩,⟨⟨Z581,Z5016,Z581,Z581⟩,⟨Z1789,(R (R Z7191 u16 16) u80 80),Z1789,Z1789⟩,(R (R Z2786 u102 102) u126 126),Z4146⟩,⟨⟨Z933,(R Z5195 u20 20),Z933,Z933⟩,⟨Z2151,(R (R Z7470 u16 16) u80 80),Z2151,Z2151⟩,(R u62 (R Z3183 u61 61) 62),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R Z5228 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2217,(R (R Z7708 u40 40) u104 104),Z2217,Z2217⟩,Z3331⟩,⟨⟨(R Z244 u77 77),(R (R Z4777 u8 8) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1335,Z5439,Z1335,Z1335⟩,(R (R (R Z2381 u102 102) u106 106) u126 126),Z3710⟩,⟨⟨Z483,(R Z4914 u106 106),Z483,Z483⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5768 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2591 49),(R (R Z4014 u8 8) u102 102)⟩,⟨⟨(R Z616 u80 80),(R Z5075 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1840 u40 40),(R (R Z7300 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2893,Z4200⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4596 u102 102) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R Z5270 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2246,(R (R Z7745 u40 40) u104 104),Z2246,Z2246⟩,Z3437⟩,⟨⟨(R Z297 u102 102),(R Z4802 u8 8),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u91 Z1394 91),Z5510,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R (R Z2458 u16 16) u64 64),Z3759⟩,⟨⟨Z517,(R Z4941 u20 20),Z517,Z517⟩,⟨(R u93 Z1582 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2661,Z4067⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5104,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1871,(R (R Z7418 u16 16) u80 80),Z1871,Z1871⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4733 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),(R Z5323 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2275,(R (R Z7806 u40 40) u104 104),Z2275,Z2275⟩,Z3498⟩,⟨⟨Z340,(R (R Z4829 u8 8) u102 102),Z340,Z340⟩,⟨(R u60 Z1432 60),(R Z5601 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2514 113),Z3860⟩,⟨⟨(R u91 Z557 91),(R Z4982 u102 102),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6941 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u62 Z2742 62),Z4102⟩,⟨⟨Z883,Z5152,Z883,Z883⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z3066 60),(R Z4342 u106 106)⟩⟩,⟨⟨⟨Z184,(R Z4754 u8 8),Z184,Z184⟩,⟨(R Z1278 u27 27),(R (R Z5386 u20 20) u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u109 Z2318 109),Z3619⟩,⟨⟨(R u1 Z414 1),(R (R Z4870 u8 8) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1485 93),(R Z5710 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2550 113),Z3885⟩,⟨⟨Z589,(R Z5036 u106 106),Z589,Z589⟩,⟨(R u103 Z1798 103),(R (R Z7195 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u63 Z2805 63),Z4152⟩,⟨⟨(R u91 Z967 91),(R (R Z5201 u20 20) u106 106),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2158,(R (R Z7480 u16 16) u80 80),Z2158,Z2158⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4442 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5209,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2189,Z7547,Z2189,Z2189⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z189,(R (R Z4761 u8 8) u106 106),Z189,Z189⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5418,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u45 Z2330 45),Z3649⟩,⟨⟨(R u65 Z447 65),(R Z4889 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5719 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2555 113),(R Z3979 u8 8)⟩,⟨⟨Z599,(R Z5057 u20 20),Z599,Z599⟩,⟨Z1820,Z7245,Z1820,Z1820⟩,(R u103 Z2823 103),Z4166⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4561 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R Z5240 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2224,Z7715,Z2224,Z2224⟩,Z3352⟩,⟨⟨Z267,(R (R Z4785 u8 8) u20 20),Z267,Z267⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,(R u63 (R u45 Z2394 45) 63),Z3718⟩,⟨⟨Z497,Z4924,Z497,Z497⟩,⟨(R u93 Z1532 93),(R Z5838 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2612 113),(R Z4028 u8 8)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5083 u20 20),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1853,(R (R Z7345 u40 40) u104 104),Z1853,Z1853⟩,(R u113 Z2934 113),Z4215⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4607 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R Z5279 u102 102),Z1139,Z1139⟩,⟨(R u60 Z2252 60),(R (R Z7771 u40 40) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3458⟩,⟨⟨Z317,(R Z4809 u8 8),Z317,Z317⟩,⟨(R u91 Z1406 91),(R Z5533 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u128 Z2473 128),Z3765⟩,⟨⟨Z542,Z4955,Z542,Z542⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6848 u40 40) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2675 u124 124),Z4079⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5121,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1943,(R (R Z7437 u16 16) u80 80),Z1943,Z1943⟩,(R u63 (R u60 Z3004 60) 63),(R Z4295 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4738 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R (R Z5343 u20 20) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7821,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3560⟩,⟨⟨(R u103 Z345 103),(R Z4849 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1445 91),Z5612,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u113 Z2519 113),Z3873⟩,⟨⟨Z568,Z5002,Z568,Z568⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z7009 u40 40) u104 104),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u62 Z2754 62),Z4123⟩,⟨⟨Z922,(R Z5161 u102 102),Z922,Z922⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 Z3075 60) u64 64),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5215 u106 106),Z1023,Z1023⟩,⟨Z2204,(R (R Z7689 u40 40) u104 104),Z2204,Z2204⟩,Z3319⟩,⟨⟨Z193,(R (R Z4768 u8 8) u20 20),Z193,Z193⟩,⟨Z1321,Z5427,Z1321,Z1321⟩,(R u45 Z2334 45),Z3675⟩,⟨⟨Z460,(R Z4905 u20 20),Z460,Z460⟩,⟨(R u29 Z1503 29),(R Z5733 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2574,(R Z3990 u8 8)⟩,⟨⟨Z606,Z5062,Z606,Z606⟩,⟨Z1827,(R (R Z7269 u40 40) u104 104),Z1827,Z1827⟩,(R u24 Z2844 24),Z4172⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z5258,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2237,Z7724,Z2237,Z2237⟩,Z3385⟩,⟨⟨Z284,(R (R (R Z4790 u8 8) u20 20) u102 102),Z284,Z284⟩,⟨Z1357,Z5469,Z1357,Z1357⟩,(R u109 (R u103 Z2410 103) 109),Z3735⟩,⟨⟨(R Z507 u106 106),(R Z4930 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1556 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2616 113),(R Z4034 u8 8)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5091,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1860,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z1860,Z1860⟩,(R u62 (R u60 Z2957 60) 62),(R Z4226 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4655 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),(R Z5293 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u60 Z2256 60),Z7784,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3465⟩,⟨⟨(R u103 Z330 103),(R (R Z4817 u8 8) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u91 Z1410 91),Z5547,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u113 Z2507 113),Z3793⟩,⟨⟨(R u91 Z546 91),Z4966,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6859 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2680 u124 124),(R Z4085 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1949,(R (R Z7441 u16 16) u80 80),Z1949,Z1949⟩,(R (R Z3046 u124 124) u127 127),Z4320⟩⟩,⟨⟨⟨Z173,(R (R Z4744 u8 8) u106 106),Z173,Z173⟩,⟨(R Z1199 u88 88),(R (R Z5366 u20 20) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2302 45),Z3589⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4854 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1453,(R Z5621 u102 102),Z1453,Z1453⟩,(R u49 Z2527 49),Z3877⟩,⟨⟨Z575,(R Z5012 u102 102),Z575,Z575⟩,⟨Z1765,(R (R Z7077 u16 16) u80 80),Z1765,Z1765⟩,(R Z2782 u126 126),Z4135⟩,⟨⟨Z927,Z5179,Z927,Z927⟩,⟨(R Z2133 u106 106),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4529,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z5224,Z1030,Z1030⟩,⟨Z2211,(R (R Z7705 u40 40) u104 104),Z2211,Z2211⟩,Z3325⟩,⟨⟨(R u65 Z226 65),(R Z4773 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R Z5436 u106 106),Z1329,Z1329⟩,(R u45 Z2338 45),Z3706⟩,⟨⟨Z476,Z4910,Z476,Z476⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5755 u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2586 49),(R Z4006 u8 8)⟩,⟨⟨(R Z613 u80 80),Z5067,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1834,(R (R Z7296 u16 16) u80 80),Z1834,Z1834⟩,(R u128 Z2871 128),Z4194⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5263,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2243,(R (R Z7742 u40 40) u104 104),Z2243,Z2243⟩,Z3427⟩,⟨⟨Z294,(R (R Z4795 u8 8) u20 20),Z294,Z294⟩,⟨(R u91 Z1389 91),(R Z5488 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u109 (R u103 Z2423 103) 109),Z3741⟩,⟨⟨(R Z511 u106 106),(R Z4937 u20 20),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u60 Z2645 60),Z4062⟩,⟨⟨(R Z722 u77 77),Z5096,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1867 u104 104),(R (R Z7414 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u62 Z2965 62),Z4235⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R Z5316 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u60 Z2261 60),(R (R Z7803 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3491⟩,⟨⟨Z334,(R Z4822 u8 8),Z334,Z334⟩,⟨Z1425,Z5573,Z1425,Z1425⟩,(R u113 Z2511 113),Z3854⟩,⟨⟨(R u91 Z554 91),Z4975,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2713 113),(R Z4096 u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2021 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3060 60),(R Z4334 u102 102)⟩⟩,⟨⟨⟨Z179,(R Z4751 u8 8),Z179,Z179⟩,⟨(R u24 Z1216 24),(R Z5376 u20 20),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4863 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1473 29),Z5639,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2531 49),Z3881⟩,⟨⟨Z585,(R (R Z5022 u102 102) u106 106),Z585,Z585⟩,⟨(R Z1791 u39 39),(R (R Z7192 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2787,Z4147⟩,⟨⟨Z934,(R Z5197 u20 20),Z934,Z934⟩,⟨Z2152,(R (R Z7471 u16 16) u80 80),Z2152,Z2152⟩,(R u63 Z3229 63),Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z5231,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2219,(R (R Z7709 u40 40) u104 104),Z2219,Z2219⟩,Z3333⟩,⟨⟨Z247,(R Z4778 u8 8),Z247,Z247⟩,⟨Z1342,Z5454,Z1342,Z1342⟩,Z2382,Z3712⟩,⟨⟨Z486,Z4917,Z486,Z486⟩,⟨(R u93 Z1527 93),(R Z5769 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113),(R (R Z4023 u8 8) u106 106)⟩,⟨⟨(R Z617 u80 80),(R Z5077 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1846,(R (R Z7301 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2895 49),Z4202⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4600 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),Z5271,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u60 Z2248 60),(R (R Z7746 u40 40) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3451⟩,⟨⟨(R Z298 u102 102),(R Z4803 u8 8),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1395 91),(R Z5512 u102 102),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3760⟩,⟨⟨Z519,(R (R Z4945 u20 20) u106 106),Z519,Z519⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6790 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,Z2664,Z4069⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5109,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u45 Z1880 45),(R (R Z7419 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R (R Z2996 u106 106) u124 124),(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4734 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),(R Z5330 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2277,(R (R Z7808 u40 40) u104 104),Z2277,Z2277⟩,Z3505⟩,⟨⟨(R u103 Z341 103),(R (R Z4831 u8 8) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u91 Z1440 91),Z5602,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u113 Z2515 113),Z3861⟩,⟨⟨(R u91 Z558 91),(R Z4984 u106 106),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1723,(R (R Z6943 u16 16) u80 80),Z1723,Z1723⟩,(R u62 Z2748 62),Z4103⟩,⟨⟨(R Z906 u20 20),Z5153,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7454 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u60 Z3067 60),Z4345⟩⟩,⟨⟨⟨Z185,(R Z4755 u8 8),Z185,Z185⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5397 u20 20) u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u109 Z2319 109),Z3620⟩,⟨⟨(R u1 Z421 1),(R (R Z4872 u8 8) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1486 93),Z5711,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2551 113),Z3886⟩,⟨⟨(R Z590 u16 16),(R Z5037 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u103 Z1808 103),(R (R Z7196 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2816 103),(R Z4155 u102 102)⟩,⟨⟨Z968,(R Z5202 u20 20),Z968,Z968⟩,⟨Z2159,(R (R Z7481 u16 16) u80 80),Z2159,Z2159⟩,(R u63 (R Z3237 u61 61) 63),(R Z4443 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22950 ok22950)
