import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s34024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85767142006812) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 1144050656069271672) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 101165472776204) (lf 61028331806735) (lf 61028331806735)) (node (lf 69827109511255) (lf 738668407435853838) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1138699) (lf 1008905283517022260) (lf 1138699) (lf 1138699)) (node (lf 134702859493557) (lf 7527091332868290822190) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401673) (lf 1130512368188047382) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884026638398) (lf 1098960780235505686) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516339626131) (lf 1117010366271782998) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 9371954894725486215220) (lf 1548459) (lf 1548459)) (node (lf 17248821465) (lf 17181138992) (lf 17248821465) (lf 17248821465)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927598900822020) (lf 9371846795140289593372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 9372062992111659581512) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 9076861052532334362712) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 109962438402120) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 7896017206044386557996) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 140754333827084) (lf 1728595) (lf 1728595)) (node (lf 136905775440087) (lf 101164599869454) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 81000834017453136196747268) (lf 1144014371850010678) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424633159703) (lf 9371846805035894243374) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1130512369127571492) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 1153052356557783062) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145159) (lf 1144006674798854172) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 8265060179407863906358) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 972886381565771846) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 17181376560) (lf 3506487) (lf 3506487))) (node (node (lf 10847144912193109418018) (lf 783720904437121068) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 1144050653250650190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324303) (lf 1153030365385375752) (lf 69826438324303) (lf 69826438324303)) (lf 3342697))) (node (node (node (lf 1220741) (lf 963864884028997667) (lf 1220741) (lf 1220741)) (node (lf 1071961176664260774) (lf 9371810775139363586092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2007189) (lf 1130533258372415502) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 675621311187435540) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 1116998271643877440) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 7379517383576880857140) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 137999849750566) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 1071946878650023972) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 783712102304301084) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 108863999836230) (lf 3211591) (lf 3211591))) (node (node (lf 8486322024707295297670) (lf 900818892795478068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 85221278351368) (lf 4899528713) (lf 4899528713)) (node (lf 17181819116) (lf 6125057699778824273932) (lf 17181819116) (lf 17181819116)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 963865983540813870) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 8265105209906579554348) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1130512368053829652) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315284664) (lf 9076861015148939018260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422724115) (lf 1008918477656555596) (lf 3422724115) (lf 3422724115)) (node (lf 106115288703145) (lf 8265042163909842763828) (lf 106115288703145) (lf 106115288703145)) (node (lf 778319) (lf 140754334040102) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 1153030367264423972) (lf 3473693) (lf 3473693))) (node (node (lf 1581213) (lf 819740899323330588) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 9371954901322555981888) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 1130538762238869612) (lf 15503777959) (lf 15503777959)) (node (lf 3293523) (lf 1107994367903793222) (lf 3293523) (lf 3293523))) (node (node (lf 11611234443) (lf 1008916278968844360) (lf 11611234443) (lf 11611234443)) (node (lf 128656552321162) (lf 1107970729612066824) (lf 128656552321162) (lf 128656552321162)) (node (lf 8121131109) (lf 891789697402585100) (lf 8121131109) (lf 8121131109)) (lf 109962102112323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7379481350381815316524) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 85221547048972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826975260727) (lf 7969732108252646506510) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11476770955) (lf 1144013269854871604) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 9371765740242601426990) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967257) (lf 1071941933532561430) (lf 8120967257) (lf 8120967257)) (node (lf 140204310388959) (lf 101165136740374) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10537312389) (lf 1117015863829921888) (lf 10537312389) (lf 10537312389)) (node (lf 1564843) (lf 864791189248278582) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 138003206307928) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 140748629082150) (lf 3359023) (lf 3359023))) (node (node (lf 99517145063557) (lf 9150503880653881835548) (lf 99517145063557) (lf 99517145063557)) (node (lf 1876169) (lf 1144026463994495052) (lf 1876169) (lf 1876169)) (node (lf 7315693613) (lf 738665111048454152) (lf 7315693613) (lf 7315693613)) (node (lf 3539297) (lf 1153056760912593012) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 117659019165763) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810447) (lf 7084369473998944649260) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 747682759824424974) (lf 1728659) (lf 1728659)) (node (lf 140204310421687) (lf 7969885230639977381902) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112710479093899) (lf 900825483422752832) (lf 112710479093899) (lf 112710479093899)) (node (lf 11437512780695877238806) (lf 9371864819434403758126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810643) (lf 1130522264732368932) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 7379472334386467536924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 1008906378532208694) (lf 4094074909) (lf 4094074909)) (node (lf 893029) (lf 1071965573368102982) (lf 893029) (lf 893029)) (node (lf 3473723) (lf 140750776483888) (lf 3473723) (lf 3473723))) (node (node (lf 100617059377319) (lf 94569274916908) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 9372063005305799114848) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826438094895) (lf 140746615816200) (lf 69826438094895) (lf 69826438094895)) (lf 3244399))) (node (node (node (lf 1543577607) (lf 1116987276527599660) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 8265042159511796252716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 1107970730014720014) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131097) (lf 7305649324896429572116) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301985295) (lf 109962102161480) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810637) (lf 91269867634726) (lf 1810637) (lf 1810637)) (node (lf 3326217) (lf 891813892295540772) (lf 3326217) (lf 3326217))) (node (node (lf 156134677913620) (lf 9371729701549977747484) (lf 156134677913620) (lf 156134677913620)) (node (lf 8523358271) (lf 7896125303430559924288) (lf 8523358271) (lf 8523358271)) (node (lf 843815) (lf 1062968269717995608) (lf 843815) (lf 843815)) (node (lf 3342663) (lf 140750777417798) (lf 3342663) (lf 3342663))) (node (node (lf 101716168319113) (lf 900819992307105846) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286921) (lf 891797947497889800) (lf 5973286921) (lf 5973286921)) (node (lf 2097388) (lf 738667310071709708) (lf 2097388) (lf 2097388)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1116988376039227438) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 9371954890327439704108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1130534358286712852) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180837560) (lf 7305649325995941199894) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10134659219) (lf 1117004865827602499) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992488) (lf 7896125296833490157620) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587351) (lf 138001997414448) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1098968476817162276) (lf 3408159) (lf 3408159))) (node (node (lf 1335331) (lf 9371765730346996776988) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 8265060189303468556360) (lf 175926223028284) (lf 175926223028284)) (node (lf 197918938923080) (lf 1130537662861443182) (lf 197918938923080) (lf 197918938923080)) (node (lf 3424599) (lf 1153040265150922822) (lf 3424599) (lf 3424599))) (node (node (lf 8633859947400709554314) (lf 1008918477992099916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495254455284244554) (lf 698136016963354636) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 16712114419) (lf 972854491232206860) (lf 16712114419) (lf 16712114419)) (lf 783712100156727324)))) (node (node (node (node (lf 1335429) (lf 1144003926019784732) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 8264925065921484406828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 1062934733606715404) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975031351) (lf 9076536752677232869390) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7453250302387237781643) (lf 918834384642531382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 7896071250339426730030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 140754333909014) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 140749837615126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1237015) (lf 1144050655733727352) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 9371810780636921724982) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 138004682702958) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 1153052357631524902) (lf 3244337) (lf 3244337))) (node (node (lf 125906229502117) (lf 1116978477548552220) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358017413252) (lf 9150593979034708475980) (lf 125358017413252) (lf 125358017413252)) (node (lf 15906726061) (lf 891813890416492552) (lf 15906726061) (lf 15906726061)) (lf 3260771))) (node (node (node (lf 9463472261) (lf 783720904101576748) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 8264961094718503436332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777875) (lf 138001058480142) (lf 1777875) (lf 1777875)) (node (lf 140204310192311) (lf 140747018469390) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11611119757) (lf 105564055650368) (lf 11611119757) (lf 11611119757)) (node (lf 101717107957911) (lf 1144009971320078382) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1130534359360454692) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 8781397866791225835556) (lf 3293443) (lf 3293443))) (node (node (lf 5972877333) (lf 8264916049926136627228) (lf 5972877333) (lf 5972877333)) (node (lf 499741) (lf 9150548930943806783542) (lf 499741) (lf 499741)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 1062968266563715120) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 819750800967778350) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 1130481580922486792) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943791) (lf 1153056753664835592) (lf 16040943791) (lf 16040943791)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 819750793317302307) (lf 2617368583) (lf 2617368583)) (node (lf 167130062790702) (lf 7896125292435443646508) (lf 167130062790702) (lf 167130062790702)) (node (lf 65426780905495) (lf 698140415546802196) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956299993) (lf 140747420860436) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 95667109314694) (lf 1008916274136809539) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 7527136372163099492404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1062940781927301158) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 1071957877390688292) (lf 3211535) (lf 3211535))) (node (node (lf 14832345229) (lf 810733700068573212) (lf 14832345229) (lf 14832345229)) (node (lf 516143) (lf 963875879145553984) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 1130537661385048152) (lf 7986798663) (lf 7986798663)) (node (lf 3408207) (lf 135252279214160) (lf 3408207) (lf 3408207))) (node (node (lf 828755251310133384) (lf 1008906383364194358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270217) (lf 972862740790706184) (lf 14564270217) (lf 14564270217)) (node (lf 16577896691) (lf 1153011673955860492) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 1122313) (lf 864790095440904244) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 7379508373079091216430) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 1130493676490096662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25502318700) (lf 9076536757075279380502) (lf 25502318700) (lf 25502318700))) (node (node (lf 7748434236364146507923) (lf 117653516173379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120764072) (lf 963869282075787316) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1585320401457315920) (lf 138003205521456) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522847) (lf 8781623046772594769956) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 7896071240443822080028) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 1008916274136858696) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 1108019659154571380) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 1062968266563715152) (lf 3359067) (lf 3359067))) (node (node (lf 33538393350181) (lf 123156577386574) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871693) (lf 698140415009931276) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641205941) (lf 1153040261258608652) (lf 136905641205941) (lf 136905641205941)) (lf 819744752848519196)))) (node (node (node (node (lf 1204363) (lf 98967322124340) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 1098963530625744908) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775538359) (lf 101164599607310) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 42333143932933) (lf 1008906383028650038) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239992635415) (lf 900815588220796974) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 137999715532836) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358969537) (lf 1107967979624726550) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 712727) (lf 900812294920405020) (lf 712727) (lf 712727)) (node (lf 2056347) (lf 9150485880549023481910) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 138005219573878) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 118759604551728) (lf 3424565) (lf 3424565))) (node (node (lf 8412526037914533249156) (lf 9371909845535072895004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834057990151) (lf 1117010363385823310) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906480301) (lf 891787498379329544) (lf 15906480301) (lf 15906480301)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 864785697394393132) (lf 10000375941) (lf 10000375941)) (node (lf 105015105872015) (lf 864785691690139692) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777813) (lf 137998239399950) (lf 1777813) (lf 1777813)) (node (lf 9372063017957968232630) (lf 1153052356020912142) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 112711552966797) (lf 963875879145463872) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 9150593962542034059310) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1130538757407031332) (lf 1728715) (lf 1728715)) (node (lf 3457285) (lf 891802890870849572) (lf 3457285) (lf 3457285))) (node (node (lf 153937533648916) (lf 6715398554930970476572) (lf 153937533648916) (lf 153937533648916)) (node (lf 12685058221) (lf 9372062982216054931510) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 138003205521488) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 140753461166128) (lf 3506497) (lf 3506497))) (node (node (lf 6715398561535624495238) (lf 963865989043896366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416071) (lf 738675560167014408) (lf 5436416071) (lf 5436416071)) (node (lf 140203773485231) (lf 6051207673089068548108) (lf 140203773485231) (lf 140203773485231)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 900815593925050414) (lf 4765048839) (lf 4765048839)) (node (lf 7717953587) (lf 963864884029276204) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215052822) (lf 85222083657748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283577) (lf 140749837598740) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1155209) (lf 1144024264971190339) (lf 1155209) (lf 1155209)) (node (lf 136901614297269) (lf 9150449850652492824628) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054863) (lf 1098969578946330662) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 8707755005684329529380) (lf 3424537) (lf 3424537))) (node (node (lf 157236471185422) (lf 9371756723147742019612) (lf 157236471185422) (lf 157236471185422)) (node (lf 12953575599) (lf 8265105220901695832128) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 1071986464089030764) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 1108019661100728436) (lf 3244369) (lf 3244369))) (node (node (lf 3154485291) (lf 1008911880922333248) (lf 3154485291) (lf 3154485291)) (node (lf 99740291179273090748661770) (lf 1071941932593037320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056519836713138) (lf 972854491231944716) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023))) (node (node (node (lf 11342520453) (lf 918833285130903604) (lf 11342520453) (lf 11342520453)) (node (lf 101716973740197) (lf 8264952088618760306734) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 137998776008726) (lf 53332287348809) (lf 53332287348809)) (node (lf 208914994790460) (lf 1153012774138593302) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 29139004465171) (lf 136350381572174) (lf 29139004465171) (lf 29139004465171)) (node (lf 417835) (lf 8265105214304626065460) (lf 417835) (lf 417835)) (node (lf 193520556769360) (lf 134150821412912) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 101166210220070) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 900805692616146972) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 9150548940839411433544) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 140754334695542) (lf 15906726059) (lf 15906726059)) (node (lf 3490139) (lf 140751984590928) (lf 3490139) (lf 3490139))) (node (node (lf 59926672416781) (lf 1117010366607327318) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 747682759690207244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 7305586271203111387150) (lf 2023543) (lf 2023543)) (lf 900805692213452828))))) (node (node (node (node (node (lf 548869) (lf 963856087935901724) (lf 548869) (lf 548869)) (node (lf 130303739125901) (lf 6641611587432091074604) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 138001058463756) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511223) (lf 828752500919402510) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1006739467) (lf 1008905279020490804) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 7896026214343152943150) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 85222218137622) (lf 8120901719) (lf 8120901719)) (node (lf 14093884494345342271550) (lf 1107967979624464406) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10537312403) (lf 1117010363385823299) (lf 10537312403) (lf 10537312403)) (node (lf 1548443) (lf 9372062981116543303732) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 17181925424) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 891803991053746214) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 918820091125661724) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679561) (lf 963882476215320652) (lf 1679561) (lf 1679561)) (node (lf 7315742797) (lf 675614716265152520) (lf 7315742797) (lf 7315742797)) (node (lf 3440993) (lf 9076870070726705397868) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 109962437656643) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 8264952087519248678956) (lf 61026184060943) (lf 61026184060943)) (node (lf 12470512451469747699730) (lf 698140415144149006) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775440055) (lf 1071957875914293262) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10537246859) (lf 1144014369366499382) (lf 10537246859) (lf 10537246859)) (node (lf 11437260579116744491030) (lf 918829986730311726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454570696) (lf 90170356006948) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248821441) (lf 1153055655092715542) (lf 17248821441) (lf 17248821441))) (node (node (lf 100065692762246) (lf 6641602571436743295004) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575901) (lf 9150503894947532996662) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 1130522267014070342) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 108857020432432) (lf 3359035) (lf 3359035))) (node (node (lf 10847144907794593103878) (lf 864785697729937452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 9150593984532266614870) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324271) (lf 972852292208951304) (lf 69826438324271) (lf 69826438324271)) (lf 3244397))) (node (node (node (lf 1351813) (lf 963864884029186092) (lf 1351813) (lf 1351813)) (node (lf 1071952929991475342) (lf 7527172396562072010796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 1071941932995690510) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147509) (lf 1153003977911222292) (lf 8121147509) (lf 8121147509))) (node (node (lf 43433863536651) (lf 1116998268757762112) (lf 43433863536651) (lf 43433863536651)) (node (lf 135801968418967) (lf 7527091336166825705524) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 138001058676774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 1098968476816900132) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 7895990175650529263644) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 9150485886046581620800) (lf 4362592311) (lf 4362592311)) (node (lf 909415) (lf 138005084799056) (lf 909415) (lf 909415)) (node (lf 3227975) (lf 972886383511928902) (lf 3227975) (lf 3227975))) (node (node (lf 101716168335525) (lf 963869287578779700) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973352521) (lf 137997836484616) (lf 5973352521) (lf 5973352521)) (node (lf 1949932) (lf 738667307924226060) (lf 1949932) (lf 1949932)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 1008901980485435427) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 9150548925446248644652) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 85222083919892) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 6125057705276382412822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570207763) (lf 1008918473160097859) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184565) (lf 9150485879449511854132) (lf 136902151184565) (lf 136902151184565)) (node (lf 1040479) (lf 12349300784) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 972867685371740196) (lf 3490077) (lf 3490077))) (node (node (lf 1843357) (lf 7896026204447548293148) (lf 1843357) (lf 1843357)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 140753327317100) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342675) (lf 140750776565830) (lf 3342675) (lf 3342675))) (node (node (lf 15772000427) (lf 1117002670025932872) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 8121131061) (lf 7969885229540465754124) (lf 8121131061) (lf 8121131061)) (lf 136350381572163)))) (node (node (node (node (lf 1106053) (lf 1008892084880957468) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 7527055302971760164908) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 137998105182220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 65428660084791) (lf 8707601871202370748430) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 7379562416274619760686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901705) (lf 1130534358420930582) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 972878684648833046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12147990677) (lf 1117015860944044099) (lf 12147990677) (lf 12147990677)) (node (lf 1564827) (lf 7896071254737473241142) (lf 1564827) (lf 1564827)) (node (lf 843843) (lf 129754721378412) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 8781623047872106397734) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 9371864809538799108124) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646725) (lf 8265105227498765598796) (lf 1646725) (lf 1646725)) (node (lf 7315497005) (lf 1153012773199069192) (lf 7315497005) (lf 7315497005)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 123156577935456) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 7527091331768779194412) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309215443) (lf 1130494775464869902) (lf 16309215443) (lf 16309215443)) (node (lf 135805995245751) (lf 1153030365788028942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537246853) (lf 918839888039215168) (lf 10537246853) (lf 10537246853)) (node (lf 11437512784544503480342) (lf 963865983540903982) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 1062939682415673380) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 747687703466000420) (lf 3219847) (lf 3219847))) (node (node (lf 117659959222406) (lf 7527046286976412385308) (lf 117659959222406) (lf 117659959222406)) (node (lf 499765) (lf 1116992771199713334) (lf 499765) (lf 499765)) (node (lf 958565) (lf 1130534361642156102) (lf 958565) (lf 958565)) (node (lf 3506491) (lf 118753162035248) (lf 3506491) (lf 3506491))) (node (node (lf 96218610196615) (lf 963864889532268588) (lf 96218610196615) (lf 96218610196615)) (node (lf 126458200129735) (lf 698134917183275016) (lf 126458200129735) (lf 126458200129735)) (node (lf 13503584176538450182190) (lf 1153040260990173192) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1144008874291871788) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 9150485875051465343020) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 1130538755930636302) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 738671708118220820) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9961593105863866925062) (lf 963880277192015907) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 9150404814656219037748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810589) (lf 137999850012710) (lf 1810589) (lf 1810589)) (node (lf 3195149) (lf 101166076264484) (lf 3195149) (lf 3195149))) (node (node (lf 156134677913612) (lf 6715425576528734748700) (lf 156134677913612) (lf 156134677913612)) (node (lf 4228309039) (lf 8265060184905422045248) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 1130533263338471512) (lf 7986864231) (lf 7986864231)) (node (lf 3293515) (lf 118759604551760) (lf 3293515) (lf 3293515))) (node (node (lf 828755251310133384) (lf 918834390816620598) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270279) (lf 1130512367248523272) (lf 14564270279) (lf 14564270279)) (node (lf 7986913395) (lf 7969732107153134878732) (lf 7986913395) (lf 7986913395)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1144009973803499566) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1130538756333289492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 738672807629848598) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 1144026463994478659) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 8265060178308352278580) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139653010940118) (lf 10402529328) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440927) (lf 1107975676206120996) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 7379562406379015110684) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 9150503904843137646664) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1621361843396968520) (lf 1108016360619688046) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3490135) (lf 9076861042636729712710) (lf 3490135) (lf 3490135))) (node (node (lf 1417261) (lf 1117004869049188428) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 1130481581190922252) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905641320629) (lf 1062926485121794060) (lf 136905641320629) (lf 136905641320629)) (lf 783715955829489692)))) (node (node (node (node (lf 1138823) (lf 1144000075715338268) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 9150368781461153497132) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 1130533258238197772) (lf 53331750412365) (lf 53331750412365)) (node (lf 113038991888536552793096246) (lf 1153011674090078222) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1155085) (lf 100060793061411) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 747687708499165220) (lf 16711885015) (lf 16711885015)) (node (lf 9408965512754617893054) (lf 891795194960723990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 188435) (lf 1144050653250650179) (lf 188435) (lf 188435)) (node (lf 2056371) (lf 900819986267308086) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 134152767889524) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 1153055656166457382) (lf 3309873) (lf 3309873))) (node (node (lf 125906229436549) (lf 1144000075715428380) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9371954907919625748556) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 101164197216264) (lf 130307900154029) (lf 130307900154029)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 810742494416699427) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943849737030778894) (lf 9371765739143089799212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2007251) (lf 891797947900542990) (lf 2007251) (lf 2007251)) (node (lf 135805189939383) (lf 8781623034677966864398) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13758603405) (lf 105558351306816) (lf 13758603405) (lf 13758603405)) (node (lf 135802102669491) (lf 8265105211006091182126) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1098968479434702884) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 9076545771971115532324) (lf 3326211) (lf 3326211))) (node (node (lf 5972877321) (lf 9150359765465805717532) (lf 5972877321) (lf 5972877321)) (node (lf 12953559221) (lf 9371909859828724056118) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 140750777180230) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 1071975465952673840) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 864786797241565230) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200121478) (lf 698139315229851656) (lf 126458200121478) (lf 126458200121478)) (node (lf 17114718439) (lf 6051171644292049518604) (lf 17114718439) (lf 17114718439)) (lf 3195253))) (node (node (node (lf 4764852231) (lf 819750800632234030) (lf 4764852231) (lf 4764852231)) (node (lf 167130062790700) (lf 8265060173910305767468) (lf 167130062790700) (lf 167130062790700)) (node (lf 103367511432038939215151174) (lf 738675560972320788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 891813891221798932) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 9597722761) (lf 1117002669690388552) (lf 9597722761) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 864790089736650804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1130533259983028262) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 140749837729828) (lf 3244303) (lf 3244303))) (node (node (lf 14832607389) (lf 7896017197248293535772) (lf 14832607389) (lf 14832607389)) (node (lf 8523341871) (lf 1008911876090347584) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1108004265991782488) (lf 7986798631) (lf 7986798631)) (node (lf 3457359) (lf 17181376592) (lf 3457359) (lf 3457359))) (node (node (lf 101166412513416) (lf 1116992774421282870) (lf 101166412513416) (lf 101166412513416)) (node (lf 118760746303624) (lf 1130522262853320712) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443662515) (lf 101164465389580) (lf 16443662515) (lf 16443662515)) (lf 3359103))) (node (node (node (lf 1188989884648439812) (lf 864790088998453300) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11363464594523139899412) (lf 7527082325669036064814) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061472918) (lf 747682760361295894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994790460) (lf 828753600967917590) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1220629) (lf 123156241842254) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 1008905279020580916) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 129752774836272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 9076861023945032040484) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 8265006121918684200988) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 1117002666804363336) (lf 17248559295) (lf 17248559295)) (node (lf 7449960523) (lf 1130538762775740532) (lf 7449960523) (lf 7449960523)) (node (lf 3391835) (lf 1071975465952673872) (lf 3391835) (lf 3391835))) (node (node (lf 26941055082509) (lf 136350717116494) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 1130485979237498892) (lf 15906611405) (lf 15906611405)) (node (lf 16712114357) (lf 9076861010750892507148) (lf 16712114357) (lf 16712114357)) (lf 864780749122306076)))) (node (node (node (node (lf 1335435) (lf 100066833752118) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 7379508371979579588652) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010252525640) (lf 1130537656284774412) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140204444672231) (lf 972855590743572494) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 42334217805837) (lf 1008906378532118582) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 7896107279136445759534) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272265) (lf 101166076878884) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 140747555340310) (lf 17249067233) (lf 17249067233))) (node (node (lf 5838921751) (lf 92369446354972) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 9371846809433940754486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 17181925560) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 129754720993328) (lf 3359031) (lf 3359031))) (node (node (lf 8412526040113556504708) (lf 9150593952646429409308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848834) (lf 1144031961552699470) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307497500845) (lf 7969885227341442498568) (lf 130307497500845) (lf 130307497500845)) (lf 3228009))) (node (node (node (lf 11074117765) (lf 864785690951942188) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 7896071249239915102252) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443449493) (lf 972862741193359374) (lf 16443449493) (lf 16443449493)) (node (lf 9150697582724241866934) (lf 1153055654555844622) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7527046286980775231620) (lf 1008911880586788928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 9371954891426951331886) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 140748495478820) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 90165322580004) (lf 3482023) (lf 3482023))) (node (node (lf 1261056275651919880) (lf 7084333436405832597532) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058205) (lf 7527172407557188288576) (lf 12685058205) (lf 12685058205)) (node (lf 2007269) (lf 129752774836304) (lf 2007269) (lf 2007269)) (node (lf 3522881) (lf 1108019656671526960) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707362447522) (lf 1008901985317683246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 828744804203675660) (lf 140203773452463) (lf 140203773452463)) (lf 3277175))) (node (node (node (lf 9597689991) (lf 95668451000366) (lf 9597689991) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 1008900880974069804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038389123694614) (lf 137998641790996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641107641) (lf 891794095449096212) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9530605704) (lf 112155421147171) (lf 9530605704) (lf 9530605704)) (node (lf 106115288719529) (lf 9371810779537410097204) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 8781541981979301953572) (lf 3375389) (lf 3375389))) (node (node (lf 157236471513110) (lf 7084369465202851627036) (lf 157236471513110) (lf 157236471513110)) (node (lf 17114341567) (lf 9150548936441364922432) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015)) (node (lf 3195219) (lf 972886377069412422) (lf 3195219) (lf 3195219))) (node (node (lf 7181033515) (lf 1144019869743693888) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 1130534357481406472) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 1098955282677366796) (lf 2007157) (lf 2007157)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 963869282075574307) (lf 13490004101) (lf 13490004101)) (node (lf 99517816152213) (lf 9150395804158429397038) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 101165472858134) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 101165136478230) (lf 2089087) (lf 2089087))) (node (node (lf 1946329093) (lf 139646433083459) (lf 1946329093) (lf 1946329093)) (node (lf 1414164371881738282) (lf 9150548929844295155764) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101321433) (lf 138005084799024) (lf 15101321433) (lf 15101321433)) (node (lf 3162407) (lf 972868784883105830) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 7896107269240841109532) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9371909869724328706120) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 7305577260705321746440) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 1108015258624950352) (lf 3539291) (lf 3539291))) (node (node (lf 59926403915789) (lf 1144031964371599446) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 1130494775330652172) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827109511283) (lf 675618014800035854) (lf 69827109511283) (lf 69827109511283)) (lf 918823944650850332))))) (node (node (node (node (node (lf 90119) (lf 963859940924637212) (lf 90119) (lf 90119)) (node (lf 103915460010125) (lf 6715398563727063498796) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 891797947766325260) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528440148023) (lf 7305649321597894688782) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5033287691) (lf 1116991674574110772) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025317) (lf 8264961095818015064110) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 1130522263792844822) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358953199) (lf 140747555078166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12147925139) (lf 1144031964036055126) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 7379562420672666271798) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 138001998348358) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 1153030367398641702) (lf 3244331) (lf 3244331))) (node (node (lf 95119098552453) (lf 7896125283639350624284) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609417) (lf 1008918473160114252) (lf 15369609417) (lf 15369609417)) (node (lf 7315742765) (lf 1153003977105915912) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 9076897092324469669996) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 112161461657676) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 9150395803058917769260) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761491) (lf 738675560569667598) (lf 1761491) (lf 1761491)) (node (lf 136905775308983) (lf 140749837549582) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11610988683) (lf 900825483422728227) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544503578662) (lf 8265060175009817395246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 190221820510282) (lf 137999715794980) (lf 190221820510282) (lf 190221820510282)) (node (lf 1157564758855778496) (lf 747687701318516772) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 117657878806662) (lf 6715389547731715719196) (lf 117657878806662) (lf 117657878806662)) (node (lf 532541) (lf 9371864823832450269238) (lf 532541) (lf 532541)) (node (lf 1089999768121016482) (lf 1062958374113345606) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3391803) (lf 972886377069330480) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912192639614982) (lf 900814494748966956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497927) (lf 9371954913417183887446) (lf 118210990497927) (lf 118210990497927)) (node (lf 69826438291535) (lf 1098953083654373384) (lf 69826438291535) (lf 69826438291535)) (lf 3162479))) (node (node (node (lf 1105927) (lf 1008900885470511148) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 900814488709169196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 6125057704176870785044) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3154239495) (lf 1144019869408149568) (lf 3154239495) (lf 3154239495)) (node (lf 135802505322663) (lf 819754093462863924) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843421) (lf 891803996086911014) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 1107975676205858852) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 8264925057125391384604) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 9371846814931498893376) (lf 4362592303) (lf 4362592303)) (node (lf 974951) (lf 138005219033168) (lf 974951) (lf 974951)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743))) (node (node (lf 92919941079177) (lf 1008905283852566580) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852041) (lf 101165472743432) (lf 48933703852041) (lf 48933703852041)) (node (lf 17181819116) (lf 828752500785184780) (lf 17181819116) (lf 17181819116)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1008901984982138926) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 9371909854331165917228) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 1062934734143586324) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521802424) (lf 738672805482364950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422740499) (lf 1117004865827602467) (lf 3422740499) (lf 3422740499)) (node (lf 136901614280873) (lf 9371846808334429126708) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101321431) (lf 16845832240) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 1062939679261327396) (lf 3522845) (lf 3522845))) (node (node (lf 1843393) (lf 8264961085922410414108) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702576) (lf 918844280381472840) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1621361843396968520) (lf 140754334613612) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3359063) (lf 8707836089169320017990) (lf 3359063) (lf 3359063))) (node (node (lf 11745452171) (lf 1144024267790205000) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 140747891343368) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564533) (lf 8707754992490189996044) (lf 7852564533) (lf 7852564533)) (lf 92369916755996)))) (node (node (node (node (lf 1138821) (lf 1116982328255512604) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 783720898397323308) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 972862741059141644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826975162455) (lf 8781388847497343172622) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13624270987) (lf 864791188510081078) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 7527136368864564609070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498056) (lf 1107970730551590934) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445881521099734106302) (lf 1062950677196406806) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12147925125) (lf 1144037461594194016) (lf 12147925125) (lf 12147925125)) (node (lf 2056383) (lf 8265006136212335362102) (lf 2056383) (lf 2056383)) (node (lf 942147) (lf 138004548485228) (lf 942147) (lf 942147)) (node (lf 3506479) (lf 1153040263003439142) (lf 3506479) (lf 3506479))) (node (node (lf 125905424130181) (lf 963856087936253980) (lf 125905424130181) (lf 125905424130181)) (node (lf 1876173) (lf 9150548943038434689100) (lf 1876173) (lf 1876173)) (node (lf 13429720636300764741676) (lf 101164196954120) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 136350717468792) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 819749695416352812) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 85221681004558) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 972855590743834638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11610988677) (lf 918839882200670272) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730988573316399126) (lf 1008901980485697582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 1130533259848810532) (lf 2056413) (lf 2056413)) (node (lf 3227907) (lf 7969741127546529169444) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 774704903049543708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 1144014369366589494) (lf 4094009373) (lf 4094009373)) (node (lf 827429) (lf 1130537660177088582) (lf 827429) (lf 827429)) (node (lf 3522875) (lf 129749620490288) (lf 3522875) (lf 3522875))) (node (node (lf 127005338443943) (lf 1008900885806055468) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661167575174) (lf 1130480481410842632) (lf 117661167575174) (lf 117661167575174)) (node (lf 13503516619794991923246) (lf 9076861008551869251592) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309935))) (node (node (node (lf 4764803079) (lf 1144008871808360492) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430828) (lf 9371846803936382615596) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 65426915254295) (lf 140747891392526) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956300021) (lf 101165002260500) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11745222795) (lf 963880277192015939) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 9371765743541136310324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 972868789379727398) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 972878685588357156) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 7084360458003596869660) (lf 10537312397) (lf 10537312397)) (node (lf 516151) (lf 9150503900445091135552) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 1071975468972752984) (lf 7449927751) (lf 7449927751)) (node (lf 3457357) (lf 130854232637520) (lf 3457357) (lf 3457357))) (node (node (lf 101166412513444) (lf 100066833055798) (lf 101166412513444) (lf 101166412513444)) (node (lf 13490512009) (lf 85221278613512) (lf 13490512009) (lf 13490512009)) (node (lf 7852679251) (lf 9002749775282748817420) (lf 7852679251) (lf 7852679251)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 1144009971319988270) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 6715425586424339398702) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 140754333892628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 7969732112650693017622) (lf 2056435) (lf 2056435))) (node (node (lf 12013723795) (lf 117653516173347) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424628740264) (lf 9150503893848021368884) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843297) (lf 16844980272) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 140748494864420) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 7527136358968959959068) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 9371864833728054919240) (lf 175926223028272) (lf 175926223028272)) (node (lf 197920146899016) (lf 1130538762373087342) (lf 197920146899016) (lf 197920146899016)) (node (lf 3539287) (lf 1153055658313941062) (lf 3539287) (lf 3539287))) (node (node (lf 26941055131685) (lf 1144026466813460556) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 698139315498287116) (lf 15906480331) (lf 15906480331)) (node (lf 16443662517) (lf 140746884251660) (lf 16443662517) (lf 16443662517)) (lf 810733698323603484)))) (node (node (node (node (lf 1204359) (lf 94569275613228) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 9371729710346070769708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1071941932861472780) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672243) (lf 7969741115451901263886) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 24740957888523) (lf 963870386754863158) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424645268) (lf 9150449847353957941294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1130494776941264932) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249067257) (lf 1153030366324899862) (lf 17249067257) (lf 17249067257))) (node (node (lf 188423) (lf 783718704608559132) (lf 188423) (lf 188423)) (node (lf 1400987) (lf 7896107283534492270646) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 138005085356148) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 108863999754288) (lf 3277107) (lf 3277107))) (node (node (lf 6641602578041397330052) (lf 8265105201110486532124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 9372062994310682837068) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 972878683709308936) (lf 15906676941) (lf 15906676941)) (lf 3342691))) (node (node (node (lf 11074084997) (lf 810742501865848876) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 7379562415175108132908) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728661) (lf 1130512367651176462) (lf 1728661) (lf 1728661)) (node (lf 9372063017957968363734) (lf 1153040261392826382) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 13758734477) (lf 963875879145439267) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091751) (lf 9150548926545760272430) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1130537657895387172) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 1153012775078117412) (lf 3416479) (lf 3416479))) (node (node (lf 5972860937) (lf 9371720694350722990108) (lf 5972860937) (lf 5972860937)) (node (lf 12953559213) (lf 9150593966940080570422) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 140754334302278) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 140751984590896) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 900815594260594734) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 698140414741495816) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 1152999579327774732) (lf 16040911023) (lf 16040911023)) (lf 3277173))) (node (node (node (lf 2617434119) (lf 864786790262095907) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 1130493676355878932) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775325369) (lf 101165002522644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171597) (lf 1117002666804314179) (lf 1171597) (lf 1171597)) (node (lf 106115288719541) (lf 7896071253637961613364) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 1071947981182058534) (lf 8523620447) (lf 8523620447)) (node (lf 3260687) (lf 891802891542118436) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 8264952078723155656732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1040447) (lf 1116998268757852224) (lf 1040447) (lf 1040447)) (node (lf 6912794663) (lf 1130538760896692312) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 1108004267937939544) (lf 3178833) (lf 3178833))) (node (node (lf 101166412497032) (lf 900825489865244736) (lf 101166412497032) (lf 101166412497032)) (node (lf 1663051) (lf 1062934733338279944) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 891789696731316236) (lf 16577880275) (lf 16577880275)) (lf 3383707))) (node (node (node (lf 11342520455) (lf 900818892459933748) (lf 11342520455) (lf 11342520455)) (node (lf 11363716799950764785684) (lf 810743595673223214) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502318652) (lf 747680006884605974) (lf 25502318652) (lf 25502318652))) (node (node (lf 1946329107) (lf 123151745400899) (lf 1946329107) (lf 1946329107)) (node (lf 499763) (lf 1116991671688085556) (lf 499763) (lf 499763)) (node (lf 193520556818520) (lf 138004547862576) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195173) (lf 9076870031144286797860) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 9150449837458353291292) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 1144024264971239496) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 140753864188020) (lf 16040960235) (lf 16040960235)) (node (lf 3440987) (lf 1098997064119550032) (lf 3440987) (lf 3440987))) (node (node (lf 59926672416805) (lf 139649252048974) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 738675560435449868) (lf 14832738445) (lf 14832738445)) (node (lf 16443547829) (lf 6051198666989325418510) (lf 16443547829) (lf 16443547829)) (lf 864776894858919964)))) (node (node (node (node (lf 1335443) (lf 105564391891008) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 7527082324569524437036) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791076936) (lf 1107970729880502284) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204444672215) (lf 140747018207246) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9887652997285959254020) (lf 1116992774085738550) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424633258007) (lf 8265042160611307880494) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711950553) (lf 138001058660388) (lf 16711950553) (lf 16711950553)) (node (lf 17249067201) (lf 1153040261929697302) (lf 17249067201) (lf 17249067201))) (node (node (lf 5838921751) (lf 963862689703706652) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 918834384776822838) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 108862053679174) (lf 1892515) (lf 1892515)) (node (lf 3408183) (lf 130854232637488) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 9371954881531346681884) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1117015860944044110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1067481769849749676) (lf 9002902895471056437256) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3260777))) (node (node (node (lf 1155205) (lf 900814494413422636) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 8265006130714777223212) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007261) (lf 1130522263255973902) (lf 2007261) (lf 2007261)) (node (lf 9372063017957162926262) (lf 1153056754067488782) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1171471) (lf 1008911876090257472) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 9372062977818008420398) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 140754334023716) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 972867685371478052) (lf 3514795) (lf 3514795))) (node (node (lf 153937533648904) (lf 7379481341585722294300) (lf 153937533648904) (lf 153937533648904)) (node (lf 12684992669) (lf 900825483825446976) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 138004547862608) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 140753863868464) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 1116988376374771758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 747682759421771784) (lf 5973286983) (lf 5973286983)) (node (lf 1144045712696983726) (lf 7969669056758351577100) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342711))) (node (node (node (lf 10134560903) (lf 963865983540641827) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 1116987273641574444) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 101165472841748) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 140747421122580) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1204243) (lf 963882476215304227) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 900818886755680308) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 1107976778201088038) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 9002902910864219226148) (lf 3391773) (lf 3391773))) (node (node (lf 157236471513102) (lf 7379517370382741323804) (lf 157236471513102) (lf 157236471513102)) (node (lf 12819292335) (lf 9371909865326282195008) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 1071965570347958342) (lf 3227987) (lf 3227987))) (node (node (lf 90068884478223274941366282) (lf 109962437705800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 1098963530357309448) (lf 13758980235) (lf 13758980235)) (node (lf 8121131123) (lf 140746883989516) (lf 8121131123) (lf 8121131123)) (lf 3506559))) (node (node (node (lf 13490266249) (lf 963869287243235380) (lf 13490266249) (lf 13490266249)) (node (lf 103916265447589) (lf 9371756733043346669614) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 138001058545686) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884563640414) (lf 82468741185558) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3557007381) (lf 1008923970718318659) (lf 3557007381) (lf 3557007381)) (node (lf 1564861) (lf 9371909858729212428340) (lf 1564861) (lf 1564861)) (node (lf 17248821471) (lf 135250333057072) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 1098969576328527910) (lf 3211559) (lf 3211559))) (node (node (lf 55528894275589) (lf 8265042150715703230492) (lf 55528894275589) (lf 55528894275589)) (node (lf 581699) (lf 9150593976835685220424) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 666607517010395144) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 140753326932048) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307651620) (lf 1117015864165466208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 85221546786828) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528440377399) (lf 1153003977508569102) (lf 66528440377399) (lf 66528440377399)) (lf 918820090991370268))))) (node (node (node (node (node (lf 548871) (lf 963856087936163868) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 7084333445201925619756) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 1130512367516958732) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975260759) (lf 738668409583337486) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9597722763) (lf 1144013272338382900) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 9150404811357684154414) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 1062934734277804054) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953151) (lf 891813891356016662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99516339626117) (lf 1144031961552699459) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 7527136373262611120182) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 16845832272) (lf 876645) (lf 876645)) (node (lf 3457325) (lf 972868784883367974) (lf 3457325) (lf 3457325))) (node (node (lf 125905692598437) (lf 8265060165114212745244) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758963845) (lf 1117004865827618892) (lf 13758963845) (lf 13758963845)) (node (lf 7315693645) (lf 738665108900970504) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 1153056760375722092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 11275624526) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 9371756731943835041836) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990867) (lf 1130493675953225742) (lf 1990867) (lf 1990867)) (node (lf 140204310421719) (lf 891790796914212878) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13758472331) (lf 900825489529700416) (lf 13758472331) (lf 13758472331)) (node (lf 11437512784544503578646) (lf 9150503890549486485550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 972867689868099620) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))) (node (node (lf 117659959222418) (lf 7084324429206577840156) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074925) (lf 963870381587415094) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1130533262130511942) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 1062958370958917680) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952352403462) (lf 918828893258481708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520135) (lf 9372062999808240975958) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438291503) (lf 1107960283043332104) (lf 69826438291503) (lf 69826438291503)) (lf 3211631))) (node (node (node (lf 1006706695) (lf 1008900880973979692) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 7896107278036934131756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254355) (lf 1098963530759962638) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147481) (lf 738671705970737172) (lf 8121147481) (lf 8121147481))) (node (node (lf 5301723143) (lf 1144019866924638272) (lf 5301723143) (lf 5301723143)) (node (lf 135801968320663) (lf 7896026217641687826484) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 140748494602276) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281468375052) (lf 9150368772665060474908) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 532543) (lf 918839882334961728) (lf 532543) (lf 532543)) (node (lf 843847) (lf 17181925456) (lf 843847) (lf 843847)) (node (lf 3293511) (lf 1107994372333289542) (lf 3293511) (lf 3293511))) (node (node (lf 101716168335497) (lf 1144013272673927220) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416009) (lf 138001058430984) (lf 5436416009) (lf 5436416009)) (node (lf 2097390) (lf 7305649320498383061004) (lf 2097390) (lf 2097390)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1008901980485607470) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 9150593961442522431532) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1130533258775068692) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315055288) (lf 828752501456273430) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5570224147) (lf 1117004868713644108) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184553) (lf 918833285265195060) (lf 136902151184553) (lf 136902151184553)) (node (lf 17114603743) (lf 108862053597232) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 1071946878650286116) (lf 3359007) (lf 3359007))) (node (node (lf 15033958556) (lf 9150404801462079504412) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702576) (lf 7896125307828606435400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 197920146899044) (lf 1099009161364930670) (lf 197920146899044) (lf 197920146899044)) (node (lf 3408215) (lf 8781623065464292442182) (lf 3408215) (lf 3408215))) (node (node (lf 15772016811) (lf 963882481718313036) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 140754333794312) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724918087124272316468) (lf 1153030365653811212) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 774708756574732316)))) (node (node (node (node (lf 1204357) (lf 1116978477548462108) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 7895990184446622285868) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644899552838074382) (lf 1130522263121756172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826975162423) (lf 9002749776382260445198) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 13624500363) (lf 918834384642424867) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424759956) (lf 864786791201767470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 1130538756467507222) (lf 15101272279) (lf 15101272279)) (node (lf 9445881521099733975230) (lf 1107986673470193686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810733704834072708) (lf 1144037459110920259) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 9150449851752004452406) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 130854233006190) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 9076861025044543668262) (lf 3178801) (lf 3178801))) (node (node (lf 99517413499013) (lf 1008892084881047580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679493) (lf 9371909871923351961676) (lf 1679493) (lf 1679493)) (node (lf 15906726093) (lf 140746615554056) (lf 15906726093) (lf 15906726093)) (lf 3228003))) (node (node (node (lf 9592469058911473827845) (lf 139649252352126) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 91277957943850287122169894) (lf 7896026213243641315372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 137998239137806) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323383) (lf 1107963581578215438) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13758472325) (lf 105558351282211) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 1116988373153202222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 1071946881670430756) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 8707610890496253411364) (lf 3260675) (lf 3260675))) (node (node (lf 1543675913) (lf 7895981168451274506268) (lf 1543675913) (lf 1543675913)) (node (lf 499757) (lf 8265105215404137693238) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 1107994370387132486) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 17180524592) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 810743601713020974) (lf 100616656707719) (lf 100616656707719)) (node (lf 126457260597382) (lf 698136016694919176) (lf 126457260597382) (lf 126457260597382)) (node (lf 17114718443) (lf 1153055654153191432) (lf 17114718443) (lf 17114718443)) (lf 3342703))) (node (node (node (lf 1543626759) (lf 810743593928343587) (lf 1543626759) (lf 1543626759)) (node (lf 167129056133164) (lf 918828887218683948) (lf 167129056133164) (lf 167129056133164)) (node (lf 65426781003799) (lf 140754333843470) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554745) (lf 1062930883168043028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 1008916274136809507) (lf 11745222791) (lf 11745222791)) (node (lf 9076626847213796245654) (lf 7379562419573154644020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1062950678135930916) (lf 3162383) (lf 3162383))) (node (node (lf 12684861589) (lf 7379508363183486566428) (lf 12684861589) (lf 12684861589)) (node (lf 8523341879) (lf 9371864829330008408128) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 1130534362850115672) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 134152767570000) (lf 3359055) (lf 3359055))) (node (node (lf 92919873962120) (lf 963870387090407478) (lf 92919873962120) (lf 92919873962120)) (node (lf 119310502125705) (lf 137997836746760) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986896979) (lf 9076536751577721241612) (lf 7986896979) (lf 7986896979)) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 819754099167117364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 7084360467899201519662) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 738675561106538518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 8781388851895389683734) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 117658683621454) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780456) (lf 9371864822732938641460) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332690018385) (lf 118757658394672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490079) (lf 8707836070477622345764) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 864776895597117468) (lf 352291) (lf 352291)) (node (lf 175926223011888) (lf 963880277192065096) (lf 175926223011888) (lf 175926223011888)) (node (lf 197920146882632) (lf 140754334629998) (lf 197920146882632) (lf 197920146882632)) (node (lf 3277145) (lf 1153056757825585222) (lf 3277145) (lf 3277145))) (node (node (lf 59926403964941) (lf 117659019165774) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 1130484879725854732) (lf 13758980237) (lf 13758980237)) (node (lf 16712114405) (lf 8707836057283482812428) (lf 16712114405) (lf 16712114405)) (lf 810737553593761820)))) (node (node (node (node (lf 1335431) (lf 95668787241006) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 6715425585324827770924) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 1130534357749841932) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775538391) (lf 1153012773601722382) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 42333143932939) (lf 963870381587324982) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499191) (lf 9371810776238875213870) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 90170355744804) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304358969569) (lf 972859988790345750) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 450583) (lf 810740302372831260) (lf 450583) (lf 450583)) (node (lf 2056363) (lf 8265042165009354391606) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 135252279517302) (lf 1876131) (lf 1876131)) (node (lf 3326259) (lf 12348686384) (lf 3326259) (lf 3326259))) (node (node (lf 8412490009117514285188) (lf 9150548916650155622428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 1008923970718318670) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 1062950676256882696) (lf 15906676909) (lf 15906676909)) (lf 3178857))) (node (node (node (lf 1122437) (lf 819749701120606252) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 7527136367765052981292) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007257) (lf 85221681266702) (lf 2007257) (lf 2007257)) (node (lf 9372063017957968363702) (lf 9076861011850404134926) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 95118293049477) (lf 963875884313002048) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505339063) (lf 9371909855430677545006) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 1107975678689460260) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 101166076002340) (lf 3449251) (lf 3449251))) (node (node (lf 153933104447496) (lf 6641611578635998052380) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559197) (lf 9371954895824997842998) (lf 12953559197) (lf 12953559197)) (node (lf 1941733) (lf 118757658394704) (lf 1941733) (lf 1941733)) (node (lf 3473729) (lf 1108015258624950320) (lf 3473729) (lf 3473729))) (node (node (lf 127005338427527) (lf 95668786544686) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 1130485978969063432) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718383) (lf 666609713886167052) (lf 17114718383) (lf 17114718383)) (lf 3211639))) (node (node (node (lf 4764917767) (lf 864786790463569966) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130494775867523092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 1062950677062189076) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1171593) (lf 1144024267454660680) (lf 1171593) (lf 1171593)) (node (lf 101717107974313) (lf 8265006135112823734324) (lf 101717107974313) (lf 101717107974313)) (node (lf 794719) (lf 1130534359494672422) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 7969885242734605287460) (lf 3408153) (lf 3408153))) (node (node (lf 157234323701774) (lf 9150395794262824747036) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953575607) (lf 1144019866924728384) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 140754334449752) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 1108015263054217324) (lf 3211601) (lf 3211601))) (node (node (lf 1400875) (lf 963875884648546368) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1130533257969762312) (lf 5302231115) (lf 5302231115)) (node (lf 16577880243) (lf 76971183046668) (lf 16577880243) (lf 16577880243)) (lf 3408255))) (node (node (node (lf 13490004103) (lf 918833290969448500) (lf 13490004103) (lf 13490004103)) (node (lf 11363716799950764670996) (lf 7896017207143898185774) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 85222217875478) (lf 1777753) (lf 1777753)) (node (lf 25502253116) (lf 9076545764274534137878) (lf 25502253116) (lf 25502253116))) (node (node (lf 3556941843) (lf 136347495546915) (lf 3556941843) (lf 3556941843)) (node (lf 516147) (lf 1144013269854961716) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 138004682096688) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 1153055656032239652) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 9371810766343270563868) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 8265105225299742343240) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 140754334679156) (lf 15906726091) (lf 15906726091)) (node (lf 3473755) (lf 1108004263508508752) (lf 3473755) (lf 3473755))) (node (node (lf 33538393350157) (lf 1008923975550238806) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 1130493675819008012) (lf 15906480269) (lf 15906480269)) (node (lf 1117027414004498612) (lf 6051207674188580175886) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 900809546141335580)))) (node (node (node (node (lf 729663413244969092) (lf 105564391104576) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941189316623) (lf 810742496161595436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791060552) (lf 1130538755796418572) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672183) (lf 891813890819145742) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9887797121270128132100) (lf 1144014369366392867) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65425170161703) (lf 9150485876150976970798) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885001) (lf 891802896575283236) (lf 16711885001) (lf 16711885001)) (node (lf 17249018081) (lf 9076861016248450646038) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782145171) (lf 1008898685977493532) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 7896125297933001785398) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 138001997496390) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 135252279214128) (lf 3424567) (lf 3424567))) (node (node (lf 10846928735012479320070) (lf 9372062967922403770396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1144037459110920270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 9076689871766028861448) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 9150449846254446313516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810581) (lf 1062934733740933134) (lf 1810581) (lf 1810581)) (node (lf 9372058511608756486326) (lf 6051207677487115059220) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154239499) (lf 1116998268757737507) (lf 3154239499) (lf 3154239499)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056395) (lf 91269867372582) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 1062939679261065252) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 7527055294175667142684) (lf 1286299) (lf 1286299)) (node (lf 864795044384964764) (lf 7896107289032050409536) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876133) (lf 130852286480464) (lf 1876133) (lf 1876133)) (node (lf 3162439) (lf 140753998102576) (lf 3162439) (lf 3162439))) (node (node (lf 8486322021408760414342) (lf 1144009974139043886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248936173) (lf 1153003977374351372) (lf 17248936173) (lf 17248936173)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 963865988708352046) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 1144008871808450604) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 138001058529300) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 1153040261795479572) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1543675923) (lf 963882476215304259) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297257) (lf 7896107282434980642868) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523604047) (lf 1130538757541249062) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 9076689887159191650340) (lf 3440925) (lf 3440925))) (node (node (lf 1288081174635397134) (lf 7527091322972686172188) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 17114325175) (lf 9150593972437638709312) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 1108015261108060268) (lf 16577781927) (lf 16577781927)) (node (lf 3277139) (lf 1098987168514834502) (lf 3277139) (lf 3277139))) (node (node (lf 11745468587) (lf 963880282695057480) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 1130537656016338952) (lf 15772246155) (lf 15772246155)) (node (lf 7852679221) (lf 1062950676525318156) (lf 7852679221) (lf 7852679221)) (lf 3539327))) (node (node (node (lf 900812293645844612) (lf 963869282075697204) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916265447573) (lf 7084369475098456277038) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 891797948437413910) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563509310) (lf 972859988790083606) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 29139004465157) (lf 1117010363385823267) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548467) (lf 9150593965840568942644) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 138005219033136) (lf 17248821469) (lf 17248821469)) (node (lf 3227943) (lf 140748628820006) (lf 3227943) (lf 3227943))) (node (node (lf 10773348923200854310916) (lf 9150485866255372320796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 9371954905720602493000) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1153002877594271752) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 1108016358136594512) (lf 3375457) (lf 3375457))) (node (node (lf 95119232770189) (lf 1144037461929738336) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 137998104920076) (lf 52232238784527) (lf 52232238784527)) (node (lf 69827109511271) (lf 6125057700878335901710) (lf 69827109511271) (lf 69827109511271)) (lf 89620667285532))))))
set_option maxRecDepth 524288 in
private def p34024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed41d7502589aa4092772cee51b9144ce01b807e8d9f1f0c36747a98f721ea282dd05b049d44c60b690eb03460a5c10c8123225f0064068512d825e39aa887c16d221d44ae019807ea2531c0c39787ae8e471f5439182faa24f0de477650e982da43a2892c5d10c69448e2a68407073d44860988e6aa23f05d47ed50fb8c2643ec381511d8c4a0b3a88dc3350419446631284709dcb07e4772511781961b4c3a15115897212cc2355113861e08fa888c0d71c0d443e0d1825120b7416c37d510d8a2a18d287fc03d21fd442e2309109857a049a883c2bd05dd16362b8858ca20b111431c51038a3a007a880c37d054242fc87590d9a1b21d1a87fc3f707210fd61fa83ef098543f630a8524858b013487142c185820b1418d50c180e604cc09a802121823b2c7358e4b029a0a1c84f50fb8e5e1ef287cc7c50f1a143a87bc175037d43d63a385ad0efa1eb2879c2bb037d43c62228297025143be36e86e8a1db079c18d50eb82da15540d2447388e63b9a874c21f0345439e06e8128a1cb04cc73550e386fa154422483a0a1c3140425150c3a1861c0a86fc64108c2435686a84a2a1bb04d472550db82360e8286cc77d0e01435e32e8eeca1ab140477650d38aae18fc868c51f0b79433e2b590cda0921e5a865c221034511ce3428eec88e311c425884729fdf01b47f750c9884a11ba863c5d10a761492862c2a1216d430e39787a10acd430601380231b9142fe2a88451074142f63be86c6a177017403f42d18aba01841d842cf859e0c1c16850b9809e020c00450b782da42b285ac5bd0d2a1a3a859c6ff0da71ee436950b1801e002c09150af80160492856c54900aa0692855c5d10c9e18ea14ac189021a0a4614a82ff052142a626a8355214f19fc852cf9502b53f6e0368fdaa1470c941978a18825712b4253835f0d1d049e0958015024d428630f843ca06b0d1c26b9034a13f03a408747078f621c1a84ec5470ad5426e29f819a886b10d426150998ba2425e29d85f6856f16f42e142b3856e0acc18d509586ba0b22849c0e90249424639787a0a11f151c2a48f0282ff05ac01581fb02fd3d3e7a586491e9d42362e8907ea117042c14750898aea167231ec66b0d4918e631c851b0c7907062af81c0a10f0d647f050858fbe1cb617d873d0e59420e15390818fb21c7e3e0871ea0ff155c3428636a0fb18dc31a82c708d941ee21385d8a0f31e643e287b2a0ef05dc0f0801ea0bf013482f5075802e1492839c555073f0df41cf507186fa01641d047b58f561ed2837c25d063541b60ba855b0a4941ae39d86c0a0a70eec8295069838e156c02f81bc8deb01cc37a87c50d85419e3cd87118f721c42832c5690346418e39d8796a0b71f0c3875053a0a6416c0395061a0921d5282fc37d073e4176039873f20b71f0c3605059878e0ee45e5505783be08fa82ac5250cda1754261505386fa05b437d873f034a18141d0505185f61cc43ea87228f930d141b346b58f921ad43c084f48f7f0c8c1b446b78d6e1efa827c3250ce541361be839aa0971bcc824c7c30e7d411e0b5817ea08b0cac33950438d9a1bda820c3d707d540d681a84f4a07f19ac27486310d1d40f634682bb048d40ee1a6811702b540e61a880c902b9403e1a2900ea06f0cbc2c58676a06b0dac819c7850f0e1ce2818c35b0d2140be7ea86eaa05b05cc01a853d050a07240cc502b80121aae35586a8a05315ec1f050278cd6185434784b10bb1409627b90238d0240863e9877e8db31f0436c501f86c21a4a80ec5430ad9406e296817e887b0d7c3464433886610f426150198c2614242b5501784ca0c6a80ac4c907f1404e2f98664a0230974165500f864a0daa7a8cf4b0c8e3d42806c45f0765402e00c8124a0131f0c3cb4fd7827e3f5a803c0e902511a4e3358692a00b05cc021801ea0071094261500183be08323d2c7c30f49310e6228c4309853ffe7fd87989ffb14fc02183909ff71f1437a4ff984d60baa048c14301211dbe3d5876e9faf130c18281548dcf3f5c3734ff789ae138452d4fe59fca1b9a7fac59f0489102e2058ff38d761bb27f8c66b0382156c2af86929fdf15841d74fed8abe06fa7f5c17503813fa607681229fcf03a40914fe58faa1dfa7f1c1090206007a7f0c1df04893f7e2b083b29fbb05d42b081c08d9b1ee4366474f8faa1d3a3d1c7b90f453f6e2b081be8ecb1f543b247538dba1e0235dc6bb0ea53f667cd87809faf1f543e3476b8f0e1daa7eac6b70ed13f4e3b587870e413f4619a8fba9f9f1c643e086de8d1b19ac3464fcd8bc60cac33a4fcb8e321f043e64fc983be09027e3c36f0f9d3f1604985811f753f0e2ab86369f831f4c3e34fb586523ed27dfc2d3061e09227dec17702f20c6a7ddc1df04253ee61ee84c29f6f0c041204fb58bc619d27d9c3430f153ec67d083689f5f1ccc36ec7cb0db93eb67d083669f57060c19c820c9f5303cc2ed84429f4f156403583ae9f4b09747d1c1df06720c6a7d0cf9b0e651e2e12b82a68e771f0c37d46bf8d7e1cea353c6a70f16143a385c7b10e151c263ea87089f3f03a400f4f9d884a110a7cdc7cb0f913e663988f978faa1b9a7cac7dd0ddf1e1c37747d38faa1f4a7c9c09304253e4617f82ca9f1f0ce410746bd8fa61f54398436f8d7a1b8a1b6c36f05e60db27c6c32302913e2e26b834702b5) (ReplayFast.packedGroup 6 0x109423546c793f2199c35089d6842f1b1c10b86fb0a1a3b2a381c5610e051bee36383cd1d561b1c10b805d075a0ebc23184670a22156477386fb0e1f458c703470380ba0eba37dc6c70a9205b46518ca500a208b40d186fb0f861c3c01b83910992130c75d83ef07da3b94127450d838e3f6a0d2c54902da43cc0d242178a1a3b2a108c2110602085a286c6c70a1a017c3818ee30f7a1e8423947bd8d8e1c0c771850d00be39ac02b8ed50f4315841e783ae8e071b1c7358703009e4442381c6c70a1a071c02f8e6b08e604c472583cd22551aa61e683ae8a1b39ac3638eab02da152402a847300c214347718ee9215a1c0c39787a10f7a372485c86a89b9337242394ee98d8e0154239806105423bac2ae83af1b930f3436346a9875e157477586470c2614242b3450d8d8e4444363805508e616ac7758549054242dc381872f0f421ef486f90db0c863ba428686fd0f8a1aa46e4843b1c95436e8b685669b931b1c0b680df01b2436c6e4450d8a1a43fc30950df8d8e0f3c0308445075942e63638445089a0b44775507f80c20eba776c0610d5715641d745ab879e117416844739daa1aac83f8473076a0ef477184371dd2190c86f4473a0fe1aac3208ed50d8e3b2c2398ee30c8e19247758ee91dda45ac15e85d10b563aaa239cebb08e63bac87f86aa88e745b4765907f0d56190476a85470d8e45ac23082bd1d5618e48328472a0ff1aac3208ed50a8e0df43638e6b20fe392c06f81311d963b8c21b8ee90c863bac776916b1d5605b406b80d91c0e372401490b90d623aec3be870122c943fe3219152a0ff3b5483f83bd227541fe735907f1d56449c76a854706fa4584397870321d6046c1d087470efa1e7c8b4507f8d563b2c32086c7038e45ac8a38eeaa013151c83f900921391aae76a86ab1dc60ef42a390ff0f861e5c2b650ff8d563b8c89090ff1cd63b541de816d0a8e0df48ad50ff9daa1aac77183bd224204c439f91271c951aae75d84390d56392a3d9c53721fd1aae3638ed50d56448421b8ee91d9645b40b6854706fa036406b8dc91c0e00a4041821f03461bf488587c51dd61aa42e5800901ee1eca355d12102da3b542a3837d0d8e39ac06f80d701b2381c6e4821f0052068c85c86ab0df9436e01490b88e7f05b42a3837d213a1e5c3e186fb0e7e436c0d24fa586ba3e92890c6c71d56017c89083b5006e01fc0e38eca8f671ecc2f346e38dc60bec3c3872aa2433aac8908e4b1d9645343a3877d0f3e3b542a3913c837f071c02f817520d2156c11b823b037d44863638eab1daa151c76581c7229a1d1c3be879f22de3b8c8908eed06f20bbc32c8ee90a5615928b7d16d0ac94536363916b1dd63b542a3837d074242fc222914ca2db14ac8a95165a16e0a5c8b2516b80be071c86b51698a8e15a28b3c72f0e0543c63428638a0ff05b41be86fb0e7e069487883a08f5f14042e4477587ba0fe20dfc1bf055e0c6a2d5d07f1dce3aec0b6854706fa088483281a30a0e1c0c39787490f5e0e842d584450ee945960b681a30432088477385570d0a434483f516381ae1b1a6c4c5571b1145862a387a10ad141960b6822120c9457e8318568a2bb00dc1e890baa2b71bec39f81a507420a5c8acc445024d448615c9120a2af0de4177514f89d2407a879d0630ad53fb60ba82c71fd943968668568a1c305d415d855f0375435e0ba90f2a1ab1974870443f86fa435a21ac43f08691b1e3638ebaa18305b40d24d898d0a18d23bac67b0c7107060348175058e0702363cd890d8e0f2486a844521823b54765914f0eea439475581331cd601ac2348eeb0c8e04d4725915122ab0a5c7f351518a9205b40d287030e5e1e843de9018a1cb3f6c872514f9d96362436390d5088a430476a81cf00da04cc73582b9026a3f9c72550c187920df42a3804d07421d1c39f877d0f861e7c36090dd21823ba2884c14d021d43762958649213943566c486c70792437476591090eea04cc735806b1fb63aac2a490d50e061cbc3d081351c96401c15e8eeb0c8e44f62b591278a5611047744fdb82ea3f6a86ac54921aa449c1d95109a1ba44f40e750dd9b121b1c23b8ed507a63b2c86e81cf0792277c2248eeb08964424735512d898a140a86ed0dd026639ac03482b9200d435e22583a08d8f3b8c36390d71d95449e2b085591d563b9c865c16d2195435603680671d56424470346c78d8e3b8c6c4913b1c96435422f912ca1ab3b8c36383cb21a91dd6025912702ea3aaa3b4c4a50ed21f043ba51478c863ba4776828706f20bc289dc4391dc5449e02580491d5639ac7edc2b91fb542462a490e88d8f3b8c6c48ed50782449c76586550cb63bac77491510f3e1df43639090a24f3b2c76a8d890782451c89d8e6b0872392c01291271dd6453c8a89153886e3ba28a8c52b0c8642728a7c04d07824502893d127220d43ce2af90f2a29b45247355147839e44ec7358069228e452e2b0900ca28f075489d8e6b039e36248a38ed4a2930ae40935147809a0f042a3837d0572049c22283a10e7e1f0c3609091a12201341e09145804a01ca86fd0df1dd5450e1e583aea2831e7c89fc77d0d8e01ca89ec06d1fbd44ee6c4812f212310e472546c98d9242442b45139a1221b22389c6c7049e1df438947a780d611a41d8478d8b5a143c3d387c50f1944de2648442a26b)) (q (ReplayFast.packedGroup 6 0x43c2820c0511dbe1f2c7624ee7a0e61cec2b74db38ba219346c442d19c1e4354709419f9dce017c0cf9133038e380a0cfcee700be44cc10b819f05a23b9c820804f00be1e4c0e38ec907fa01e406c90650a8e36cc1cf8641218541967668547073e36cc3a1848920c9439e08280f0a1ab17446c4504180be44cc0e38e66a0371d5420d4ee785a2067c7738df70f763b9c6ff81cd033e37dc16890b91c0a152402a901b089604c41d08df5209211043cb877d1c1d406e70490d51c253ba608d83a09dcf0b440cf821721723b9c3dd903e9dcf42e4168819f042e3ba41fe8ea920363ae46e3854920e61bfc39d87590f2e15a42b6852b006e3b747738437083e122476b4ee9a07e013c0e6807901b24104774839d0e8641243ac87970a8e426e20d856907c643ca774c04f08a2112c774909b1d66151c32a839f2187128c3a184ed20c9426e08e8ff0a0833aa475c8dc70a921f0604187c0a07f39a41fe90e69fbb3af40988e468f7704644ef42d1842e3f741688dff00be1e4c81f42d1833e3f746fb87bb042e40fc1688549086e384470782a10c8614ac86190b69fbb3f7402f8793006e01fc0e39041042d40e617e82d28d5b1ab40654fdda172085c8888549042e1eec21b9101033e426c02780d921fe40e4041821f0f82068c1fe873b0f2e14ac2b386411fba128a888c3b91d5144061dc8edca1ff0ee46e347c1843e1f023ddc21721721eea879c527072143ae8668504a1cf398c0288e691c163992356c6d30d59437e1fe844b16dd4376225844d1dbd436e1c8853b088515be3cb85058ade14142b64db99b72112c6e550d981be00a4041902aa19f1e5c2b250bf88020ff476d50b980c20eb2859c3dd012142b664f8ca10985426e1dc8e689f7f0d747df5091861e0b4a3ead0c107ff1ac4380419f833e003c0fbc05d0249067e02e807f00ba0eb410b87d501b2067c0e38e031d92014c2a383fd1b660e7c5b786410e86120c3ac8ecd083a13b4251419f822207340cf81f707fa0ffc70490910a02384a848c4a305be049a1ffcdff0e1e07340938297057a3844323844922a107de7028ea91d72371c2a483ff00a2087c839910f0dfe0d1c388815b049e3e5c0fb907b8e620da21f7c08b07de40a280dce051d523ae42a490730e761e5c2b485290f663b623eac05d075a085c3dd903f208240e40e380d920f60ff475490730a921cec21b87971dba442c295903d1dbd067e0cf87d5203636cc84d84ed0c82128c77447d59d4a42447f887d5052e401a84dd01b091236ca848c70f06fa38047528dc302da381c7f8808300521d2414b90e70d6541f61f1841aa0f70ee40cf501ba0f638146ff901b1c0d41ee20e87550e7641248398ea90e1e41e62a3839ea0e7014484850698a92068a832c7590839414e2ac83b0a0830ee4764503f8772381281ec6430acd40e61dc8eb8a063151c1cf901ba0c210727f8ce071fdb436475d4f919f220dea7eec5011dc11b461fe821f010615543e0419f9c0a371c0418ea91d72087c02886d1019603a436981290dfe0a5c0cf4eeb8cd217443334ee98e1e382475e8ead1c17155410f87b18f62381a6d9c5470ada1e5c3cd90490eb20e7c20d805307c636cc1f38ee51c153b9e1f183e71db23b9629b83909c8b00a481546d19d7238147548e491b8e05b410f80510052020c06586d10da61bfc0cf81a3052e142c09480dd2055383683c85e68f731ee475e40a38146007a3eac70f1c8e37d472287cb9dc6155410f87b08f8b0ff41fd8e0c8f83032c85981a28f770f0c1dc8ed68f73112476247b18e92459c0d147ab8ab606f23cac297024d1e4e2b083b08aa7154c82947918abe41f23c7c35f20791e1e2a490648f0b05d47f8477d877a43723bdc04721211de602c91008eef0df485f477382d6406a39ec413208106060b58180834f05b40d3419f82da067a1d0c37d0741068e0b681a2834305b40d0439d86fa0e72378c73d0de11b9639e86e48e971e1c3a5472f8f0e1e1212dc72f04b51ace39786b28e4b1df439243d98efa0f62358c77d0d611d1e3be8746805f1ec4017474d8f621d3238cc7c10e311cae3e5872a8d731f2c35c475b8faa1d6a38dc7d50e351c5e3d587168d5f1eac35747718f561eea0eec7b903b91d663dc87588e4f1f1439346cb8f8a1b2a287c7950a1d1d8e3c9850e8ec31e44287475f8f1e143a252c77b09491d763bb84a48eb71dc4252474b8ef21292395c7730949108e3b184228e531d7421147278eb6108a392c76108451c5e3af842287b31d2c1ec42fb8e560bea38ac72705f51c1639482fa8d731c9417d425b8e2e096a357c71504b5077638281dc805f1ae401740098d5e0022356c6ad00111ac635880088d671acc0044ee38aaa01641fe839e9dab15641d54ecb80a6448a75dc05921d50b161df82c49d5705cc84d4e6b82ea41a2725c66d20f505fe298817e9c0f01648394dc989c240e2652c66b206103c60a080f08bb319b42ec41e982ee07a2345c66b0d151a3e335868e8d2319ac34841bd82ea06f20ddc1750375055609f8154833705cc0cd419982e606620cbc173032d06e60ba81b884d305e4134419582e60652651c3310ce91f0e0348fec8f4f15743d347bd86be40fa3d0c06d1fb91c3e02980591bfd11ce18783090595085e10b8ed508e6014c387439b8a8e0df4867839a8df7) (q (ReplayFast.packedGroup 6 0x812284c0d90a1201f42848f57038e3c3c79b8e131d3e01542a481c91de637cc01581f30ee61bcc39d90e91c6e016c0d182211f063fec3cc8e050d563dac7bd86d1877215a2284cf7b1be61424368803707a201fa368cf37008a018402f805b1ed63c3c3688e369c2737cc284915d1eae142479b81c9038e3bcc787852d03e6152470786f71ff61c443cc8f7b0ad2093c1da83b904423dac7c1845f1da93846872839e8f8301443e04e0f805607cc8234e0988be42e2702c5091c0714ac21b8f849bef14f40cc4df584ba0d741664703849e419c28245098e060f342844755894e11ba284c70300c21d542848ef31b9f00d403f4dc386723eea3aac5091de607247ab474380be01fa381c7031ed614247798f8101ae38dc7bd8053076e0ff42a3839f0e861d6483e8ffc837f09f40df47039ed60ed47bd854701ae38dc02983fd073e1d1c3cf85091de63e043be8f85205a3d5a369cffb0f3215a2284c0d71ef61b4c74f8e371f0214243818f6b076e0ff423e84890a5a0e6a381cf811e6e121c24487031dce3c3a381c3cd0e05142602e850900a2014c7878f6b0ac21aa2284c05d1b861d541fe84010a123daa3aacf811e6e0f0c818841d1ed61d5439d90731e1e14347ab46d381b21b4a6e1c3b5079a3dac6e0c3fd20611b4e71b817b1f023cdc6f9821103e637043698f7b1b86018401b8f811e6e3d5c2208f8500fe071c78783c30c923b9a6e1c1111f023dac238844b076e291a6e0cf371be607cc0bd821102223e041e6807d1ed611c422589aa9b7301642aa90ca840b08140ca47c588960edc1d047b9806a08423d8d0f7037a06647d281968f5314fc0cc46d382623982367c3090425159629f81968a131aac7c1443f8aaa016411083fb0f610b462cc85c284ff151c1dc839f0e8641243ac87972135080e11e855b1fd5069e11e87aa833f015c21f40cb8196069c0cf83b5042e370470282031bee015c03e85091c12112c2b2916b1c2215443bb87430e8a41243ac876f0f2e09fc3e2841d0912384c1688b9884ff309c61281bf026237d413f8375029e0bc4320913b091915960658e028a130f440cf42038196069c86187c31c2237047028217033e0f4470484490aa2017c1da864704061f148268b992092171c3cb8e0305a3159432c852b1c1d080e2ad90f70572380a065c6cf033e39240d3914907a2085c1fe8053076a151c1cf87430da6071c06c916b04060b443d480831cc6032c28482191cd51ea66e586471b9d142677a86471de10b460298547073e41243cb87450ee21d0c3d486d322d6071c02f85650a0e14246ff82d10ab639ac87b8219052e032c0418dcf1b72184a168c053073e1d143b88ef51de239bc22481170c25080e0298547073e41243cb87450ee21d0c369805f1d7a0b443dc8ec51b86159404185090196184c10c8297037102261018579011139260cf83d11c913abe1ab837a9d5313d4734c72b0f01398e0298ecb0446445a724c6cf033e014c10b83fd034e017c1da8547073e1d0c3698ecd1c92156c03e80d9037a086406580831b89392610b83fd00a6067c1da8547073e1d0c3ac841d0912014c2a3839f20921e5c3a187a90aca141c75b8dff1da11c3e12e828a8dab157c0de46cf833e1b3c23b91208d9f069c02f819f076a085c75481c722d6370476b8edf0a8a191c3678e630ab643dc14b82b91cd243740988e4908823b7429585cb0aca184c3b8879c8d9f069c0e380d91b8e020c8b58edf0c8e151475c8217033e0ed43678edb04461c3c20d841d07c60f9c76c8ee10a6e0de436a8eaf05d20bbc13585f31dba14ac2e58e0d0ac93abe15a824503ce077c2ce46d588fa2aaa367d16b1dbe191c2a281c700be156c73590f704320a5c15c8e69009e437406586d50d9e1dc43cb90189d5b09947254ea99b823b22753c1e70a49398e7ef90be9c8b11343094dff844616b26e0c1a700be3f7a387c5430eaa1d643d2879b0b5a141c2b2456d8afa022604481e885a3191c75b916b1d89069e0d3819f05a20f4470442d1834e37fc10b819f21860f34702870f076a37043e282d10aaa15b43cb8e130aaa1cec82490c10346438c14b82191c221a148694dc19c0e3fc482482970f2e384c2828e030c82455a168c6410c8e19241688e10834f067c0d38dc107a23ab26e0c19f076a3aa410b83fd00a6069c8618ea51d4e398c225839d0e861d6420e84891d4a391404180d91b813a9e1da80d91b82020c72286411d4e191c7598eb506f2441a722c05307fa151c1cf874320921b4c3cb80cb21fe088c7578eb10b7e3ad20d3c19f076a3aa410b8ee30e92459c2aa80530726391410f81a7224e045c81f4e45833e39141e88ebc9c8b067c1da8ea9042e0e4c722903f08ee3afc3248ec308823f7275fc3b51dc6014c2aa83fd1d8e0ed4824879721fe3afc3a186d301b2370c04180cb045a16fc7604e459dc61d040b6805306fa017406c8dc30106424c0928e4701ba3912754c19f20820f347545041842e067c86183cd1d72087c02883b50a92448c839910f0c821cec1b187970ad214ac8908edd1d92191c17882ef20820a1c15e8e49026240fa89dc4ed02cd449e3ca81a6a2473b9c75c512187a20f3476b511186be0c6a880c117164d43fe2948564a1e7017484950f18ab20eca86ac75b0db5430e03e819e8f9701443e550658ca6) (ReplayFast.packedGroup 6 0x19fa787c34f1de7180c33f4edb84ae1c8a730ce61026d1dae3b587dc9d9b157483f4e9f87c2130a730c6dd0dad38de01f81949c0b04442fc82cc9be706a411f4dad80d60eb23d2c0631f3d1426074900483d315540d140e3888a3bc2061c5091b5a381477980c30092012c0268e9f1e1e3dac8208f5681873b6c7b581e91cc21e942ac80c300ce14246d683b31c6e07a40718e6083d314246d68edb1ed607a47668df300461e942ac80c300ce44d40398edfa17a1e7c2824ecd9c0a3bcc01f87a50186019c70181730a1236b4043801f01d23a7c1e58ecc83d319047ab8e051de600fc0f481c305063c3c79b85491f021e5c3cd873b0e22430414b82eb06c63b7a7c0c1e91c0a3bcc0e18f0f0a923b6c7b587a50ab2030c03391350ad214ac2208f849dbf3aac0f582529dbb03ac1344edb8a1236b476d80251cc23b7c2a385091b5a0f0476d80251cc23e041d087970e763b727c0c7470f3e3b7e21c8ede9db714246d683c10a8e3b6c360873b20923b741d04f7b8c82141277ac06504053bc6031912f02593b762228e051de607a476e8e9f1fe23c3c3ca8eba9dbb07a408d8f571d76070c7874ed78a5a009c36186c11ff61cec3b9818120d23b4619381d90e091bd601386f5056938162848dad1c0a3dac758c04d1f0538160618e0501aa37ca702c7a50ab2030c03391350a1236b4013817b03d23cdc15a81d5039e1be410190bd057201cc0248e9e8e0b152402590690e0a43020f4c1e91e6d1c1612b834b04621c2c38241e9a03214246d687a50186069c787804b03d23bcc01380730d863fec70282b51be539be2a48e498a5a15a2702c0d50185380e03386aa83d31e942848dad03d2380c1da86ab1c0a3daa701ce031cc200fc29f819905063d5a701c1e91c063dac3d28559076614246d681351f0238de22f8e6e9c073d5c3d280c3034e3c3c2aa81e90a1236b402584051c920a0c74f8e61226214246d680250f4a030c0d38f0f0096115e89f8700880b14fc021819883d314246d687a50186069c787804b0016019c0318f6b1d3e0f047ab8e490332149c39f864105e20de47c341a780ca069a061c0c31da2030c7bd8ed703d210146f980c3008214246d68e37008e01cc09980271d3e3d5c7788ef283d307a478785091b5a38dc360873b0ef63cda202c0c303d23c3c71b85091b5a15242208f850a5610147c083c90c92419c89c856a880b10e4061422b8076065a061c0c31cc1038e7c08509026a36b2061c5091b5a030c75840e19ff20602061c5091b5a04bc71b85091b5a009402381e91e1e406403986c10e7641a40b6854908ee430411580c31ed61e942ac8e9f00d64032061c025008e01cc36090490d860df482f83a1080a030c81580df01c603841538fd308ad35861b182ea8e2714fc02187b08d8b01a415c90f684a31d9c22941e98a1236b471b804703d21b147b58f8304a11b163d2855b00da3bd43d2855b00da44d42848dad0d8a42f43cf85050c923e142208edc8d8b14246d68073004e094215ac52d1c1d09467f88ef2840b022c81441e99c6e3cdc2848dad0f4a156c0238d611abe3d5c0f481bb223e43dc11d82371ed600540058f831de6380c18d827904d214540cc41e99eae14246d687a50ab6011c6b08d5f056a0abc0f48219046e06cc18d820504a2010c7794251804214246d6852d1f063dac1d783b504a108167ab85091b5a011c7018f6b075e0ed41028ef3004e14b4128c0730d861b1485e8ffb0e221e7c0c082510a0a09ac1b1864105e108162848dad040a09f46f9819520ce07ac3894fdd8e22093a701c5091b5a011c7c18ef3040a380c6f94f838a8e0f047c141e9855e0ad43d2855b0a1236b402381bd0026002c0368f6b0782151c0f48ef31f07009c29686c883d335846af81e91c0637cc1028fdc9c07151c2848dad0782008c82f83fd1ef507a60ca819704fa144c0f4831a8f4b3e0c3d28df32032380c7798f370da714b42a186d31c1d419e011804700e5380e70186c10e763e0c2848dad20ce3c3c025854f1e6d419e70190bd0f3e40647c185430ad2149c29580431f0a3d5c14281c3033141060e18fda9c07380c74f85091b5a4104022804b009a3c3c7b5914b1f0214246d681351cc23d5c15c8fe6a08340642848dad0f4a37cc81fc02300e5380e80c85091b5a1e946f98023009201cc2848dad1d9a42f43cf90191f06150c7018568a063008c2a186c98d9201ca80cc509203236b23d2c5091b5a1e9480cc3c71ef53b6e28480731b593b360998f808f4b3b6c2848dad01aa38dc023807301aa38dc7c185430d8242f43d2879f1e6e15a42838ecd1bfd3fc60e18f569fbf08b48344fdd83fe0c6a77ad1431f013b6e7c18f7b1db6100406a8e369db700842848dad004e3bcc0128e6108823e142958edb1ed63e0c2a185690f361d6420d83e31ffa0f2c7c081331d3e3d5c778c14d01d23b8e141810e9db73e0c2a185091b5a0e4c0268edb20be00840128e611ef6384413f852b07a610ec7c24edf88823e043be8f849dbb04d47304e118a860fec7084edb87f63dea76bc5091b5a0f14768c4391f01153e2a790ca9d9b10047bd4ec985060662759c54d00463aca75fc25d05993ad6039906b03453ace1fd905e9d6304d47c04e6f825e3a7a724c5091b5a04bc7ab82831cc1384e2b081bc9c0b0eec7bd420584fa)))) (q (q (ReplayFast.packedGroup 6 0x9ac099813517e22fb4628c041213d1f563ea81430282401476f8023028201cc099804b193631bc8e78c928fab0ad47fd87d4988f01540c68141028619043248647200a31246288c191a2632cc37a86d30096011c6b38cd9188e0aec1014c49983a32dc37a86d30096011c6b58cdd23ae3122628c4410ba2050c0a090050a6e0c0c18885f705160504099813518a20af409147e1809a0e823eac7990a091cfe2ba906c80ab338c881814100aa048c14b82b9057a32fc67e873f23ca477c32381a50096478a39fccfd0c8e05040a191e7003e05cc64b852d034a012c0288bc101ae30b202ac141028646d402a801f02ea32fa02acc7700aa152488191b523ce2ff418a81410606050c802801f041a325c015852d0faa04cc0988bc118b20f342208ce719f2192439f47d580aa05b409f87e10fee20f404a8113022e1f528f3c3c319d546d68da9102a3cb0f248f1c037178146d663b91b5006604c462c51b5a36a31da8f0c5450c8e15aa8dac1331781440e88191b5006e2f041e38ceaa3a3050422f8124a36b440c01b910323be00846778bc123a246d403951df8a5a010c64b51b58d863fec0108043236a325a8ecc18f041947460a0804d009601246738cbf18ee117c09682b919c5440e6778bfd0282050c675801f02e605d464b8cbf005614b42a491030ad21e647fd91b5830210e421b8c5904e233e2881c173192e35241818311076a0f1c1dc8bc119ce10e421b85ab076231641498cf919fa124c138864311093e0e280837902cd35260a08143220514c628c859c831b06342988d49008601045fe8cf3192e07ec62c8303062a084c26084af06220fe467583e7086e33e414982711439352601b8bc10082316409a8cee8a6314c40c68021008600dc02091b519562f5463281351a9204bc64387730de61cec0a090b1024a342c14b845f0572349475d8cd08a63063401b8531031a170c7c191d123b14776041809ea3a32f440fc8303062a084c26084af07f22f341f380db0716290c70183b7179114c61818315042606342e18f8323b207e426084af006e0fe45e683e701b647442988a431c060ee45e445318a620f2c5e485470da23ffc0bf51d9806e2eaa7c1c141028640147c18071031a00848da8bf50a6247648da904717e9476e02685290782151c3644f8383f201c40c68f8307ce010c10b82b523b31bdc388824f043220fc06d4f839f06130425783f900e2170c0c6802106060c54109814301b6476468e8e03076a034411e8cc9009615248e351d983f20f1c8ed4f83898212bc1fc81f9031a0c0c18a821323b23e0c1dd91db8716290a7c1c04d0282050c7c19005042d476602683e700863e0c10b4c5d81fa31728ebc143047a03428eac07101b5474e06b8244a3a3010c01b8bb89fbb3f7437b51cf8572048a8e6c4d72329472e111824ea36b472c8da8c10a39707cc0fc8caaa3930884621483f828603420c6c303062a084c26084af031a33cc5fe91c507f2325c0fd883f07ce33aa8e2c141028640128e1c141028647120c6d1c30282050c0c681f503f240145fa51c78286034410c8eb4a38b05cc00f51bb868e0da241fc141028620fc00f418d86060c5410991bb0282050c00f91c5102a01f440a85210a3a148c0a08143031947160a18141003e145c26084af2389470e1818315042646ec2608141095e050c608801f02e6145c65581f3102a470c8e2c3f90721470e290851d0a4605040a1807d031947061d791bf879a073a8dec07d039d46ee0a0814302ea007a8dcc1c31a1546de0a081431062007a8dac1f517e946ce08c8158a363026c0a5418d839e05cc00f818d0a4946be2c785950a4946b67d88676a35706b42b151a98e3e1cd28d3c66f0af6130a8d2c17702ea08fa8d1c4d50e5546860f28244a33f1354779902109e9467626884d516b93bce1a78ef2a3371d4c27a51998ea613da8cbc4b9096611ba8cac15d23273f9427a51918352090a8c7c5110a3216742e1518d8c3a091e274868e8487091c1848242a0cf419c81b518b83520b3a8c4c69b230f16dc8bf51858352460e2398240a3031afc252517f86c21a420ddc55f037545f621680f0a2f712a4237517980ca06e28bbc35509c61a028bac4e9194941f6079907ca10b180c12b90850cfd3fd63418f9502bd1c3605e8ff484631c34118517380d206e28b8c61f0d1d45be35c871d05451c36377870ca2db06a41204ef389aa3bca8b4c58b0cf1459634a91638b6e42828b0c1b32129456e2cb85910a49439626d90e4a2af0d2433f51278bc6449a8a8c0ad22a1454e0ef836104894546052801ea29b060c0e5514784ba0a3a8a1c4b307f13eb67d68674a27f17e489ec111059d44d62718f0ea2630d9c7d08676a25f12e41fc5081a10219fa893c2571f3d0a960ce82a49f3f0cac7cf8674a2471c7c37551218ab606ea88bc5b706c209040328244a21f10a407850ff8366033c11f50e58c0219fa86ec4e10192057a865c20d218714e40cc50ab8aae42aa85fc3310b0219da84dc42508d941f62ed828e881b0f5c206506b80ca007a833c7cf0e5e13c26e7c1c91b9d41062cc80b504253fce7f9840ca0330d5433f900d9f2a05727fcc55d07553fc62c082129fa716a43404fcb81fa05227cfcfcb04e93e1e7cd8fcc9f0b0a4c7c0c30f041d3dae26f8f0e9eaf0e5422c4f378c22) (ReplayFast.packedGroup 6 0x15a4295877718e6320c2a98c8c8eef15043bb819f1aa610dc6b84bf197e22fe460e83c10ef11f56024800b1a16008c3ea8c009a17334403785bf1a1634ca689c73b20923ba475d4d0b8a3601bc2df85750092011425b830b0782151c03990bd0f3e16f42b4868f0a5617446ba4c4d8b7e3132679c3c1078e3472668c04900e2019c06d4cab9992087c61b4c3f807630fa637c3f7017530fe29c8209032d304603b818c97ab034c02446f5801600c402440558282050c02a418d81b20122037cd3b00de063406c8c1080df2f541e38d0b031a304401e806f195633cc37a8c3f008e009c03986c10e7631bc6928c8720e63342643c141028605d4036801e98df01bc655802719e61bd461f804700e61b0482483fd1c16417c765839d19a215446ac84451abe358c15d906498cb04fc7c1406f8282050c802806f190e34fc679406f98ca34946898c6f19a2044437a8c3f00de33ca69fcc651a4a344c6378cd100c61f2c61f406f862a0c2c05e83fd043e01bc11f807715313196033806117aa011461f8d1318de33440c68c110076342c679821f0ef61bfc3808711217a093c03981eb004a3aac1418c649a2734fc8e2806107723492637cd1317aa017c6374d139a2605040a183bb1a4a01b48024d139a26019402f806d187e46e4692854717aa0ff44ee905f07a6009421c8c649a2706346088cf98076470a37ac18d01aa30420c6c0931a2630fc6a48d4d19f22f54011804b00e61b04824873b031a344c61f814102861524860900500ce018c6928ee9190d063667c8bd50046344c65583c70a5a0634668804b206201cc37a8ed6831b344c61f809300ca06326a6ccd100ca01226a4ccf91a7f0f1c5ea4cf99a2630fc0498cf898df05040a18c6e9a27024c6898bd51a7e0ff46928061031934fe69f8cd1017a1304257809307f20c54181813f0616084c679823f043e2504551809b141934fe6898bd50126017c0c64d13817a024c8ea4cfd89c6057267cc05b031920fe033883e99c700fc8e14cdd8a5215a266ccc890266353265fc49b0a0532de1988676995f33ac1fd8ce6993f0c8c64dcdc918933e641b44c4793ba03244da4be580da384a39bc73306c91c1e383873697c30ff44db4bdd877237025ecc7bd0b792f1627191351f2a40ea5dac21f13412eae1dd8eb2934f088482d854e919301244648baf00ce2f240328bbd0aaa018c5da8bab1782011400b8c4704422f645e683b90ef22f842ab89a70aea431c5ee852b0da21e5c39d90491d760e845e28297088a41945f249a7809223245d7806717922f341dc8bc100ca2eac2608315060604fc257821317aa0fe40fc83e7134e290c0e983d31f061722623cbaf00ca2ef45e08067179215540318045002e068c37f873b0e221e5c5f48bd5019e311c6248bcd0aaa1b4421f852b17b22f742ba8557218d31265e483b91799311e5da8bbd179212dc1858311097a2f84169847508a20a845414be983f2093a464c0bd01b51f560a0813f004a1f547718bec90b711bc85c40558a2e007a024c04900aa05d446448319fba0ad202acc9b00a9209e26084b7095e12f460281f3215901564138303062a4714106804900aa063442d883117d200ac0f982b50dee1b3429b8037188e01f41c883e323ba30cc01b8d490d512fa6649821f184920c602a885b06160c5411f882706064714106804917d2147441881f30d52327a5f4c049119305040a18037003d216e1858315047e209c0248055180a2fe45f4821f0282050c01b8d49003e0ebc03e8816904f31240248055062a05041858143193608fc4138bf917d20ff410f89b710b601e400f4827862a326c18191c5041a31240248055077205040a18037003e209c03e883d195e2322413c815104e32be0f983fd1849326e06b8048989301240a08143189231be0b98035003d31266648c090092015418a83030616083410b81f301ae08fc61b821f134201e48db4c478282050c40a801e813f410c04f4bf585b20a3a3eac02700462fd2101c04d20ba0b12024c7d500920ed46238bcd0772080c5e44c4780921f541da83c70782080c68e47d58282050c802804900aa04fc3ea8bab17722f340f982b507861bdc5e8871104a60d8c0b3850117c91f560a0814307920f1c1e08d37181234fc10b8d1d03e60ad437b8711049e088466481752296007c6418041025e318a101ce0301b5012602a8c470faa050c624802318de47140248547009a3ac482f821707f60ff46578c25238e034411e8c928093130425b84af097a42b437a86d30096011c0248d29198a30cc63f81a704060ae40ea4c6f988e01543ea8c490282050c6378c9b200a329a64dc6f50da6012c0238d4d199a475c61d4c6f831a01543ea8c47189204fc6378cb70b8e4714280816706f2326a65dc51f0b3932de6378141028616fc8028cba98df07cc15a86f50dee011c0248711049e08648e8883f184531266068c6f197e2fd42968027196e42f43cf85690a8615141e58c15189211748294cb780e6012465b4cbf98de05040a18173003e00fc5f6812f196f47445f84c6f8282050c8028bf51d6230123c3c0590f0d316604184071cc5311e5d58055031a05040a18c468fab01540c6814102861f545d58c47a00a2ee43698bd90b7e2f923eacc4700aa050409f8143200a1f545fa852d004e14143cc8ffb0302)) (q (ReplayFast.packedGroup 6 0x1a40de4dc18202041c00f4d6b86be097434a8dc12142187c6b585af20da0b2a76bc4e120753ace1a38c4917f93aae2ed8ea78676422a731c339061e09ec1064e13823604e2708c30f06020c546af4b2f82322cba705c2610bb137ce146828f007e065a6e0c2610bd6409a6bac61d229d35c612f801e9ad717c433042319b920d441184d67899a05526b1c6d90279342e3178d0a9ab309046ac82449abf3ef4753831a9ab3019487b4d5384c20c6a6a6c31b1f7a078c2924d4980d21e1269fc191042134ee624903a9a5f3e641b24d2980be06e2692c18f042109e613c831a9a43179c3da87609a3b042c0aa4d0f8b76149210ac2790429342e314852499e70d0c7d84cef8d7e0da2675c5b70b85339e1a3815c99bb0cf405c82128b8316dc2e04cd9823a13740ad4cd583be3e3a668c525199a06d41654ccd8c32188c2924cc983be083a662c5b10b6a1492623c4cb188d2fe61ac8bf8907f071441f44c187721302659c54919b932be19291ac84070efc1014cab87723842368c5470da12fd62f98bf48dfb14ac37e46f58a661bd2653c4dd2365325e271901899270ca47e547c580ae1f12646c04b1fbd322602890e88e4b0e04392472987021ca238bc3810e2d1c9e1c0872688470e04211425b82e2096a357c1710d5d07760b781dc87b30dfc1ec4c83865a46c261bc4e3186d30a61a78c2898ff0cc40a541e980b207a2639c32f22d126e629c89b88acb010c2b2479380da1e4a632c0431d55318e1aa8f970fa6138c61b815b0bf204442374c5386c216ec0d68fc8989b0ca424484f50ea63f2a623cc3f0a720664621c10902a92fd612e810b17e930ee27187c70fa23e5c3e986bf02ba45dc111900e986f0d5433f4c3386621b747cd814920fa328a616c1a9212930a626d8f36984b186431191ae9847139c1af868e983b131c2814c1989aa13d260ac5f30885304634e8ca4981f0ce409f80b11f4a12b40aa4c0d822e3e2a604c4d109e930166078c0d0985300618482fd041d2ff626e811902b52fe67db837a97e313d45f6d0210cfd2f861ae8df297ab0904122808720d52f2619c8f8105192f0618482fd0b32084a5dec5810b892ee61b085b70d192ece30d90fc975f02c419e818305ca3eac0ea830f00ea01e4145810120ed26e601d820903350fce1f683f309850aae29a873e85530aac17b82a89193012c834483f80be157c3894827891612242418b768fab117431c46fd8a8a190c2b546f584e20602260c0591c2112be8af81a280df018c06840218982008425788c900de1bd41e987b28deb00842608bc10dea2ebc464806f027e050c37e8c87177a087c83986ff07ee1c4405d87bb83d6093a37ec03d11911bd6010883f0983130402d8bd489830c2c18a84af031a017c11f807500c213046908cef1876333410f8be11a6d1306260818d00be01d402e8061096e12f4257846d06160c5411f83c31a3a2ecc641844b13711306257818d062a12dc18584bd00c201dc02f805d00ea08fc23689b50f7631dc639821f184512be26084af00c20632260c4c1079612ba260c021098112be25780210faa130603787b3119112be0c686f50faa01bc181831100be016c5e484af198a30cc839821f0dfe1c441278537086e1ecc0f588270872065c0cd81c9051d12be3ea8bc900be016c25b84c100de12bc25e86fd186e30a41dc843f189a310a37ec7d517920c2c02f831500b608fc02e804517720df403783b91992320c3d9816d20e610e460486fd21b2318a5e4c30b00be0c5402d823f19ce33ac61683b9177301d462347d598220ed401088c917822f245e687d5177a1f2c06a8bae976732ac67547d59792151c0ba83b500de050409f8143179a00f41fb801f01760114032843903d608245d78bb317720ff401687d4907f0354464477b8282050c40b801e88af0354024402180de115c01083b50f651dde0b9803b003d1be61fe905e8043115c01e80208aa715242b4402188ae01bc1fb8bed190e008422b813f028602ec0f585530ee61be485e80730096011c06a8c288aa701bc0a1813f017608246438c971926012c03986c10e761dec2a9906880432fb422b806f027e050c0108027004a1ddc64383f70f6602ec1e581eb0412329c6298c93088232cc3248ee70e06154e2a98219107d2fb622b807100de2fb40108027004a0fdc09f81430176082462987b308720f4a5f6cbed007a01bc68e83f7009a01cc3618ffb00de04fc0a180bb03d608243b9821697db00f45f686c300e6013402380d518652fb67fd807100de130409f84b7095e12f40a183f70f6602ec1e9843703d608243b990ad196601342a3852b00e644e43684777827e050c3bb47d58ee6412c1cf4553827e050c2a98c248eef00840138c970aa70fdc10480ba88af012466891d500ca115c679855317f2331466a8eb31991154e8ea845719a233cc2a98023004a2ff46028c1517da1e1c29584411831154e2a48049008a01cc360873b20d2154c1108ce7195e417a2a9c049008a152403986c10e76430414b90490616018c25b8d29191233643bc83a11ad6111468786550c723194348445780de15d402491d500c60194668804508ae154c06787d48aa7012400b806f0a6e149222bc5570aa630146628c7f1a3a34bc01183c708ae43122a9cbf1004615041e080730d8242f4824879f0a0a) (q (ReplayFast.packedGroup 6 0x4aee27b8fe502b94ae6624815ca32b135c1a39194a56f162c657470d8fa63e5c0ef835d0e194abe1a892aea48317a492052b586a22ff2959c06908d94a3e19886dd1f3631fc33b8093251d4ac6241920d823248345fe52af9f2e1c6c3918157044a0a8a956c42518c54aae7e08676965f045c59752a9869a4a5a29ec53d0bed4a9e16f81a908e62f82845c53903350b0e172908a81db0b0c0764fb386863eca952c179003a005c09282d281db03b42eb8268a2470d348914d679f421f22621c33d1acd02de265833d016e310a90ec34f2439495e1ae9256826f0d3c2718117026e056a951c62502490be61ab82f89dff08b477f52a18bb611dc94e529f864a19da94ec5f90cbd4a6630b9298a537185c310915aa53318848d7421b84360a8a82ac55d20a94a5e375871f22bd4a561a68355166d0c9e0ec83270d7133762cc8cdca2bf095c8af529380e204f2948c5110a7247ea868c51b21a147e61aa91f921c91f6605e87d8a14f0d740d4835509c630b485382ca830f061c108408d811a0f8293bc61d24ed4a3e2c082109db70d2c76d528d8906384a2e9c5d30bed3f3e7e78c928dc7095c371459b830e166c108526f86b61a64937525586b20cd492a523386aa48ca945c26505954a260d4835d22d14a1e0d4835d1f9148a61a49228885f10bc2ec52859b5239740978e9aa5073e5c3e9870ca503136c26f8b96a4ff0c7c93a521d89b64872933c149194603cc933527da3da324a93dc17302ea073217cc2dd06f508be17c8255045d49e6350926ea4c7046c93152778926432293ac34906d149ce39887d321c90a9630182a487ff0df41ff5271823204e2842c6dd028d3efe26e8ba48fb304442fc859f1f7d09262cf8248854b0d3c12b84e3186e325c84287d9017a075c38f82a5047d49be173837aa1fb0d7c87e526d86ae0b6c1bd526b83523efa1ffc05907fe07a2934c35d03520b6c93486ef0fba30dc8bb85f90b3e460a934c2db06aa138c67e815b017a0444932d26517c1499e2ed91f49f230d5c34c861f1f2149961878c2ca417482c36f422f8596067411751a9a352324a931c34f0c22420c6145261841a496629c9258a4bf06cc11f42bf857e08fa92ec26524b717a47255259806a066292bcf970fa63814187870ca4ab077c7e287d70dd21c32929c5810b91398607e8e60a3531b943e88fb49f6746a47d952518bde17a468751a9a3520d92927c73322853f1619886dd1f363f12386c3550e1933661a68cd8a49b1f1c7e64fc598fe3f1433b524b8fa617e48ab52498dba0522891c11d09ba0a9c891815aa48f0d641bd52459f9e09d2921c7cf06de324a920c5ef0a4948fe19891d518fd48f601d8039051547de8fb873083fb0c840fe4d0f8b72343a91dc28f007e0a3291ccf95229d48de271835502b533f61aa8cfc8adf1cec1da856ea46b487c01a828aa4670da47cc914ea1670e8c1e940a983ca02a4859523187fa3ca2917c59f017a090a916c6d90dd5064e14e87c6820f041c0c98290a457157c31d5229a0d21a02913c17702ea0902912c1b322c2018c121522386763474115c10b0455488689182a2a01b45dc1aa84e32019487e1459207032d487630886828bd709742f885eb19a143b633790ec853b1f4c8f4834d1f2e1f4c67e829d017a1c8c0eb8244a43716047c05219899247d214ec34f09c630dc14e815a9aa719b46a95217848a08fc801c55b21ed1dae264900288a71dac2295215885a130a909c1fb1d6d484635e920f86420daa906c6eb24171b6409c4ea78be63a9a901c5f30996480a115d20704560a2a904c7c70ced381627183551f2e1f4c702517186be45c2903c28b0a7a0a3a902c5f908e9480e08591f49f033e0437452018dde0bea09bc6eb0db204da8ffc59f23fb1f7434151fb839a075402f8feaa3f31f743778bfca3ef1f4c61b51f589263e728f9cfa1194547c62ae8636a3df0d6c34e837aa3ab1b948ea51ed9f5e0da28f5c05b00be08fa018c339031e00c2853c5f90222429a8f4c59f22ed358e6b186eaa3cf0cc40a451e58bb60a328f1c42b0c2e17ac70550a586aa138c8529176a2d30d548b451df84ba0b22123c5f9048d4776728812f1d09475e7cb914ea0bb0cc482e4d7f826235fa8eac7d10cf1474602e8122a39f0c3c10651c78dde1f7461b51c389ba0d54614811d214946e61a990e49cc30cc47308148a36f09ec18d51b58e361b6a8d9c25d0c3e0b2a018c031041945a60ef823f1f9202f42cf916919f91b5602f86d4a3630ed42b551699f2a45da8afc117054d34762658d1ca29f138c81d514b87ce19da867c6090c1e1a9c86741b983761e840dc806908e143a612e90311f4a19b4874514386860da289ac30f0525440e1928674a1fb18c434950e984ba3e941ae866f19a143662ab863ea12b060c10845bb8b76407a845c5f103160a4283ec59904213f4e26f8fd2a0d706a4165506999de1f7a702cc371c0a056a832c1791ae1417e0ef83610b6e2ee46ac855f1f911c368bb870d19f9417633b8fc718fd416e2c08dc2a097129c8a150438cde078c18d503186720644813c5f1051940662cf85c29acf02e46b3500f8d2a42827efc6e70cf12f262c085db17913f2e0eb820e9f6f024c80a4f8384aa1c8a7c0cf9b0ced3cde0a0825f1f453ba619881491f8e328a773c5db0ce93b8e61986e89dbf) (ReplayFast.packedGroup 6 0x14ac2b44c45888210dc62d813519e114269a385490096430414b87970a1233dc2ac855719d233fc862915918f114266468c2f0f3e42f40258073004603545ff425380961524766854f04a6142414282831ad231a42958025187b15a489c87688a13012c2a79073188a14fc2a490c1052e19bc25f8319096a12b43358173187a35b482a8d2b189640fc60b89b91ab632cc3cb90490aaa046c64580630a11312e36090bd20921e7c2aa8505088a190431c4c3d8096153c8398c45268e19b42fc90c50ac6322c0338509182e40fc85e879f0dfa14146b486410a79142602589b9010e356c8028cb301d21e7c63490bd2289094e83993470a92012c8608ecd0cda155c2849363207e312c1298cb30dfa0fdc63589b9187a306a635c66d1aba30f67bd853c87ef14fc33782850306357460d83f70b39094e76685490096430483993470aae1424464821926c6312c862903f052e19ac3cb879b20921c442aa935f088a1814308825305ca060c1708a6b04962d8a129cecd18ca07ac6358ef117d6094c61e4c6b990a2fcc129c9b90b92094c32e8d609897012c81f82971896307c039802518d60a0c4dc80c319661e5c8248555088a046c9ae8c8ea6c7152433686c1217a41243cf85550a0a15a432086050a564d846b94509a68e155c2ac90730cda30d469890c51902142485e879f0dfa1414696864126c30a1429e450980c6012c81f8073180e0094043850918c14d7e2aa84450a92067c09a82c5191e31ac9ae8c4a8c7b0de431e5159a09245642aa535d80c6401a9abc66d0cd618d431b8445052e3fb67f68554a6ab008c0128beea6a701ac22f83cb07594d16321934b086e3452766c1c503a5310e6918d4f158f15649a3485b8c2234620e2c1c9268a0ed40e28ecd26a616ac9aa41c5a6ae4d141da81c9038a216c9a984b5097611d401a8305062614fc1c8843708720a3c0cd8c431a320c14189828f061a0b246618c7d1a0a317c1508451158e03f44b15353a6a6341242dd357268a0ed425a84bb10b64d5c0308035062e12fc18984bb02e6036406b8091003e10e40785357a68a0ed49ab935d1b5b117c6d6535d839234249a281c926b70f0c68353598c8e34629abd34503924d5668283b91a0d4d4e1de8d08a69b19bc335934ca6a3035c61a534f81ae312a9a2c0d7038a07249a28ce50e76330c8398c30a69b15642de534b8c8e3422704c3cf1c114d160e48ce50f2e07240e29344a693155c2de53478cde19b40b9853f0a494d1633784bf063212d42568173268a14fc82a9346a68b4d14337866d02e614fc2928557268f4d1c68c86470a094d1e6848d19086e1bf468a53459a0a3444661843f1a0d30f66678cf120e630f29a1c059095d4d06028821f095d372e0fa8dcaa67f14ec7ce533d8d420b8c923533b8ab6073a99cc5490ad512be2a484aea55f0d1c18f825706ca4abc39851fd89c60d4c6e485a90dde47f215fc30f057d40ce60c903322854c7e1a4931ea66f16642e2533585e20b32894c05d225537fe8948dfea0e30a5c39d8eba8ed3012c039445b8ed2116a2aac55520e14cce0fa8f20a6634cc4312861f16f54cc658a861d163541a68349156a5e313549789156a65f139484d532d8962140a5f6c4d517d94cae19992ed06f54ca608b834d04f93e76262848f1f39085619c830f04294c9e2788fd919454c968f390ef02b54c8e64990ef17f9498e12b9262a64313541928349263a13da98fc32518324c766778788a6370d843465319a06649d298bc31f06d14c560648ff288f7134423d84f4a6270ca40a4531186aa057a987c35317e14c363db8612a3670b648d94d6b85b235aa5eec05317b94a0626a9280a11b19348464fd386a63f4a5fac33b17e91bd601686f4885f099c2175227862a00842c083030425402602c900897ab489c5ea51ed869e29fa840c32323d930ee1a28c3aa047135481184f49e670d241a2834315113c2e0ba90809df7122423e8a629c370a34220828a9c2b3bec70a8e330442386a77dcf0b1e663bea985c32f0ce94c26196814aa60f0bf416651eda3da052a982c437051d4c0e7e39036a6030d1c5fe4f93986631fc1878f92a337135c8cd47bf868e1efa97fc78109ed4bf67f284f6a5f7158429252f99c0a1f1a97bc03d07214bd6244848717014bce3e1846a895712e42558442a5e34b0c3ee4bed97da13da977c4d522ad4bb618382fd05194b960b992e4a5d7127c1e952e9869240926acc30f04ba356268ec33b1a394b561e386d284bf10a412f412d885204b2130c26125a94b9e6198780a5cb05dc10752e3822211c2840c561235d37ae0fa81f31bd50ab684082ac9f333e6490752e19fb219d296fc35706b21e825f8c4d517e132ee28a8cbaa5bb0d4413e41cb82e6072a96dccd9116d439e057801e84bf097c87345318a2214c28c9c4d72326056296cc03707214b5e2fa828ca5ab17b472552d3891211f42438b789a9b0ce46a652d185fa1a4a967cb4d147e320c4ba41cb82ea072a966c6dd19054b2e1a88a8c9b473d6c1e08da29f0b0ce47c252c9864a0da27f2cfe502b509f626b919302b509e613e8278a22319ac12e9110a58f018c03291dea58b0cec09f8d719f7a35c418d52c38e5e13da960c4d709ed3c2e111821f1e153cce1168f329f5b0c947d652bf9f3640da6eccdd903f63af295ec4d7068e))))) (q (q (q (ReplayFast.packedGroup 6 0xa14101860b0a8215940f583ff0096315c03990bd0f3e31142b485050a5607144d38cfa8d830274202863d050a080c2b281eb268e0ffc5e58bdf0ab22f0c5ed8bd319661c0a31ecbc704064d1c31e85611a0918f6101860b013a343461f8d05268e15041ff8559137233946888d731985080e1c9853f0cde19b4101906d0c7a0f4c3604769850a3ad2360c09d0aca0b447fe463d8c7a080c337866d0a7e41b43b48d11086e1b023b4c63d0cde19b429f820320da0274202828504a635bc360c04d0c162eac655852b158d18f61c9866f0cda14fc101906d0c1602742028565060a19ac1898bd70b32171c7fe83d325d6126c21b84390d4a0de414742538a0218f2101c3ff0406094c5e18bbf087e2f6a129c393268e158c305809d07fe19ac02682530d8201cc0118769187e1f5467a46c18d8241c4625476997fe10fc60b42538c1602746698cd7187e2eac5fd42038c164d1c04e85570f5e1da46698cdf187e26e41018ccf04a6330a3b4c60b18ae0ffc5f1876898af14fc04e8025137230fc633803f1a192f8e9a3855707fe1b0485e873b20921e7c75d85550a0a18149b18d18937314fc04e802318ae4d523d7d3470aae0274202826b07fe2f8c5e3828517be172c32186fd0a563832305d3470b021ebc4dc8ef1179602742b28581062e0c1410983ff268e1ebc4dc85290a8219ac1c98f7b177e381c2ab856917c61e5c05a860a9ef7160429f866f0cda41b42e149b9813a15942c08317060a26e2703cbcb17862f6c5df857107f6088487a8e069d9b11b431c47af8b021ebc9a38ecd1de315642e14ecd813a159418b8305042601c41e980b51ff93b2601f91369d6b00fc22147af8b021ebc2c0809d080a0c14189843708720a3c31e85c89b73122498f4c3d8a9230f26b9c221191d35867f78cd29abb03646034bd38c8619245f18bd301c62f1a6a8c5812031336e68486491a2932ce10c822117ca2efa647c04b1d69323632186491a8a341c0718d38990b156c2de4c758b02170a62bc03f1805310e02983fd20f1182e824873b06fa05b475d85550c161844353858313d92ede24f849b13f92b1e04e8d5d187e306a4dcc0d904251f5621f8d5a8f77485c694463d8cba18f23cac66d0cd6157c15d86368e03190c67d403f807e3b22365c6431aed14f682c8bcf0782347a1ffc3b5013a15947fe8317060a410218cc16d07fd071633784bf063212d425681730a7e415421b8d6d0c8635a204ec09d038a15849a341c5838a02740e18d04858b19bc33692fa838b02740e181c5058a2f1a0a2c461028914262ad866f0cd60ff42de823d17610fde21c9304858b02749a3855f0cde19b429f906d0782151c02681c31a2234649a285050f2e41241cf83fb1a0d0516336866b0abe0b1c31f40e38cda19ac32a83f6813b07140718bbf1d9a0b146638ccb010312d40b9853f095a19bc25f831920aa337c1e38081199e14241e5843919b6315c37e80250f3e42f4097807318ea01143ca4081878e4d1c2ac8cd7096a05cc29f84ad0cde12fc18c905519be010c323901d0f321b2c099813518ea315c074806b0506043c8028c65028a053404081eb17f6008c04e42c5a68e010c0e280e3177e3b341c9804d0782094c66783d3199609fc1fd8cd70aae337c32390eb0589094e665850919b614ac1e0804d0da21e7c85e8073004a10e462b40e3838a094c38089b904a6071429e87970e762f0c3808bcb00b2153c5ed81e904321eec2ab8be3218a2edc2a490731762310c14b904901c615523ddc66f0cd616f2380cac704a607145ed81c51d9a094c5e1853d04421c04172879b0e221eec632479588be0eb2380c1c50a92094c5e1853d0f2e1cec62182970e0241243ca8bd30faa2f2c64283c3179d32169a3829719162f8c5e18317061a15641208bdb190a08841d18a9e991719b433591f08fab19ac02c83bd21c615548828be28f2b07141298ecd0a922f0c29e87970e7641cc5d88c430e0241243ea8be3218a2edc6458bcb00b21e5422289b90741322e031845f21e232165e18317061a19ac1208bdb04422af43088ab49887068475d821904422f2c9a68bda8e0314f43cb873b038a3b341298bc30c821c045ef86430c922f8c5e987d58faa0a5c15e90b7176d1f56336866b0faa3f0c5e58db917b514f60e28ecd04a6152433784bf063212d425681730a7e14f4320870117be14ac321856917c641544dcd059179d1c0633693608a7b141412981c51d9a15242b3852b17be14245e783c317a50fde2ae845d0c69094e76682530e0242f439d879718860f0429e87470aaa1114025903f196614144dc86411d9a19ac16b83f70c7214ac32186d11a8926e664286d10a56306c4dc8d5c990b34f44dc8c0a8a7b19b4142853d0a12110432c8c8b1aad310e129873b0f2e1524766866d190a3114142853d0882190432c8c8b1a72310c1e3901c991704d46364c458a7e19bc25f8319096a12b40b98c6b0a5631146968d51078e415428286471ae53216129873b0f2e1c0485e85491d9a05cc284853f18d6012c294852b188a34b46ae83c7207e0f2c3d98c1a98d731ac1e3856898d719bc25f8319096a12b468f8d4320aa40f46a2425384a60ed41e383c118d3012c67690730a9e350468f8e03187131162958d428a1319b4142865b0a79094e12985090a9231a46228cfa98d3) (ReplayFast.packedGroup 6 0x313c07482bd00c640240948ce1088a45ac3f08be6834b143469a84c11aae0ef42a38d1b0cda12d433584bb034a33842ad86550f220aec8b5864f0c7e2f9c6bb84450fc243343be46558cde143469a84c11aae0694670855b02ea0ef425a84bb1af211ac224864716f2490432f41a5877a020465e852d00b206946bc91e1219a438a0d2c059010232f41de85470a5a155c9ab8641267206943cb829720924e32260c50d1a6a4d8c68d86cb0caa1e546708081197a14b428684c11a691bf63c38d0289834d5c2ab8d6f0982351a365c50d1a6a1b2c5f383c1010232f42a38e490782020465e804d004e4502365cd791a361de436581c7057242c485d46cb8a1a34d46708d1b0f4e01740408cbd0a5a10dc6bb86cb0dfa40243cc80e91ff6425c63647a78a1a4d8c69a47799af2143469a8c910f4e33843bc93638772351a3d3cd1b038e017c899450d9a3614346ab8081197a14b49b18c6d212e3fec3cc87a71af215140408cbd0a5a10dc3658566a12f020465e802d0cda060437a826b1aee196c84b53638a1a10e46ab5155844220c2286c4770f4e35e40408cbd096a12ec296938f23c21e5c39d850d192211bc862879319c114363d38d79010232f4296938f23c21e5c39d87991ff601ac2868be7004e1dcc8aa8ce102ea0b1429b9362a2ab020465e8d790a5a47843cb873b0a8a012c09a90c122aa31b2286cd1b010232f42868ce11a0641cc15a8c4f01a630829c7c3c31a8d1e9e2ae87a720fe2f9a3d3c7a71922346c07181331aad4e362ab866d0cd618fc22283bd07414b1e1ae81df04ba3e9479b8143244e48f400f92c724bd1a2634486348f530c3c180828a8087010c2b28dc30f5120c60f98830a1cf029c87340a38156028a9c5c5390e7d42be00790aea7133f4c7ca8dc8a70f0c8c8a153858e6246ea9c1c7890d7e4e0619291ba9ae73e5c3e98f8b1ae6455a9bfc325263b4c7427a537d86924b229bdc40120454de68ca90350446408a9bbc4e70d1549d61919274a6eb0d7c34842ad84ae0ab29b6c35726d94dce16a90109e7312247034eff9c3a3bfc79c537186b23f229b7c0b1041913c62788ef2a6db0b5475f536b86aa2ff29b4c6a10ccd4d9e20091cca6cb1a842e24f2d83f607cc79653639aca07d468153618d6a19da9afc081042e07d4676534d862e4d329aec355204534be69793009d5f0ccc7574dd183ea37429acc34f2049381e7038c92a6ab02f48065351a55645da9a7c0b102a94d36040820ea6970cb40fc814aa68b0b7c8c55199a332324a882c33322094cf61ad861f05ba0b3417f93198d320be27cfc33d1f3d4c161b18166a60711f408c827ca5fb3e6c88152eba5d64bee24484f4a5d70c9498e505986c24162939c41309ed47c61b1913aa3970ccc17191eea3673e1c3c05179860247ba8acc4f30ea71d4c649514586a24c8a89ac4892651448e23e9328a20b0b8c1bd4c4b85aa312a87ac0fd02711ec604087b09f3f02c47dd4cef9f3e1f4417b8ceea0e3092c118c1d9019208c2833c0b31a393f067e09176a0b316dc1225057822e4c927d0cfa12375415626680b302a940fe18f8eb2a0430d847e44eaf85aa3aba80ec3251d6540160588d1c9ef70ccc7bd4fdda4e649d27d8c2570c0a448a7d7cfaf02913dee12e82d5051d3c9e19291429de3097416a8eb586ae0b22706c41320cd381e3a984f89bff4c6460c4159817a05626f7c353204537560e390f69ae704442fc84709a5b0d7c8d94d2382223e2a278d02109e1337e272846a996713942364c819e4e3ae40fd8dd498d70d6482b4c6789ca140a630c1f31bdd315e27484c298970ccc8f74c4589ae0d3497e4c3f852e18da5f1c47709e92f7e19c8183226a3eaa21fc43f23cd2f4e9818c82958f0cd493749fd82de05c435c49b986664cf24dbc69d1d35269e199891b84ba1ebe16a8c328f37176c7744769866214ce36e8f9b0a0f452c63f443f9f8e32da1ffc5db01e63ba21fbc0d91bd2085c0f98f2a850b150c9a090730802141c6ff4047808e0f1c03941c58a6607cc7ee8e0e813b14b436840818102341c0e2809d080a14fc25684bb0ed1071604e8405060a0c4c1fb82531a8e020604e8565062e0c1404081c507a241047fe41c5a68e0a142af85570aba07141ff8ce51986341421f8d10850b07149a3809d080a0ffc25a84bb20260a1431e89f913c60e8c235463da6964d646aa460b86623ec465b4285838a1e6c9ac809d080a404c040860b07fe12d425689e30c7a0f341c182850f5e27ac2df850313e6104c4fe479b9a120716040853f013a12b425d81c48c7b111448d863d1a460fec2cf93470f36158a48dc0810fab0f3485c463d8b3e02043059347013a10141ff85630c7a1ebc61f82030faa34c4323844d1902035c2cf8317061a091461a8d2904460ae48098aae8fab112460f8c59269d1ebe693844901851e6e04e866b13ea182c9a384050b8630fc68e891b196e1f1c3e98c29139a06d44db91b913e61b0616c90128c7b02041fd840126a10a166958d6d0892353a101cce919fe112467841c5a05a3ad2040c6c1013a14fc31e803f080a0a1410193470a8215940f583ff0cde19b40b980811a5a3184295802519d230f46358cc70f3641b43888d2b049e472c0978219186a320415c9178810305cc29f82c50d8218f404093470ab2027420286c10c7a)) (q (ReplayFast.packedGroup 6 0x191c293c25319e114260408c9919821524336866b1c061564617805104a6392467887970c8e1cec67f8c3f218114161628081193214b466085490cd6278c5c0856b039e1e5c39d90490a0a3bb467445058cda01641d08ebb088a18446c48cfe858b020464c852d198215242cf86410cb2194c2b58cfb19fe1e643cb8ffb0e761bd48628c5b18f203a4162912900ba0b7c09142c58f3e42f43cb873b0f323fec0408c990a5a33045e180271192011c3b98ed103010a16197870483430204296852b196905ae002812902d6094c336866f20da149c2ad86cb19da33c41e184b5097630bc14281a10d8a33a463c846d21bd0a161e180811932071c5e18027008e42f43cf850523c219043ca8cfe82d700140b5427fa57e1cca0b5c16b19da33dc13f8ce907f627740408c990a5a071c655804d178509fe0ba82c50a6e170a0d0c06d0f2612d425d8fdb21ae26aa0b5cfef014333b41dc8ce8800b04a4284803702d616043d98ee507c616fc142827f01020c5c25f8305096a0c342568313097609040028bf717f6302c60b82b704420f0c602865d01c610dc21c8c1f0526306c5f7864304e229ea002c0810f0e001410b83c30df9001636882b50dee1c4436686f30e76150c0f9802b0442153c0d0824d000a0d0c30580a08f0f02046a08cb119ae14b41e183b9056a15246a78d2b1ff6038c21b87991ada40f46b442b798160ee4603428582d604a433787790a6e16fc3d98509006e0c5c336830d0cd609fc12082b70f96018402d90750ac60a143c385f914122a8454c8c9703e6100460547cb82d61ecc09487790b7e142401b827f056e0c5c1868241097e12d425684bb01ae02441428787141221640f9801f0f96040c7eb47cb82520de4545866b154224f41aa90808f0f088c3278c2a850b020410b8c95050a309a294cfe705ae427a15bc0811962305c66b82b51ffe39ba13fc1c70e8505ae28480370f0e05ac0e3807e82d705ac28485290ef20c5c186866b04fe0864120823f0b3e02f470182b703ea349c669852d26850ade8068a4c84ff1424294878702d600dc3bc80d714860adc3d3827f043e1f2c50481f51a4d09fe663805307fa09fa521c7a70cd630ac6208c350a5a07d402c84af149a4e24522478782d6142418b830d0cd6017c02d823f00ea130215bcccb0a5a4d020b5c1290a120adc294806100be208418b830d00b608fc25a805d0ef212ec03a8a430f0e11b44d0816b043e30d2521c075062e017c186805b047e0174040866f060a19ac189865d086e170c2de855705a610e414982ec856f0adc284483d98720ee461a4821998e0ee466542b7a266071c01b866f062e12fc18684ad0cd6036406b83f9047e0e4428882b68f0f1e1c0fa83c31a951e9e35585c28da3332c1e18253199d193e25f84b5095a12ec10f91c88a5300dc3bc8081097e12d425684bb042e32b4294864f215a018436883c31952038c21b807f197232d40e385450c8632542b387970e7643147048c708da312ec25f8081096a12b432790ad00c232b4294807f038e1e9a327c081042e0ee465685290da21e5c8248c43184e193c069850c8c9f02046568217097e12b406983f917ee0f9c52145098ef204a4040864f010e20842848217195a2eec65083c70a521b444d285c30f2e073c8248c430d96309a284c0810cd614f42968a4d134a073c41e87990f2e3fec82487730002009c5e78bcb195641e42848bda907b20f468f85471c9120f604e85051c9219042ff87951a61208604387790cde14dc3d9859d0b7e1f84040866d0cd614f441e8a4d134a29148d781cf0a8206b47248a090f3216a47fd82b5182d1f8604087e0810f020404387b30b7e06943f0c217177632845fb8bab196106960f98bad1d62301a043c0810f0e2ec40438cad1d62349a043cbb10a1a00f404081f519420f1c29486d10a8e01348ed8797195609fc01281a507fa315461380870d96073c64a88211a261e9463846cb8cde19ac2ad823d0b79193e09486cb0c9e1f845d8c081177607d45eb47e182521b2c327878701020f1c3f08cad0a5a009c61e8d609357094c23747e18f0e0f1c040852903ea3fbc3d3cc952682170c7018c268f0f4d7c69e464f872602043c38217179e14b401387730de63fec39d879918d2332c0ba82c50a76350c64685670a8a193a3c3c6cb0f0e380c2e147878ef21e1c7f78bb101020c5c18681cf047e2ed45df478781020f1c4d28fef039d143604087870a1a32b23c3c1f503e6304a365c779010219bc33685370f6616742df8f0b039e1b2c10b8c0b1a82455466546cb862e0c3412086cb01022efc64a8cd725aa2fea365c0810a921e1c3658bbb19622fdc1e382210046323a365c52d03e61b2c5d64787934a26841e3822117b51de60408317060a08343d9934c8c9f3514329864e8dfb094c65446cb878e19560138c3c8c9f35143ca8cca8a1b07e45fb44c193ca26d49c489dc834b020465881f51ab505ae4d489a5072a26aa094c50d1a6a0df468d8081197a05ac25a866b097614b42608d57077a06946b781291af211ac224864716f62de44ef839b05be16848678b14825306946b7850d1a6a13046ab8d1b02521e54670850d1a6a06946b784c11aae0ef40408cbd0a5a1bf2094c3bd0a8e020465e852d0c82193c2b58d770f321e5c7fd90490dea067c7658c6d1922) (q (ReplayFast.packedGroup 6 0x13d417992e081a710dc1868317047e02040e6816d137a3394661821f1861021e0028027000211dc0948081062e0c14186866b0626194432b82cb051a073411f86a1198630c46728501043e26fc4dd89af136226cc195903280a3009c0028081039a000409480d30cd6001401389e5000211dc186831309aa13d43bf87d300a217e416589c9233e30a44f1849313bd0146335802713ca1354000847709ea1dfc3e98051062e0c34987867d049226d2028c66b000a009c040808703a22794000847702520c5c18280d5041a2694028832f0b020274069c50113c1027626a9360810f001401380010252020418b866d060a0c4c02d81cd22560a2c4e080e10cae17dc29a820f134a034c0284027800a020404e81d5010e009c33584c0813b021c013800500023fbc071814501b2020404e8c9919ee33a4676819f18f10276040817f1a5632c460b8d41034202720bfc08102fe085c3698c0a82ff020425f84b5095a12ec0bf90ad17ee316406b8c2682ff14b43698c0702fe2fca0cfc52d02ff015c6554145804e05fa071c17f028a3fbc06b80e319ca067c68841a18f323fec15a419f810206843cc819f1ff6328415a8d5c834302047248c9c833f02043cc87971ff641247658c27056a03645f5416d9a2a190c68c4087804e0014000816d1fde020425f8305096a12b418984bb014210dc3bc828d01b210e415b80e101ae20f40cf81f3010d067e50180c9143d05fe337866b190905b67f7853c804f3fbc0b6853d025200140008027010205b40ea817508ee19bc33683050cd60c4c4f189e50a02278426a919f09ea27243c081b51f3614947e692d7138105b6094800102da11dc0408317060a0c34335850101b2083406b82450b3e16fc0288a4926ba29320b6c2191fde020425f84b5095a12ec05080d9056e20c4043d0ad0772085a013c16d000204a432880051fde0c34189817f034e021c013915d0599021e094800519ca020418b83050b7e083c29e8087134905fe0b68081060a00147f78317061a091406b80d50a7a08344d28ce5034a1f820b6c00501020c5c18681d523a606a409485bf0b3e001404081d5000204a432b830519921a7c0408313060a001414680010cd60364028843901c2286c5138a1f142e288c20a935881c715142a18d6c800305b47f7800504e214b4002816d0342038c336866f02ea05fc29d85250a8215ac3cb90490f323fec25d84b50abe11ac2ed82030cd6346468290e3089200044ef8b7b07361dcc0d6930b15361f1c3e98fd282ff14b4002816d0342080c0718175033a0204337866d060a12d4335831309760a340bf85370a4a15042af856b08d619943cb8b7913c62e04571904909b606c4682819f163211241a782ac82ff0014686808106260c14002828d0a5a05b40d0820301c60a1468280e10a8e427402087990f2e3fec824817f033e300c63e80e922110a160408313060a0014146816d0342038c57186650bf20a149a68a1a850b19ac0718ae5025207d434f86a115c22b3c26a83492422455a101c0051a11068633684b50cd612ec32087910c7905b6002816d034234241e48bc6834300140b682030342020464e8bc70caa330a101c005010205b40e8820313c604a418683130bb6193416589c90d422754129c32519e6440a101c00501020c1418986410c7a336c0edc441051642620b6c005010207341298203000a02040e68129061a19ac18982c903b61a7c07189c913ca05b44f089d50bf24bbc19287df0d7e450a071c00501c509c60408c9c83b70c3418982c90102073425a866b0976076c31e846f02da28044e989f90c2235541e18d44840704a43508363000a02040e6820304a7017489942038102073425a830d0cd60c4c25d82c903b618f423786c71402470c4e941db896a19ac25d8c8b1d9905b633589e5061a0c4c16489c9096a12ec237885b13bd05ae326909881c74d6c68440e18102327468a827118bd0146040850d19322ffc0fd8cf4808f0074091402780be0c5c18687ba800b020400280270a5a3262013c2c5025200140b580e3095e330414b8081008e154c3cc87971ff61cec82488c906960de40288cb9004e06043b9826b04ae0c9c38e82eb054e04cc32e8d5480a30204335865304a618e422285551942009c0704047800a05ac07184af19820144040866b008e1e6499c860303b5011e1428203000a05ac660854902da3fec02390f8850b05ac07180510102073c4114203825200140b5820301c60b142578cc105360a7c2a4866b0b9617f4304856b170227943cb865905ce1cec6b48b451192089c192905106cd011e094800502d6080c07182c5095e330402880810cd6011c0edc1cf13c9011e2a480810c0615ac3cb879f0e7642f446485a303b63504658802703021dcc0238284895f04a4002816b040633dc16280e3000a0204257816b000a3302257c04b1932150c860873b0f2e3922162c051000a2f0a129c653191501460718129000a05ac10180d70102330464c8cf7185e14b41168051095d038e002825301c633b41e18cf081c702840718cff086e1c02129c16b000a02046608ced193215241e1852d0ace33c43cc84371ff633ec37a843918b5080e67682030786149a101ccc119da19b416285050a1233a42a78fed088a362412982028a9f33b416285050cda19ac14b8fc319fe) (ReplayFast.packedGroup 6 0x10ec44385e31221148644e85e310dd12f6290851d0d4616f42e2443b865e0d6421d85e3090b21a40ec8484887710ec44244858682178c12b872d0fbe3f4c47c443b890a467a061c3830a46147431b832f0876162c06184bd110a2274434825703b21f2225ec5e3110e180c437443b8f9621da0f6c4bd087607b40b281610ef61dcc0088173003632f468181f303ea30846378d648ee700740088161021e145c29185f70cd60de407088851102221c2448355178a09f443781110ee51dee21d85170a4612f40f685f70ca235dc351843b097a07b440a88490cd6212c41a884509aa3f3493d87c705b61f4c787883683db1dec1738815097a1e6c21d877b05ce0b743358173103220bc40d832b04ae0d3c65e8d0303da07d43e4c72324111e6e1bc877b897a0c14350837a8c7b176c079810b1dd21f9221dc553097a05cc21d86a105c617cc995455385c249ea21dc30502f205cc21d82d502c20a3414583ff0fc910ee416866b060a1474291817902e618dc2a9828d051610ec31e45539036148c335851d0c6e20bc30183791af112f62a984bd02ee005c0bc83750f35154e3bd817502e6154a3bdc4bd0ef61f223e5c5e311cd1f260bb801702f21e6e0c6831a8ef70ddc25e879b01b205cc3bd8dd11bba1dee0b981fb03f23b1a2aac55503f607e476145559b9a07d46ed44bd8aaa0dd40e584bc8dc73cf40fa8ef68aab15540ba801102ee005c0bc817306360dec09f80490076059404986e3039e1f94416882b18fe12248cd46e3827e004400b82e705ba0b8c3f288150ef6206c40c832d18fe07641a886e28aab05dc0bc837706360de400b8049012604fc0e581650fca31fc2aa882b09ae1b74416878125f51e6e010879b1f791eee7678f1b03e6377a3cdc4bd06ea49ea3cad2430cf11e4e9218cb6897b0cdc3f2833310320dd40b2882b1926135c36d86e51f2e1f4481d8fb5103612f441647919212178c4404787802e007409246bd9fa61af43e444bd82ea005c00e817906ae12f43b94779a51e493a3b9c17502f23ad2381c34f252e453a37ecee90fe11bde16f866483431bf40b181650d3e1c0c07e8871093a1c14191887d26023e5c39886f710e206848a1886e8e071fbc3f9849d0e0a0c7c39f46fd82c6059437e87ef0fe6127418f87030e0a1cfe75988048e070c7c24e869709fa46ec75988110e624ab440246fd82c6059400e8011021e1bf438191e7098a1b6c7cb873f0d2e3ba446285db06aa47d499188b68e7f127438286d3116e06845fe835511891c162628c668e070d1c1384701898a127428146fd90e213148f386db1f2e4c0443e879b23e91bee39991ba8def49d444346d3a5b6222a368c01d0aaa05dc00b81790da20c6c091811706e63a42368c017003a048c08b8c7c8d9b475c365c6db192507460ba817303a21f92363c7d10d7e4c5a354c4e924ed155600b801d0aaa048c354811718f51aa600e8555002204fc32b810f0fe231744374555861605d400b801d02f2155232bc17902e617cc146465591a6178c43a46519092178c41a464f89ce461a2b5c4d709c613845cf4555859212f695182ca887b342c21e43118b6e1a4a13dc63109d2392c687901e80cb06a4808403b8282050c00f8457234900e62aa835906660dec10c81eb03be3cdc01c803b097a0c4425b9227247a0a2c1478bd502e6060c67c92c723d609ec8468d1702ca02d406a823f00d211d403285fd0ad627a44e88b2f13e21044302870318ed15ae2b58413224627322b5d123139501964f389ef13ee104c2fe403b8aaa0d641998fbd03be15ac7c781911aa6019479b803b198a2f522fece891caa04bc6c9456b80ca0d640ef83331aa600e410482910a6a03541cdc2450e7e08fa032c5551f4a0d647d181df06663eac106818f00ca4194066921680cb0ccc0ef83591aa60194067839a80cb421c03293708073077c2aa833306b200e47319227063500e605a803884f7019c036823e80730d640ef80391f1e0ccc2aa827b063633e48f5818325ca4b1c06a823f223e10e41e98ffc8073077c1ac83330aaa00e479b8bd50b7e0dea2aac3330626020470d4553839a20522a7c081062e4d3410685bf17a9150e31292a68a7b482c8f34527823a18141a6878a8a1b31240ad450984ba4582282c59f2049130612587c8897f18b43138524897711f460444af8692439435e9274895b0c94898439b83be08fc7dd938b04190d9e9258730858b0c8c7d79274856f1b747cd9266855b3144221429f89d21a2a142c34904e30c7c93e42498dba3e6c8f38fa90ce908b67cb8dc8840f4c546e44203857234a2100c201040e0c6a0edc3bd0c8e43ac87141a58a320b6412e851b0a2233420d0c61f1845067e03383ac82ff15d42ac852482db319410b41458942197a094c69f0b8d038e27286fa81a7135c7f284f2811715dc04583e081430ebc28c83e0810f13a430e868a80a3014471983fd1ecd01461fd84011c51009e03086a8800b1514295903c80030004028800501ae2f1c1e38d068003021c0288027000200140948081062e19b418681cd047e034c07180a1198230ac1118cd71b12117441040a18cda0514617822d19ee362422e80a0828b19b410f864f1b12117441e40e38bf20014000847702520204182866b062626fc4de81db051a26bc2f180e30a0226ea071c4d517e2)))) (q (q (ReplayFast.packedGroup 6 0x1cc47cb83470a1a40ec08887f10c6211ba327c4c5091e125e273869b0a050ec6273918886e70c9439f801b101a2024244931f10220c940ba817906e61fc41af863105a60d1c088865a86e7006c406880909123c9c39c872f06e5006e982851d02ea005c00e801b03421a7c38e84c70ee6204469684e70c9e1fc409185030fd6045c24b84a1100a1fdc1d887ff01a203241ca8df88ee71dcc3f593890ffd1c760d0832502ee05cc3fd871d10221dcc3f58c3b206e4a7c3f385811f1d1dce0ba93810e5b1cc47cb87d30aa91c761a381751a5a1fc408b850d0e0b13843ff46fd8d3e307232dc4d70a19145e1928fa11f990cb634d8c1c84433f6423d41f18dba324a09cc17502e649ec09c85db065a058c28b82e505be196c0e7807d01b207c4382834704421bf2382c01d002e048c02381731072222c4538117090e36f473681f31cfd07c602381f11175145e09c85170a4617dc1968163027249ec02382d7050e0a0482a87051182222c45d88ab0912045c1a680d3082622c2382c1390bb60c941a386fd86d24bf439946d789ae40ea196c13924f60cb428b852305ae0b7c2fb432d808e49ec09c85db0dfa0cb4192870505ca203436b889c8e2b47cc1b44705808e04e428b85230bee06840b3432d918220e43f982e505be0cb4438888b192603f412b92448dfb04e42ed927b008e145c29186410bee0b5c37e87f31946222c3e38f972076138445846fd8bb60c941a383690e663e6c371930b0fcd1b8e2ed8ca28daf47cc8a146d38912467a368cdc911dd155667e922f22ed12f63f88bc5102112166d58e9d025e397a1b9c4f509a61ffa09cc4bd06e649ec09c8849090a058c2aa880c8cab123c382455586420d1c0ba8017003a05cc93e91bb0c164204442873103f207ec0f782d71d4a1c8c091889d05323992242c321068e242426b8caf2376162c39c88e70e5e13d4243838311a504e609c848502c612f4110837323761ccc39c8f9b0e5e05cc2a98881108a1e4482290370aaa02cc470455389ae4bea242c1390676121209cd27b008e005c00e81670aa60b5c09184bd064a3acc8dd87310e661cd47cb86dd0db204e43f888950c7b479c31dc0f31f3904e608b903b099e1384477817502e63e7424780f3213604e48f391bf09161fda2a9c4bd04420074008810f008e059c7ce873f1f3a18ec07e85528c773acc43e4553a3ce1b7437d44bd86e649ec0238011002e00740b988c1107212f445d81630fe60cb42a982d710e2043c07e8f9d116e049408c84831c8238fc09c81f3210a1b5a2a9c017003a048c4458117118214740ba801702e6154c079863b09ca123c8e0909a8c77222c45b86d3245a4a322a9c88b1182147429181731f3a18ec45b86d30c0a1ba47418e710dba07cc98444bd89ae2304244932909ea222c3c082d71f363f34438448582f205cc085829286e749ec02382e505be06841b98871111622ec00b801d069a135c091903b0dd61c7c8af85f9090a4c0c45b44858a3a05d400b8173092647042384373a4f60b9411082df034207c400e8017024614740ba817306e63acc26b91bb112a1cc424986a9114247046b94373a4f60b9411082df034207c48a187311f2e30321b8c17502ee0d842db824084430c7c190883483e3220444c8347063e045c28684e111e507b664987ea83971fec649887682bf391c6db81fb1c9d04ee6b19236818747dc93a404783da0d5c061804705fa0b8c368815e808f057c06181ed06b20d5c1ad834105fa147400b801d0a4618dc110884b10d62444023812302ea0dcc170882e808f07640ba817902e620bc17081cb00fa0a2c038804711ae03cc08b848b1ce6399c747813b053607c436c87148443148c0f6835b06ae147431b815f01860d641a08175002e00741b882e1024612142718817105a180c08b8e77043e08847fa4485905a180c08b8e8286e73c7c73d82a11df1011e00b804686e305cc0f682fd018605e4145828d0c7a154c061415f818607b41ab82fd02f205cc40d82e1051a0a2c07985db02161bf2061c0c3102a030c0f6835b105e030c0f68359102e057c06183731031057e06181ed06ae206a061c4bd03da0d5c1ac815f10a60d6c45088370186145c29185f70e5a0cbc0ba81731e7a3c4c37182211f8219ca0afc0c303da0d641ab835b0a3a145c29184bd0c6e17dc32a815f10d2180c7ac83711f11057e32a84e30a2e148c25e85f7090a030c0f683410ee622144248257064e1ba438e81170546087c0af47738a460d6c1ab851d097a18dc3018f890e5b0dc493d4655818607b41ac835b0682221c425886b0656095c0ec87150e3209d407e81611021121606181ed06ae0d6c25e851d0a2e148c31b85f7090a3cea25ec2e724f512160ba8efd002e007415081231d010dce0f683410909030e06181ed06b20d5c1ad834109ae0dcc443884b114221ac19581d904ae1ae4374903a86e712f48bb859f06e514862cf8eff0446088470b437386e6171a25ec1ed06ae1f7437784bd229e21ba25ec7d70dba07b41ab923902c2324c3f8437386e607b2061c0c3034207b41ac835706b60d04422890d11322194440848584ae0c9c21dc6e9229d030e0f68651018616041ad835706b20cbc290843b0bc6221c27192ab1e1d10ee290832f110a121448840c386b60d5c1ac83410186195425e87910a42) (ReplayFast.packedGroup 6 0x416434a8bb901aa186c30a877b042521ae19a92788f17324c8da878a90d30dfc432c3810e55217e7a78db31ea11f2e6f587ca90b70d7416d918490b316647e84853889a1124743484b9d0e3a3c2248e8a9093172c3228e44904314b42b3401180222082408c01110211fc600887f0897b004425e427b802209ea21ec011087905fe008817e897f004425f41a580220692051c0110145211600890e68f4b00443d2482f80223702415c011248120960089298903b004494d45eb802217aa40dc01124a11cb6008872c902f0044685481580222eca3f2c01118491dee008915a8ca300443bd4525802233121d9c01119990dc600891ae86d700447f14177802245420bac011218d05ce0088524803f004400f41698402065a09cc5a90461011e2248f28803704c473d401789ca0eca008c011003604e2008c16902c6011c40e832500362054008824b102e0dc441786512466206a008c047103a05a44158347003620540b9858b104a135c192836b0e623e5c0ae80bd0022005c05980db070601fa0b9c347003620540ba929f095a1f1c1258f970fa6205c2aa8371105d05a6023881d02d2059a023c17702e6011c42283350126083c2c0816120ba1f9200dc1eb003521160bb81732236011a41fc30b096e1a42015c0830055206e1ae881a907b131465f483983f6085a41bc3450bc63eb2416c7d31f2e138c416815a906b3e5c3e99237105b44fc61b4823884a123c2374821a482204240cc325246520462658fe323e91a2e88f92f2837744840dd868a901b171c2ba85c89013063c832480583a600d40e646ad809e020c35647ff84c645f23a1c53f007d1be601b83d10e850eee1dd86f88ff717cc33147f787ae12923f9c2b9055e03c20e4d02d03923b223f8c14122a2489a3f7c4d524511fae4e3892113fe27ec0e5c1cb19251f9e39892748fc7077c82c47e1880a08423efd1bb06461cc43998f970dba3e2c09881488f973cb46eb45eb85b217aa0a2c69f028908060408200857f0c1c15f47c9810220fa071c48f01c51e6e19a924686230d84188479186ae4dca32bc4e326210fc6184865681170fc40454787860a4d3217bc081177508be17b822e8ef70d74668422b867608aa2f5c35d0bd51dce1838d588e7b0c7c7d9472d85b243a2389d3470e2509e604082788da30b747c84657862e384225ec4e9097e1a3a164c2650bb107b692b873083a30d6c34c918c8343077c66e401d816a41f200dc6d1003a006a0bcc5211c72087c788401d866a05dc0b9820d0162007419a92e50b0200840bc817702e60834049905d034207b416a80d903a107b625e880c82f305dc0bc866b06b60c6a0d0c33505c6195a00ec17702e60cd4106809325ca160482e87ef065619dc3e387cf1f2e1cbc00e880d02ca154c404401d866a1a840d082f910121b5c3f8401b8da2006c972833d059205cc108809325ca0cf43f98c7f0dca1f440bb8f8f016a00747e688c10dc21d3445581a111761cf4458401b8e5a1b443b9858102ee05cc373801b0ef6417465b80930f9e08341b7833903da00723bdc17302ee1b9c1a2801b0b02182a3b9c5810da21dcc049905d01621fca3b9c5810da205dc0b9820d067a0ce43f9879310e11cb63b986d102ea05dc0b9877b066a1cb4635477b82e605dc37387f302ea05cc94787d70dd215541b888c48ee71b440bb81730dce006c1918173251e1bea39fc36106351cb606a820c8e3b0d2430546e7867a4dba368c1391029196e39691ba8ca305d40bb8241047e167c9aa450f99fa088c8bb409f8dce48da015c02b013e411a23cc35d05a5007600e887086e717942ef850e859305a498241cb8dba1e0425d401d82d2006c440837308f200743bf87811f2e1b747cd8f8d220603cc2ed8651260221f200ec01d0396176c1649102803b004400e810e839711e419181cb0cb6052a0e5c4790396196e36d8f970ca212ec43e4651884a124c8fa8625094e348c23741cb86460b240e58cb685930b243e841cb897621f493384c90ca2072a23cc86f0646450c39987390e5e196c43b84c907060adc43a887d08f2302232dc32302e62f4c3bc88348ca30f9c960437382d2220400d8885068e0c8c1b98489206905a600d81690c7b0c8c31dc3470c0f0da438a87330bb61b7431e45238bb618ea28ed17b0a050ffe1408f9c86e70c8c0b983690e2a182c840873303f24a3c3284169803605a41d883231d6646ec42f87311f2e1b42164c3230d7e46ea148c69709ce1c02032c2d700c90a1614683ff051505a60b481a10a3a05d400b801d0a4605e4142863f05b2195c17e812505910a1600d83231d6605a40d0828500360c8c44a923312090a160ba82d90e3905a600d832302d20dcc14883490cb61f8c48084db050a49d430587150e6214bc3e9868122ae15c430686071a411c763c382ce8e0b3e5491b465b85220d24291851d0c6a0c8c0ba817902e612bc38a82c50bb6178c079887d05260bf4952429192220c8c37d81730dba3e6c8f38ca31f9a03cc2ed888705220b5c417437380360dcc48288a1270e1cc47cb8cd886e70d2493a87310fa60dcc87288951ed623ba1b9c9011852227200dc3250036203432d881106920dcc7ee880486e7196c408834906e60c94272848f084a0da46318730865b139c196465ba03a20141b984e7064a123c21287052376)) (q (ReplayFast.packedGroup 6 0xe0d1800706ca242c28387fd0346001c3fc890f09d2202c09f84cb0cd61094261850708ee000c318919711ea044427087f5117a0d1c192850c80071fd40d1800706ca242c44d85070916234440588bd0006207c2ed82528007001c0d188bd06ca242c44d81170a0e122c46887f9121e13a4405813f099619ac21284c308ee000c285837d0212042c44182eb10020dac1d2846b213617e402e80690f4a1cf46c88f011c3e087c647480189d2004c1ef8fe721920e2425f47fd890623f23fcc1a3000e0d9448587f5117a141c271889c8feb001c0d181611015103e19e934e86cb001c0d1880b06ca0d1c00381a3081e2264271890e8ebb078c0f08e9e881f001c207884d11f91b1e363929e87d3199c41285c88347068c283848908fa203c40383e9102607443ae87f487d3068c28384870ff220043fe841309aa068c2838489101e0fa42c085c90b861a842cf92e90fe91d761c0837f09ae22da0d1c1a30eba141a41dc32519de440a3b6c61d010e181c32f85af10551d761c0837f09ae1d6c398938109ae21a437484d702c2231c244847d20761db445c888d0e9b1a543de43e987020dfc1f4874d0eb9068e26a838106fe068c73484f68347058441484d507020dfc1aa872b11661f5c37481a30d0120a626a8349064a208e9148d51195d207e2658425103d1d462c08f9e8a0f1d44283481f8922110a3f3c4d31c191d4620587508edb05844614751800e058437ec8bd068e0c941c0837f06d21cc43ad84e111e9103e274800706fa0dfc34a9187010e23d4433859f09c203244348751081d1aee81b824b1acd181e2d980868a0f001c405840b89ae102a110c2211f99102e1c0837f1d510fae26c88f486cb058445e4007800e0d940b288b909ba0fac46388651152120443e876d0de22ff41a8850684a30e041be825087d705941aa800706ca22e426d887e800f123c1b28165000e231c1f588b30816141e1d8885688170d4420543eb82ca0d9400388c707d60cb445643eb82ca0d9443288a9082222ca003c36502ca0e041bf8007115a0fac0b187f509c61d6c36d87c70662141a1f5c16506ca001c456838106fe058c3fa84e30eba1d6c3a686db07d20fac6418c930b02024c41d8873212a207a003c36510ca059445484e507020dfc37e88c31166137c9c4848b0e5610943eb86e9000e09368bb81a3880233f2003c36510ca0004003850b06fa34dc7ad83f507e63fbc6f48f711e0e068c37f8f2b0e2207e4126460187b605ca291d0d523cd125e09891e688ab0e041be845486cb222c432836502c61fe41a388bb06460da4466873308a73e6c36e91e70a46328a1b2c365068e222c0b188010646122c443860711e10d9644583650916114c24786550d3622ac44b445382c6235a1b2c88b0916125c19184530c020ec434d86bb0c9e0d9235dc8bb11150d96270834706fa0dfc4308dc901921bb47cb86bb0e62103c1b2859f04964cdc4214601910e241c458865488a713841a3888b08a64e243f38f970fa605740ad9177186e02f4088859f0bf21d9c2fc8861105218023b3c4e51045125e3b388a1098a125c475888b0ece22841a3845311be22ae27288aa914311dc3b3848f1141222e3b3888b11d22384489832d1116219446a85010caa240c469888691171274262888511162262450c88711bd22061d583ad0a22002c1c8486d8d360eac7fc88a08ecf1d9c273869b110244b2426c4dd10fd114e23f84528ecf21941c0837f11c2236447d83471116058c208840b0fee1d74409886d0dca1d346418c9318fe0fa43b3884c91c3138c44c488987020dfc44448d38902122c4814881891e2204469890708ee221a421c8871085234e247816308ee234c46bc887100d234e24784e70a02461c23b888710c20d14464d2530c1509464348250914316cc9bb489782c6204a444c4e30eb518063008603112d22062478363110120a69358828910f137443e902f2601102e064840a8ecf024c82d88888c030d24229c38106fa136c300845321c91156434876708a9102e1be837f09c2102c0ae48819102138c1c0837f1172058c403918124e92206271835510ff0464462486591922194450849b098a140c27389070232133c4628347110d219646488d3022e046444b84e31142126c262850311e221944308881096e12d41c0837f0eb61b6c649838310fe237c7d28c831085234e2718355118923264508654918b0e041bf84a50de2056a460c4e30d0522ee26e930109061bac7ea887c91431a6c44588a091630cc4351863b118d228e0858f9c9143059434d88a11146058c4588812916f1d6c45348b1864a126c27e8eb3100e22ae2128c63114f1cc49c048a39142058c3fa48a189360e041bf83310eb61cac36d87310f8e1ba48f38c930cea40ec07985db1142228c08c91bb1f3a22e2451d23702b60d1c46348a181e6228491b88891ef6228a450c131025e0de41be8f43079a36523fec3830ff922761c0837f0eb61cac3e387d72206191461b4899864a0e041bf88958eb64e12445c4e109c623ea443c165118d221627386970a0522060b1880690fb0e041be811908a921961bf887d09c2219243ec6e91b9121de199906e804f157401348758bda05ca438c48916a907fe68e810b0676488c0ff828a8eef077c17f8263041e1ddc7dd486f9f2e1f4c287461b83be) (q (ReplayFast.packedGroup 6 0x2c1a521c4e909da135c27b877f0f023e5c7cd8a430f7a43f4318835f06a2372446c815b168e02f4088903714721a545aa8fcd15a63afc4698e6b175b036c5d5c0b102cd290e26b84f70efe3e5c81d8a1a94330ce49478a190065286e6e48b0891f70d4447d4a1983060bba504c99f14d62f4c5ca4a01948225dc5e98b4e93cf38c4784821f1e5d278e19c803293bf29745e9899093bb1e2435f83452591146e2699273112e1e0451f8f871431063e7cd8cb70b024a3c0bb8339031e146a4eac7250ec5274e4ba8fcd1299130619084c08d770c9435d49cb82ee084a113c227054513c624484d509e127265aa8b57161221c48cf49c7951e281c54684d3112d22462f892ec8eef354491445f1a3c617c40b9449183be1dda01ac491219100ce7cd8890806300d401987a9006126fe5f290e1057211c2448d0bf112126f61d186210ac512f62d784bc82f305e477f49b59606381c4cf49b3890e122454f440d89a6103225ec35b097926c681d8a868eef06cc3bb91c5063526be81d8b1a84d32c4c5b98bc516e90616007818504d126ae0318fe88eef09940da877684f309e410649a58cd6315a489c6d71361244627490fc921f4ca4592490d8426170c0f19348885710ac4a3446d80ba018484d442b9f9a24da164c42b059107060e0846c8fff047c3ff42c98c560b22485c1cf26763faa0b5c16b08851e1627487850f424aca484c1df066a432c7e849078b8e20342de45218a4240921d4c3a900be158a482c2130a720832481c1b30242447213ac25701fa09d2480c82b11d123f62448b6291f7032446c48f9806e0f4a47ac4e9230d23ce836847291e30b9480948ef884a11ac03590c891d712245ca48e98926187434a865e84a313a412848e789261094274861d0d521a5414f8fa708d5238e7cb88a691c300dc77248df8282485239fc66b03be1cfa46cc4d7257502362bd808c91af048408f801e8a3741dc109426984d2146c87b48d5867a04fc18d904303be16f23aac4a90ea9234e12e82d291a302048db48cd86920d4c8f648c795b63f345b140a18142130a462c42b0bb1230e00c842d1d3d18de1f0851f0a3218da45ec06108e122ee2db8d749173324c57d48b7902e2ee2459ce050efd22c629285c488f306d423c48ad822e2c7a455c263003d170662985b706c21a542e0868d0c2a1dea454c35d22d91ab6356894291430b042eb922a8b1b14bc2c6489d8652052a44dcf970ebf37245a8458d8ebe163244cc69d230d1ac63588762912f13dc44acfd9206d224636e8f92911b137c91447b586920d0c59945e78bce1ed43b0488b8cda405a444c5cb0f47184c3b8c7710ec11d7e3d1875e8d5b26647e9898c8007000c356437380060dca004c00300111ace00186b28ebf000c3af476380061d8a443c00321f11d8600187608d4f000c35346b180061ac2441c003205521fe0d4887d97c221e606b81d290e72ad46e48b9890d312843344867866a0dfa432d03b164d21862cc85c88173166405c904a8cfb3e6c2ed86708aa3169433e85510811215e05c907c909b298c5e98b8c908f12245cc44ab894612aa421c80b132d207e3bf87810fa63e6c34086771027167c5de480f8d4244123c6c003065e1dfc3c087d31f3645dc61b930b0cee172c2a5852f0b0a1e32405cfcd12a5201e12e8c328dc70b54371480189c22e5a3fed1b30aa51ad624486b48eef1dec3bb421b8dd21bac35c871f04351fe626a841307ae372406485a91fe51fd6954903a850b0ce40c1825d05091e9604e8d5120451ad635a8fcc8e97097416a92e68e7b40dc7ec92728dfb0d1c1258f991b911b8e199825d0d2330cc1f546458d424da42e48eeb0b8e155c3bd452384ba0b5c853450b83be0d747d291691aa61e1c0da877a894b1b6c3e3934b196d102e17e8e0487d71ba43eb8c37246e0e062fc811126d90dfe35082f8800f1b6c3bf87c718fe452c27b4003800e102c001837f0702001c26b874b0f9e0fac37184a487d7001c26b80f307d51296001833100060dfc1c0800709ae1d2c3e790bf0006001c26b837f07021294372814b012611dc255874b0f9e405465b8003000e135c1bf8381094a1b940a588690f0213dc1f3850b115a148c1a688911ef6324c43c45238006001c26b837f07021294372814902622312285c37f0702001c26b88948a0f13a417e83030d22469c25e44558b3e171a1bec82b0cc1068e310861702e5001e00386fd000e068c487800307020dfc47a84df08aa238c1be84a50db61bc46e4914f1926320c433889b1106211c22dc2d50071115600381a3121e23d426f800307020dfc22a80f301fa220c199837d094a1b6c3788c7f19fa37248a78093017a219c44d885924d20b5412e923501b5115600381a3121e23d426f83eb80060e041bf852286fb001c0d18889121d0d962158e0a84a318c418841a3800e23d400381a3117a000c198838106fe138444a41a3800e0e041bf81a31216074434c88fd09ba1cac37488f519b2372444d916310cd068e001800707020dfc0d188fd09060df444d88f509b21d6c1b282510db604442fc936d1926220a1bec007034623f4241860507d609421b2c00306fe0e043ad87c706620d9422a86450ce90d961c0837d06fe116a0d1c00709d223d41b286f103450d961bf838109c212920d1c0070d3a461c47a8dc910cd) (ReplayFast.packedGroup 6 0x1dfc7cb8353246e04442388fef06f220b2444c08702c22222502cba11f9a2bda444ca0509f21e043bf8f97010e1a746e48a45111213e43bf8781148a0d4446c8f971b921f4c1ab917704520de417d426f89f21e0436e877f0662479c993872301be172c137825a968f40dc4ef8fcd143d0bee397877f1c0a095417d833106562542522cf9706ae1a7419982d51489272e16682cf061e098c13281b1035e272a444c9b511123ce457b4a4584ba38146198888940b021c34e8161010e0de40438a0509f21e044a489bf1c0e0ccc53e4a0589f21e047cd877f010e0d5c702825d140710ac46a8ffd251d272e3bd89ca91ab13e43c086dd11a926fe7cd8abd129240dc7e68a15006629f2473d32911cd15fe2bf83e0934b156c76f48e989f21dfc7cb8dc906a24ca4116896123522b12473c9391906281246ace071906280a2a8c86f1e5d034e27c877f0e9e1f4c26a855106aa45dc61b80d31d5216842e7811313a91fa63f48e07109d23464b48c83146522be086801e8383070423548899b92264a282c3530a0a171a443cba10912135c99484f5165a1e0475786dd02c22bdc649899290ef1ddc4a48eaf1c0e29f2434c9932652381c5968eaf15ed15fe2bf831a9047134c93947ef9ee63cac1118e2c8eef4ca454447158eae2e521d4c62107510616005818482d314e40b441b9937e06e225ec69d09791036209840c84eb0ca413a42898512234237cc69f10d11aee296818083ff0c3c0ff468986ae21da2a7c5570d1114360ef8be08837071c37c4203838e080a032c35d00c906961ae81a4856f0cc415b430d861a153a185c3230e29063e1a3850c80770c2c01d4087831e106c04386bb15462d941a284870def135c9bf46bb9046063e043818f082e106c2098a99068a1bdc19286bb148a239c5ba8c3b26f24a7c309858112f202c47fe82108eaf0c9426b827688371ddc1da8087031e222455188db068a135c1928277170e126420d89010eae2e2461d9233253e440c58e852f0c4a1b0457385df0fde169c2d1888691131ddc411c08709a622241a388af12020c944118aa8915f021c1a38dc927121ba47cb8f9b0e624c5c260890115de295c5e189ec9113134c1a387df25d62a9a3efc8e31b9117c624485f08f9b2aa447580c923991dde37b8499010e063c20989010c0e184c3bb920310520c941a384d715622bdc35d86c714be14342c080b1067a044448685c30f0e084c238830f06120e8c46a4777864a135c4a0899318761ddc94f476d8eee1b1a37bc18f010e104c27686f70eda1a94192834709ae104c13b8aaf174230ec3dbd253253d1db6192813f068e135c13b8aaf0d762974058833d084a132c68e89a515ea10247f886c68def104c30384891322184e19287de8c0f135c2f8c34726fd09de244931c84b30c8c914422786464c72043c18f010e05f60be8b47082a2cea0bec41708262cf2043c18f010e17c40be8a8d168e4e244808b4e82fb021c26b8413151e0d4445784990c8211143038b5724062b4c195876d044e2c2431286f70f8e1f347cb87d30e32056c67e9177186e04540898131017e08a42d185a70e46096430987b7110e220c2f2817d04ed1bde569832b206e19dc33a8a390b02176c05882110dee1012113c351229e045c12b86e90dd6429435c871f044d1db61a884f526524c3c81187810b46169c7cd8bc68c0f1a543b645f1977e104c5aa85530f023e6c7e6903715a6401451c4087911212640438a8d168e25b46e486e90dba324c56885f311d24e245a740879112190426b844508262a3c4b783510662021c5ab87a50ed21f5c3749177186e056c81d85a30b4e17e40988b0923ce1b047e38bc6810f1a5430e80870c0e1ef432f85af161217c408b8ad3179703f4992488991122efe5468b47169a290e1a88a07819212248e64889882625bc5aa85530a670cc4299878090ab122481144f388aa408a116c4d701a613cc08b877f045a2caa3d1cc8314810db62c185871111063e521836d031e111454b84d7151a21541aa902517da13dc2a5877f0f023e5c36e8f9b2076056c08a8113112e281c5df8641179224ec9018a6f065619dc33a85830f452f2665185cb17792efe42a8a97152a17ec7e68a6f177a401449d4bbd98fe32dc04c80970b06161c358436d977a2efc26a84f70efe1e2435f836c97874a7c881818305ca2f225dfcbbd068a2efc0c784d7257a13dc064877f0f021e247cb8f9b0d7e40ec26093170f7e2f0c57b8a5f175e27d25e1c921126a25a44ac910303060b9412e833923c92ef626b8bbf0c82111427b877f0f023e5c3e98f9b177a0d4c8128bed1fa6168c2d3903b17862f1e4578b4715a60cac33b86750f47161c2ef87a297872efc5de84d709ee1dfc7cb9237022240ec1a98bed0bf21f4c7e9878114360b6412e8ebf05fa30cc901896e86db21bc1b64bbf9486063c26b84f70efe2ef443784ed0d4a3cba5dec18f09ae13dc3bf8f971b922d5a5ddc7ff01452ed63de8b1c831f063c521c4d7270613da480c695010e181c2d7890088eb01f41e9440983c2078c1f0418f89d2290c54684d709ee225c3bf8781140e3e5c3a78f9b207629fc3de90fd0c62167c34a8a8f152a0f5c7e6875b081229bc210839308ea048408f818f02ee347449d4bb389ae13dc3bf8f9717621e047cd903b145340dc5144bb1a076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ac26b890f09ea1e047cd8fcd15de0ccc0b082d504ba30cc4c5443ba4a632da1d1c2dd05f21894331831d1dcd06ee26a8b87178a2c7475781610c41021e0dd808707462a8c269864508e21a8427986a10aa23abc0b086db082f29cc649893e8747105c197808703760e8c21d81d117121a843e6443b8746105c1978087037610ec33e869d0f9b372490d85c88747105c197808703760e8c35087a51fa61f5c7cd92530ced1e9635087a509de2c723d2c6a10aa23abc0b086db15ce324c4c1467d86a21f32310c983189a2b9a20bc1bb010e105c5518a0b09a61884322caa903a21a7455387bd09124ca4540462188e21a8443384f3950213be08b8455214911c6553848909ea467c3bf878115023e5c3e98f9b246e30dc7e681110bf24db45394417810e06ec20b847103a21a845c48a5709a6219c592903b0dd23e6c2e48581196e05844c54471882e021c0dd8351087637243e686e909d2058434e8c11097a3e6c2e485810b2e32dc495443b970e2e24244869d26522ed220bc35309aa19ec04381bb07461a8420b84990b8e1724483859f0b021884340865f0cfa1f5a20bd38916ca293c243886726522c721d1c35327122e1c2448bc50aa64c3c13e8b1d0f0217e40888f9b26da3f3457342fb85ba4da20ddc087074607ac0dd841305f60744350843a85f707ac17d90370f9e1cbc3d242fb82c20bea1d1c4ef0376021c1d18413156207440b08aaf091220b21d1c08709de06ec2098417141a2a64238849902c20e8a238c41309aa2abc24484f50f021da423844ef8376021c27784f30826105c0e88b7514be126432282e713e913ce1a98087037613bc0b080870d4207440dd8413082e13cc23b83a308771724298890687471a840e888670876171c2e489070b3e20741d192e3214910ee4bc8b130ed210ea3b8c69d0f7913be3b881610fd21224277841313221da43748ba10d3a40ec3de8b2a8fd31fa4416c41309ae13d43c08f9b0ed23f344c989512652312c4b047e9882626443b487810f4b135c27a477182c21e94244841313220d4c26a84130ed21f5c374867f0d0248dc81d8b2b11ee17e42a585a3022204c49b68ee915ea17942e5877110911e9626a841309ea1e043b484d509ea1e047cd877f0fa626447798fcd261e17e496e811112c24db44a84505a06e2852238c16112810bee24489de84d340dc9948a2c837709a404384d709ee1dfc3c087d31f3606ec17d81d10d4217242e3858102c2167c8bb8cb712910bee17d81bb09ae13dc3bf8f9708e2141434e87bd0f4914162448abc88e30bec23b81bb09ae13dc3bf87d31f2e48dc61b81110bf211c428287a589ae12244d8450582c21dfc3e98c370bf23e5c91b811126da45dc2cf87811f361b742158c830b8e0d5c3e98c370bf23e5c91b811106aa0ddc1bc882d17ca272c7a88a1285f70bec0dd84d70a0a1d540b0869d0f7a1fa23aac4f70f023e6c55e88970eee3f3450a8a7d066a0b540b089be8a0b06ec5e784d709ee1dfc3e98c370bf23e5c91b811106aa06ec3c0936d02c23e6c21583310f4906ee26b84f70efe3e5c1a88dc911b202f40dd85050eaa0744350890713ce1e162ad85c68eab11dc21285210d3a1ef43c2452189122e82282c4d709ee1dfc437850506f23c5a0ddc1bb05f712643508f7883770d4446c80bd05f613a434e8c11097a279c3de81bb11d21724170929085f70bec29089b5110d14860b084d709ee1dfc7cb8dc90f0214845228eae8a433e6c50242fb89ae13dc3bf8f9706a2056c08888d91b921f4c1168c3722ee14141ab85f9045205841bc936d05f509a604382690a42074426b84f70efe1e047cb8f9b0eaa40dc81d8a1510ce2a223aac4d709ee1e043bf8f970d420d545f692370bf204442a888e708ee1d5415b888891cf1a842498f78911305848a789388aa30d5c16e82f905fe3812290c08704d214842a8486989ae121c4d7452183a21a8423b835111b20324290848716e91546043816109f21dfc7cb8dc9010e09a435081d110d213e43bf886f09263cd2134c087111215444d988e7084a11dc1a888d9017a0324134878586b61e144f348e788ee1ef497a852189aa0d4c5f684f711b217e43bf80bd1f2e148491b88779fde4b8a2a8c889010e15444e681610fd31fa419984f90f021b745e3887709d232948f784bd05c2239c0c8928f12291fa63f484f90f023e6c2748ca502c212f42158a0311a91fa63f48776939b154444489cd010d2f562cb8d3e9407165c2e449cd91d20ccc44391ef05c213e43bf8f971b924ca44e64887845a13e43bf8f971b92221a474c16111d1154627c87811f3622240438eaf02c2280c3de84f90efe3e5c6e4888709f215443bf4889810e1a744448bd513664bd41a990250b5209a6243826897ab2224043869d136a1ddc4da8bcf82c22f1e27c877f1f2e48dc67e804f06aa408c5f8854b0f023e6c36e9329022621445e489388fd3058427c877f1f2e48dc67e804f06aa408c5f8854b0f023e6c36e842b0fd2044c5e449b589f21e047cd869d045a05841bb8379136a2f0c36e8033265223425e1d32912d12efe5048033133d26d699489b51f9a2b32116c35111b2031427c877f1f2e372496e87811f361b7498790230a964ca41168113112617ec5de816112c12226043869d111211dc4d992f509aa0d4c5f684f70bf2) (ReplayFast.packedGroup 6 0x179a447ca55178a28aa278c35509aa13cc2788489178a21548e684f50f1b223c200878c8d23077c26a835925061dfc27a848924aa262212dc4d511a20ccc12e825b05aa13d424486911311234647e84d50432236c279848911a213d246dc6db1f2e1f4c67e91770802236a47ec4d50e1a116c36d877f25f613ca069c16101a6021c07386a1137213e447e898b15de135c8cc48fd89aa13dc3bf87811f2e1b742a8903b0e572b0c649895e81a7039c04384f901a611c2279c98919262bb2278c4f31255034e4c184d50432111427b877f0f023e5c3e98f9b0e5613c481d8cfd22ee223c591878d261612242f0840301a51cae26a84f70f023e6c3bf87d31f2e0d644c18219088a23f446d8355250648dc67e9177186e075c08985a50b42100c39585cf065e19dc391858902e227524c1c4d506b2077c27b8905a5061dfa278ca5509e228aa46dcb8711b6293c3c6855291a323443bf425b84b61dfa47ec7811f361dfc52a8fcd24ae0b5450e46838b3e16c4341882b253923de210875a831306240ea48e980fa036a473c78110451d4626a834904ed04260848751113105660d4918b059604440ac82be91a30de492b48c786ba41ba455c5b50b8d21c619e81df01622412424c1df0dcd080635488ef1186048a0dbc35d027e0cf40ef80b10dce3eec1cd81b7040120b6084875182061cb606680cf003d10360d4909117c106de05b80cd019e22aa073c84901ce021c0db840d068e135c396875124e620a443847519176135c3bf87811f2e3e6c81d882d206e4a7c3a88a32905b1dfc7cb83470f121afc98b84d72076480c562841326411cb61a384d70c4a1cb4939882d10e322ec9018af70d8e16042c58f9f14bd12460408490905b0d1c901888710e21cc43e39317206e287a396c34709ae1dfc3c48f970d7e3e2c0ae9317022202f4419839b214646ea206c4d7081a49cc416872d118e16042c58f9f1471231e9018b0915a640ec1958f80905b22ec5ab472d90e2221c51c87c7206d103626b877f0f023e5c7cd903b081a28a47cf85810cee0cac9018abe881b1e047cd877f117604fc206872d05b2495c290d037148110363c08f9b1176103456d9037065629043a88676881b221c3bf41b7881a0d1c26b884901ce021c2908251036e13d49398489105a2caa0dbc5b7068e135c3bf87891f2e1afc81d8f8b02ba4c5c08880bd22a606dc1214521881a0d1c26b8849010e231c46885210efe3e5c81d92eb16712346073840d09da1a9426b832510271dcc40992288ee70d1c65741b791a2347412f80a3035606dc1778773244523461a384d7064a09dc56548c7868e135c46385210efe1e047cb8f9b02ba02f41cd92eb206e29aa1cdc35d027e0cf40ef80b11f3e222c482839a918f0d1c26b88870e621dfc3e3931709ea49cc2448871118e148c4f948c7a06e2892438c13f067a077c7cf92890a16311c373440d89ae21240738087081a13a418882510c4e18b4438877f0f023e5c7cd903b145222263bd8f9e881b021c26b884901ce103429088fd0f024ca47cd8889162122661ae8243234206cc1b5488986ba04fc46390371482077c60782890dcd103604384d71092039c438877f0f023e5c7cd903b110e1034514487189ae13d49398870910f0d742658f970fa64a0c2aa830103ca06cc1b58bbb02a9103604381df0dce3e7c058833d09ae3474623840d110e49cc4e448878efe1e047cb8f9b20762c3c7e68abe9093039c89d483385b237d2416c3251a75207626b877f0f021e247cb86bf20764e040ef8b1112b64a0c17e8fc48f471b744bb8c931f8a0ce456d474f8f4625da206c4d704a24a24943850d0a42167c05e877f0f021d3c7cd840d1409039e0b080e68fd31dfc3c08f970dba40ec6498c83142d1ca63c092cd0e511f363bf87811f2e1b7481d88d08a4313d49398520800f0cc400342fb9926320c5134193822e0d345e540e781ce021c0e887cd0fce1a840e884d70fd213d4939899306b211dc17d892d12c240dc19781928fd31dfc3c08f971f3640ec81b89250aa224d23f3c35903be219c35084d70fce1dfc939899309de25823f3cf97250640ec4b447cd83a2160c5e986a11372074426b872909ea13dc93984770ed21ba481d82fb14591ca63bf87811f2e1b7481d8c93144e154450b4583866a219c7e286e90f02135c92a903b24e62cb2073c08701ce13e6274889881cf021c22280e7091213e42c143e589120f922c3c1150226152c5e44583891208640ee83e58cc613548cf84f50efe1e047cd90371f9a2494491825b85aa495a0eec48917a60cc48d4858723520cc45e9848909ae154c994877f0f021b747cd8c7f0292328c65b809707ca03cc07a85db0bba160c754872908463dec0ee825b14660d5439144f9866a13e43bf87811f363f147e6867d83be0d649418bc308b62562073c08706b2111433e8a0901ce277a2c3ca27143e20cc04e83d70826161c06944f989ea13e426a882c84df077c137899312a24a0c926426f9f8a1e042a940e789aa0f5c2099273112e1dfc3c089331f2e1f4c36e8f9b23460cc414e8355250648dc61b814919461734073842303ae04c4137467d89ae0cd41ac867d24e6264492a8ba08cfb077c3bf87811f8a4a0c4cf466393261f9c49a464589320bea310c2dd059913ce6498a1c85f7189417d4471972a)) (q (ReplayFast.packedGroup 6 0x3c9c5988baf139d125e3b4899686db001c043836d08f711f498f436d86da104c578834909aa0c7c3b6436d8692135497884f725d2152c3c087891f361afc93f887b064a4bac793867706da19d21f2c3490ed90dce23e927085f740ec54140bf94ee45644a14033a06e2962003c087000e00cc0b0919d05f611f427a87811f36058405f8f9f0b0219dc179930285f705848ce816105f628ec0b0827b84f6225a17dc1b705632c2c08b8c4504f7104c5a8426da06e28e205fc2010a4100ce043803306e6080454887f916a100ce0b08006805f40dc5318fcd1441001e043802f0066001c05f80870fce09b423e82010cc509b63f38496800f09b4003827b09761dfc3c08f970dba4dac3a7427b97a628ea003c00709761dfc3c0881d0e1a1e8a003d19d16ba001c7cb870d229e2c2a136c6a11372135c2c1826d0e5212ea136c26d09ae1a844dc827b0fd214cc27b427b89ae0ac49398bd314b100ce0178087006602fc13d8999133e11f41f2847b0efe088433e427b89ae09ec10083e5132d09ee1ac81df04022634941877f24e507766a98524806700bc276816709ae00cc25d82010f021b740ee82fb134e1f32137c3330f5d077619a8fc48067021c26b821900662e9c2448c4d04f62bf422d81dc8067021c10c803303ba2132019c35909ae077c01980c50912241427a403386b20cd426b845b006649cc1378b9880673f143c0402f810e00bc0194523912e249224bc999131a24bc26a873c817f25dc1008970806700cc10080be806726644a187f9131900be0438033005d0dce54b817d16b900ce26b8373092e00cc23e817d0eed00ce26b80331665125e24b84bb0f021b74649930302fa0d0454b880f14f9125e5ae886704d90dce1008373092e2c2c8eb8006892f148c24b84f70d4214ce3b487d708aa45da24bc7810dba1dfc7cb8497246d148e27a877f1f2e40ec54184f50efe1f4c7e985059f2e21921b9c4ed056213dc27a847702ce1a8416e87690fae199c2fc8c3685631dfc3c086dd1926320c1588a3b15aa0b644f142b18d421542116c7d30d5906ee0be8a96805f021c01781bb09ae08b424484f50efe1f4c5e1919f127246e44b1422d928e05f44cb41bb810e00bc26b822d037612243bb817d04f74ca4599422d84f612248cf84f50f0247e45858a830ed208b213dc201018b2cc4019d03b1f2e001a017c087005e0314019426d97a62992062c4d7018a282424484f50efe1e047cb86dd1f36320c28292b514c90316136848909ea1dfc3c087d30dba3e6c8fc8c830912283c4208355239a09f461b80c5022617fc5e4426d909a080625d877f1f2e4daa017c087005e00ce0198999017f05f44a4403386aa4c0c4cb89711286154c244930f25ba1e042fc81111f364db4421402f810e135c0178033017e06ee55e8ba702fb0d449814033810e135c01784f70efe1e047cb86dd192605f4244803316ba4ad454b403389ae13dc3c086dd19260cd43aa8351260600cc57e417d96062d8c19c82d5177d00ce16a8032805f05f401780bf891214cc27a402f82fa0d549818ab516b623fc0dd800706621f5c374878107d630dc8bb923702ba13d457d88b90a96168c0898115017e08a409981310dc21b943918ee90fa209b41b9914b005e1aca0bec355260613dc5f690250efe1e042fc854b1f2e1b747cd9237192604440898115037617ec0be936d116a2f220ddc6dd11722d6c0d2c2d513c505f643d8bbc81a71cc4252920e810f034c0dd808702fa35d42dc81a50c3a13a4335813f0996124c10041a58c3a35d4274842509261aa440d846b11de1aac1c48665056209ea0bec52301ce05f419281a5068e2c94144c4d71a750696414817c820f18941ae813f06760b640d2825d23c620cc48190ed02e6047c2f59207020e007c14681e50511148e069862501ce05f419280870376148c26b818f02224d144f64523910e229a279c1e50602132c0aa8899019e0daa12dc5810ee5034e073817d09e6034c043852304b60d1c2db85c30b0232ba2c2c3471a75148e26a8349064a4bac69d8b2289e705f406980e7010e0944192825b0ea205f40dd80e7010e221c398927f15da148c4f5417d810e039c06984f30376135c0be8b071762045c3748f9b24062b4445d8b4f214a0cac2cf8c750ced05f645d81b7169e28dc197862509ae221c3bf87c709ee19dc0be85810b860e2492e852489e7034c0738b4d091213c404380d301ce2d340dd8251169e221c3bf855289e34ca458344ef8646135c1a38613263911c60f887d687470c84191892a85f34a4c06d429d91d6243a12dcb4f068e1c520ddd13b01a7058404384f901ce096c4c581bb13722bbc64986db1f2e034c26b903b164a19145b684151711096e04381bb01a61a8412d89b906b2039c3d282f908ee0a74277895e853b0d5426a833107460a743e3843a87472b0c64985c711561b6c3e9868285f30d549bd91cc84b706ec350808706b20be416e862505fe0b3408883550aa209f43e38477074506ee07381bb010e13e423841bb8376034c04380e709e106ee043825b1d5e034c07381bb04321a441aa88db09e612249b3885484b7034c04380e704b613c61ac82190d22236c278826b111e0d5410c858509122f1442a85530f1a47322c2c32f11ca2624591829d022e1f1c8548cb72616183c304852f0b0a) (q (ReplayFast.packedGroup 6 0x1c100834909aa2374574832524fe1b1c98e9229031e1cc439c8571090e04c47cb87d30e5e20ec0ae92ef09ee17942ef854b08021a9c80d4381869213541c0841388fa4dfa1c0cdb917190cde0038381169e001c19b8aef04de021c0038b8f09761e047cd847d121e4c0c12e82d505e63aac33a4337810e001c5c7833704422e5219bc6a104de0cdc0438007171e11f4487817d05ba491c554438184de001c043820106fb05845a4426f84de001c043832509de26144c584d108fa0d2498e429d8d421b943e8843a84df0df4003826f0976104c3bf87811f2e1b7464983810539108616c8806870312ec3bf8f9726d605f45a789b915510a769b58aee84df0df4003842104de080414e426f800e0e04209826f1d5d10861008b4e84df097425d878109da09bc35244138402262a1c0c4bb0f021b743bf8f9726d6262c6498aee86fb021c26b8007171e26145a48087000e0df45c686a107022ba4757833305c6441458f83071dc61b5a1c0c355192603f436d93250aa222b21bec3550912467c6268bf104fa2c7c1c08ae8856303f4905427b866a47ba13bc82f02a90666415819884db135c0c94199893e197a0c2c5af0b660df2095d0590f1e45e2017c6ef0fba4872003c12b005e001c34a938104f61cca095c02f010e04ac0c284d108fa225427a41858642135c0c2834704ed061639e8b98825704ac01780871df6061453184d70be104ae0958583005d0616268847a825709b40178007010e135c0c287390e5e04aa0c2c4d7067a04fc33584130842077c1b0884910e206dc158873f0b6e445c1209059030a06642e988a1035a033400f842f111110861a392eb1569104e1a2931708422bec209852088430d143ab441393f206bc57d437385ae451a159c5b302e509ee7cd87b684db47c4017426993ba13d2062c48716dd02fe34a85b70b82403c82f402f818a00bc05f913b010e001c134847d09a213d43c08f9b04f6134423e84f50f023e6c3bf8f97067604fc888826d07ae104c0be8ca7138e02f475485b703ca10841219191036620bc68e81ff0fe6028a134ca3b09ae40dc3e387cf1f2e1cbc81d812b1ad62c2a062c02f017e031400380870d3a11f426884f50f023e6c625812704d2104c08c8e9a818b00bc05f8007010e058462584d7018a49cc3bf87811f2e3e6c81d9037145d09ee9948a28805f09ec05f802f02c2134423e84f50f023e6c003826d08262ecc0be82b3201e16dc4e342b38826146a13dc0bf005e05840438a3b09ae09ea017c4ed02ce02fc0038087005e134423e84f50f023e6c15987e904d2104c994852285671a7415982fb85ba1b4430f900f0ab616bc1be42b389a211f427a87811f361dfc3b28f97056616dc5dc85f9168e04646538459017a101c12182c71d410ace268847d09ea1e047cd82b3082605f446a842a8567134423e84f50f023e6c5a3402f89ae00bc159882301890ace3bf87e91f2e1b5c4b140c594b22f4c4c6402f89ae1a7401782dd0c3e2ee424b8667018a2f8a017c12b0f023e6c017412b9046211c27a40c58efe1e047cb86dd0c2502fe0959005017e04ac062913a856319ac1b08f3703be0ce482c9117019a1fc40bb91d91ae103160b08007010e0bec0628007067247bc170847d09a213d43bf8f9702fa244a062c007010e0bec003808706b6203c26b82b1091203144cb42b1a6522a0c593841311f504ae05f8007010e04ac15982b10c1202c4268847d09ea1e0c36c877f1f2e0cf4265815501e6384c50d8a7e85670acc268847d09ea1e0436e9329157e324c4ad412b8256001c04382fb83be0cd41ad866b0b6e1a74810883f0d1a186c450873e8257058405f8087025611f426884f50f061b6423e817d26520dcc49c80fd14d904ae0b084d7025649cc5938af1131a2aac1a58117179504ae3bf87811f2e1b7430982fa817f02fc802913b017e312c00340bf817e06dc05f8007010e04ac159860988fa134427a877f1f2e1f8c05e8ca68567182436e88e716a104ae05f800703be0cd433585b70d3a47bc98d883f056502fe0038087017e0584307833d0162191430f84d108fa13d43c186d90d2a04ac0aa80f306e519160be8a6f04422a52307ca9109ae183c44d877e817f001c04380be8bd71a548b840bf817e198c2f586448cc7134423e84f50f061b640be837314de03f449d464582fa0cd434e926d09a211f427a87811f3610ac202928e817f02fc26b860f89ea49cc4238b510bd70cd498c40bf8efe1e047cb86dd0c120cd498c80bf0826183a05fc4d70bd6122405f86139b92183e4c68c9315e118264b88c9315a917ae45c899684ff07944634033868e4c5a003c5eb0066001c043827f0c12160c53283210f6a0a24599427f8bd600cc00380870c1209fc2c18a6509ae0c841a3827717ea2e9a13fc087000e00cc2f585830c12299457e834704fe4c5a304c5830162135c1a386091a3a2bf20d7c0b105ae060c7d587a903c220bc03a81af2299182698b87390e5e49cc5cd45eb8066001c043858309de26622c1c4d108fa11ee27a877f1f2e4c02019c00708f600ca299c30f06020a3a1b6c6af0ec100ce1b68007010e13549be87330e723e6c39792730065125e5078bd312850db61b68007010e11ec26a937d0e621ccc39c87d30e5e4bbc60c84f7200a11dc2fc8db9092e1da4478891c8a43) (ReplayFast.packedGroup 6 0xd6c34e8c4b220a14143b680a28a0b0d4426b84f5239a1dfc06485048f1f05843d4400787c6001a073c78f07c6039a3c7c26d0f52021c0b0878f0f5e163424484870f424e241c18b808f5f0b8c35085f3092619a22c6c35109ae473427a932901921dfc3c08f9b0f5e2cac4b08b2d112603946518def261e172c2d185a70b191ebe199835704ba0b547028c3313251e861c18b7281cb0cbc072478f810e1a743e6478d8eae12f23b0c3330f691abe3d081c081cb07641a884d709ea09f48cf8bf1204602743bf85ff0bf6168c2c487230ec20394357429b853608ca14ccfd30fae1f6c3ee870b0dde0a623a5d3891679181e9c48b6287d30c2417e90408463372437486dd269608c2136c60707d21d2c350826d14ee11f4100932914fa0bec536426d87d2181c136874b09ae058449b84c907060adc3c78a708e970fa4136860709da29ec2a987810e96058425589368e970fa453d86070aa61e0436e877f1f2e12249948a6d09ae213c222877114fa0d5442a8bf1246e33f42fd8115022629d406084031d52058449b91e7084603ec359460787d229bc1368607090e0e0c53843e98e961ea405187b707d205843c684d709ea4ca43bf87af1f2e2a0c9b58a8887d3028c35082e30fc611dc1f447e382c2135c35082e3066613d499487810f5e24e43f0cc33060e44123dbc74b23961ea23d7c7810efe0b8c199835704ba108470289488e971ea43a5848902c20ccc3d787b709ae4ca427a877f0f023e5c3e986dd1f36246c544885119fa48dc8bb8c3718fe479c6518cb70106045408985710bf617fc01485e10d611ede3db894906ae097416a88b30aa51ebe24480a302c213b434e8c4b0f5e135c27a878109561f368ba838d09791ebe99489388e97028c3d78161128e135c199932909ea1d2c54347b792722f144a447b585c247ba3d7c38313651ea6051906722751e960e6880521151e8e3c084ab89921b747cd91e718fe328c2558cb68b1b135427a87811f36408c198809d0cea27f42c6478f8f02121c27a44ab812603cc2ed858107f20e0c255478d88fa121c1c18a9a8f072e6c20a8b7a8eef135426989928edb0e0c9694765890e2dca3abc5950b911d5630c925c843b17cc90c4157822e086c0ab821f043a45ba3a8c0b50b321f823a7c3471a5d1cfe34e85b717f118be7c18e048c5318bc314873d86e21802353c35101923f4c2d487db0fba1c2c37782330d4e1cae1a890dc8e530b7c2e487e50cc1061634a861f030a403a38ac6950de11c1e26591f5105a02a440846f18b6e171a372cdc903e307c437446e18b02412a356c5811f6d1a9e0ce913c8c0340541c6860080df0bfc81c406380c6402c03746919b460ef46cc468380820e4233ec06b0249034600680d080f701ec03b801e8aa315444138ba28cc702b469246578aae05ca322c00b021d0df61a3837d262d0a661aa81d90b52032435c82990465186e2b5903a8be317c45b0450f8fae1ba42874613819a4682308d0ef246d183e0938e908c13092c4dd4523908a148a2f8d38916a5177e4e2825713a104761aa811d0c22420c90e447f88fe3d5a2e9c1192149170627085848aa312042418b7c8a470fe41c783dd003d14862718fbe8a3706d40b9450b89ba20020fec1d909821c1c0fe440d86ba10321b2d11305a507b60f6836882e312fc1b2416f82de05c439142998532195a278c1271d0912ee9008dc8892f138c47b8c62887b1314221402f805e3362215c3390a1509261988248882f47a42e244138de21fda1c0c81718450ac615883aa86fb21bc398433784ba0a4a09cc24b0271056616f81588563067c2ac8fef0485034600580d0853b178c185428982221d9a113c2b11925028e0518007010e089c14e8b1f16920d1c1928288853b12ec3bf8f9708fa13c408c8f8a844f089c13691cb02b9089e0518007010e089c14e8336844f058400380a306fa021c113829d89761dfc7cb847d09a20a742f884f0844f2c7c4c28b8d169212241a18413044d0df6043800702ba028c19b847d024e4ca408c84bb0f023e6c36e895f196e05f463f85811502024c7e88a2b03f21a747424337963e44d45c6426f89ae3132136c26d0146021c003826f08fa0df40b084f1068e0cda1bed32915850cde23e84d1063e4c72137cb1f15d20cac08b84d7031e0df2136c0a3000e021c136847d09761e0436e93290e5509b658f898504da2ba20ffc5110701028e003833702ba135c0438d6b082e09bc09f833b222210f421585b71a3a03541219191036607fc051847b8572097a215c42b1f2e1dfc25d443d969217c45c6442ba6024b2c5fe433782ba001c0438417085612ec3bf8f97087a187c34a8bb9066d10f614e822126022b42215cb4915d20c941a3851709ae4c745c684870c3e1a548078b670b5e16cc0cc441782c209ba209c4d317050e062d9843c84df09bc89d4337a60205f4546429da6022d32137c087000e0574137829d05aa097419984bb0f0230cc34e924702fa24fa14ec087000e057413784bb0f021b743bf8f9702fa329c20b80bd02571a742db812a84df261426b826f15d20ccc16a825d18661e042a984f5171a11dc34c861f0ff509be6268c93053a2e320aec007010e0cdc0ae8583171d057619b826f000e021c1c0815d06921354003808708260d2426a83251a762fd458f415d810e)))) (q (q (ReplayFast.packedGroup 6 0x21c0b686950e2a001a137c7fd03fe09bc2c78347014602cc19584cd0d8e160426b937f08ee0fe425c84e9031e0444237862d0c4e18022c7c0a3010e163c54a8251161e4ca417dc48705f5163e5aa87d905f70e0c5a1426f8ffa09bc26b938301461db427a426f810e05f45ad4221881e20b41cd41ff810e44ea0f8c7fd1321074626b84f507061d92043c161010e0744004869d09ae028c0be82fb0e2a218411089c303fe2472043c0090d3a13b404388f503e2028c0be895315f61e8c2a941f18d3a16dc8c384cf177217e447a80a302fa17142ca858f116e07c43fa896283e31fd46268b30810f021c051817d04da1a743e6835115f6281c57840878d3a05f40f880871286265c521898c83e3028c0be869d0f9a09bc0f888728b07124c17386690cce3bac2f78825116115b636e889c8a0b38bc71684491c4d021e8ba878d010d134606b80ca83ff064c4e74007800e2d244308a3b03fe25c464986db1f2e1d7a0ffca9101660d443af86e9064e095c0ff8b0a85e70bfc983424587061fea110c2e70b92171c3d2855b23f61e94948819b00163faa0e5c3710b8906ee2d985c682fb028c23e816d001206ec0e580b302c2160c08c9329260605f48c98abf068209b405e85b709e609120e5c16d0376072c38a856c8397160c0b6847d09a213d43c08f9b088a06ec00480a309da4c0c0be82f304da19dc2db85810b8a1a74255894c837705b4004847d09a213d43bf8f97037605842c1936b15b506ee0b6847d09a213d43c08f9b0dba1dfc7cb8009014611140e5858304022b6c4ac86a118fe32dc6538861012602f451380db03f606ea0e5c16d08fa134427a87810012028c22284ed095625648fc895683773194065416d88fa1344195816d09ea1e047cd86770b0206ec0e5832b08fa134427a87811f3619dc2c0822102da058481f817d19d62a520e5c16d065611f426884f50f023e6c33b85810a0a44ea0ddc6950b9105b6195826b08fa028c26884f50f023e6c33b8581039602cc0b082010376068481f8a41070620040b641bb88fa134427a87890d7e00cc0dd416d8f9605b20e5c32b08fa134427a87811f3619dc2c0877f1f2e08840e585eb106620ee35085c890674dac4cf45eb8396080481f897683ff1a5480785eb0c3e07fc2d7904b10563ab41b846b3a5120072303c1a103520b7c63281cc8847197476340c7919a2a5c1a58b108183181c5aa40038006100c06380c10eb61acc22785cf084500762cc801d0ea202d46e141fd849607f2291c4c90a4511fe26c847e902f0d748c1420789c2081a0b8c51502e11d463a88c648f530d1c40b4521815a1ea228cc4d70a41142e26b850a83ff14640ff482f84da29e2072c26b01c920a619e84cb02a9209e7dd890c90470d149bc421b8696086a40ec14111850c36182830c90371f2c10b47e586024a0a3d6c7ad1bb207e46e547ad9dde318479845ad89ae1f9427a4573a06e495c3e343d98ae616b41ec87ac902f0d541a88a96900f1b6c36e824d25fd1d2e3a58a8a90072a5c5a287d916ad09367cb87d3049920065a2841516ad1fee57a841515c51fe6088818e8fe725244c989810fb30d44064841511b11d7e3af8a908e2f0d7c16944219cfa3cac2258f2288173a647bb844b1ec10fa6205842087ab16dc34a85c484ff30dc91b85550bf221da13cc43107e500e60a1827e801313b413580e50012028c1f4833903be0d6401c80b5244e09e2004c009014501168118bf1239a1f6413e4009a0ce44ec0b0826b01ca26e40048489090e0114625809505aa09741998c3307060fac97a40458012121c244826b01ca26e40228095870625fa022c4c9090e122423b876d084a0e0c12487f31631002626b826b01ca0ccc27a877f0f023e6c004825d18960b5492b8c33014e24d498585db1ef648ec082801f0366458402e81d31241002613580e50de209ac07289b906b21fe426b84f50f023e6c36e9329066613b44b48b391466227c8f38c7f196e328c07a80fb012607e404a85810bba2cb41c180a7071e2c6c2559015082a11141ea8f2f1d520de438b8c330012011483247f989ae13d43bf87d31f2e1e049948355250648dc8bb8c3703ae044c1b687f912cd0db62a58f9b1946172c1b647f989ae13d43bf87d3186e45dc2a58f97246e044c94181d706aa1e047cd93290bf60db44b089250b420cbc98585e10ff10db67cd8331196e328c4fe87230a5e15c41b647f98fa63e5c1aa9283246e45dc61b81d70226152c4fe836d0e451bc634e86f08fe71ba436b47e98926404a22bc0cf08ad029e0f280cd07ba029c048478fa15e487a057c0af0f1d1f9e12e88c701020a323f2d2490f011f8e7bc8e9b08963d8a3edc4a9225d062603c81888f6f3cbc9188e1c8f6b079c12247af9d2e11447ad40479e6a011c79f47a983be0ce48ec47a19c6a3da41fe8f788f1f00dc06d441388261caa2c6c5150a2218fa072c0e50adb05f413640898ada02242e145058d3a17221f4d00502cd039e19d905481cb039c13687a901ca14142c686a1220a0fa4051458d814605842c6450f8706028a072c26d0f52039c3c783330a0a0394051858d05c61a84882830718661ba46e48b9b0a1e3c822c6c3e30eda1632072c26d0f52039c3c78505066624bc401899901ca265c17186a106fe049c4b181171d21039624480e48a0b) (ReplayFast.packedGroup 6 0x121c20a84f50f021b747cd8c7f196e319441c40a9812a02a405180c1090e0e0c4a740c181520254060894d000e25643f6817d010e028c4a880b5124603ac4ab86a1065e0d5426a881f09e903ae197835509aa12242a9885517e209f48e6809d0efe16942d085fb0226100c2c487630e4a1d6a05ac0b510b1030604a80a9010e028c0be8953000e25640538db9064a48cc4ab894b0c4a245c9a282df0352201446b4095810e030423b80a3012a0e0c07584d5090e324c36d86dd1f2e1f4c3c084f704fe05f41268b6e81d7028c04a80c108ee0e0c264817d0152021c00392f5090e324c07e8b7b0db61b7477484251f2e1e042ed8b7523ea0ab4269804109ee043c07584ef0dae21a4400933106ba188204ac0a3018202a40438007012a11f4243850f130225ec26a80c512d61a842c18918818b0cac1f24095814602a424484870129030606080c501f2056407f83552046167c195809d0b024d920acd329015205b44b340ff89ae02a40ac84f481f3135c0438219065216b427a80ff01f21dfc3c080030ad905663bf87891f2e1afc36b927f12b5031606080a902ba001c5e140c182b2135406080c480071f4c7cb835519fa48dc8bb8c3702de000a062c08703fe056426a80c505ba495c3bf84f4818b056405484d502fa03141aa829720462fc48e6827d0a96100c0898ea90b9e1c9c0b6930c83ff02a489d415982b2057619480fd0b5905660548087000e05f44cc87770d6a13d44cf877f0c4a3e5c0ac892081831d4c27a40a9810e001c0ae8009015203040ff8489090e0804192923307062b8c5608607138108061c18ae483ff03041a386f7018305840548009000e05740608161015200240038adb09aa0574059808709ea1dfc7cb87d303fe428c04e858102fa0e0c56a904b084a221c13441ff82c2001c0ae84cd044209ba060c48707062b3a054c0c1063e001c0ae808709ae0d1c8dd92b90e6202f405480b301b607fc32d805f06d6415417e87e483ff001c0ae80b301820c7c26b8585068e40fc26681ff07064dfc24392f52662163a0ffc00702ba030418f91bb0e721cbc81f84d709ee0e0c3c140c182c203020f8c3791d8d030619581f1000e0574043820108ee11f424380a703fe0e0c59f80c10b0219dc3e38f97110e1b5c58240c1884a02cc26683f920960e341ed8c6303461f1c47780c10ce90806003815d065607c426a84f5013a1dfc3c085811f2e1f4c7cd86750bb602cc0be8383202a412c1c684b907b608041148269810e1b5c91b8555186e2c2c0888fef240908a604383b31d5a146c2aa4201800e13b4352841683ff001c0ae848905f507c60b08009010e001c0ae83830ffa2d145b184872652276c3038b1082b30d740ac41d183be0d74445852503be0d744458fc9036a12443bd820e81cb127c33240c582da2642060c5db1021021e05184d7010e09b4060832b018a324c07e88070b5a121c1c18a98818b021c0608355260609b43fe84d7018a251c4a1894101ca24ec01987310e72093496140e58146124c4a086a1070624f424384151ef1031605180870182132413684d702c202cc062838301ca00cc1b3858e81cb109413687fd0656135c54a8a8b0926121c04e84f50b0209a43bf40c582c2021c0608355260609b419580a315220e0c54d84871bfd0306043826d0146001c19580c5129203f406085ac818b001c04384d7014605843d48a9726fe030624383831541021e26b80e501460d440ff938901820cc4043838315ba121c2d6902309ea4ca498791cd01ea1dfc3c0822906d9021e0ff80c109ae13bc198938906a2028c64980fd189a1b6c36e93250b5a3e5c3e98781022e121c67e917703a20e0c5898229010e1d2a060c1ff2712039405180c112a207c419580c512de208c1c1848712f103161009389131a124c05183510d420e0c4bc8487204647341118f34818303940ff9389014605840608ad307060c94411848715b9030605180b302c207fc1a887fd065603141c184250182208c01986c708ee1cc42c08269a096318a060c351000e03043a58493090e4c3c13e809d0bf204442c09197202903160b082012712028c5a88383018a208a0ffc0e50146001c0ff85950662001c64980fd0db616b47cb84871b920e1a0ffc0a3000e07fc1c187f283ff0394051800703fe09a42cacaf707061f64572426986a2135c003832b04d2121c95c80c9070f0e0c5ba41ff82c2028c0038383100505b626a86b4810f0b741ab862e800f00240be816d0e2a021c00384d7068e0c94975858515f609445654087800e021c56a8ad904a207fa137d329157d05b6003826d04de05f40518007010e135c0b6869510c2428c2c283870e9a285c37e8ac4870f288437e8af082db135c137834502fa028c003832509de4bac2c2895715f62b2c05984cd09d224443de863102da16fc06487d907f24654571838709720f7423b846f91ae11ba137c17d000e021c56a826f0912240456c426f86a2001c04391cd01922b4a0ffd135157d05b69758af480231dac24983db222a156485a400783fe028c003826f02da1a5438a886100220e0c26b834726fe121c54d8a470dfa2dba2c7c31f09ae0d1c0c786c726fe04442c08477232e0fe2003c26f0146001c008c61d09d204fc33584250ed6124c23583db07ba23bc008836b0ab24b4482a400784de)) (q (ReplayFast.packedGroup 6 0x4ac2c48fdf246d043e08780e50257121c24480fd0ad60d5499240e5893e16ec2c486111905003e032835d02c2003c0b2837b05fe0b3416581a9047a0392087c3130b9e09b47fb83551795039608884870a1e324c36d8f97246e04ac2444091918a10bc092400f821e00d41bb800e806b0d7487f400f82ca058401a800f012203940ca81a902bd06560b2835d02c2043c11f80d703a6057e27a848717a611f2087c23708e5039601a800f01c316fc291409182ee16fc7dd403586ba058403280e1061e0994131810f003e1cb4053823f057e2f8401a809102ee2422048c165032a0a2c2df815f00fe0244072415f8b7e065a048c0d90121039618991a901ca152a048c48701fa02a40af403582ca37dc155820f032e036403f8091096600d4145c5cf093e2f4c2dd40358d3a05942cf86a1006a1fac85281190c4246a43034197851613d42c5847c81c300ec0b2859f06ba058403282cb059a06a411b8111213e0c6c335810d01c2176c24380fd0ff90436852858880cb0ccc16a816102ca115c07981970f22019414681970f2206d4086936c832f065c16387fb032e06a422b80f302ca058416a8333051b08dc14685db0ff90a360d9825d051a338c3f3419788ae3abc16a825d0666116c1ae91df0d121c3c3c78db321e642bc14686850d4218d40e98515032d1e3e12e862b0a4a14fc70d470f84ba0b5422b810d0d13155c31992252125115e16a833308b60d7434484570aae157c12180d70e1d115e199825d0d120b5414785d1240e02041ae8d5f07e21fcc22b925e8e1f0974319855f23be074c3c7468986660b5438780810f224db40d981b5238a1a2411b810d84ba0b54912833306ba1fb412e82d5244a0d743099093021a235a3fecee9090d1fee12e82d5244a0ccc1ae86131de206d43f9825f115d1fce12e835d0fdb0204387828f240e47142f68d5e86cb0d741b247e58b2216fc5ec401b9e32006c72643538fca0d9c1a982ac8fcb0d241a2826e8fb3088413486030d9d1f3613481d1069e1c8c19a8fca8f97162444682f48007138c00147bb967e25ac26e811926491e8e1e186908b830d9c1b686fd064a1702348c6910792368a1e7c3cf21710cde19c833685270a4c12e82ee8f1b214c7a3475da15e42ea18ac3150eb91e261918eb28ca30b7c3284637869241a2276c1570f1911fe3988425091e318a232c4650c6e130a1f4c2d904ba1cc41f48732862713b41898165124d0c4e3c4893308fe24d48fc892f09da123c189447f89da1a6c27683130f12123c499892d08fe24ba3c6c117255d11fe1a384ed02324c0437586ef1faa1f748728935093624a423f85f90c0a308c49247898626127427643138626249c1a384ed064a3acc1b4892f0e6213942128c630c9e24d2189c16509d90a2e7468e57025e365a040c31301020a2a139c25701fa09ca3c1c0c90df91e0629b85c88eff2f4c2a540ad86720c6c6b88809015a1dde17f91ce895b0d1c256476d89c2056a3b5d389089d1d960228dc904dd15461b38dc90829001e00385508bbf001c2ef4609800e18223afc007176d1d6e0038b2e8ea7001c94a474d800e2f723a5c00714211ce600388628833001c20c472f800e2e12393c0071721107e003841e883b001c20e448d800e123237ec00715091bde00389648daf001c56446d3800e2c82367c007162d1b1e0038b0c8d6b001c59a467d800e2cda337c00714c1196e0038b968c5f001c5bb4621800e265230ec007171518360038b588c0f001c5d145fb800e2e922f8c007169517be0038b408bd7001c5af45cf800e288a2ddc00715d516b60038af88b2b001c56b458f800e2bfa2c4c0071601160e0038a308adb001c52d4555800e294a2a9c0071479152e0038a668a37001c4fb450f800e271227bc007137513d600389ac89df001c4e844ed800e24c226dc00712e5135e003899c89ab001c4be44d3800e261a24fc00712a91246003899a8913001c4ff4487800e247a23ec00713d111be00389e0889f001c4c74417800e2ca220ac00716a5100e00389f087cb001c55243d9800e25121c3c00715650db60038aac86cf001c54942fb800e2ae217ac00715e50ade0038b9c855b001c5b04289800e2e4a13ec007175109be0038aba84db001c5344269800e2dfa126c00716e1091600388ce8453001c5b44221800e2df2100c00715c107fe0038a9c83a3001c524418786aa138c22987d70dd230dc0ad85f9051105f62718347022e48cc81d82f5244105b6980899882bb165c0c341598b02165c01081d081ff18c423740f98c5a16ea075c09100f5034e214867c818319b43378172816b0bf436740a98f7607d40fc8dc4810b136c1a480d317a63e5c3e9923719fa30dc8bb860d089e1d6c042840307b1028e8e39236813b15ac6734095800e2762043c0070be22a4a022c007173d0026312906a800f002405480b501460e0c2648087000e011424982b70fae1ba413f4045810e028c054800709aa0cc404a8219008a201c0a48c7f01f603d4001877f09ee154c1224045800e0d5405480b501460e0c0438331012a2b7457a84870da602742d68ac50b0203cc3ff80450366148a05ac0a9000e13541988087014605f404a821915e2201c0a48c7f01f603d4001877f09ea0e0c2438ade800f02a404380a303fe02d404a8007144e135c57b838315ca) (q (ReplayFast.packedGroup 6 0x8e411b822115420d141258325149a27940b1808b053a060c572427f846e088434f827f052208820c1c27103061de4034423984420ec411c427f8caa080a11cc2370406088411c863d011509c616b8284846f08dc192834906d21ccc110816308a6022a11cc163044108de1108163011608e4192808b069209c4919806927023acc11b4239810a47e4465811484430c9411c834704fe0884134832504a207fc64d824c84ff01a41928585048b13841264221864a088411cceb30c5d0886110824d271207fc192834906d21cc47cb87d3092609fa110c325246601a41a48245010a04541b4808b0e62221c0ff938904990216140808b010a292c11c8bd316d50216110816516860cc4154928f010a3ff2154c6fb168508e6110808502ca2d0a042c2210502022c0428b810c9e0a04045832304710a060b18220810b08840c38b7916e6470c9c48069153e02143598a4a84733acc5bc423787d22b7a11ac2ff05fa4cd2103c4c5093a070c60a420396f6080c04582070f122d12103c16504d1080e0b18268822b0c941a483690e621f4c8bb84e31f2e339c0c787331f361b748f38cb7194631fc29785dd0052030c08a8113010617fc2b886b083cf0c9431b41c389524cb20aac4e50a39054e2be88f28177188c2da81b50ac5022e26a808b02ca25aa045c0bb09aa13940458981064a11fc8dd412391de1aaa05dd01d12f5022e26a869b203a19544bd406980d22c1419286cf02c62574045863b1629022e034901d160901a60b286ce80ab0f5c103403d80aa080c01e8389018100f615c81e700aa0f4c11b914908c6119c034820321ee070c7f5803d21623f9c091801902c605940a982eb0116036c11c823507fe35c2045c3f50176022c66a41538032070c0aa80db07ea02ec0458c0102a6131446f408b811610cc7ce41559dea04a2076c349256d00f615c81e700aa0f4c11b914908c6119c101803d070a0fd41f982b9046e11a4233806921ee3fac7f48fe7024603b426688df02aa0f6c1ba833b02e60bac46288e90cb23bd42e240ed81da23a211bd0b1190d054e1f0857b0f6900f68a481e700aa0f4c2338203057201a47f5803d1fd2048c0a980db02a2237c1f7817d8116170a0a9cef5047208d418d815311be20742bb85c2807b079c02a83d304060ae40348feb007a036c4d580ed846a03b201ec1e700aa0f4c10182b900d23fac01e82b900d23fa409180190176077c076c16706ea4b7c18d405583ce03b402a40a3a67e0e4202acfef057201a402a9149033a04440be85f9046e028c58d423785521c84377834d246e056c2708b748407079c02a9149057201a40ce90b30ac2157c032817d8222048c077846b099e139413486cf0ea640ec375871f05520a8c3ec825704020b8c0be85ee83cf452415c8069038e080c80186c503ce1a2c25384b523a242c47f390bb046e0a0460a82ee85030d6479b8383231d08de17684430cb222aa0f3c425229101568a482b900d213a40f380f91baa01520f3c4e900d21abc077812281db3fbc032405580aa0ae4034914906c203b433590b11fce048c00c814101de079c11a8d71258a0a047ce816683cf19ac1b08f3702820064274823702ce039c96280db03ce054440e423789d219ac06d816307ea02ea076c4e905720d6c1708d4901f21b1202ad14906ee13a415c835b1a9219ac034837906ea45fc34782370b7203b425f831b216201521bbc2b905d60ae4034869506ee070c2e3871512150dde03490030f864c6c8b9430181aa347213ac34705b60bec1958739207e0e1c8dd87310e661afc2498f970fa63e6c1b684e102b6044408986a9223209bc34085a50b4209d418083e484eb1fdc88185cd04e90c061c18fef106a0b7c27b42db858e145c1b342c782c246a41ec42bf893e1bdc7d88490851b372420b42758e4a17943b14265a19602d211fc6e91dad06462cb81910bea3e12056c7f1015908f6271818e83cb04c40c741cb9f3610ea0cdc325065e154a0cbc1970b2a0c8c24f4197863e0ca426d41598dee124430184d6811f023c18d412b9f9e09d2072c589178a163a066d2630d8d019634887a3078e0ee46cd400f82ca003c2fc80650de2058409586190c4618943508867019a16242d685cf0a320d5408c936b01ca1bbc8ff81ca819b04ac00781610de2033424384890c4a0d54991851a825704ac03280cd0a1d04ae0b086f1001e17e40ac84d704fa04ac7da4159819a0584243800f0bf211c461b412b8f8e1f3c3e9836f186e324c26b410f8b9e40dc2dd40cd85b604ac08780cc82570b6c0d4835906f60c0443e40cd85b60d64007887f061e30b40f28377035203340329279025621e48c8412b8aae0734402819b11ae4432087c1a90e7d033619a8c6b01aa03340ac8fd0801f0594095810f001e019410c837924a60cc433b905d087e1f1c07e80fb01ea000c2c4412b801e0de45dc410f82ca003c0b082db090d02469299044801f0594007885b02c20244350869d021e04ac26b84910656495c2f187c70ce904ae007885b01221a8434e810f02ca04ac0cad1a904f904ae048800f10b61a7408792570d95043e0b2816100ca127c2c4925524ae173c14586db0f8e12943a89309242632da048c165001e205c0da81b310b60d740b080650f361a341bd82ff063a0b3408885c50b02043c0e580910bb6) (ReplayFast.packedGroup 6 0x3af40f88253079a3ae42a38eb705420a7418a8e64853b0a840f883cd1d72151c1298217004a0a7475e42a185423adc0128ebd0c92191c7618ec508820af472381311cc90a860f883cd1d72151c12980251d7a0a843a2876f06ea07c475b86411d8e0de403e82ee868719241a1429d853a1f121a1c4411d850c5601e8ea500b20ca414ec29d0e890a86129821703e20c541fe80d71c010a763b7837480a7014c1fe829d05e9094e22284d083e3085c01282691d7904be0e18cb2809b41841bb40259d6e108c12983d11b0e0f2c75c8217087210dc7238ec3004a04bc2958e65009a07c4150404d9b0e01342a381cf077632ac15c8e011dea3b02150c253220e3b14321875e84a70a846c382911d720d0c15082531b0d0a8675b821704fe3ae421b841b0b563b0c7528ec50c86172c1e78549088a117c73290c5054243ea1a1cdad1cc90a76830838484a704bc21c8e46835f0e8c0d786d304a60d0c192864106c60da439990051432134a129c5bb0bc6094a0d7c3a3068e06bc26983c7053a16ea1e3c3a3035e134c138847c835f0f1c0d7847c878f145c2dd43a38aaa058c18983a30aaa0f2452b83b1078e282a1e4c55524ea12bc399845314a10f1e1a28c9b149d0f16330858d1be50836425820d1e8611447aa420d88961e320b4c25d0672489c0ef85211b860d740b4820c84f70b8c350910504f620ec2c8830720620f0e3348667073e171a1e0c783082d09ee23b86a1066a44140b2816106820c1c171827b10ce26e42f98493051e1d6c07983c123ce1b6c7cb83b7a46e0eda1e0d20d0c410efe350812909421be42e48575073e4da21dec5eb0c1a439415643b9886e0192197c331065e0c4a1d0c3a101290ede2fd92b504dd0ed63a7865a87431d3c28d439d873a10f21cfc5d10cad0e762ab817487330c2493080b4814700dc0514277898a436a09ec81b0f5a09dc09e43978672084a132c30905fa0992039c3b500e50e561da8568870b0ed420c437b876a107a1bbc3b508390dd61da848c86530ed41d0431f876a0e7a18ac3b520990bd61da839c800f104400342ed8916001a162c3c5000d0aa6240800685230f040034285877e001a140c3bd000d09fe1dc800684ef0edc00342758792001a139c3c7000d09a61e1800683071a640c1424d862e0c52004c35d001103fe27480fe848b138420940c79e66031a0b8c51f02e10206182808081f313a407c41ed86aa07b20abc34b02ad08fe0608d4c83cb138c0f282c4802b005432242378b2a105436384db09c2064a118c121019e06cc1b2422984ea20ba110ced706d9083e30484f482b3123c03240e582b20394103c27d23521622072c4e301ca1ad48d486d681cb064c07241598dee127c0ac870309ad080e0ef833506b20c6a100c57f098507fe877855083f3047c12f406d88c6119c1f940178ac201b400b41f580f201d400f41eb8e5a090a0e8c409086906461ca80068307003c85086d1134a4cf20a5cd911d0e04bc72941498b6a46aa09ecc81027a371c0fa8de4827b07cc0fc8ed8825746a417a411b844e04ac950878a81f7160c5e986d280cb0f4c03240af814e02bc00f406580ca001a066c3f31dc9025e2ca860d019a0ab2045c257068e0c7c2764085867609da034c4c906621b747cd8249029632dc25c86ac800f060c110808b000e17bc0f58b45010a2cfc04b87bd00d22cf4229823e812f060c00385ef03d61a6c5a240858306001c59e81eb168a17bc0428149088a088404584e7012e2a2c6e48351228a1a6c37487bb159e4dd436e80f30b5e320c1c081911469025e0c1800703d62d141d885ee810b01a404b8085069a074204bc0690c0a120c0c180070442022c08d853d01ea03ec0a48331114a137466c86e90dd61b7436c8fd5029604f422c8097009a220c36180728293060c0038b3b0bde07ac5a284e703fe1ba437586d91faa052404286970e0105260c180070906088404583310dba05240a5802901263e6c59e84d90bde131c0f58b45196e328c2c085e1071a1a6c1fc83db070201a4302811b08b204f41cc83970d9107fe0c18007167a17bc0f58b450762372454541eb8306001c2f78221011607ac0c38b3e83d707ac8fc808483d7001c0c183550bde1a7c0e88655167d074622282210116060c00385ef0d3e1eec99180f3040e2b3a003c1650406001c37481d11d5e08dc03441d184060884045820101fa324c8d48ee9087e1b6c36f80850b021c640e88bd3045207fc03485db05ba0884045820101fa4ccc0f58e591da61ca471b41ff8402080c110808b19261b6c8d4808501fa10fc2c086df0e320744194827303ea11bc1738f2083a30884045832903a2219c19a806904ae09cc0bd87cd041e02fc0eb8edb03fd001e110808b0dba001c6498200800f3e6c36e82030442022c19991e7196e03cc003808505c61f82003c22104063abc0348117011619045e2800704d213e48ba81ff0b3e12f4126823103220742101c22101161a8434e808504d246a410082030dba3e6c8f38ca301e6176c7bd8bc500d1080e110808b0d4202148d482010d3a09a45e28202846f091481d4007824e128c0038e9c8443058c0c181610bdd080e1f580688307060c110828102c60c9404582370442080c1a384530e6d060e13f8183050308840b1808b0d360d1c46442398b2216bc2e24183810a))))) (q (q (q (ReplayFast.packedGroup 6 0x13a409f832506d21ccc7cd84250cd634741758f171e3e374c8a585c30b02413c32183f30e4d023e1b18097008a0314343862d0c4e1094274866b027e132c073810b1dba05340a7873d011d039e1b18097008a132c062842501ce34741f48f1d1e2e05ac230845d1cf63c541fd841681cf0d8c04b804509d204fc3358425099605f426140c5884a13a43358f210f7a34041f4816701b205340a880b31b1e3944261813523ba081479a910b053d02e619281f104960a2c2b6409f864a0d248d6409786c619ec1928349012e021204ec37d0a1d01162448011008a1f7c137835d0ad60c940d4809d05ae1fe48ef409d864a027c2b5834706d2063c75987310e661cd408885fb1f2e3e6c35b809d051202f41c18543081a09f414e85f905da192a04fc3470a1a025e05e8c49013902162b583252452025c04281670022167c04f836d187631d494f409fa7122fd411440978ad60c943528812810b059c19280110ad648a42cf80850d4a171a042c35d068e0c941b4873125061ccc7cd856b064a48a42cf839b010a0c940f682d9018a043a042c0b309e5010627a84f7091204e42014011812e1b1c156801123861832008c4230022025c15686c7178a17aa008c097055a10ec04f815f0202000404b82ad0d8e040c07380b30022066c2a982990b820214249859518ca1c0c2fc80b90b0219cc2ed87070356010205cc5c32096048c09e4011816604fc19e859903420b4405c8bc1104e0042073c5f1079e039a0afc1010206025c15684df08761b1c3a98157046e0cc49928bc502be19d407985eb0bb60b0c10e82e5052a0e42080c097055a040c08083c90b3e137c363875302ce2f148a785eb0dd21bbc24c8f9b0fba170c33f85810bf20e0c2f890370cee19c42a9832b0bb602c442485950cca0a0c4144101812e10ec85282ac81cf40dc2a94097812e096c192810320322232042c0a7099a02cc073808505ca040403a818883d73b5c2c1410387de105204bc2ad07fa19f2020c753055a08dc21d8097099647d402081030e0a137c7e986810b82167c0f5443b822e1b1a1f7c32507dd105e08b841688671e0496c442389de025440c8488883f1d6c278428984da40dc14444118b0640dc36941d383be10ac01a87f08313074c0c4841087fb0c941fe4007882a001c2f8441d8ada162c397406986d201a4399441ba186172220cc40510ad104e2c487f50cf9054e0a98212882306ac00f440b84fe3d0a1acc5c306ca16f213ac35904d209d45e6435986b22f42204c2e70cd10f9674a844d1edd0f0e40683c285170d1464d415f8fa21afc3e38f972286453c15640bf8e5e02fc1f29389051213840c9828b0ec2057a1ffc16102ad0ff62b5858487df011420a9233082d0fa60b38d1d05d50bee37e82fb178a09ba0f1c1e3076611ca1ecc417271219f21e9c7cb0b290f3e05880b702ba0e421e4c2ad082a16a41b341f183e220ba1e3c7930b290ace34a87150b8e203494882b28677444419d8166877708e4100c2b30b8d023e047820087470ecc169439f8ade41ca1c6c2ed1c290c9e1938a36870b045c5854381886a0c86288832100260eba149c29305e10d661398d36869709fc6bd432f864a1af2047c08f09850c9e1d18a548643144c1c683e0857f0c8c190831283cb0c8c0f242a585b218943f442a39f2e027214dc72f0aaa41c41f2420f841e0252123cbd30e9506be1f2824b035d075e80e866e82af059c05fc3850dee02fc24f815709222f1426b8761090d055e0ab83d9017e26e424f40bf817e075c22740bf870a1bdc135815707b20d6405f832f09220afc31082a509f2135a0ebc4e1070a1bdc12b815707b20d341ac80bf065e045c81d86e90dd61bbc35c871f0fba075c151819d0482167c243917705ce135c34c89010c1d055e1c286f702ae127c12b80bf06260d2c19386e9073d055e0ab8491101e02fc18981d9070a1bdc1a5832f06b6135c8a786e90dda1ae4385844f019216a414d91fc82af19040ab40bf817e055e1c28246817f09ec1c283810dee127c12b832b017e0f641a583bb09ae055c8a784870dd21bac17386b90e3e0a8c0ce822510f238621ddcac7090d02fe1dd80bf09ad0eee1c286f7069a0e041ac849f04ae453c375871f054606748b4439f9b92113a1c2c39f070a12421cfc3570d42441443382dd001e0f64227848706a203246e486ed0e16172418981d90f4a067411981850b52135a123c4910dee2f1426b835b0d3a113c27084870ec2127c15f87f5048e18821c2c00f07b21dac26b869d1896113c24f8dc90bc61ba47cd8090851b0a3437e4381822e1bda095c2b70256113a1bbc3fb07fa388a1bace8508963ca20d7c5f1035e1c9a1a1c54b0b9e20dc3a5404d8a9a0fec02642c7858e38b218fc40b0f5e11342248e92862b04a434f86f90cce280c406839e85b71e0497b42c79c4e112c6fd42a1854209a41408e26854338b413f8e28825b3e74096843c853b09f42f1858884a70e042d7937483e30b6c17d406b85f60b1c417402583e2361c0128ebd026a391c1a181f11b0e01ac732802502663af2026c04d063d01ae0f88d87004a3af40358441026a391a035cec30a563adc1298eb900d607c46c380251d7a09d401e8ea5009615248d887970f3a1cec3b790c1026a0a5c7239007088a0dd2129c1f1004a0e4c03241f1804a) (ReplayFast.packedGroup 6 0x165400886c708760cac34a89010e2a095c1b384150e56086c20f400980aa16040048157011e025c1e3800305be015400788670d421e942e3880d03620aac330861f0b79025e3aa8002811f000c3aa825d00060b7c04b80ab204e023a055c0090666059a04bc25d000635ac16f80550b02062c04782fd063a0ccc15692f90ced023e12e800902ae000c02a858100420dfc047809703fe479a04bc0f30be60dca047c35d21da1942004c003011e000c0b082df00aa00240c28089079206a40db87a4801305840018009000624040434055800617242e186a10d2a167c00882df012e189400480ab06ce0ab48bb87d70dba02cc3aa841500aa154c0ec86a68167055c64982a50b29002631282df001206a49538263100a1cb2055c0030b921a5435085c30b3e024204bc0030b921a5435085c30b3e0224048c04526aa01aa047c25d05be3a9a044c2ad0ba61832031c063010b021c035c08500890156058833d02ba209c0a940259756084a009ce8904d23a2a001c003004a1a742e3802500aa000c2db806b0d3a004c0ab812b1b92072c37440558006009434e85c700aa1ba400180890b6e0a3400185b700aa1ba4110802500061d8402a86e9022e1cac20140558006009434e87610026055c04486dd1f3631fc65b80930b0217142cf85b70b66023c02a8bd5097a1d6c09389b70ed211f202ac1571f3632dc208841d017e1da402a8246811f3e6c65b85811946176c36e8c7f012612ac0b88600804b059c009c089002605843638025200a419c2a985f1206e1f1c7cb903b09c21052012c161002616540098089000605843638257065610ec1a685eb09963f3489387c701e61c6c391840f0a4e0a9c2a9860d0bf20764274831106cd000e044801107fe0224001867d04fa0094374861a804b1d4c0088f9b1f6a32dc2c48581011e0094136408f93c60de42e440038112000c072808902c20042001c08900220ffc1aa808900220cc40478097004a1f5c374809122ee48dc10c859f0b86160421f905d196e037c01480030f8d009619883330dba3e6c63f8cb7269607ec0f780250d72159412a82e11865025e2a58bc50b0502463748cfd229e0f02047c089011e00442cc85c906f2278c3eb91770b3e0b42047c011011e495417d83d927122f1415b408f81f62f143bf87268117169c2d185e68113022c047816102ae0b54199825d18660fac045808f04ba0ccc0b0815705aa022461986e9001e1d92047c09102ae023c04481950122025c045408f8122022c007806b0112023c2c4409182c2022e044808b002617ac352855302ce02ac3e390370be2419c2ca85e3012102ae0b3801301120ab41aa87d3077a221c04340898172022c009819b0aa6059c2f580ab06ce0d440ec80890b2a178c062859f082a154406484bb0dd21bb437582551f361c2c36c8c73046617c40ce80b30c521c5c07c860d0f7a048408f80e081f30444222848300c60be2062c16706be244430692b50dd23e6c63985f1016618a407c86928113059c09f8d1d01120cea055c16706be16dc30980c50b2a09741808d1d2322090c055822b036611ec00f40c584a218342db855302ce178c0628c730be202cc314831101f31b8482240c58f8e3e5c65380bd2322025205cc77102c2055c625800f00d6022c1a880c517fa4c8c37485cf0dba320c25585ba8117022c05c800f0d3a05846258771066a01ac9368157018a039e8a2850e818b16b4372865a8173022c00985eb02ce06dc80280b1099607c4207835101e64ac430684e9122210942d987e501ce03fc16486008117022c8028167011640140ab81a50dd2003c37187648117022c0b08157040e058404bc00f00d6023e9c4812a8117004c2f585952352055c0db80868027004c1928363012e011404783610b6e022c98280b9018a075c7d09036818b3acc30e40b989963f84416840e8117004c192808b02ae12ac37d408b811e004c1928363012e01140599067034203e406286292376049c17580b90e6236ec7cb808b03e6319473340c586c6025c0228013011e03e419280c5062103e683380b30b6e04443ad8629021213cc82a88a90469023e009808e818b133c0c740b98eb6049c1758e7a811f0c941a383690e623e5c2858eb319ce196c064838680270c941b18097008a13a41a3842506d21cc43998f971f36004c982813f0996023c06281af206e4a7c88185810bb6039c107808b01720b5c19d810b0a65039e058833d049a084a062c363012e0114274813f0cd6109426584c307ba02cc83383db0172103c20c859b06d610e425f88ee811f13a412880f90622189c444808f01661cf2047c08b206e104476b872e811707ac2b6401381160d8c04b8045018a0c941a383690e663e6c3988709084a13a4335816706be24441288631027e132c2cf85af0b6616fc26180e71a3a07c40808601011e0f8404682f10026386411781bd0e46089477c41018592176c7d640ff899610943ba838f086e03fa047c60102e6057414d90370685022e1b1816706c6025c022808f0b6e17042d98325068e0da43998f9b084a13a4335813f0996130c0738d1d05d63c5c6e9914b01160e0c139827f1b1a41fc78a408b8da6022c2dd40e781660812047c325068e0da43998f9b0e623e5c982808f016602c42088ed7083a4a7a047c363012e01141a39305011e)) (q (ReplayFast.packedGroup 6 0xa071c885000503863b3800281bf20f400140d18252000a067c3b1000503161968002817f195400140bb828a000a05cc0e3000502de7ce80028167307400140b189ca000a055c48f0005027624e8002812f126c0014095892a000a048c4c50005022634d8002810f139c00140858d3e000a037c6a3000501b6281800280d713fc001406389fa000a02dc4c70005015627184e11735011627d80028083000413c403382ca000a018ccdf0005009613f82911b4d00460b18002801f12140078d7f1b09003e09a81331c8500262808002800f43642df8eea8007001c06a803302ce010400780090006034401286950062185480285e90022392a012c033001e0d4c012832520f6001c05e82a2804b00cc0078086800f001c02080331759001e0198003008201ac00385c70b3e00c4036401188361dda003c02500aa0104001806b0062170c2c0805b001201040038033000601ac0188011001e0114114809d095901562cf8025001e00cc001804100d600c40088009000e02240228229064a027419783b4804b0044020800f0012000c31280630b3e16fc04280550cba01bc01281211179009600880030c4a0104012830f06120784169811f11ae05dc3dc4025808200cc012406f8082001c001806b00620044038806f067a04440ab8e610219015616784730242047c0bb8213016a0152042c05f0f55018e00480070022000c3128041010a170c92c8063067a02c437383990eee078416680b711ad02160048041001e000c0358031006619742e181b90ef60ea44de808480d7025c00840638066059a008c007008200cc004800300221a5411c8a03102a00c42f482e90cc100c634a8a030775001e02080330006001c00886950472280c40a82610401001e02083390006097416c90310122001c0f180630eaa00c2031c003001e35ac16c80330c46018c1674031808200cc3bd8024800f001c03b8003001e35ac00487ab0b86160402090050061016e019800f07920222018c00f00660d4c0ab860b010d001e048804100060b640188d6b04ba40c419c804100660024001807f00be016c03081e3208201ac00340918082000c16c80310012024403f90bb00be4472048c0030c4a1264360408580fe03440424041801200cc00780950082000c00480330336003c1078901006600241d04033801e002400186a10066060c480816106b61d6c0ab91050a1e142c5e5819306a21bf2019c0030d42171c00180090b3e00cc04880ab05c613bc24485df023a146a055c0030066024435080b304f60ccc88283070012000c05583c4816705840ab80090166024600180330d423abc0b08157001e002428d80e709ed015617f82f3134a0b2a019c00f0012000c019835706fe0b7431282ff05e60b2c09087aa8067000c35080b900aa209401982e30156198202ac0b90aea000c350803304f60b8c882859d0a6214e4448403382c2055c00480b2800f183420a800703223d02007c00300aa0f540078033137200440838166806702ec001805507aa004400785c30b3e16c42da8033036e0244008862504620ab42a991770fae3e6c81b85f110561c1a019c157032e0f4c07e93130db61b743e98733006645dc15640bb80aa02e641d8002816713bc24486cd0a1d003e001805507aa003c41d8010801f02cc001805507aa003c1a38045064a0da405c870d0e6102e6001805507aa066c0229281203248a2059c00f0012025202ac0030b02015438a8011137205840ab8331016602e405d80fd2626176c8ea40bb80aa000c38a80110166049c3ad816102ae26e405c82271cc211dc05d82b1058a0a1474940bb8006015438a80110d42160401085c711560e0c1c4880d0cbe03042ce85250bae080a05cc01100061a8436b85890b5a115401740b380aa000c38a80110d4202cc2e3880d0b6a20aa059c05500061c5400886a10b8e000c24980550e2a004435085750cbe1e040d140558b021dcc007800322ca0ab40598055036a1d543bd83710aa615cc2f840b386ba02cc2df86130006197402a82b9055e06cc0da85810172443c00f803707160ebc03240b981e6042421f81568167171c0048055034e000c8b2800f00d6025202ac00f0006459402a859f00db0024048809480ab0154001806d0ca6171a036c06d06ba0904187800300aa0b4c05985c70cb20b2405c40b38486033c120812501de0c3c00185c70cb2176405c406d84860d741208317061e3f240018623017614c423c806d0706067a036c581004201b202ac00300aa188c2da881680ab000c1ae80b300aa090405cc53707e102ce30c928a80ab167c007800322ca1604004877b03364d4424440098012096c02a408f864a08f2004c0550006002404782e501660044159861504c102ce001808f05ca002402a81610ec20ccc4dc86a1220a055c948880d060e02ac330828f034603cc8f386dd0dd21d6c1db40ab8be6000a047c00900aa1604001808f05ce1a840b08157066202ac05986610bb619e43e387cf1f2e0dbc64980b8816702ac00186a1101a171c02a8557016643640b985350926102205cc589229e1b5a059c0030c2e175405980030eb617e4055816102ae1a842e3859f10d60d0428c8bcb08261b5c01785ac816719b405580550b02008465d84eb07e502ae00182e700aa49bc15982ff0c2a496a047c0090006) (q (ReplayFast.packedGroup 6 0x3e5c3e9936b02b623040238b0a811b0cc436d87c723ce19e4079807f8bb60422034c0911829019e0428383017e018604285c901a214c465d90890c7e14d405d405b80b60a4413f8da480b736741398f5e80a306047ff8394808f04442fc81008087176c07f40418a8a159c83190c4803f010400f8d8080830a441398e92805702c404a806c803f09fc6c1401b803e006c1398e5a801b00347b182911b51003613f800c801700ac0058097001210ca018ca59203a28e2005c0090066011404e8097012210dc21884391ffa002c16d878105e20bbc14980db066e0c0c18284c3011a17142bb859c804f018409a400b812e10e400480ab027e002c85780370bfa009c21c80ab012e002409f90af006e09fc0a5402b812e002402285c90b0200840204027a0a6171a012c0090b91007e1a58d7c803b00946cf82731ec1006e148827f1af900361398da0800f003400388e10b920034003801f2172006c042810c8037007c00680070552004404888e11ffa42e401980d9027a08441898a3b0086038c0f28a64800f003400f80d90036412c29b84b1000e072403190b907c6007414082691ec5007600680d7003e032c85c82a101b2028c296802b03e60fdc13f8f24802727ec4eb891d06920c2a003c00d01b2006c8258063010e12c40098007003a06c4018401d8036018c00e8667000e12c4043800d01b2412c0098581003e42e406b82a100660734239817b10fe01442ba85bd0b321504023805b0f420324013405b94b22aac0fe8b50808f003400f90b905420aa402387a11be21f0478640518036018c00e866700a10076003801b0962021c031800d01b2412c0098537096e12d40088033003e007402d8067224a155c028406780b600cc008801b096a12dc031800d01b2412c29b84b1010e004c003801d01ae007c89b90f324ca0144868854e80b7006c031800d01b2412c25880870026001c2af80318352241a00ec669076617cc2c98579067e0b043d240078036018c2e3801f001a006c258808700c60364825801300ea14dc06b80070cce007405780f10a49007600d8063003e003409390b9003a3a5413f8e9a803b046400d80870066031c00f8011070a01a40854013801a00dc008801f217201c403f875d00be171c00e80070cce00c4009820d05da04c45d381371661001e0038638803b0b3c2ba8557000616f428480148037003402d801f0166000400e80c50b8602142c083ed004210d42618429084e07dc1b8800d003e42e4095803701ae0a84008803300a2017c2af807f0292071c03382230035014600680d70066007c85c8243021e014415480a71c2a2a3a087c243001a007c85c812b0542043c1218b99071a2aaa087c0c90802101c0138f5a814f003406b82430022007c85c8051055238543c48940814704cc6f4404385520bb4531401d803a02cc00680d90b7e0214062859f002200cc00f90b90086373c10880a6808700340088033003e42e40a8803188163d2a00ec59f0166003406c80110066007c85c807500ba017c06285bf010a00c41778639041a004c085810f003a010c198813d0145043e06380690709042e08b896280d30c8c0344031801a036402d85bf07f20f6c3ed8085018a035c0088033003e42e4085835906ca0b3c2888031068202d40e4813d062626844d18c9f1351042e04285bf018a167c00680d9002200cc00f90b91b12434400e8043014f04f4189833101463acc51f91f91481028e52c8a3b111a2992024c323031d00c617888d305dd009e15482ed1569007e058800d003e028c000805b08da10940c684c307e60f6c2e187a7000600c200fc01f016200440068037084a11b403f8001004e3ff40e68529021e003401b80b1084a11b40008027072206341c04027816211b401b812f004e235c7f3401f884a003401b805f00fe01240d4801f1fce06b483f810e803f003401b805f00fe01240d481ad0162028c02d80a7003e000421688df07b641fc018810f02ea042a024c00d006e017c03f80b1084a1abc0e081b120fd0036006804901b61ecc0328ed50b8503c613381270c7203c4220842e80cf019c55a8051155d019e033885d1522250c08a8ab680cf01444a08ab1095e2a3a006c04901b602c4212800100ca09d41fa800c809303540328e0300ce0124006819f016200040a7415185da0aa4050414f8b8610941f9414d9cb604c474940a1810a02820a2d073043e1bfc3888be8827f1e041c8413980e209cc9424135817e0eb2099c27f1bc5043600480650066002406c810d1ffa00dc77287ad04220c9c13f8de307ce3d92086c0d701b200246f48e2d1eb63cac7fe80370a8e085c1c882b50a761bcc7fd8f750e761e640e29073104208643f78f071cd63d3a050c99716b602240f28ba680a30aa402880a0801b220400084250162024413a84c306420e44341800b0019028615481911eb50036048810d04ea0034050412f80b6050c7dc412d8a6a0f0a013c125004e0382095c12b1ee60a047ae412b84d209fc7b34003873a000a094c3150005028e0518002824b4cbc0014123825e000a090c253000504761df8002821f32cc001410d84ee000a085c12d0005005e00b8002821310f4001410782b2000a081c1c3000504060aa800281ff228c00140fd8e02000a07dc187000503e637c800281cf21b400140e588a6) (ReplayFast.packedGroup 6 0x35c718801b0002035c00383cd1c56389400e8127012200aa00ece35007a0af470b8e3d00b2076a000c3d1000a000402e818d0039008e05f90f28037005c091801b001e008c7158e351c2e015c2a387c503b61d243a38e3d22ce1e7c0f490b70efa38940bc8297215638ea011c0170246001400d802300861d347828f690a9241cc1cf873b0c921e5c7b68f49072a40b429680ca8047005c0918005003600443a68f291e0a087c83986ff00fa03643888759123a379c127809b06f5006e00b800500be0634091800f004600947158e1d0036015c2a3804d065238e43a0807d0ab63fec38982b509a100960118017000a017c0c688f9024601f40088025004e1d340188ee10a7e1e143d84031906203244f740278106003c02780050f6e3ca417a88ed131a014c3a081130132220a012c00500fa017c0c680170246010c3a680310f921b5426882191061008e01180d91b69008e00b874d01b2379a00bc3cd000b02fc00b8025000a008a012c0bf0fa9008e0008d33003b001c01b8431008a03342e4401b9c6a112c7154017802e003405f83aa802f001c0078017001a15742b08d8b1b6210dc6d7852b0c86010200bc4390271003e74d801d012e003c0328e9501ae1d346fe400f803a0f346c280971d3a003c220801b1d4636fc29586490046011c73c801701bd0076139827f1b0a009c74a401b80363a6c00e8e790a923a746c2827301aa11046fe8ea30c9214ac8d887970e763224742401d802e0244036401b9b0a3a6c1e582728017046402a4005800e01bc0228291000a0bdc13f8bcd004a085a002c27f072601bc03080070872006c00583b900b61bd47fd879902f6073c0ea8291000a00746d482bb011218e2012c0071ffa09e4012406f800e002c03a818d086201e4022806f00020332037c025000d01a63c3922703a20e5a033c0e50e650156967861116c5012e0988e5c808f152402591b1227201ca021c3751e6900c61f28f68803f00cc02a8043003e0044023401f80d2010c43080550c82010c043806900ce1d5c090801f05d602fc093866b006201bc63d8e7b086231941fa83f30151007e02180bf00d2021c03387570242049c0dd825f003e002c043866b01b207d439e8427025d007e021808700d21d5c0908015017e039c093801f00df04648804069802201bc00a8043017e01a2018c043017e00c2037c0550086011e05f804680d3171c76a84330019019e02180bf002200cc0038015008e015602a8061813a000c003405580aa00cc5aa40558022010c05f8b9926023e5c39886eb0db21ba436e84dd023201545d08087012201b40058477019e2abc1a2899121ea2bd40dd932518fe03cc0498061170e320c52e8239140621d45ef4061808601545d08087012201b400581bb019e2abc39e85ed09822f7c52e4043810a010c0448ba100de2d5402ac349002226444718bfd01f62e62021c08900de010c0088047808e23b45cd8b51022a2632023d01d23f22d5a021c0470012010c003404780de02245ab80fb002225ba021c015008e4e043998f9b01ca264c7e6910300862bda023c32506920da4398806300124ab201fc0d901ae03aa017c4011c3d00861fd84071c410056044808701bd000e0428003010e03f2001c00300420b7c00a4021810a172404e812d01f1005604280bf0042176c00182d9010a17242c08015005e00fc0238adb06621e52023c03f005e008404285c90bb6000c16c85810646011c57e8fdf2601011e19180850b9216043ca403f805e02142e480210bb6000c16c8581002a1c7419886790f8e1f3c7cb836f19264dac56a402f810a1724010853500060b640688581101a004400a809d0eaa05fc836852511f201941c1840500e2036484482650eee0e8c0888921013e24ec4b8896d12de09148fe8447027500860018085101a02ec3c083b2802b021416e85c901f214d408e4003810a02fc033809d010a040c017858d0b920044068880d0b02155c86c80210182175c03484cf21a601541a3838300060184079803f008e08240ef80d904160c6c032823b21e246f400a809f064a01fc051899880ff4c0437486dd028e248202ac383013a0214019802f01a2155c03490d3099e43642eb858d018217242c080210b3e2034008810300c200fc02381df0006082c18d80f30682015482b897680d3021407e402f8176176c033807f00d2021401985c9002203442c0859f247e00bc4ad407f8176176c0338069010a00cc2e480110b0248fc4bb4069817602141b180d1101a027433385f303320ba42ac847480cf00440498067007f02140468047013a03442cf85c90b0200cc081803f013e015602a802f805e25c202ac34f013a045c271802f02364c940348ad4807f02140468047013a00cc081803f16ba25dc08c84dd069a046c992806915b500fe19280851406023402385c90b02027409480d1020601544cc816d09ba1ba47cd86790bb602ec2fc87f512b20b9419c803f021101561a3808d00aa011a01fc03f2002434a02ac085022e046c04e810300fe2bf402a80a3822e0274034932480ff021408b83250b92160404e810309ba4c0499286e901e63e6c03f8678808f027404280d10b3e17242c080330206011c5888969068e0234599811909ba4c8c9928acd00d303cc034408d810a02fa023c103013e256c1aa84e3011a)))) (q (q (ReplayFast.packedGroup 5 0xcc0028009002a001c00680e50dd2109405f809123522b6c0088a01016209c40fc8005002a001c019801f049a372454b835d0a4205a41868035002d003607d8009800a000c00a8007006600444b6897712ea2f148fc895b12e202c404a896f27120f5c49d849706ba1f1c81b89d3062610ac8b481b30fe1001e1c180048003007c0048065001200cc0028003002a000400884e1000e003400781110026167c852885f133e01245b1401381ae006a007c00900663d2c74481190262028472a84411e9d00360118007000a000403580630012003400780b9084a006403d91d1002618ac31983df071205ca00cc4250006005400c80e9023e0e0c0b5808108c9004e002800100d6018c2618317007d001e002807d0066000c00e91070172002400e8033000a01f40019107000e003400780d901ae0094000806b00c600440fb90f3003203bc00984490a0a351420384c3070640a47bf4013800a01f401980150212176c009401d800e0034007800901b2035c012802300420072012c00500fa000c01982f100023cac69c8e2d1bd203242038f730b7e3dc44188145042e06fc783402380120492010c005000601f4004803305de035c2418119063e108416382bb073e39d200ec001006600440508647000a00cc00a807d09c2275c0f389fa8013003400480011b51003e0028143028201ec5e6400d80e20032003c007001b001404b8064800f00040048f41000e3d7c2958f5b001a3d843238545000a01f479191b10f321e5c7fd873b01ae03647138de120e6383c7818217007a1d0c0a640079eb600347b086470a8a001403e8f23001e101410b852d23621e647fd82b5000d003e7a0826b1eb600347b086470a8a00148168287042e396c296802d23623ffc35d400d800a01dc03e800d1ebe00741358f4121ae1104816908f1cb6085c016800e803b00347af85d10a76000432685f6801b3d047ad86490a56001403b807d1e46435c781908f23621e5c39d907301ae389a003c0d91bc100160028007001200040064005800e4d4c00480048037007c00d8f4100423d3200dc377005e3d1200bc0a50159003e29680508003007400080d9000e01f400d8f791e5e37b4011800f002e3d4c0278f630fc6151c19487411ff60ad410b87430095008e0008007079a006c7b185470002001c06c8ded0022008c72e8029022200740418f2f1a8e035c03e81031ea600f478489e7028a1f0418c8f7d080e037407a80f7214a14dc03d81f723a2245448b89210122141c01c401b8002001c06b801b003a01f41e680250e9a3ca2012c00700661d347a48f69007a3c141cf86410c8e441c7b7401d8002) (ReplayFast.packedGroup 4 0x405880050012001c3998f9b253e160488185db016e041403480d902ee0e940834001800a00240018015002200040058999178a4e044b187310e1a08b2005d01d0011000600483231d66002c00283890012001c04b8091068e00545c793810c164204399858107ce024c4f182490cc602d41cb8001244e08542148427047e0e9c83b400b80120c8c001834724ea1cc40b78114800700140048003002a0044005800d133e265c08c808e801b0024191800b000a000c00a80070f7e3acc398873311fe2e9c5c68f970dba3e6c27182590186161c91b400b800a025c00483470006005400880b1084a0c941b487310e66318c072899e801300240028015000e00cc008800d0016003c5a78b5d02321374241822715b628041c480170dd240ec0098b10802f001404b80910ed2092400080d31d2d004e19c8005002a00cc5fe8ca706821ea405e81df006a14847f0803b03b9003e0068033000e002c8fc8b49178a2c2c0048bd3235228ec56a800f03a62a42007d389003d002e0068009000a000c00a80070066004445f8b6316b60d5408c932326d6002c8528ad90dd21bbc19c8f9b0fba3f146518cb7186e2a5429785cb01150036004800500060054019800d01f62d8a006c033000a002400a800d01ca1ba40078b11022e0d343b6801e801f)) (q (ReplayFast.packedGroup 2 0x17e408880e101da04544c240018002002c00784e30012000c1a38011064a4e0404786370e621ccc08885f902de3e6c07081151015003e00580090006001400a8011064a46ec399851712b2039457e400d801a004418980090006001400a800b10820454532400d80220c4c00482bf00ce46ea000c0092702) (q (ReplayFast.packedGroup 1 0x4415f800b23761ccc0018f9b000a00540038011206e262c0728b8e800700240088001057e001c00191bb0e623e5c005800d068e138c31b923702de) (ReplayFast.packedGroup 0 0x800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34024 : (runProg 6 (evenMask 217) (s34024,get4 s34024 0) p34024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h46 h52 h62 h64 h72 h76 h80 h88 h98 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4159 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,(R Z5416 u20 20),Z1128,Z1128⟩,⟨Z1987,(R Z6058 u28 28),Z1987,Z1987⟩,⟨Z3005,(R Z7083 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z194,Z4450,Z194,Z194⟩,⟨Z1346,Z5523,Z1346,Z1346⟩,⟨(R u12 Z2251 12),Z6260,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7340 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4682,Z491,Z491⟩,⟨(R u93 Z1486 93),Z5646,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2480 80),(R (R Z6490 u64 64) u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3505,(R Z7579 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z907 u20 20),Z5156,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5787,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z6770,Z2734,Z2734⟩,⟨Z3759,Z7825,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4274 u20 20),Z35,Z35⟩,⟨Z1155,Z5437,Z1155,Z1155⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨Z3033,(R (R Z7120 u28 28) u104 104),Z3033,Z3033⟩⟩,⟨⟨Z272,Z4510,Z272,Z272⟩,⟨Z1380,Z5550,Z1380,Z1380⟩,⟨Z2285,Z6368,Z2285,Z2285⟩,⟨(R u120 Z3308 120),(R Z7394 u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z558,(R Z5087 u20 20),Z558,Z558⟩,⟨(R u29 Z1502 29),Z5675,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6574,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3578,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z958 u20 20),(R Z5313 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,(R Z5836 u103 103),Z1789,Z1789⟩,⟨Z2801,(R Z6855 u64 64),Z2801,Z2801⟩,Z3800⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4345,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1196 u88 88),Z5463,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6152,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3052,(R Z7176 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z315 15),Z4542,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1401,Z5588,Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R Z6404 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z7508 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5107 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨Z2575,(R Z6616 u104 104),Z2575,Z2575⟩,⟨Z3644,(R (R Z7697 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z988,(R Z5342 u20 20),Z988,Z988⟩,⟨(R u52 Z1828 52),(R Z5982 u88 88),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6946,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4399,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),Z5494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6200,Z2225,Z2225⟩,⟨(R Z3100 u116 116),Z7285,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4602,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1450,Z5612,Z1450,Z1450⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6448 u64 64),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3455,(R Z7538 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5130 u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1594 93),Z5746,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),Z6684,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3704,(R Z7774 u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5377 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6022,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u62 Z2957 62),(R Z7001 u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4170,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5421,Z1140,Z1140⟩,⟨Z1998,(R Z6070 u104 104),Z1998,Z1998⟩,⟨Z3012,Z7088,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z226 65),Z4467,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,Z5531,Z1350,Z1350⟩,⟨(R u12 Z2261 12),Z6278,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3254,(R (R Z7345 u28 28) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u106 Z503 106),Z4698,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1490 93),(R Z5655 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),(R Z6508 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R (R Z7611 u64 64) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z923,Z5162,Z923,Z923⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5795 u103 103),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u62 Z2752 62),(R Z6798 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3764,(R Z7852 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4291 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1164,Z5443,Z1164,Z1164⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6118,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3038,Z7138,Z3038,Z3038⟩⟩,⟨⟨Z282,Z4515,Z282,Z282⟩,⟨(R Z1384 u28 28),Z5558,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2314 109),Z6376,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨(R Z562 u76 76),Z5092,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5682 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6586,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3594,(R (R Z7659 u64 64) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z967,(R (R Z5319 u20 20) u103 103),Z967,Z967⟩,⟨Z1811,Z5867,Z1811,Z1811⟩,⟨Z2807,(R (R Z6862 u64 64) u104 104),Z2807,Z2807⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4358,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1200,Z5468,Z1200,Z1200⟩,⟨Z2197,Z6162,Z2197,Z2197⟩,⟨(R u52 Z3066 52),Z7206,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4558 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,Z5593,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6418 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3359,(R Z7513 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5114,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1557 29),Z5719,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6634,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,⟨Z3651,(R (R Z7704 u28 28) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z1029,(R Z5353 u20 20),Z1029,Z1029⟩,⟨(R u52 Z1838 52),Z5994,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R Z6951 u104 104),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4410,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z5502,Z1304,Z1304⟩,⟨Z2235,Z6220,Z2235,Z2235⟩,⟨(R Z3104 u116 116),Z7311,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4611,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1460 u76 76),Z5619,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2420 109),(R Z6460 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R Z7543 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z830,Z5137,Z830,Z830⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5756,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R u52 (R Z2651 u20 20) 52) u56 56),Z6692,(R (R u52 (R Z2651 u20 20) 52) u56 56),(R (R u52 (R Z2651 u20 20) 52) u56 56)⟩,⟨Z3719,(R Z7781 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1091,(R Z5385 u20 20),Z1091,Z1091⟩,⟨(R (R Z1945 u34 34) u46 46),Z6030,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u106 Z2975 106),(R Z7009 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4186,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z5426,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2031,Z6082,Z2031,Z2031⟩,⟨Z3018,Z7093,Z3018,Z3018⟩⟩,⟨⟨Z244,Z4479,Z244,Z244⟩,⟨Z1357,Z5536,Z1357,Z1357⟩,⟨(R u106 Z2270 106),(R Z6292 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3261,(R (R Z7352 u28 28) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z512,Z4726,Z512,Z512⟩,⟨(R u93 Z1494 93),Z5662,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z6520 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,(R Z7629 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z927,(R Z5169 u103 103),Z927,Z927⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5808,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u120 Z2764 120),(R Z6830 u28 28),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1172,Z5449,Z1172,Z1172⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6128 u28 28),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3044,(R (R Z7151 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z287 72),(R Z4522 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1389,(R Z5565 u103 103),Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6388,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z569 12),Z5097,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5695,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7668 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z971,(R Z5328 u20 20),Z971,Z971⟩,⟨(R Z1815 u97 97),Z5960,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u120 Z2817 120),(R Z6883 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5475,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2209,Z6170,Z2209,Z2209⟩,⟨Z3084,(R (R Z7237 u64 64) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4571,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,Z5599,Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6430,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3384,(R Z7518 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z712 80),(R Z5119 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5726 u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2589 49),Z6644,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3682,(R (R Z7710 u28 28) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R Z1039 u116 116),(R Z5358 u20 20),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1859 98),Z6002,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2921 113),(R Z6958 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4426,Z141,Z141⟩,⟨Z1327,Z5511,Z1327,Z1327⟩,⟨Z2239,Z6240,Z2239,Z2239⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7318,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z455,(R Z4627 u103 103),Z455,Z455⟩,⟨(R Z1465 u76 76),(R Z5626 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6468 u88 88),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3467,Z7548,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5142,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,(R Z5763 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2682 49),Z6702,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,(R Z7798 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1106,(R (R Z5392 u20 20) u103 103),Z1106,Z1106⟩,⟨Z1960,Z6038,Z1960,Z1960⟩,⟨Z2987,(R Z7021 u64 64),Z2987,Z2987⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4262 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R Z2052 u8 8),Z6090,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3029,(R (R Z7107 u28 28) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z265,Z4494,Z265,Z265⟩,⟨Z1374,(R Z5543 u103 103),Z1374,Z1374⟩,⟨Z2276,(R Z6356 u88 88),Z2276,Z2276⟩,⟨Z3297,(R Z7375 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5078 u20 20),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1498 93),Z5669,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R Z6528 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R (R Z7636 u28 28) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z933,Z5182,Z933,Z933⟩,⟨Z1783,(R Z5825 u103 103),Z1783,Z1783⟩,⟨(R u120 Z2776 120),(R Z6848 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,(R Z5456 u103 103),Z1191,Z1191⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z6140 u104 104),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3048,(R Z7169 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z293,Z4531,Z293,Z293⟩,⟨Z1394,Z5578,Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z6396,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3334,(R Z7503 u88 88),Z3334,Z3334⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5103,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),Z5706,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R Z6604 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3618,(R (R Z7684 u64 64) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z983,(R Z5334 u20 20),Z983,Z983⟩,⟨(R u52 Z1824 52),Z5974,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2828,Z6918,Z2828,Z2828⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4382,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1261 29),(R Z5482 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2214,(R Z6186 u88 88),Z2214,Z2214⟩,⟨Z3091,(R (R Z7247 u28 28) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4587,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1443,Z5605,Z1443,Z1443⟩,⟨(R u45 Z2393 45),Z6438,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3434,Z7534,Z3434,Z3434⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5126,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1581 93),Z5738,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6674,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3691,(R Z7730 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5368 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨Z2942,(R Z6975 u88 88),Z2942,Z2942⟩,Z3883⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4435,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1335,Z5516,Z1335,Z1335⟩,⟨Z2247,(R Z6248 u88 88),Z2247,Z2247⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7331 u64 64),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z465,(R Z4638 u103 103),Z465,Z465⟩,⟨(R u29 Z1477 29),Z5638,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6482 u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R (R Z7567 u28 28) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5149 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1651 80),Z5776,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2714 113),(R Z6712 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3739,(R (R Z7802 u64 64) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z1111,(R Z5405 u20 20),Z1111,Z1111⟩,⟨(R Z1974 u104 104),Z6050,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2999,Z7059,Z2999,Z2999⟩,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4165,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1131,Z5418,Z1131,Z1131⟩,⟨Z1993,(R Z6060 u28 28),Z1993,Z1993⟩,⟨Z3006,(R Z7084 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z195 1),Z4451,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨(R u12 Z2252 12),(R Z6262 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3237 u61 61),(R Z7341 u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u106 Z492 106),Z4683,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1487 93),Z5651,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u104 104),(R (R Z6492 u64 64) u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3506,(R Z7597 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z920,(R Z5157 u103 103),Z920,Z920⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5790 u103 103),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u62 Z2742 62),(R Z6771 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3760,Z7844,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4275 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z5438,Z1158,Z1158⟩,⟨(R Z2107 u42 42),Z6106,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3034,(R Z7124 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z275 72),Z4511,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1381 u28 28),(R Z5551 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2293 u76 76),(R Z6370 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u120 Z3310 120),(R Z7396 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5089,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),Z5677,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z6576,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R (R Z7652 u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z959 u20 20),(R Z5316 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1799,Z5854,Z1799,Z1799⟩,⟨Z2802,(R Z6856 u104 104),Z2802,Z2802⟩,Z3813⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4347,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1197 u88 88),Z5464,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2185 106),Z6154,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u52 Z3054 52),(R Z7187 u64 64),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z316,Z4543,Z316,Z316⟩,⟨Z1402,Z5589,Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R Z6408 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R Z7509 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5109,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5714,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6620 u104 104),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,⟨Z3645,(R Z7698 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z1017,(R Z5346 u20 20),Z1017,Z1017⟩,⟨(R u52 Z1835 52),(R Z5984 u88 88),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R Z6947 u88 88),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4401,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),Z5496,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R Z6202 u104 104),Z2230,Z2230⟩,⟨Z3101,Z7307,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),Z4603,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5614,Z1452,Z1452⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6450 u28 28) u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3456,(R Z7539 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5132,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R Z2626 u116 116),(R Z6686 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3706,(R (R Z7775 u64 64) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5379 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨(R u62 Z2959 62),Z7002,(R u62 Z2959 62),(R u62 Z2959 62)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4171,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,Z5422,Z1141,Z1141⟩,⟨Z1999,(R Z6072 u104 104),Z1999,Z1999⟩,⟨Z3015,Z7090,Z3015,Z3015⟩⟩,⟨⟨(R u65 Z227 65),Z4470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,Z5532,Z1354,Z1354⟩,⟨(R u12 Z2262 12),Z6280,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3258,(R Z7346 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u106 Z504 106),Z4699,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1491 93),Z5657,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2497 49),(R Z6514 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,Z7614,Z3540,Z3540⟩⟩,⟨⟨Z924,Z5164,Z924,Z924⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5802,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u62 Z2754 62),(R Z6817 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4294 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,Z5445,Z1165,Z1165⟩,⟨(R u109 Z2121 109),Z6120,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3041,(R Z7144 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z284 72),Z4518,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1385 u28 28),(R Z5560 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),Z6382,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7493 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5093,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5684 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6588,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3595,(R (R Z7660 u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z968,(R Z5321 u20 20),Z968,Z968⟩,⟨(R (R Z1812 u97 97) u103 103),Z5954,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2809 u56 56),(R Z6868 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4366,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,Z5470,Z1203,Z1203⟩,⟨Z2198,Z6164,Z2198,Z2198⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7207 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4565,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1408,Z5595,Z1408,Z1408⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6420 u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3373,(R (R Z7514 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5115,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5720,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),Z6636,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3668,(R (R Z7705 u28 28) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5354 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1846 98),Z5996,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2895 49),Z6952,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨Z2236,Z6228,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7312 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1462 u76 76),Z5620,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6462 u88 88) u104 104),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3463,(R Z7544 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5138,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5758,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u52 (R Z2652 u20 20) 52),Z6694,(R u52 (R Z2652 u20 20) 52),(R u52 (R Z2652 u20 20) 52)⟩,⟨Z3722,Z7789,Z3722,Z3722⟩⟩,⟨⟨Z1095,(R Z5387 u20 20),Z1095,Z1095⟩,⟨(R (R Z1946 u34 34) u46 46),Z6032,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2976,(R Z7011 u104 104),Z2976,Z2976⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4187,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z5428,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,Z6084,Z2032,Z2032⟩,⟨Z3023,(R Z7094 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z247,(R Z4481 u103 103),Z247,Z247⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨(R u106 Z2271 106),Z6350,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3263,(R Z7362 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4727,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1495 93),(R Z5664 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z6522 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,(R Z7631 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z929,(R Z5171 u103 103),Z929,Z929⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨Z2770,(R (R Z6831 u28 28) u104 104),Z2770,Z2770⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1174,Z5453,Z1174,Z1174⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6134,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3045,Z7154,Z3045,Z3045⟩⟩,⟨⟨(R u72 Z288 72),(R Z4523 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z6390,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,Z7499,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z574 12),Z5099,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1527 93),Z5697,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R Z6598 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R Z7669 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z979,(R Z5329 u20 20),Z979,Z979⟩,⟨(R (R Z1817 u97 97) u103 103),Z5962,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u120 Z2818 120),Z6887,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4374,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5476,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨Z3085,(R Z7239 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R u72 Z380 72),Z4578,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1412,(R Z5600 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2384 45),Z6432,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3385,(R (R Z7521 u28 28) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z713 80),Z5121,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1568 29),(R Z5727 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6646,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3684,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5360 u20 20),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6004,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2928 113),(R (R Z6971 u28 28) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4427,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1328 u28 28),Z5512,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7321 u28 28),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,(R Z4630 u103 103),Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z5627 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6474 u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3488,Z7559,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5143,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1642 80),(R Z5765 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2693 49),Z6704,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3735,(R Z7799 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z1107,(R (R Z5394 u20 20) u103 103),Z1107,Z1107⟩,⟨(R u98 Z1967 98),Z6040,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u106 Z2988 106),Z7029,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4266 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,Z5433,Z1149,Z1149⟩,⟨(R (R Z2053 u8 8) u56 56),Z6092,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3030,(R Z7111 u88 88),Z3030,Z3030⟩⟩,⟨⟨Z267,Z4495,Z267,Z267⟩,⟨Z1375,Z5545,Z1375,Z1375⟩,⟨(R u106 Z2279 106),(R Z6358 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u120 Z3298 120),(R (R Z7376 u64 64) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5080 u20 20) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),Z5671,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R (R Z7638 u28 28) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z934,Z5184,Z934,Z934⟩,⟨Z1786,(R Z5827 u103 103),Z1786,Z1786⟩,⟨Z2779,Z6849,Z2779,Z2779⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4327,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,Z5458,Z1192,Z1192⟩,⟨(R u106 Z2178 106),Z6142,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3049,(R Z7171 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z298,Z4534,Z298,Z298⟩,⟨Z1395,Z5580,Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R Z6398 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R (R Z7504 u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z5104,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1532 93),Z5708,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6610 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3619,(R Z7685 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z984,(R Z5335 u20 20),Z984,Z984⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨Z2831,(R Z6921 u28 28),Z2831,Z2831⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4390 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1278,(R Z5483 u103 103),Z1278,Z1278⟩,⟨Z2215,(R Z6188 u88 88),Z2215,Z2215⟩,⟨Z3094,(R Z7257 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4589 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1444,Z5607,Z1444,Z1444⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3451,Z7535,Z3451,Z3451⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5127,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1583 93),Z5740,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3699,(R Z7769 u104 104),Z3699,Z3699⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5372 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z6016,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2946,(R Z6979 u88 88),Z2946,Z2946⟩,Z3884⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4445,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1341,Z5518,Z1341,Z1341⟩,⟨Z2248,(R Z6250 u28 28),Z2248,Z2248⟩,⟨Z3211,(R (R Z7332 u28 28) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z470 12),(R Z4647 u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5640,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u80 Z2468 80),(R Z6484 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3498,(R Z7571 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z883,Z5151,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5778,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2719 113),Z6755,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3741,(R Z7810 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z1114,(R Z5407 u20 20),Z1114,Z1114⟩,⟨Z1983,Z6052,Z1983,Z1983⟩,⟨Z3000,(R Z7060 u104 104),Z3000,Z3000⟩,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4166,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1138,Z5419,Z1138,Z1138⟩,⟨Z1995,Z6066,Z1995,Z1995⟩,⟨Z3009,Z7086,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z207 1),Z4458,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1348,Z5527,Z1348,Z1348⟩,⟨Z2259,Z6268,Z2259,Z2259⟩,⟨Z3242,(R (R Z7342 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u106 Z495 106),Z4690,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1488 93),Z5653,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z6500 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3521,(R Z7604 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z921,Z5159,Z921,Z921⟩,⟨(R u98 Z1750 98),(R Z5791 u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u62 Z2743 62),(R Z6778 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3762,Z7846,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4278 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z5440,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6114,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3035,(R (R Z7127 u28 28) u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u72 Z276 72),Z4513,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1382 u28 28),Z5554,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z6372 u104 104),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R Z3313 u126 126),(R Z7489 u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5090,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5679,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6582,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3591,(R Z7653 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z960 u20 20),(R Z5317 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1800,Z5856,Z1800,Z1800⟩,⟨Z2804,(R Z6860 u104 104),Z2804,Z2804⟩,Z3818⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨(R Z1198 u88 88),(R Z5465 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3055,Z7202,Z3055,Z3055⟩⟩,⟨⟨(R u15 Z317 15),Z4550,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1404,(R Z5590 u103 103),Z1404,Z1404⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6414,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3353,(R Z7510 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z671,Z5110,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5716,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z6624 u104 104),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,⟨Z3647,(R Z7701 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z1018,(R Z5347 u20 20),Z1018,Z1018⟩,⟨Z1836,(R Z5986 u28 28),Z1836,Z1836⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6948 u28 28),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4402,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z5498,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,Z6214,Z2231,Z2231⟩,⟨(R Z3102 u116 116),(R Z7308 u88 88),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u1 Z420 1),Z4609,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1454,Z5616,Z1454,Z1454⟩,⟨(R u109 Z2409 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R Z7541 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5133,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5753 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R u52 Z2649 52) u56 56),(R Z6688 u64 64),(R (R u52 Z2649 52) u56 56),(R (R u52 Z2649 52) u56 56)⟩,⟨Z3716,Z7777,Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5381 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,(R Z6026 u64 64),Z1934,Z1934⟩,⟨(R u62 Z2964 62),Z7004,(R u62 Z2964 62),(R u62 Z2964 62)⟩,(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4178,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),(R Z5423 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z6074,Z2001,Z2001⟩,⟨Z3016,Z7091,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z233 65),Z4471,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z5533,Z1355,Z1355⟩,⟨(R Z2263 u42 42),Z6286,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3259,(R Z7348 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u106 Z505 106),Z4706,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1492 93),Z5658,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2502 49),(R Z6516 u28 28),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3542,(R Z7617 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z925,(R Z5166 u103 103),Z925,Z925⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5804,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2757 u56 56),(R (R Z6818 u28 28) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4302 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z5446 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R Z6122 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,(R Z7145 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z285 72),Z4519,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1386,(R Z5561 u103 103),Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z6384,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨(R Z564 u79 79),(R Z5094 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),(R Z5686 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6592,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,⟨Z3596,(R (R Z7662 u88 88) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z969,(R Z5322 u20 20),Z969,Z969⟩,⟨(R (R Z1813 u97 97) u103 103),Z5956,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2810 u56 56),Z6876,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4367,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5472,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2199,(R Z6166 u64 64),Z2199,Z2199⟩,⟨Z3079,(R (R Z7227 u28 28) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u72 Z329 72),Z4567,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1409,Z5597,Z1409,Z1409⟩,⟨(R u109 Z2364 109),Z6422,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,(R Z7515 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z708 80),Z5116,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5722,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2587 49),Z6638,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3675,(R (R Z7708 u28 28) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R (R Z5355 u20 20) u103 103),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u98 Z1848 98),(R Z5998 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2901 49),Z6956,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4419,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,Z5509,Z1316,Z1316⟩,⟨Z2237,(R Z6232 u64 64),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7313,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4625 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1463 u76 76),Z5622,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2435,(R (R Z6464 u88 88) u104 104),Z2435,Z2435⟩,⟨Z3464,(R (R Z7545 u64 64) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5139,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5760,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R u52 (R Z2653 u20 20) 52) u56 56),Z6696,(R (R u52 (R Z2653 u20 20) 52) u56 56),(R (R u52 (R Z2653 u20 20) 52) u56 56)⟩,⟨Z3724,(R Z7795 u64 64),Z3724,Z3724⟩⟩,⟨⟨Z1096,(R Z5389 u20 20),Z1096,Z1096⟩,⟨(R u98 Z1956 98),Z6034,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u106 Z2982 106),(R (R Z7015 u64 64) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4254 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z5430,Z1146,Z1146⟩,⟨Z2035,Z6086,Z2035,Z2035⟩,⟨Z3026,Z7100,Z3026,Z3026⟩⟩,⟨⟨Z255,Z4490,Z255,Z255⟩,⟨Z1359,Z5539,Z1359,Z1359⟩,⟨Z2273,Z6352,Z2273,Z2273⟩,⟨(R u120 Z3295 120),(R Z7369 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z5074 u20 20),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1496 93),Z5666,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6524 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R (R Z7634 u28 28) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z930,Z5178,Z930,Z930⟩,⟨Z1770,Z5815,Z1770,Z1770⟩,⟨(R u120 Z2772 120),(R Z6832 u28 28),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1186,Z5454,Z1186,Z1186⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6136,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3046,(R Z7157 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u72 Z289 72),Z4529,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1391,Z5574,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6392,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,(R Z7500 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u12 Z580 12),Z5101,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1528 93),Z5699,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R Z6600 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3616,(R (R Z7672 u64 64) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z980,(R Z5330 u20 20),Z980,Z980⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u120 Z2820 120),(R Z6900 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4377,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,Z5478,Z1254,Z1254⟩,⟨Z2211,Z6180,Z2211,Z2211⟩,⟨Z3088,(R (R Z7240 u28 28) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4579,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1440,Z5602,Z1440,Z1440⟩,⟨(R u45 Z2385 45),Z6434,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3386,(R Z7531 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z722,Z5122,Z722,Z722⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5729 u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2591 49),Z6648,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3689,(R Z7716 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z5363 u20 20),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u113 Z2933 113),(R Z6973 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4430,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1330 u28 28),(R Z5513 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7324 u104 104),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4631 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1469 29),(R Z5629 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6476 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3489,Z7562,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5145,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5767 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2708 113),(R Z6706 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3737,(R Z7800 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z1108,(R (R Z5396 u20 20) u103 103),Z1108,Z1108⟩,⟨(R u98 Z1968 98),Z6046,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u106 Z2992 106),Z7039,(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4270 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z5434,Z1151,Z1151⟩,⟨(R (R Z2055 u8 8) u56 56),Z6094,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3031,(R (R Z7117 u64 64) u88 88),Z3031,Z3031⟩⟩,⟨⟨(R Z268 u8 8),Z4502,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1376,Z5546,Z1376,Z1376⟩,⟨(R u106 Z2280 106),(R Z6360 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u120 Z3299 120),(R Z7382 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5082 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5672 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R Z6570 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3574,(R (R Z7639 u28 28) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z936,Z5186,Z936,Z936⟩,⟨Z1787,(R Z5829 u103 103),Z1787,Z1787⟩,⟨(R Z2785 u126 126),Z6853,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3797⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4330,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1193,Z5459,Z1193,Z1193⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6144,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3050,(R Z7172 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z300,Z4535,Z300,Z300⟩,⟨Z1396,Z5585,Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R Z6400 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R Z7505 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5105,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1534 93),(R Z5709 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R Z6612 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,(R (R Z7686 u64 64) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z985,(R Z5337 u20 20),Z985,Z985⟩,⟨(R u52 Z1826 52),Z5978,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2839 u103 103),Z6925,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4397,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R Z5485 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R Z6190 u28 28),Z2223,Z2223⟩,⟨Z3097,(R (R Z7271 u64 64) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z406,Z4597,Z406,Z406⟩,⟨Z1446,(R Z5609 u103 103),Z1446,Z1446⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6442,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3452,Z7536,Z3452,Z3452⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5128,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1590 93),Z5742,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3701,(R Z7772 u104 104),Z3701,Z3701⟩⟩,⟨⟨Z1065,(R (R Z5374 u20 20) u103 103),Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z6018,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2947 62),(R (R Z6981 u64 64) u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4446,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1344,Z5520,Z1344,Z1344⟩,⟨(R u12 Z2249 12),(R Z6252 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7335 u88 88) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4675,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1484 93),Z5642,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2471 80),(R Z6486 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3500,(R Z7575 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z903,Z5152,Z903,Z903⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5780,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),(R Z6756 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3756,(R (R Z7811 u64 64) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1117,(R Z5409 u20 20),Z1117,Z1117⟩,⟨Z1984,(R Z6054 u88 88),Z1984,Z1984⟩,⟨Z3003,(R Z7067 u64 64),Z3003,Z3003⟩,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4167,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,Z5420,Z1139,Z1139⟩,⟨Z1996,Z6068,Z1996,Z1996⟩,⟨Z3011,(R Z7087 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z221 65),Z4466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,Z5529,Z1349,Z1349⟩,⟨(R u12 Z2260 12),Z6274,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3244,(R Z7344 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z502,Z4691,Z502,Z502⟩,⟨(R u93 Z1489 93),Z5654,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3531,(R Z7605 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z922,Z5160,Z922,Z922⟩,⟨(R u98 Z1751 98),(R Z5793 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u62 Z2751 62),(R Z6794 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3763,(R Z7848 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4282 u20 20) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,Z5442,Z1161,Z1161⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6116,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3037,(R Z7137 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z277 72),Z4514,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1383 u28 28),Z5556,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),Z6374,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z7490 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5091,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),(R Z5681 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,⟨Z3593,(R Z7655 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z962,(R Z5318 u20 20),Z962,Z962⟩,⟨Z1801,Z5861,Z1801,Z1801⟩,⟨Z2805,(R Z6861 u104 104),Z2805,Z2805⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),Z5467,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2192,Z6158,Z2192,Z2192⟩,⟨(R u52 Z3060 52),(R Z7203 u88 88),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u15 Z318 15),Z4551,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1406,Z5592,Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z6416,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,(R (R Z7511 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5112,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5717 u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u52 (R u49 Z2578 49) 52),(R (R Z6628 u64 64) u104 104),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,⟨Z3649,(R Z7703 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z1023,(R Z5351 u20 20),Z1023,Z1023⟩,⟨(R u52 Z1837 52),(R Z5988 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),Z6950,(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4403,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),Z5500,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6216,Z2233,Z2233⟩,⟨(R Z3103 u116 116),(R Z7309 u28 28),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u1 Z421 1),Z4610,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1457,(R Z5617 u103 103),Z1457,Z1457⟩,⟨(R u109 Z2411 109),(R Z6458 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R Z7542 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5135,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5755,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u52 (R Z2650 u20 20) 52) u56 56),Z6690,(R (R u52 (R Z2650 u20 20) 52) u56 56),(R (R u52 (R Z2650 u20 20) 52) u56 56)⟩,⟨Z3718,Z7778,Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5384 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z6028 u64 64),Z1940,Z1940⟩,⟨(R Z2970 u42 42),(R Z7008 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4179,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z5425,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2003,Z6076,Z2003,Z2003⟩,⟨Z3017,Z7092,Z3017,Z3017⟩⟩,⟨⟨(R u65 Z239 65),Z4477,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,(R Z5534 u103 103),Z1356,Z1356⟩,⟨(R u106 Z2269 106),Z6288,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3260,(R Z7351 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R Z506 u76 76),Z4707,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),Z5660,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z6518 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,Z7625,Z3545,Z3545⟩⟩,⟨⟨Z926,(R Z5167 u103 103),Z926,Z926⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5806,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u120 Z2763 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3769⟩⟩,⟨⟨⟨(R Z61 u34 34),(R Z4310 u20 20),(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z1170,Z5448,Z1170,Z1170⟩,⟨(R u109 Z2128 109),(R Z6124 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3043,(R Z7150 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z286 72),(R Z4521 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1388,(R Z5563 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,Z7496,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z567 12),Z5096,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5693,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2527 49),Z6594,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z970,(R Z5327 u20 20),Z970,Z970⟩,⟨(R (R Z1814 u97 97) u103 103),Z5958,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u120 Z2815 120),(R Z6882 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4369,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5473 u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2205,(R Z6168 u64 64),Z2205,Z2205⟩,⟨Z3082,(R Z7233 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z332 72),Z4569,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1410,Z5598,Z1410,Z1410⟩,⟨Z2382,Z6424,Z2382,Z2382⟩,⟨Z3382,(R Z7517 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z709 80),Z5117,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1566 29),Z5724,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),Z6640,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,(R (R Z7709 u28 28) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5357 u20 20),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1853,(R Z6000 u104 104),Z1853,Z1853⟩,⟨(R u49 Z2907 49),Z6957,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3878⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨Z1317,Z5510,Z1317,Z1317⟩,⟨Z2238,Z6238,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7316,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4626 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1464 u76 76),Z5624,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2440,(R Z6466 u88 88),Z2440,Z2440⟩,⟨Z3465,Z7547,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5140 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5762 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R u52 (R Z2654 u20 20) 52) u56 56),(R Z6700 u64 64),(R (R u52 (R Z2654 u20 20) 52) u56 56),(R (R u52 (R Z2654 u20 20) 52) u56 56)⟩,⟨Z3729,(R Z7796 u64 64),Z3729,Z3729⟩⟩,⟨⟨Z1105,(R (R Z5391 u20 20) u103 103),Z1105,Z1105⟩,⟨(R u98 Z1957 98),Z6036,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u106 Z2986 106),Z7017,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4258 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u88 88),Z5431,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z6088,Z2041,Z2041⟩,⟨Z3028,(R Z7106 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z256,Z4491,Z256,Z256⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨Z2274,(R Z6354 u88 88),Z2274,Z2274⟩,⟨Z3296,(R Z7370 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z5075 u20 20),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1497 93),Z5667,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z6526 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3561,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3561,Z3561⟩⟩,⟨⟨Z932,Z5180,Z932,Z932⟩,⟨Z1782,(R Z5823 u103 103),Z1782,Z1782⟩,⟨(R u120 Z2773 120),(R Z6834 u28 28),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4322,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1187,Z5455,Z1187,Z1187⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z6138 u104 104),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3047,Z7165,Z3047,Z3047⟩⟩,⟨⟨Z290,Z4530,Z290,Z290⟩,⟨Z1393,Z5576,Z1393,Z1393⟩,⟨(R u109 Z2321 109),Z6394,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R (R Z7501 u28 28) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5102,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1529 93),Z5701,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6602 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3617,(R Z7680 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z981,(R (R Z5332 u20 20) u103 103),Z981,Z981⟩,⟨Z1823,Z5968,Z1823,Z1823⟩,⟨(R u120 Z2822 120),(R Z6905 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4379,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),Z5480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨Z3090,(R Z7243 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4586,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1441,Z5603,Z1441,Z1441⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6436,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3433,Z7532,Z3433,Z3433⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5124,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1580 93),(R Z5731 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R Z6652 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3690,(R Z7725 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z1042,(R Z5367 u20 20),Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z6012,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2934 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4434,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1333 u28 28),Z5515,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R Z6246 u88 88),Z2242,Z2242⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7330,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4637 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1473 29),(R Z5631 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6480 u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3491,(R Z7565 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5147,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1648 80),Z5774,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2713 113),(R Z6708 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3738,(R Z7801 u104 104),Z3738,Z3738⟩⟩,⟨⟨Z1109,(R Z5403 u20 20),Z1109,Z1109⟩,⟨(R u98 Z1969 98),Z6048,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2994 u126 126),Z7054,(R Z2994 u126 126),(R Z2994 u126 126)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4271 u20 20),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1154,(R Z5435 u103 103),Z1154,Z1154⟩,⟨(R (R Z2056 u8 8) u56 56),Z6096,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3032,(R Z7119 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R Z270 u8 8),Z4509,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1378,Z5548,Z1378,Z1378⟩,⟨(R u106 Z2282 106),Z6366,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u120 Z3307 120),Z7390,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z554,(R Z5083 u20 20),Z554,Z554⟩,⟨(R u29 Z1501 29),Z5674,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R Z6572 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R (R Z7641 u28 28) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z957 u20 20),Z5191,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,(R Z5831 u103 103),Z1788,Z1788⟩,⟨Z2787,Z6854,Z2787,Z2787⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),Z5461,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6150,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3051,Z7174,Z3051,Z3051⟩⟩,⟨⟨(R u15 Z314 15),Z4541,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1400,Z5587,Z1400,Z1400⟩,⟨(R u109 Z2325 109),(R Z6402 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z7507 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5106,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u126 126),Z5711,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6614 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3642,(R (R Z7687 u64 64) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z986,(R Z5339 u20 20),Z986,Z986⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u120 Z2868 120),(R Z6931 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4398,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R Z5487 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z6192 u28 28),Z2224,Z2224⟩,⟨(R Z3099 u116 116),(R Z7277 u64 64),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z4599,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1448,Z5611,Z1448,Z1448⟩,⟨(R u45 Z2396 45),Z6444,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3454,Z7537,Z3454,Z3454⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5129,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1592 93),Z5744,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3703,(R Z7773 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5376 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z6020,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2953 62),(R Z6987 u28 28),(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z3886⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4447,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1345,Z5521,Z1345,Z1345⟩,⟨Z2250,Z6258,Z2250,Z2250⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7336 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z476,Z4681,Z476,Z476⟩,⟨(R u93 Z1485 93),Z5644,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2477 80),(R Z6488 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3501,(R (R Z7577 u64 64) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z906 u20 20),Z5154,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5782,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2726 113),(R Z6763 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3758,(R Z7813 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z1127,(R Z5411 u20 20),Z1127,Z1127⟩,⟨Z1986,(R Z6056 u88 88),Z1986,Z1986⟩,⟨Z3004,Z7082,Z3004,Z3004⟩,(R Z4158 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34024 ok34024)
